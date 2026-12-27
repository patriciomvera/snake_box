import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 8191327223218675843084) (lf 90117)) (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 1080958476085919788) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 1117024657037197412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 10470088732) (lf 8191246169420499304480) (lf 1155211)) (node (lf 58827026571307) (lf 6715389547731715719196) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495239061920104516) (lf 9150593965840568942644) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449927759) (lf 1103478675795738646) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 1053936880133685292) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1035913683048103964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 1080966172667314234) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974903) (lf 1130511270421233712) (lf 974903) (lf 974903))) (node (node (lf 1286173) (lf 1080992560946429963) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 8043591158634331406380) (lf 8120623145) (lf 8120623145)) (node (lf 1558297154224209946) (lf 9150666036628746534988) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 6272631650169745866760) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3211615) (lf 7231862348601457147924) (lf 1204359)) (node (lf 810742502202318980) (lf 13691027532) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023044291) (lf 8043618184630142189620) (lf 127008023044291) (lf 127008023044291)) (node (lf 843877) (lf 747672312786239496) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 1106020) (lf 8191246172719034187814) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 810733701544968220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 8043699250522946633782) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7583965233) (lf 1130514567479771162) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801122323) (lf 1080963975187660854) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 8633850937998068514856) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 8265096213702441074752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 1130514570432561222) (lf 2056411) (lf 2056411))) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550824107) (lf 7896044227642150830124) (lf 12550824107) (lf 12550824107)) (node (lf 6376087631) (lf 1035944469373681748) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 8191237149027105013768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 7674737328758622568468) (lf 2483134469)) (node (lf 26940786663461) (lf 128657222615126) (lf 26940786663461) (lf 26940786663461)) (node (lf 663621) (lf 7822338320538517733428) (lf 663621) (lf 663621)) (node (lf 61030076604459) (lf 666609718516678668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 954848888546885643) (lf 7674737355146901635140) (lf 647215)) (node (lf 130304007577771) (lf 8633913981795782049820) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 9150548930943806783542) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 1130525562998865952) (lf 811091) (lf 811091))) (node (node (lf 954862087519248530) (lf 1008922871206674443) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550856883) (lf 7822284270745919422504) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 9150566950839874437184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 87046201075363972919820304) (lf 119858310889516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953510063) (lf 918828888695078956) (lf 12953510063) (lf 12953510063)) (node (lf 1585320401457315872) (lf 1035945568885309526) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 7305577262904345001996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3449251) (lf 6272613645666841002010) (lf 1122439)) (node (lf 401449) (lf 16107044964) (lf 401449) (lf 401449)) (node (lf 99740291179273090748661770) (lf 8043744285419708792884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 1130517865075179532) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288604689) (lf 1080956277062172683) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8265096193911231774748) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 9150639002936354357302) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 1130512369261789222) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1053962166686400519) (lf 50031738724379) (lf 50031738724379)) (node (lf 134152566751380) (lf 8855419032465845207080) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120967257) (lf 8486457149184428113996) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 8191020976244990836744) (lf 3244301) (lf 3244301))) (node (node (lf 3422904355) (lf 126455917625396) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 8634040091381441675308) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 8855473103149164445786) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3473749) (lf 6493929535256949604372) (lf 286727)) (node (lf 95119098552483) (lf 116561118134336) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289221) (lf 9150620983040286703660) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 9150666053121420951658) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 11275427880) (lf 7674611236765148987428) (lf 1155085)) (node (lf 58827831861283) (lf 7822194192156302082076) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 1116991671688265780) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 1130514567211335702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 918833285130780683) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 8634112140179386712092) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 117112149942421) (lf 9150620990736868098106) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 1130517867491098672) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 98966515908636) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705065) (lf 8633886968994110799916) (lf 8120705065) (lf 8120705065)) (node (lf 120410684874907) (lf 8634040113371674230868) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 7305658325498614562824) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3408225) (lf 7231889370199221420052) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 117661971955796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 8855274923874838855732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 991335) (lf 1130496974085505032) (lf 991335) (lf 991335))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7305793452179133595690) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 9150395794262824747036) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 1103472079396962336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836931262867980292) (lf 1008908580441292858) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607889) (lf 7084360464600666636328) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881991) (lf 8855392024062220468288) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 87971467526284) (lf 117659019165736) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362575931) (lf 7527136367765052981292) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 9150621005030519259220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 8781541966586139164680) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8191327227616722354196) (lf 11074084997)) (node (lf 3288670247) (lf 14630551642) (lf 3288670247) (lf 3288670247)) (node (lf 565257) (lf 918833286741590068) (lf 565257) (lf 565257)) (node (lf 1630363545428901930) (lf 1130488178260787212) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 1035913685531148316) (lf 8191291225207982391364) (lf 1433745)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8634058111277509328950) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 792723702222815268) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 1053958868151468043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 7822338313941447966760) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1035933474257403968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 6124949611188743929864) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938193) (lf 128654404042796) (lf 123705863938193) (lf 123705863938193)) (node (lf 12886425774) (lf 7896161321232462676012) (lf 12886425774) (lf 12886425774)) (node (lf 123710025179297) (lf 8855473100950141190230) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277107) (lf 8191020978444014092300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3391869) (lf 7969732114849716273178) (lf 1122313)) (node (lf 92919941079177) (lf 136354877866086) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243971) (lf 8855401024664405458996) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 1130491477332590612) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 864785690750451723) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 8855392004271011168284) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8633941019886220738618) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 1130525563401519142) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691307031) (lf 1080956277062664232) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930391) (lf 8265105227498765598796) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 6493929528659879837704) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 981879283478380588) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 9150666044325327929434) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 7453232280287582666764) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 8781325800401094754324) (lf 286739)) (node (lf 95119098552453) (lf 12885721152) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561454579844) (lf 7896026217641687826484) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108016365720846534) (lf 666607519493423112) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 7305793448880598712356) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 8633850931400998748188) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 9150639001836842729524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 1130491477735243802) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403111059) (lf 98965107015732) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 9150666010240467468316) (lf 106114751783081) (lf 106114751783081)) (node (lf 9002984002601856041108) (lf 7822338327135587500096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799962132) (lf 119857237147676) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531963) (lf 7896026213243641315372) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 981901273710936148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211553) (lf 7453250292487068925960) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7231916391796985692180) (lf 1597603)) (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294601) (lf 7896071253637961613364) (lf 4765294601) (lf 4765294601)) (node (lf 7584129065) (lf 1130511267736879112) (lf 7584129065) (lf 7584129065))) (node (node (lf 253969) (lf 16643981319) (lf 7674755355251759988778) (lf 253969)) (node (lf 26941055082509) (lf 819740900799725596) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 954863183272247350) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 1130500274231050272) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670547) (lf 105562176782400) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8486313014205142695976) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 963875880085143616) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 1130525565817438282) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 15034212570) (lf 8265123247394833252438) (lf 15034212570) (lf 15034212570)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 8191075027137100775446) (lf 13221601413)) (node (lf 335911) (lf 136354072559706) (lf 335911) (lf 335911)) (node (lf 729097) (lf 7896161325630509187124) (lf 729097) (lf 729097)) (node (lf 131407411962059) (lf 1130493675819008012) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 8781650087062056714310) (lf 1187857)) (node (lf 1062946280693907620) (lf 8855301932278463594524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123159329734800) (lf 8634085132875273601078) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007219) (lf 1103496268921569316) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 981902375571374166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 8043735271623384268840) (lf 3557187605) (lf 3557187605)) (node (lf 5973401685) (lf 8634112159970596012096) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 123156108116112) (lf 102266661453876) (lf 123156108116112) (lf 123156108116112)) (node (lf 4362575921) (lf 8486457131592242069548) (lf 4362575921) (lf 4362575921)) (node (lf 123709958062240) (lf 8634085152666482901082) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227961) (lf 7453178237092054122508) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79174032212100) (lf 3506557) (lf 7453250302382673575962) (lf 79174032212100)) (node (lf 96768366002340) (lf 6346436651858344083484) (lf 96768366002340) (lf 96768366002340)) (node (lf 1053954476615417994) (lf 8486484157588052852788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1130534358286712852) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 981879282806915079) (lf 11879456905) (lf 11879456905)) (node (lf 1433771) (lf 8265123215508996046876) (lf 1433771) (lf 1433771)) (node (lf 14430134419) (lf 954865382295502906) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 1130512369530224682) (lf 958517) (lf 958517))) (node (node (lf 102814874558611) (lf 128649974808587) (lf 102814874558611) (lf 102814874558611)) (node (lf 16577388711) (lf 8855491090059883266088) (lf 16577388711) (lf 16577388711)) (node (lf 136354006221012) (lf 9150566957436944203852) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195157) (lf 7969669054559328321544) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 123157516910646) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9150566939844758159404) (lf 14161633475) (lf 14161633475)) (node (lf 6778560549) (lf 1117015860944076896) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 7674611223571009454092) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7969687075554907602964) (lf 1138821)) (node (lf 810742502202319010) (lf 136352327729216) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5839118407) (lf 8855256909476329340980) (lf 5839118407) (lf 5839118407)) (node (lf 1108016365720617126) (lf 1103469878763061256) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479126669) (lf 14228217940) (lf 8191291207615796346916) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 7527082315773431414812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8043645207327418089526) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 1130496975293464602) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 8043555127638289121320) (lf 97318390276241) (lf 97318390276241)) (node (lf 48934106488855) (lf 8633995066380284166208) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122612) (lf 1103492972534120516) (lf 16712122612) (lf 16712122612))) (node (node (lf 88521223397525) (lf 128653330300956) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414163272303001642) (lf 8633895976193365557292) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690001999) (lf 1008922871475208276) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178789) (lf 7674638242969750470664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 119861129461846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 729159) (lf 8486367063997741006900) (lf 729159) (lf 729159)) (node (lf 991345) (lf 1130517864806744072) (lf 991345) (lf 991345))) (node (node (lf 385035) (lf 774704900767711243) (lf 7674737344151785357360) (lf 385035)) (node (lf 11068316684945203691532) (lf 7896044218846057807900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449862223) (lf 8265105215404137693238) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 1130514567882424352) (lf 958547) (lf 958547))) (node (node (lf 117110136348821) (lf 112156897542155) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 8043618178033072422952) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 981890278594658368) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 1130525566756962392) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094074909) (lf 9150449846254446313516) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018337) (lf 9150566962934502342742) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3424627) (lf 8191246163922941165590) (lf 73735)) (node (lf 3288670245) (lf 131956428636256) (lf 3288670245) (lf 3288670245)) (node (lf 58829979623499) (lf 8486457135990288580660) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1130500272888872972) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957261) (lf 774711504212951080) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 8486421093999130017820) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1053942375477182518) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603))) (node (node (lf 963870385950048390) (lf 1117010364392734806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661720085) (lf 9150539916047970631720) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 9150639008433912496192) (lf 8120901719) (lf 8120901719)) (node (lf 3260681) (lf 7305577260705321746440) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (node (lf 12953452704) (lf 8043744281021662281772) (lf 12953452704) (lf 12953452704)) (node (lf 6913040483) (lf 1053962166686482522) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 7969714092754625363980) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3408255) (lf 6272631663363885400096) (lf 106507)) (node (lf 96768365985928) (lf 7822176177757792567324) (lf 96768365985928) (lf 96768365985928)) (node (lf 1679437) (lf 1008905279289163828) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1103472078725873686) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 94564711235595) (lf 14027202705) (lf 14027202705)) (node (lf 1958063) (lf 9150566931048665137180) (lf 1958063) (lf 1958063)) (node (lf 1744981) (lf 8486484160886587736122) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1130522265135022122) (lf 2023543) (lf 2023543))) (node (node (lf 837755303000948874) (lf 136348770959460) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 3691421737) (lf 7084360466799689891884) (lf 3691421737) (lf 3691421737)) (node (lf 52232909905995) (lf 1080976068271964236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 6125039683181291503624) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 131953610063926) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 8855446056262632734764) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927751) (lf 1080990361923141732) (lf 7449927751) (lf 7449927751)) (node (lf 3440973) (lf 7453376395475658784780) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 5682272796012252938260) (lf 155653)) (node (lf 55528894275589) (lf 128655343566906) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1116987273641754668) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 8855491124144743727206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 10469212171) (lf 8191291205416773091360) (lf 1269899)) (node (lf 58826892337187) (lf 6862963500321660567580) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495239061920104460) (lf 1035926877187637300) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 1130500273559961622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 1080958476085461003) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491191848) (lf 1053928081826021404) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308436063486509076) (lf 1116994970223149114) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 1117024658043895920) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510377) (lf 8264952087519248678956) (lf 4362510377) (lf 4362510377)) (node (lf 1558295504352788506) (lf 8043744303011894837332) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 6493992579054663139336) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3277151) (lf 7305649324896429572116) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661100425350) (lf 8264979113515059462196) (lf 117661100425350) (lf 117661100425350)) (node (lf 6913040425) (lf 1103473177297993736) (lf 6913040425) (lf 6913040425))) (node (node (lf 112711552966797) (lf 819211) (lf 7969930279830390702118) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 8486313007608072929308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792661942320) (lf 1130517866014703642) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46731190509573) (lf 864793387331960843) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751733905) (lf 8855211866882985787432) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110882003) (lf 954868680830386240) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 1103496271203270726) (lf 2056379) (lf 2056379))) (node (node (lf 87971467575444) (lf 100066832859176) (lf 87971467575444) (lf 87971467575444)) (node (lf 12550824091) (lf 8486340038001930223660) (lf 12550824091) (lf 12550824091)) (node (lf 6376087583) (lf 1053958868151599188) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 7674737322161552801800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 8191246162823429537812) (lf 2483200005)) (node (lf 2751782949) (lf 131955757547606) (lf 2751782949) (lf 2751782949)) (node (lf 5436383241) (lf 7896125296833490157620) (lf 5436383241) (lf 5436383241)) (node (lf 58830516477995) (lf 1103463281961631756) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9150422815860589019164) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 8265123229802647207990) (lf 7584096337) (lf 7584096337)) (node (lf 811059) (lf 1130534359092019232) (lf 811059) (lf 811059))) (node (node (lf 954862087049461892) (lf 116557293060180) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388643) (lf 8043645199630836695080) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 1008911876358930496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 5534653800828964536328) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 123156845821996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12550856879) (lf 8486421102795223040044) (lf 12550856879) (lf 12550856879)) (node (lf 1585320401457250336) (lf 1053959967663226966) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 7453151215494289850380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3187075) (lf 7969714100451206758426) (lf 1237127)) (node (lf 3288670217) (lf 16643981412) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385855918090) (lf 8265105214304626065460) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177963) (lf 1130525561656688652) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 954848889621086236) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 7822284280641524072506) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1053962166686400523) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098977826827436180) (lf 9150566937645734903848) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449987498068) (lf 8634031101774372962380) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3293453) (lf 5682272789415183171592) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 128654940913716) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 9150621008329054142554) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 7674584201973245181964) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 7305586274501646270484) (lf 155659)) (node (lf 99517145063587) (lf 117660629778496) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366530) (lf 8855491092258906521644) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805726941351) (lf 137999045009434) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143932933) (lf 12080701492) (lf 8191120070829955956772) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8855473082258443518004) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994799) (lf 1130517865746268182) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 954862086109429812) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 8855473069064303984668) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307415701) (lf 8855491099955487916090) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 1103500667773452336) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405158271735988264) (lf 9150395803058917769260) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1126021967331868874) (lf 8855401042256591503444) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490077) (lf 7969741112153366380552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7305676346494193844244) (lf 1597579)) (node (lf 100616656707747) (lf 119860995244116) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436399685) (lf 9150422829054728552500) (lf 5436399685) (lf 5436399685)) (node (lf 843817) (lf 1103478674856214536) (lf 843817) (lf 843817))) (node (node (lf 7527046286980976582794) (lf 15436177510) (lf 7674728333653995716650) (lf 7527046286980976582794)) (node (lf 33538124898341) (lf 6863008536317934354460) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 7896161326730020814902) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 1130493677161185312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981046450943836164) (lf 102261292744715) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855234388183685070992) (lf 7822230227550390878248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653084887) (lf 9150539929242110165056) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007277) (lf 1130534361642156102) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 123156577386536) (lf 2214846491) (lf 2214846491)) (node (lf 4094124085) (lf 7822284272944942678060) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195735) (lf 8855491114249139077204) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 7969930263337716285448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 8781650059574266019860) (lf 13221568645)) (node (lf 26940786663433) (lf 126458467762266) (lf 26940786663433) (lf 26940786663433)) (node (lf 729169) (lf 8486421107193269551156) (lf 729169) (lf 729169)) (node (lf 1630361895557480490) (lf 720652914045222924) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 1053928081825431563) (lf 7969930297422576746566) (lf 1433739)) (node (lf 130304007577741) (lf 864776897073512476) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 8855419040162426601526) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056437) (lf 1130500274499485732) (lf 2056437) (lf 2056437))) (node (node (lf 10256777031044682629126) (lf 1080980467862077524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6863008549520194945170) (lf 8043699242826365239336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1053947873035321408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 131952938975276) (lf 123708011454621) (lf 123708011454621)) (node (lf 12886393006) (lf 8043735273822407524396) (lf 12886393006) (lf 12886393006)) (node (lf 123710025113761) (lf 9150621006130030886998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 7453232287984164061210) (lf 2751602697)) (node (lf 97318121824393) (lf 131957099724906) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 9150548929844295155764) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177901) (lf 1130496974890811412) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 9150539909450900865052) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 8855301948771138011194) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 1130534359494672422) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897477251082) (lf 123152013983755) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12282388647) (lf 1116985074618499112) (lf 12282388647) (lf 12282388647)) (node (lf 136904298930389) (lf 963882477154910284) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 7305586267904576503816) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1035951066443448416) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 7231889365801174908940) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 6272586620770541846548) (lf 548899)) (node (lf 99517145063557) (lf 126456722931776) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 8043600170231632674868) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720846502) (lf 1130484879457419272) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 7969903257133114802212) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 9150359765465805717532) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 9150666023434607001652) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 1103472078994309146) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013723795) (lf 98962757812235) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 6641602578033813061672) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098995421161226388) (lf 7896125303430559924288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028512710705334) (lf 1130534360165761072) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10478020867438799962124) (lf 123155772080156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064487963) (lf 8043600165833586163756) (lf 33539064487963) (lf 33539064487963)) (node (lf 1826911) (lf 8634058127770183745620) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7674611221371986198536) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7305703368091958116372) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352519) (lf 8043645206227906461748) (lf 5973352519) (lf 5973352519)) (node (lf 991333) (lf 1130512367248523272) (lf 991333) (lf 991333))) (node (node (lf 385041) (lf 16644104312) (lf 8191264189316566958122) (lf 385041)) (node (lf 33538124849165) (lf 8855256896282189807644) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731147) (lf 8634031089679745056822) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 1103489671583268896) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283283) (lf 105559827677195) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 8633886966795087544360) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 8634040102376557953088) (lf 135804250415255) (lf 135804250415255)) (node (lf 25636552814) (lf 1130534361910591562) (lf 25636552814) (lf 25636552814))) (node (node (lf 6375596059) (lf 131952670539816) (lf 6375596059) (lf 6375596059)) (node (lf 4362575917) (lf 864785693166534700) (lf 4362575917) (lf 4362575917)) (node (lf 15034212566) (lf 981902373222563926) (lf 15034212566) (lf 15034212566)) (node (lf 3375405) (lf 5682263784414951669772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 7969732112650693017622) (lf 11074183301)) (node (lf 2751782921) (lf 15033204832) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 8043735278220454035508) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1130494775330652172) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 8191327260602071187536) (lf 1140957193)) (node (lf 1062946280693907596) (lf 9150449837458353291292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422757008) (lf 8855446061760190873654) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056439) (lf 1103500666968145956) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 1053959969609433174) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074917) (lf 8265096200508301541416) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882133) (lf 8855473088855513284672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 5534689829625983565832) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531868) (lf 105565196386356) (lf 123158188531868) (lf 123158188531868)) (node (lf 4362477601) (lf 8634031084182186917932) (lf 4362477601) (lf 4362477601)) (node (lf 123709957996704) (lf 8855446081551400173658) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277113) (lf 7969687071156861091852) (lf 3277113) (lf 3277113)))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 7674611231267590848538) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 6641584557038233780252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173263995018) (lf 8634058110177997701172) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129856929895) (lf 1130488178931875862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 981870487385358364) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8634031091878768312378) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 1130514568553513002) (lf 2040053) (lf 2040053))) (node (node (lf 120407060603027) (lf 131950455947364) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577388695) (lf 9150638995239772962856) (lf 16577388695) (lf 16577388695)) (node (lf 136354476007638) (lf 9150593979034708475980) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227925) (lf 8191029983444245594120) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 12214632502) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1008900881242652716) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 9150621011627589025888) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342667) (lf 7453277316283856453644) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 8191048004439824875540) (lf 1204357)) (node (lf 774711505958748292) (lf 116561923440716) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6912860231) (lf 9150404814656219037748) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 1130491476527284232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 14362402902) (lf 8781650068370359042084) (lf 112711552868493)) (node (lf 8633913991695816810658) (lf 7822230220953321111580) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 130305886822541) (lf 864791190724673590) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211025) (lf 1130500273828397082) (lf 7584211025) (lf 7584211025))) (node (node (lf 7748434236364146507923) (lf 1116991671687872523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 8264916056523206393896) (lf 132503030833321) (lf 132503030833321)) (node (lf 47834326425623) (lf 9150503900445091135552) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708437720) (lf 1103496271069052996) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521223397517) (lf 131951865233436) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414163272303001626) (lf 9150404810258172526636) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510338135) (lf 8634085149367948017748) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 7305793433487435923464) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 7674728321559367811092) (lf 2483101701)) (node (lf 8486322024707362447494) (lf 123159664394326) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973270537) (lf 8633941016587685855284) (lf 5973270537) (lf 5973270537)) (node (lf 925737) (lf 1130522262853320712) (lf 925737) (lf 925737))) (node (node (lf 253959) (lf 774704907143184412) (lf 7969930285327948841008) (lf 253959)) (node (lf 11068316686594672459788) (lf 8043618171436002656284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712209) (lf 963870382527004726) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1103496268653133856) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 1053954470104891403) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 8486340035802906968104) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 8486484164185122619456) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1130534362850115672) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 1008923970986836054) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 6272559594774731063308) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3473779) (lf 7969930271034297679894) (lf 188423)) (node (lf 2751766537) (lf 136354475212896) (lf 2751766537) (lf 2751766537)) (node (lf 58829979639883) (lf 8634031088580233429044) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498218) (lf 1103489670241091596) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731785) (lf 837761898996252712) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8633995046589074866204) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1116992771199893558) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419))) (node (node (lf 117659959222406) (lf 1008926172627337306) (lf 117659959222406) (lf 117659959222406)) (node (lf 93091568025196665124454420) (lf 8043744278822639026216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 9150666030031676768320) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 7453151213295266594824) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1080983764853358682) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 6272631652368769122316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3441023) (lf 7453250305681208459296) (lf 221195)) (node (lf 1400875) (lf 8264898035527627112476) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8486511179185817124916) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 1130493676490096662) (lf 7449960551) (lf 7449960551))) (node (node (lf 7674638256168252833928) (lf 1035922479140667399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 1008892085149630492) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 8634058113476532584506) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 1130525563669954602) (lf 991351) (lf 991351))) (node (node (lf 981870491076804746) (lf 1080990363466727526) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8120623157) (lf 7527082324569524437036) (lf 8120623157) (lf 8120623157)) (node (lf 52232909840411) (lf 1117004865827799116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7231844327605877866504) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021443) (lf 9150593961442522431532) (lf 55531042021443) (lf 55531042021443)) (node (lf 7449927719) (lf 1117019159478976612) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 7674737324360576057356) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 6051207677487115059220) (lf 286725)) (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021381) (lf 8634112148975479734316) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 10470121500) (lf 8191327234213792120864) (lf 1400971)) (node (lf 58827831877675) (lf 7084324429206577840156) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1053941275965554740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 1130511268676403222) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 1116987274648551468) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1080949679992897564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 8634112156672061128762) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 1130514568956166192) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 92369446043676) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705077) (lf 810742497637990444) (lf 8120705077) (lf 8120705077)) (node (lf 122610245066907) (lf 8265105231896812109908) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7453223270889304653832) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7674584206371291693076) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 131955086458956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126457193447558) (lf 837768493448773684) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098343) (lf 1130494775062216712) (lf 8121098343) (lf 8121098343))) (node (node (lf 6346382602072256233604) (lf 1138788) (lf 8191327237512327004198) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8633886960198017777692) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 918834386253217846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192107217) (lf 1130525562596212762) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 954865381221548043) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 9150359772062875484200) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441748167) (lf 8486457142587358347328) (lf 119311441748167) (lf 119311441748167)) (node (lf 958525) (lf 1130517868967493702) (lf 958525) (lf 958525))) (node (node (lf 87971467575436) (lf 105564391079976) (lf 87971467575436) (lf 87971467575436)) (node (lf 12550758555) (lf 8633913990591875072044) (lf 12550758555) (lf 12550758555)) (node (lf 6376054863) (lf 1080980466318475348) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 7969885227341442498568) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 7969930269934786052116) (lf 9463472261)) (node (lf 22542605918217) (lf 136353804124246) (lf 22542605918217) (lf 22542605918217)) (node (lf 729157) (lf 8043699249423435006004) (lf 729157) (lf 729157)) (node (lf 1630363545429098570) (lf 1130484879725854732) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 1008892087498440732) (lf 8191246189211708604484) (lf 1187979)) (node (lf 130303739125925) (lf 7527136358968959959068) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901350691461298487312) (lf 981884781036519478) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 1130494776941264932) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 116554944118795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 8265006128515753967656) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 8634085138372831739968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 5682227753418909384712) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516209168) (lf 11543543852) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105565600006318) (lf 8633995055385167888428) (lf 105565600006318) (lf 105565600006318)) (node (lf 1585320401054597152) (lf 1080981565830103126) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260721) (lf 7674512144379207122956) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3219847) (lf 6272631660065350516762) (lf 1368199)) (node (lf 335881) (lf 128658296356966) (lf 335881) (lf 335881)) (node (lf 99740291233317385788735498) (lf 963869283015376948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 1130534357749841932) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 837764092583575563) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8486457122796149047324) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8265006138411358617658) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 1103496269055787046) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1053962168901124186) (lf 50031738707987) (lf 50031738707987)) (node (lf 134152566636692) (lf 9150593959243499175976) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509781) (lf 9150539935839179931724) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 5903633718300100444168) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9150548925446248644652) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 8855491117547673960538) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 7674521155976508391444) (lf 286731)) (node (lf 99517413499043) (lf 119859653066816) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 9150638997438796218412) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 138004682154094) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 12080734260) (lf 7453277329477995986980) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 774704904525938716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 9150620987438333214772) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1130525562327777302) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 8855491083462813499420) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 9150639005135377612858) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 1130522265537675312) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 112160655638556) (lf 33537319477261) (lf 33537319477261)) (node (lf 1405189058732671016) (lf 7527091331768779194412) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1126021967331868826) (lf 9150548947436481200212) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522845) (lf 8781397851398063046664) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7453250299084138692628) (lf 1335443)) (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973270597) (lf 7527136372163099492404) (lf 5973270597) (lf 5973270597)) (node (lf 8121098341) (lf 1130500272620437512) (lf 8121098341) (lf 8121098341))) (node (node (lf 7527046286980775231620) (lf 15704342539) (lf 7969876238833885413418) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 7527091322972686172188) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8043735279319965663286) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990160) (lf 1130494776672829472) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10182981059645553156100) (lf 1053944574500093963) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8855301943827497320592) (lf 8043591156435308150824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881943) (lf 8043744292016778559552) (lf 122610110881943) (lf 122610110881943)) (node (lf 16779215084) (lf 1130517869235929162) (lf 16779215084) (lf 16779215084))) (node (node (lf 2214846487) (lf 11275108392) (lf 2214846487) (lf 2214846487)) (node (lf 4094124077) (lf 7896071249239915102252) (lf 4094124077) (lf 4094124077)) (node (lf 123160269373654) (lf 9150639019429028773972) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195179) (lf 8191291192222633558024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 7305604289999667413014) (lf 10000375941)) (node (lf 3288670247) (lf 128657491050586) (lf 3288670247) (lf 3288670247)) (node (lf 5973352457) (lf 8633995059783214399540) (lf 5973352457) (lf 5973352457)) (node (lf 131407546245291) (lf 1130491476795719692) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 1053928084040663068) (lf 8191291226307494019142) (lf 1433735)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 9150566945342316298294) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 1103489671851704356) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 1117009264881107028) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482805) (lf 918826689671823400) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1080969471202197568) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 6493884492663606050824) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454609) (lf 136350985551916) (lf 123708011454609) (lf 123708011454609)) (node (lf 12483739822) (lf 8265096202707324796972) (lf 12483739822) (lf 12483739822)) (node (lf 123709622460577) (lf 9150639020528540401750) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522869) (lf 7305586270103599759372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 7231889373497756303386) (lf 9740061023700435124228)) (node (lf 97318121808009) (lf 136355146301546) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314768067) (lf 8265123228703135580212) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 1130500273425743892) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 954857688062918700) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8634040082585348653084) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 9150449853951027707962) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 1130500274902138922) (lf 958565) (lf 958565))) (node (node (lf 85232590957988797898440714) (lf 1053965465221333003) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12282388631) (lf 8855473075661373751336) (lf 12282388631) (lf 12282388631)) (node (lf 123159866687700) (lf 9150548943038434689100) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293455) (lf 7453160220494521352200) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 8634058105779951190060) (lf 14161600707) (lf 14161600707)) (node (lf 1053968771877191842) (lf 1053965465221365856) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3342663) (lf 7305676342096147333132) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 7305604288900155785236) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 128655746220096) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366468) (lf 8264961099116549947444) (lf 116561924366468) (lf 116561924366468)) (node (lf 1071983720075411622) (lf 1130485978969063432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112709673787525) (lf 14228185172) (lf 8191264186018032074788) (lf 112709673787525)) (node (lf 129205167038635) (lf 6862999529118679597084) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 8486340043499488362550) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436235950) (lf 1130493676758532122) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161207443) (lf 1053941275965161483) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 6862963506918730334248) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 8043699256020504772672) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2039929) (lf 1103490773510832196) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 10469802012) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064422427) (lf 8264961094718503436332) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 8855419056655101018196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 7305703361494888349704) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3457381) (lf 7674638249566820237332) (lf 1089541)) (node (lf 6715398561535624495238) (lf 131955623329876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 663623) (lf 8265006135112823734324) (lf 663623) (lf 663623)) (node (lf 8120999977) (lf 1130514566271811592) (lf 8120999977) (lf 8120999977))) (node (node (lf 647185) (lf 16643981323) (lf 7305793455477668479024) (lf 647185)) (node (lf 11068316686594672508964) (lf 7084387479601361141788) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 1103490771094913056) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 99516339626117) (lf 1053947874981527616) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 819747497869492264) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 9150548936441364922432) (lf 122609976631495) (lf 122609976631495)) (node (lf 25636552798) (lf 1130525566220091472) (lf 25636552798) (lf 25636552798))) (node (node (lf 6375596055) (lf 136350717116456) (lf 6375596055) (lf 6375596055)) (node (lf 4362575901) (lf 8486367059599694495788) (lf 4362575901) (lf 4362575901)) (node (lf 14967062742) (lf 8634058128869695373398) (lf 14967062742) (lf 14967062742)) (node (lf 3391789) (lf 5903624713299868942348) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 3288670245) (lf 126458870415456) (lf 3288670245) (lf 3288670245)) (node (lf 50033081294923) (lf 8265096207105371308084) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 1130496974353940492) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 774711497837576199) (lf 8781623070961850581072) (lf 2214731789)) (node (lf 1062944631225090188) (lf 8265060165114212745244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653840) (lf 9150593966940080570422) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023651) (lf 1103503965503078436) (lf 2023651) (lf 2023651))) (node (node (lf 100065692762246) (lf 1053959967663112203) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094074901) (lf 954855486690852904) (lf 4094074901) (lf 4094074901)) (node (lf 6510288983) (lf 9150620994035402981440) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 5682263782215928414216) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453062800) (lf 112162266251316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1441187618913386528) (lf 8855392013067104190508) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1013431976446263456) (lf 9150593986731289870426) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309881) (lf 6272613637970259607564) (lf 3309881) (lf 3309881)))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 7305793443383040573466) (lf 92368171745412)) (node (lf 92919873962120) (lf 7084306414808068325404) (lf 92919873962120) (lf 92919873962120)) (node (lf 8634058123378647646346) (lf 8855419039062914973748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211051) (lf 1103469879702585366) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 11879587985) (lf 11879587985)) (node (lf 1433767) (lf 8486484144393913319452) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 9150539925943575281722) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1103496269324222506) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 131948912345099) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986125593821334) (lf 9150666016837537234984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007636) (lf 1035940071327170636) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 5903651732698609958920) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 8486511174787770613804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 9150639026026098540640) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7305793435686459179020) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 6272613642368306118676) (lf 1335429)) (node (lf 810740302977712260) (lf 117661435084876) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6912925767) (lf 7084387492795500675124) (lf 6912925767) (lf 6912925767)) (node (lf 7584145509) (lf 1103472077786349576) (lf 7584145509) (lf 7584145509))) (node (node (lf 95118293049477) (lf 14362435670) (lf 7305793449980110340134) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 8043591149838238384156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 7822338321638029361206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584210993) (lf 1130511268944838682) (lf 7584210993) (lf 7584210993))) (node (node (lf 1220629) (lf 1116991672963498036) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 774711501595705384) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 7896161332227578953792) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712106200) (lf 1130525565414785092) (lf 16712106200) (lf 16712106200))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414163272302936090) (lf 7084387488397454164012) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338079) (lf 8855446078252865290324) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 7674728314962298044424) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 8191237155624174780436) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 14362116182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581641) (lf 8855301945472603127860) (lf 581641) (lf 581641)) (node (lf 991273) (lf 1130525561388253192) (lf 991273) (lf 991273))) (node (node (lf 385055) (lf 837755301926486044) (lf 8781623053369664536624) (lf 385055)) (node (lf 97318390292645) (lf 8264979100320919928860) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 8486466144289054965814) (lf 6510223437) (lf 6510223437)) (node (lf 974931) (lf 1130517866417356832) (lf 974931) (lf 974931))) (node (node (lf 810733704834072708) (lf 1080976068271767563) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 8633913988392851816488) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 8634058116775067467840) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 1103512765488545886) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808796176) (lf 116559775957036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953542839) (lf 8043699245025388494892) (lf 12953542839) (lf 12953542839)) (node (lf 53332287299617) (lf 8855446079352376918102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 6493920523659648335884) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3506547) (lf 8191327228716233981974) (lf 319495)) (node (lf 335909) (lf 15435874404) (lf 335909) (lf 335909)) (node (lf 58829979607107) (lf 8855392017465150701620) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 1130512367516958732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473609) (lf 981877087072370728) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8855473083357955145782) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 119853479051275) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 8486484150990983086120) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 7896161338824648720460) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7674512142180183867400) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 963864884968865836) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1117012562409193562) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 7231862344203410636812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3473791) (lf 7305793446681575456800) (lf 352267)) (node (lf 25841543503907) (lf 8855193845887406506012) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535388921869) (lf 8634085131775761973300) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1130494776001740822) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8855446047466539712540) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308436063486623812) (lf 8634085135074296856634) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974951) (lf 1130534359763107882) (lf 974951) (lf 974951))) (node (node (lf 981886983818403978) (lf 1117019160754192486) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4362526761) (lf 7822230229749414133804) (lf 4362526761) (lf 4362526761)) (node (lf 1558297154224275530) (lf 9150621000632472748108) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 7305631303900850290696) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704884293) (lf 1035922479141126188) (lf 5704884293) (lf 5704884293)) (node (lf 7986798631) (lf 1080992560946430052) (lf 7986798631) (lf 7986798631)) (node (lf 3490125) (lf 8781559983183671934988) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 6272568606372032331796) (lf 548869)) (node (lf 88255274378863047984037892) (lf 112163071557696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 8855473077860397006892) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 9150666050922397696102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 11275395112) (lf 7453250307880231714852) (lf 1663115)) (node (lf 58827831894059) (lf 7527046286976412385308) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920055308) (lf 1080962874132430900) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090799) (lf 1130512368188047382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422773267) (lf 1116987274916986924) (lf 3422773267) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1116978477548732444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 8855473085556978401338) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 1103496269726875696) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 8486313016404165951532) (lf 8120606761) (lf 8120606761)) (node (lf 122610245001371) (lf 963886875201421396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 6494001586253917896712) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3342687) (lf 8191093040436098662420) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 136353133035596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126458200121478) (lf 8633913994989921583156) (lf 126458200121478) (lf 126458200121478)) (node (lf 925799) (lf 1103475376321282056) (lf 925799) (lf 925799))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 8781650069469870669862) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 8855247889082935050268) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8633995060882726027318) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 1130534358689366042) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122309) (lf 981886982677020730) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030800529) (lf 6862999535715749363752) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748119) (lf 8634031095177303195712) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502318652) (lf 1130522267014070342) (lf 25502318652) (lf 25502318652))) (node (node (lf 86321998758028) (lf 116559507521576) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126002723126591642) (lf 9150422824656682041388) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376054815) (lf 1117009263874310228) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 8191246156226359771144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 8191291198819703324692) (lf 10000343173)) (node (lf 2751782949) (lf 123159932829786) (lf 2751782949) (lf 2751782949)) (node (lf 5973254153) (lf 8265060178308352278580) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 1130485979237498892) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 85768618082315) (lf 7969930296323065118788) (lf 1187975)) (node (lf 97318390243469) (lf 7822284264148849655836) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 8486484158687564480566) (lf 132506252353741) (lf 132506252353741)) (node (lf 13651122103079349665842) (lf 1130496975964553252) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 954862087519248516) (lf 1053958870097805396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824099) (lf 864783494143279144) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 9150593972437638709312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 6051162634893771505672) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 126455380754476) (lf 106113677893777) (lf 106113677893777)) (node (lf 12886425782) (lf 9150503889449974857772) (lf 12886425782) (lf 12886425782)) (node (lf 123710025179345) (lf 1117010363385938006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 7969660049559096819724) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3375485) (lf 7453223280784909303834) (lf 1630343)) (node (lf 97318121824421) (lf 131956831289446) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410282221763) (lf 8634040095779488186420) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 1130488178797658132) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 837764098019508268) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8634031075386093895708) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 864793389747929146) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 1130517866820010022) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 1117012563415990362) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1035920280117870632) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 8043744298613848326220) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 6272568599774962565128) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 136351522422836) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 8265123224305089069100) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 9150639022727563657306) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7305658327697637818380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 8191029990041315360788) (lf 548875)) (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163408068740) (lf 9150666019036560490540) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805189808295) (lf 1130480481410842632) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 7674638258362913259556) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8486276978811053899804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 8855491096656953032756) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 1130534358420930582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 98962757812231) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 9150638988642703196188) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109332) (lf 9150666026733141884986) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 1103503966308384816) (lf 16577781943) (lf 16577781943))) (node (node (lf 10477894764999764770828) (lf 117658213859356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1405189058732654632) (lf 7822239236948668891180) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1126021967331803290) (lf 8265123246295321624660) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178785) (lf 6494019600652427411464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3375461) (lf 7674611227969055965204) (lf 1597587)) (node (lf 100617059377319) (lf 14227898452) (lf 100617059377319) (lf 100617059377319)) (node (lf 581701) (lf 7822284277342989189172) (lf 581701) (lf 581701)) (node (lf 925797) (lf 1103489669972656136) (lf 925797) (lf 925797))) (node (node (lf 139275) (lf 16107233392) (lf 7674737340853250474026) (lf 139275)) (node (lf 33538124898317) (lf 7822239228152575868956) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990128) (lf 1130496975696117792) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 954868683179196480) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8265105220901695832128) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986864223) (lf 999910175803162698) (lf 7986864223) (lf 7986864223))) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (node (lf 4094124061) (lf 8043645201829859950636) (lf 4094124061) (lf 4094124061)) (node (lf 123160269373654) (lf 9150666041026793046100) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244331) (lf 8191327221019652587528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 7969687076654419230742) (lf 11074117765)) (node (lf 2751782921) (lf 131956025983066) (lf 2751782921) (lf 2751782921)) (node (lf 663561) (lf 9150503893848021368884) (lf 663561) (lf 663561)) (node (lf 130307900137643) (lf 738667312554737676) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95667176423558) (lf 1080949679992307723) (lf 8191327255104513048646) (lf 95667176423558)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429430988) (lf 1008906378800791606) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 1117009265149542484) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074931) (lf 7896161319033439420456) (lf 4094074931) (lf 4094074931)) (node (lf 53332287348821) (lf 1116998268758032448) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 7231754255613330292744) (lf 3482023) (lf 3482023))) (node (node (lf 105563922071696) (lf 100067638165556) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581121) (lf 954857685714108460) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 9150666042126304673878) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178809) (lf 6272586616372495335436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 7305676349792728727578) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 136355548954736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 981896882577490058) (lf 981883681524891700) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080994218401956012) (lf 1130514567077117972) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10805715081) (lf 954857684640038923) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 9150548916650155622428) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8265060181606887161914) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 1130511270018580522) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282290327) (lf 9150620980841263448104) (lf 12282290327) (lf 12282290327)) (node (lf 1117015867454570708) (lf 8265123241897275113548) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 7674521149379438624776) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 8855419034664868462636) (lf 15235342531) (lf 15235342531)) (node (lf 6778806341) (lf 1080987063388242016) (lf 6778806341) (lf 6778806341)) (node (lf 3195211) (lf 7453250294686092181516) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7674539170375017906196) (lf 1106053)) (node (lf 6641602578041397330052) (lf 131954281152576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 819754094939258932) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 1130488177992351752) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 14227767307) (lf 7969930278730879074340) (lf 95118293082253)) (node (lf 102816082649251) (lf 7084360458003596869660) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130494776270176282) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 7895981175048344272936) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 918839883811356736) (lf 1761367) (lf 1761367)) (node (lf 991321) (lf 1130512371275055172) (lf 991321) (lf 991321))) (node (node (lf 10478020867438799912972) (lf 126454307012636) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 32439015923739) (lf 819749696892747820) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 9150566961834990714964) (lf 6510338139) (lf 6510338139)) (node (lf 3293473) (lf 7453277314084833198088) (lf 3293473) (lf 3293473)))) (node (node (node (lf 872488965) (lf 3506533) (lf 8191147083631627206676) (lf 872488965)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436399625) (lf 864790091213045812) (lf 5436399625) (lf 5436399625)) (node (lf 827433) (lf 1103496267042521096) (lf 827433) (lf 827433))) (node (node (lf 253963) (lf 16644137080) (lf 7674728336952530599984) (lf 253963)) (node (lf 11068316686594672508940) (lf 7822257242551085383708) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731143) (lf 8043744286519220420662) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 1130512368859136032) (lf 974965) (lf 974965))) (node (node (lf 117108525670533) (lf 1053947873035026443) (lf 117108525670533) (lf 117108525670533)) (node (lf 92484965266054652776169490) (lf 7084387486198430908456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211661586583) (lf 8265123235300205346880) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636487262) (lf 1130534362313244752) (lf 25636487262) (lf 25636487262))) (node (node (lf 1318945) (lf 98967589650476) (lf 1318945) (lf 1318945)) (node (lf 4094074925) (lf 8633941012189639344172) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8855419057754612645974) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7969876227838769135638) (lf 13221798021)) (node (lf 26940786647049) (lf 128657893703776) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060803) (lf 954862083760619572) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 792710508083281932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 774711497837576203) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 918820092602056732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429430928) (lf 1035927976699265078) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023635) (lf 1130525563267301412) (lf 2023635) (lf 2023635))) (node (node (lf 117657878806662) (lf 1080981567373705302) (lf 117657878806662) (lf 117657878806662)) (node (lf 3557072917) (lf 8634031081983163662376) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 8855491103254022799424) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 7231790284410349322248) (lf 3227913) (lf 3227913))) (node (node (lf 123158188531856) (lf 116560312827956) (lf 123158188531856) (lf 123158188531856)) (node (lf 12953460897) (lf 9150539918246993887276) (lf 12953460897) (lf 12953460897)) (node (lf 123709555343520) (lf 1035947767908565082) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359035) (lf 7305631306099873546252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368641532038) (lf 3383707) (lf 8781650062872800903194) (lf 92368641532038)) (node (lf 96768366002312) (lf 7527028272577902870556) (lf 96768366002312) (lf 96768366002312)) (node (lf 1053962173196812426) (lf 9150566944242804670516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 1130491477466808342) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 1008900880973791243) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8855419025868775440412) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 9150548933142830039098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 1130517867088445482) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 136347495727115) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362526773) (lf 6862999537914772619308) (lf 4362526773) (lf 4362526773)) (node (lf 1794139) (lf 1053954470105088076) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7969687068957837836296) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8634085127377715462188) (lf 1613893) (lf 1613893)) (node (lf 6913024039) (lf 9150666047623862812768) (lf 6913024039) (lf 6913024039)) (node (lf 3391821) (lf 7453367388276404027404) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 7969714097152671875092) (lf 1597573)) (node (lf 810742502000967812) (lf 123158993305676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 7822257255745224917044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121016421) (lf 1130493675550572552) (lf 8121016421) (lf 8121016421))) (node (node (lf 112710479093893) (lf 15033491552) (lf 7969876236634862157862) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 8264952078723155656732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 7896125297933001785398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 1130512368456482842) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 100064618643510) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 8486276985408123666472) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 8043735284817523802176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427))) (node (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584825526706189451290) (lf 7822257251347178405932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 9150593983432754987092) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 7969876220142187741192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 7453376399873705295892) (lf 1409392645)) (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (node (lf 5973352517) (lf 9150449850652492824628) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 1130534357481406472) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 954848891969896476) (lf 8781650074967428808752) (lf 647199)) (node (lf 97318390292621) (lf 837755299309240348) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965261) (lf 8634040096878999814198) (lf 7583965261) (lf 7583965261)) (node (lf 974899) (lf 1103500666699710496) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 1008922873824018516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 8855274917277769089064) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 8855419045659984740416) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164884652048) (lf 117659287601196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953542831) (lf 8265060173910305767468) (lf 12953542831) (lf 12953542831)) (node (lf 1585320401457315920) (lf 9150593984532266614870) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 7231790286609372577804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3252619) (lf 8781650060673777647638) (lf 581639)) (node (lf 3288670217) (lf 15704342628) (lf 3288670217) (lf 3288670217)) (node (lf 99739700883462732043010058) (lf 9150539922645040398388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 1130514566540247052) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957257) (lf 92365687947275) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 8043735265026314502172) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 8855491097756464660534) (lf 5704933443) (lf 5704933443)) (node (lf 2056371) (lf 1130511269750145062) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 1035947770391609434) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152566751396) (lf 8634058103580927934504) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901717) (lf 8043735291414593568844) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 7969660047360073564168) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 12080414772) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8486466138791496826924) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 8634112174264247173210) (lf 6778806307) (lf 6778806307)) (node (lf 3522875) (lf 7305649320498383061004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 614411) (lf 3506559) (lf 7674737335355692335136) (lf 614411)) (node (lf 32438747504683) (lf 6641602571436743295004) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 1130496975025029142) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 9150593952646429409308) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 1053944574500438074) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974935) (lf 1103489672657010736) (lf 974935) (lf 974935))) (node (node (lf 981886983751221386) (lf 1080992560946429959) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120705079) (lf 7896017206044386557996) (lf 8120705079) (lf 8120705079)) (node (lf 1558297154224275482) (lf 9150639015030982262860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 12483067962) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778626117) (lf 1053936877919043628) (lf 6778626117) (lf 6778626117)) (node (lf 6912794663) (lf 1117021358502264932) (lf 6912794663) (lf 6912794663)) (node (lf 3539277) (lf 8191291194421656813580) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p37624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cfc747805b01761c841e7829b0192032c16c82eb05e23c4c77e807d08bb1f148ce8ec3072b172c79b429b879e3a3c4cf80bb138a1c8c390871f0dbe1b4c1e6836706ea0194115829b1dfa0e547538105174a2ddc1ed845d1e661e66043847688bb1c7c22e89010f312dde3bb873f0e7a1dd439d875d020a01f402d8b77006a00540ee8ed900a6013c1348e711cca38fc0698187011d2e9602d814896ef0f3c02d87750eee1cec39f87cf0e7a2e9410f838b16ee3b640fc8014974b0f3c1a6838a96ef087c1c582031db11e6675387230e3e117422b8ba5178a05845489143019d0e5602d87230e421b7c365808302fe006c07e810b1ce20d8410f81491db21dd41ab873b0f9e0e2a021ce8f00b602ec39187210dbe1b2c8cb859f072a01fc2bd8ea7010605fc5bb801b005a03f40858efd1ce246dc1e791b9079a0d9c0a883610eea087c39d8ed90f3207741ab8043040946e604187210e4605f405d80c905b20bac78987c5234a3b0c06b819b1cc946de02d8723078e0f241b382d905ea0544775877d03be38361118ba18e961e9a1cac59f0b26271470687230e421c7c36e86d31e66021c8988b770a963bf45d08be10bb6191441d875110ce0e5475391b582fe00bc23b51b38396174a1cac3950e4d46c68cb845b0e6e46b632291a990f220f6435883ca34f1e9c061874b0ed945fe3918721234d2dde391871f15170bc414f42218b963cfa05dc723017602f48d78ec323663a9c0d88e8f04422a2c8d883cd07921efc1b3836f07ae1cec7758f130f3e088c8d691a903b23bf446c913e844346bc76191b31d4e06c47478063138a08fc8da822102aa0dbc7758243049e3b6471f805322fd088611f86df0d962ddc1b08219843200741104b778e461c8436f86cb16ed46d611f81b11d1e1c8c39086df0d96006c016810904362dde76c836303fe2e040b18b76a36746bc76180b7016227143918721010605f40bf81990302066c00d802d01fa39c4732803f011e1d7c3b0873f0e861f043b991b1047e086c76c81ff025146c68d78ec3017a02c43918a8b07920f3c1eb83011e2546be3918721035606b47538e8f0106469a8d4c723047e2a2c1e482fb23520f628d6c0bd017646ae0ef8222a3531c848d48ea7036206cc7478f3b9e7e16d42e5852d0a763cdc79d84331e5546a63908083235646a42d88f3e951702f405d80b70e461c8406582f505d60bc48d48eeb1e263bf479f81df0b6a16c428b8a8b078e0d9c11187a10f4a1cfc3a387ad0ef60a2c8d68ea702fe03f4088814d1d1d46b6390816313812a2e05e80b701621c841e791ab06023a9c3df81ab0e763b0c3d581cb0516058c0af8a8aa3571c8c390817d02fe072c0888ec3035a3a3a8d4c7230e4206d40d98e8f1d4e469e088817ea34b0c048d1c0c323431efc8cfc8630ec94676390871f01ca0c043df873b0eca030c25384a923291f16391872101c20c043df87c50e761d1c3b287950186465c79f85b10b6e07040c0919b02fa3a9a8cdc181030606147388e652333013405251978e421c7c25a84b1232b3cac8988f32a3271c8c06683cca3231c8c8c7c0c90799463603282f52317078c11a407580c201d2428c6d30d961c623a7c74f10a1462606480f1230f0f641e451858db61b4c1198612a307012c87f5181a2fa3a9a8bfc0ef00dd45f6391872122f7020c0bf51798dbe1b4c1ba51778e460be41e451758e521c7c1e083250d2e1aba8b9c6f50ace1c6a8b8c1ed03de1b9a8b7c6f50e5945b637d8734a2cb1bdc8b2516b8ea245a64338726a2cf21a42df516586720d828b1c70b22ad45862e0886990521d363a688690e4d457e88e8032a2b71bcc272856722b545763808734a2b704e4287511f8b7e201443588288f971c9c88f87caa2b312ec35651578de61c6a42cc8590d8d455626586b0900f21844035153822e1b9a8a8c6f30e0e1c628a7c81f105a1f728a6c803102f21dc40b480f8a3e200c43b880ea29721843e5514986520c540675147805a00bc2f65145813207240d25143838e02640d251418db61b34396513f85e20a6289ec2ef053944ee377855109b613f289cc01b005e10320f3c1e703ca0e9a89bc3a7010a0794178829ca26b14ec29a811aa2670fac2375131810e0fac23b512f8dee0d7a896c109027944ae8958fab086a3e92895c44b08723e8a894c305224f1e7c43187be874f1c8c1d3442380ce10943868422a24b21243bd512386760d7a890c7271066447e430886ca23b079c0f486e6a237019c211511980c203dc038511781de073a88ac6ad0d6a0bb40675113a092403c28c9042898b129c262511181de0742887c0ef221b0184038510b8aee172c8825109821204fa0eac0c703a91c76379871ca20f0184078826d00e51526176869488df021c23745438a921b5c2a151059c6a15ec71e51038a8a150c3869100a1f7021c1f290faa203019c1f18424a1ff018407980728b97172c2d850fd80c203cc03850fb891211ba87cc6dd0d9e1cb287bc4590afa43d6393881721e721dc433464d8c9a0bcc14f50f183d60a62418c86b106143be15a90ed8e4e1ee4429886ea1d71b7436790e98cda1cb2873c4590b05439630690dca1c721dc43a50e1823205ea5eacd2907662f5286fc4e909d600ca86ec1eb05de08f286dc59509c615f286cc2fd0569435e25f84c31ae5) (ReplayFast.packedGroup 6 0x3b6402d81b11c7e0374110415fa38638fc775815f1d8646bc8df415f86be010c1638f13238638fc1618efd1dd6077c02e91cb083605b4152815e84431c84110415f81ba06048e08ea705b601f439081cf1ce20f3c39d87ab0516057c110d19d234a3cdc8cb8220a3970d7c02182c71e26472c1248eeaa3970d7c02182c71e26097c76c8e3ea32706c40a4441ba3260d9c1af8043058e3c4c8e18e3f00b2106c76182c31dfa0b6c0b682a50e46472c1e482f51dd6092c8d5879f0e7639c28e5c35f232602040b691caa39f46ec06751c983364702738c25f01ba01643a987bf06020f3c0e7819f1ce1464e1af8043058e3c4c8e18e3f01ba01641618efd05b60a9439183c723260f341e782f51dd6097c0ef83010f7e1f0c39d87430f3e1d5c11183691d1e05540848e719ce2471e01c806ca3870d7c027806102da01c276cc35f009e01840b6826900e5106e76c80cd05ea3bac20d91c31c7d106e1af804305863bf476c82f51dd6077c1638f1305b601f439191af078e0f3c20d51af86be010c1638f1304960b0c77e81df00ba038416d82a5235d470e1af804305863bf40ef805d058e3c4c07081b705b6013c0b682a500de08fc8df91af87a60d9c79dc301224e088a78fc8630f3d3b660db835f00860b1c732c723230d2dde030806e86bf010c394835f010a2dda1afc0430e520d7c5bbc2d500861f148e68ec305d63994152872307920f3c5bb8181030a47047534b7781aa46bc03c81bd0f221cfc3af808f006a00dc8838e3e93fb21943c0435f80861f1417587230e3e0af4151801d005a07ac77583c922fa3b6402187c5239a1b7c365831706be090c7328ec31d4e06940c28a7306ae04f473847c58e521c8c38f82d305ae0214178839482db010c39487230e3e031406483c9063a05b416982d7072b0794151416d80861c8c06483c9063a03a41ec404381763bf402187c5239a3c4c1548e6501d202ec77e87c5239a3c4c02182a91cca02041538ed9009e02940cd8ea70302010c05d8efd0f8a473478982a91cca02041538ed9009e02940cf8e7101520b6c03e872102022ddc0b68e8f00b606c48e381490ef21d0c3b480c313fa465c7998f3f094e0e520b6c04301763bf43e291cd1e260aa47328081054e3b6402780a501521c840b689fd1e6615ec79d49fd8e421c7c4fe416d9e260aa473287210e3e05b479989fda26212442468f2b1e3e10ac79b47f181861e043a3c8650ecd05b678982a91cca067c738810108f201f4390871f23863cdc25389fd0fe21d1c3c2816d050a29324fec07d0e461c84231828513f9470e23c87210b96125c79f8f1f232e06cc8e14b778f8a473478980430e422ddc79980e51e6e172c79f857b2391473639182eb07ae0f228e4c7290e423c4c17f86af149d2dde02180bb1dfa1c8c390871f010e47241e482eb16ed47268e48087239746ec1e080cea393021c3e2804301763bf439187210e3e0f1c1eb8b779e2611cc15480e516ed471e391836706d20f3417a8eeaa3870f7c0b4845f0f0a21243f851b98e76466e3c781be8f8b3b0c39187c50302470c8e083d91d4e0f24064919a9c1b38343b651898e4646223e2c0bb1dfa46fc3e2836f1dd60b840ef805d06ce3b0c8d787232372032406883c9079e0f640de80f10f1e38fc39d824f0f3e088a8dcc0bb1dfa010c45e91bf0f8a0dbc77582e103be0d9c76191af237646e48e380cf05d63c4a45ec7230e3e020404181a5119a0a1445e51c780ba09241e98223037a1e7c431878ea38b467c3c751b99d8646ec06a80db23711f168df83671d8646bc8dd87230dbe1b4c747805b06ea0bd41e483cf07b21f140a487750e761e3c8e181bd01a2035406d8e651c7e09ac0228072a38706048e08ea7233606140758e64a3831c8c390817d810605f28cdd19b030a020473251bf8e460f1c8dec3cd05d60f628ddc6df0da6018c03283752325460608481548837092c07091af00ba06f43c787930e761d0c3b2879f0eae030c112806d0bea106c01e8f2b22023c7a3bdc77b10921e92545c14900da11763ba88630ea50a6e3c888650ee1010e021823f0536086412e8ed88537010c11f86df0d960d7c1b080530436078c7758249049e38fc8838f1280871c844e080bb00863bf205dc7230e3e0214545404385360f3c02180bb0e4201f48c08f3f2376032406582d905ea0bac7758f1300ba11728ddc3cf00c6267c39183cd06ce0dbc775805d03be0b84111879f0e761efc8de8f1323760c028dec32307ae033c7618081010639940d28ea7030a22ea8c0c07d05360f3c021806301761c8c8cb9181079a0d9c1b78eeb00ba077c17082230f461d0c3b480c301a246ec1eb8ec301aa399404080cea37703440318f1301ae03748dcce651c7e46de0228070a303465c390871f01960b6417a82eb22fe3bac7898ea700ba46942bd919d01ae460479951b1891a11ca14dc0430176271439187210e3e0f1c1e4836706de032c16c82eb05e23bac8bf8f131dfa01740ef82231d4e01f43d087a30e7e1d0c3d68769051a176c14d8f3f232e15ec0618f3301ca035c8c0c47316ef3cdc2468e6485373bac02e87210db61b4c2da853b1e56186c14d83d323623b0c06185cb01ca3cda14dc5ff1769010e05d87230e423a3c0218f3f05360f2417885b51dfa145c8db87c581fa04148c0429b8086)) (q (ReplayFast.packedGroup 6 0x1f1472c80bb00f23bb470f83c7223245e406183cd019645fc7588e6d0e42240474d81b3060f3c442e583071e1145fe0d581ad1d3645fc74151e58e42240474d81b31e22478629d85b4a2f3077c172805d047e1da43a187a30bf6089288cc7c501763bb472c806f1dba010c06a80d901a63ac47848e2d22f247840249118a3c3396476582ad23c23c0c30089c6a3c3396439487210e3e44c48808f051e02128c320847f178945e636d86d30c25445e02580709c3f01bc0218e1f1e123b743e280bb1dda077c172823f00ba0d9c11187a30e861da472c807923ae1b7c369917901860354758911706e9475e390871f096612dc8e1cf0522623c0a88bc0631cb201e439085cb01ee3c4425c80c301a638b488b83c1019e006488c51179202445c8c381a6a2f31c848bc89011d3606cc0d58f110b963ac270fcedd0f8a02ec77681df05ca08fc02e836704461e8c3a187691cb201e406c84ad018645e44808e9b036606ac78883071d612406041917e860f1c842d885b50b9214ec78684331e0501be02187230e420bd48eb87c500de387c18383c9079a0dbc11983d9120239b674191d1036a47043bb8f1092030f640328901055223f48d787290d621a74732c71f180e19ec605490187b21ca4390871f1c8e06d473185cb0d62398434f8a670cf629aa183c0431c3e0b8c03e806f047e475c3e280bb05ea019439187211cca0f241e683cf06ce0dbc1198e6d1202391c18382a71ca209a4707919d095a12e473085cb1cc50c1e723805b05c601f447e83071cc246be07b80ce92030f3c39082a9001212b425c88fd019e03dc0e685b11e6923f638f89010cf623f2736c2e300fa08fc39487211cb23a0c02d8e6d0b961ac478480d9095a030c8f087671c5a1cfc13487ad1d960ab40ee869b051a19ec6034e6d9d060b8c03e823f1e2212e48f08e2d04d2470c765917d2382066407e91af1cd9478602d91d9806e034c77551c3847e09a48e19187808e443a004c07d0552035c00450ffa2623ca270fc06f23ae1f1405d80431dda395470f8e6501ae01e416f823f05ea1c8c59183c9079a0f3c1b3836f1cfe00248ce82b11c5209a47634e1fa3ae1f1405d82f50e461c841e483cd06de399473f91cb036a470477d8777839616c2037d1d70f8a02ec17a806500861c8c36f86cb00de3bb472a82df00f2035c73283c9079a0d9c1b78e7f0eee2c8c59f91cb22fa47040cc8041003600b41b082b1042e3b1a59fc05b23d12c8e39084ad09723bdc2e58efa8eef03f4082917d1d3101be17a8723230e1ddc02182e300fa475c3e282f500ca1ca4391871f07920f341b3836f00de391c59182a71ca243fc3588e610d3e387c707825f16e20a1459f4e1f81de387a87fc7210b96398c25c81b5233a383c02490fea33b016c06e825f01861d943b4873b0e861d4c3bc8ed980da000c0a44b2380b60f3c171807d16460c1c73080f704c22364067430781ca12b41834b238e521c840da8e630b961ac4730869f139501be394871f055201bc591806523c209540778e7b1c3f0124039406f85520f3c171807d00ca016c76c81b11c3e097c03780f701de47642568e3880df0aa438f80cf0032021c480864100de38d276cc0650082387c12f919d1c2e3a54077804923c9387e394871f16472c8433a86af164501061e786df0d9645f48e08199003600b40c081c706c201bc10b80411c3e097c4cf404181ae010476c808f06021d7c43287c08eef010c171807d23ae1f1417a80650e461b7c3658e591cca0f241e6836706de3a0c8f78f1123ee12e415687771d963a6c0f1917d2382066400d8361042d47be741805b05c601f439487210b961ac478480d9095a47bc74d91d123f704148f451ef8dbe1b2c8be91c10332006c01681c706c201bc10b8e2d1d96096c8f751f79d060b8c03e86df0d963c4425c87771d3645f48e08199003600b40e3836100de085c7168ecb04b6267a3bbc1b500b604148fb87790eee1d0c0c387691cda030c06880d31c5a47e6023806ea3ef06d45d247778eee1de439f87430f021da40b480c30af6034478291f5810e033a732c2f51cc947a68f480c2a3e7217c3bc51f187a63ada8f7c71f136219d44d951ed8ef247ae42f8768a3d31dac8f3d1250291476616f91d91c720c1e061869f0eda0c1c3a5c74b0f8d479611f8e9b04be01cc70b51e384be385a8f0c25f1c29477e8ee8ea5036a39ca8eec1b103663a32004c2df0e421c7c18091a50f7e002402d805f0e7639fc74387ab22620a343208e88a3b701ec03e8e98a3b3039406e8e38a3af0bd4040806523ab3b0c06751d38cf62e1a8e8ce9b03623a0a8e5ce99036239fa8e1ce9b1d963a0c7368105235d4666040819f233146be02d8357071605243ba87cea33f1fbc230477590c61dd28cec2551d353bae03680c3233e1d4a3c2c8490f093b6612a825b1c593b0e39180e9230d2cee39182850cf62cea1afc71f164219ec58f416d86ce0f3c79d404386be02040b680431e2639c617591ce82bf0c5c039404382be010c39482fb1ce20b42747c54102ad39c639182f10e3e0d7c04082a3004605b4067441b85ba017439180c3234a1da41e78743078e1e8c1b38222844308fc11a83670291057e1af8043058e3c4c1618efd05b601f41528723083606048e08ea72396057c17a83cd07920dbc1e783d91d1e) (q (ReplayFast.packedGroup 6 0xa268bf890105be08fc14484b30c821a0c42387430f4623f4774897f80ba387a47ec23f0e521abc390871f12fe379470f86798af63a5a144c2a9054e0a9403e917f0e3e1c84898890105be397c7508ee31d9e3cc402e8e1f009e12e40d987a10f461cfc3a187810ed2211c061868301ca0a1479680810e3e1c8489889011d420b7c07680a522fe060479884b90366030c0b380e102023ae48cc8e6e83732404021830700de1ca436d86d30c363be40dc82890cf21abc47e4679854e0a9403e8f0d05be08fc390871f0d3e341417e82ff050a35446ef8b0b0cf203b48d88ba30186058c2d18ea517bf172c1ec4ba3810201f478687670ed21cfc3a187ef0f46387c7708ee31d8a0f84230804f23c92c2e03e8f0d1dce3c947518e1f096e480c3d148fd8e461c7c8f08e02851306e477c807d00de3c3436986db0c362404021830705be08fc39482891d2e077c70f879f0f421cec39f87bf0f5a0a343208ea123621ac475180e50d3e47a2144c7291df20a240dc807d00de3c3436986db0c36010c18382df047e23f43588ba317be2c2c34f8ee703be387c3d0873f0f5a19d41464b0b81021c8438f8b0b014611ca5efc07d0e461c8479692051dc6039434f81df083637840b18d0691fb3be40dc807d00de3c3436986db0c362404021830705be08fc07691b111fa2e8c77181df1c3e1e8439f87ad051a19d458592070e352e8e38f86410d3a380a47ec7290d5d1c6e7718e351c3e0374894428983723be403e806f0da61b6c30d8901060e08fc02187290e461c8438f8beb174630145ef82890c8219f435880ed23623b8c750816302c2106c54780e101ba481c8858eb883733be403e806f1e1a1b4c36d861b1202010c18382df047e1ca439187210e3e1f1438d81a51cca3a3c15480d717d62e8c6028bdf151e0a24358816111fa3a5c7488bf50372106a747c07d1ca639247268e1f01c206ac8d348fd8e461c8438f88fd17d62e8c6028bdf151e1904263816108e63a82732c7210e3e12b425c84b7240a39747928f29010e11cc15485b1098e2f7a38dc30700861c84732871b095a12e425b8f250b963ca2732c90100c61c8436e86d301a2039406e80d71cc2383c2e5920700e2444400d85cd1d1d1c6e3e28ef900fa01bc78686d30db6186c4808043060e0b7c11f87230e421c6c06483c9222e073415485b123fd1c6e3e28ef900de1b4c36d861b12020c1c11f80430e521c6c3588bdf055239747248e610d3e10dc58592071c1d2f7e38f8c050cea399238dc07d1e1a240416f87210dba1b4c36585cb23fe0aa45f5911724221c6c2a08c0917be167c2ac8f38a3ff01f47298e491cc647fc70f511785be1c8c390871f17d62e8c60286751d053be60378f0d0da61b6c30d890100860c1c16f8721222e47bc74c8ef11c5212dc06e920d1caa00dc21b843b08623bdc77c8eef21f63bcc90780f70b9648449008efb0af6257a907ce551d32476c390871f034a3abc0c2920f1612116457a52119202018c2e681d703a20f048c081a6a41f06ac0c280c301221d94431875ca41b483488b806f23de38a47788081086e10c477b8eef01da125c02880a8a41b445c03791ef1c523bc448087290f8a0b44040804f086e10ec2188ef71df23bbc0768497082a029c28584d10b9a068a8f7c7230e3e0214178829f23de1f1288bc0630e461c7c88b808505e20a7c15187c5003a482e0738070a22f01bc36986db0c36240402183070e523a6488b80f3240e1a743578b0aa413020402280a49a0b1c8c38f86751a092c2e39187211bc2341c0b08b0aa40f018c0388045008e069a88bc0431de212dc48091db00de3c3436986db0c36018c18382df047e1ca439187210d623bdc072869f1bc2341c741842b0192445c7774c078cea301a902c4b3096e3c82901c74302c647da900c063019d47fe3d181b323fb1d0c8fbc769018547be04087230e3e0bc414f82c304dd1fa642f87e89d07240439183c9079a0f3c1b383090f7e1cec3b2879f0186089c74151e98e461c7c7018d07050a0c12786c05d00be3b82741c1631d2d387e0ef8224860f01bc0218e1f060e03447418063236e3b748fb8eed03be240474d806301a202bc172805d047e1c8471680db01be3ac478485cb04de3c4402791e90e7e1e8411285f50c023c0c88084271e0214c42238f0ca3d302048eb87ad0fde46c478286410af60a3423182a523cb11e405451b181021c8438f91b09d070c1c0588e1f008601bc76e82e500ba08fc74191f71dda077c8f28e2d01b63ac48e483691d36088c08291e7a3ce1e928f2ce1f060e034403091b6a3c30a1468351d58e461b7c369837507b20f1a88cc3e10a3a107a183ce1f010201bc76e804323de47dc77691d5019a0c1c88c91e8860f077c8eb82e500ba08fc390871f12023a6c18382250bea1804781913123ca3c1406186410ece1cfc3f7917f1e2215ec23283db084945fe39091e0860f240474d91d705ca017439087a30e861da4061917f03660c1c75851d59c3e02048dd91d4a3ef0204391871f05e20a7c16182a3003a008c761807104dd47be391871f00f601f474d8eed22fa0bc401682a2a3d33a0c8eb82e500ba08fc06187690e861e8c1b4805d0e461c7c11191ab03b23bb48bcc2f105454466040917f23a239b68e48eb09c3f010c8eb806f1dba0b9402e87230e42) (ReplayFast.packedGroup 6 0x3b1e21e8ef09d0f011c03a428d896a12c41464e8581ce482273ec10b22f939a67348e7d1c8a060c7244e7d831606147334e699cd23a440c38e4c9cef3ae40d68e889c8f391c73981ab1ced394675781ab035a3a644808e7e8f57218c3d54b239646394472a47438e421c7c77991311de11cee02e82df01861da43a187a30eca1cec3df87231df2387a73dc08505e21c8c38f829f05460a940ec841a9bfb030c33c91aa992b217c3d1435f8c260d7a591c2b105523b1a3bbc7930eaf217c3ab43078e421c7c71a91311c650c0e02e824b238d0bfe390871f096612dc146cee322623b820dcc05b018647b40a8400980de010c11f830703720a3417f8ee30e3e1c848988ee1096e39f402d91b705be1c8c36f86d306ea47541e3859d079e0bc43bb8edb001201f472980c323621d94773873b0d3e1efc18442ff9bfa06e4021830700de1c8c390871f0dbe1b6c36991bb06ea47541e391910b3a032c17882ff226211dc30d801f005e0f948be83031d0e3a1421880711c29208607280c28607476c1e782df047e0da418191cb164646740388e288607017416f872323561e7c39d87bf23c2039406b8e7b0c02325433a828506050bfe03781b90e461b4c36f8375078e0f3c8c891bb00ba37f41468043060e0b7c11f8e8910420da40ef82230f3e1cec3df82ff23c30b7c33a83089e1b21dc3eb4e8f81ee17340eb4e0387ca1292410c8211de537f614681b900de1c7c36f86d306ea37f47448ee306d227da6fec06f0da60a3402183070e421c7c36d91310c361ca43578dfd1c0539ee390871f010e44c42398e5d091a3c92701c7210e3e3b8c898869d1dc217e47014e47835a06c47484dfd8e521c7c36d86d30d5e184c34e85fb1c050a366fe8043096606e4183823f00de1c8c39086df0da60dd48ea83c7232216741e780cb05e23c3473f86411d1e002472391c91ce60a3415282a71cf6013c05281cb0b623a342bd91e0851b190403f82df047e0a345d151e18e421c7c5264e8f808606e403791d50b3a0bc47868e7f0c821c8c36986df06ea0f1c18387210e3e3a3c8e091c903961f1472385b105523a342d18bec9d1f02c402181b900de47542ce82f11e1a39fc3208dfd096601fc18382df047e1ca43908e7323be172c3588e8b0d3e3a3a786c06f03721b4c36f83751bfa010c18383691e1939461538e509e1b1ca436d86d30d5e184c34e85fb19b937f602181b9060e01bc394871f0db61b4c36588211db6190435786130e321a747018e090c3e37f23bbc721036206d474b8ee90eee4702410c2f10b3b1c8c36f86d306ea0f320dcc06f0e461c7c2ce81b88e7f3b8c3008f20837306e4037873f1e1a2084771475f90ca1d7a182d1a30609208603780430e3e1c848988820a36f039406b8ee72362394a77ccef923553a3e0ef805d0e461c8438f8de51a1646dc0b1873b01861efc3b483090e860f3c3d183c712c30d9c8d548478e421c7c74b8ea10c0244c474f473f920206e403780430e7e17ec74b473f8086211c0dc830700de3c3448091db0c821cfc774917f104317e4770473f896617d403182df0e421c7c36e86cb036615ec6ec873f1dc244042138edf0a621004747473f8e421c7c4b083e1083a11943f7873f0ece208406185a901a2038406e85b71d5a38949039110a1e71b1c39390f310a946de3b287ab0186058c147519f90ea1cd288bc6eb221745b443ac72721e621d23a8c82f0ea221d439a47ad9e4a45fc79a428d83be017432082df047e1c8c14687ab0f5a1cec39f87bf0f4246ac1b383c7079e19dc1814f0d837217ec021486d90da1c9a747c50d1b25211e48091db0372010c18382df047e01bc39187210e3e3b6c74c805d0c023bc4898917f1d1e3bcc77d84b3036615ec06187650ece1da439d873f0e861efc3f787a3108e088c77cc367078e0f3c33b8308908f1c7c39086011de244c477984b3002619ec2324289809e02920dcc90100860c1c16f823f00de1c8438f81b9226245fc14488471db63bec74c8ef3097239be03f8e8f00ba45fc77d8723036639bc06191a50ed20f3c3a183c70f460d9c1134e8f80c6034406e80d71c5246dc72a4e6fa2fe3bec2bd81b300fe017448082a50f02030c06880dd01ae38a472a8e65a40e48223c0c2a500fe017439187670ed21cfc3a187810fde1e8c113822506ce00440099191079a05a422f80cb030211e404680ab1ca9211e391871f0b3b0214178829f23de1f14031804524150a260dc917f1202010c18382df047e01bc144859d0c822e8c74b88471dd12e8e03e805d03be387c14687a1161721943d64847808601bc11f830703720a242ce86410e421c7c36d86d30af6184c6ef459d80fa45fc38f8721226224040318ea11dc63cc40d981df0972106c06882ff81ba035c71a91b71cbd0a2603e917f0e3e1c84898890105be08fc15282a705520a2434c869f05fa0bfc2ce8ea11dc63cc40d9805d1c3e12e48d34679a3d61e8a2cec23f0e421c7c2598641108e167402e867912c1167611f84b30c82211c03e87210e3e47fc040859d0e861e8c70f8ee71d2e3b14076857b009e135c69e80a511fb072c1ec459d81021c8438f8769018606cc2ce81af0b463a547518dd11d2234f402780ed03960292423c07d1cc63b5c7748f350102013c02e80ed0152387c23c84970f423c7439f83df233d)))) (q (q (ReplayFast.packedGroup 6 0x58c03d8723244a3cb417c83cd079212ac1b383cf0d963ae42ce91cd23ca3c1477982db2339106e0b0816300b21c7c391806308360be41e683c906ce0dbc1e78ee9049e29dc34986970d321aa42fa8e0d1e2129de12782f90e460f341b383c900b21c84394871f1e6a037c53b92231e6129de79a807b094e29dc77d82e11bf929de79a84a708a601ec0ae87290e3e1c8c042829f1cf63c448f591cd062e398c25081a508fa29da20dc0590e421c7c391857b05f20f341e4836706de0f3c20d922d0d261a5c89886990d5217d477182531e0a383606e82dd242d106e391806305f20f242bd816300f61c84394871f08363834911c08708e611dc067869307ca0ca476184a49c1b3cb42558e0c883748bc2bd816102c6106c91184ab24523cb2917c417245b1b6c369871f0e460be41e6869706de185a706c0590e463cb417c80df079a0d9c1b78ee305c229f60ef824f1c1a030a53dc4cb019d106e03187210e521c7c20d808708e611dc1f282f9094a033c0758ec2883701ec0ae87290e3e1c8c7798f2d010a0bc4882829f0792037c1518ee3054a0764127841b1e0a47ac18f91cd062e06942508a7d0ba629ec2608a76a45703b416b52298e46021438f82f3054600c43908476a44f1c7c34992051e061aa4792476f8ede030a912ce8d0af63a2277ec74309663bf28cac7210e3e4652911c7430af63bea910c059029529c60388a711d4d48363208464a40b1c7c9064f2ba40a3cac2578f32a43f1d94061521d887a3c828d0d1a10185486e061876510c61efc1e98308a343468418450ffa1fe3cc2777ceef08621d0a729c07b1dbe394c01e8185012148668d38224a42f089c893830890af21ac42b86c6a42b0374545521380b2091401d806ca4231d5c3e1520f81b6092c16e8a8a9e3b11dc79483e508623c72906c60d0d2d482e2188ede851b1c8438f828c9517016476c88250f4e088c008800515153b6602c875b0efa3b628f3d1e72355465e25c91968cf319e41134eab9d5e478c75551c58b76030c8e281c2a4131c8c903c2eb07993b2e8f987828e8f005406187470e790e5638f87231d963bb40428394a4070bb434b51e383ca478a8ffc0630a5a055a8f7c1e505a51fb63f087eca3d7020438f8723057e0a7a12ac767018504a612a8128a3d3470472351e5810a44128f1c71f0e46021415e82a0a3c31ddc0de47d78db61b4c38f87d68ec31d5c3b04149820a05228e3c4e30b2a15fa602c0651809462e17583c8851701f41455175a2fa042c0d4516b85ce0a8a882c71f0e4645d2365c05901b606b40de814923e61e4a038c6df0da6399c03886cb1cfa0d848b54e6780e2462c74d91e3220a399c038823f1d0d462e8828e6700e208fc8c58061008e03c4039518ba316385a8ccc5170b5e3a928c5c26500e11ec621b8e9e8ec71ec441287628513020407582c7051146268e68e9aa2eb07ac17782a2933328cc0928998a20b047488280710d961b4c8b5c71f22d60e1c38c8a6ca2d71c7c4f151058d961b7c1b047498f62005441287489df30ba411a4e0b8d521a4a602c2e923152c8643c881990d6206258ac76d0185219e8e687c49027204c416887e900b21ac402407180e21c7c4d847718e521c7c067869304ff03b435a40718ee209fc43380711d35219e58a87290e3e1c8c041917d079200b41ec82a323920b4c4e4477184fe1b7c369871f0e462c54433890116420f241ba8317064a08cc605868f0ee23012433c27f0e3e1c8c7058867078d382e13f8b150d961b4c38f8a03062e0c9405d8c0b1d32382c1198719180a18946064e0b8e3e3a5c1708ba30bea19dc347804294072c5439183c890cf0c5c4e447d78d26184a13fc27f0e3e1c8c501427f8dbe1b4c38f8723162a46ec13f890116420dd41e482330fae3be400447d781061c8c58a83c90646033a13fc27f0fae21dc43383ad1c153b1637f859b0e69382e705872696431c8c1cdcb15079909fe1d6839b073a0cd4199827f16412c963aa83d896432c845928e171d06392415682a91d2a09b474d4e83808a039c8864b218e462c5459283c900b20f3c59083d71d22036c1c587d50fa62094424875b0f4a01b48d5803b1d2e099c74a4b21854a3a6c1548e490d961b7c38f83d90eaa2c82592c6cb0dbe1c7c73e8b2186c2278a58ac2f905d600223b8c67700851d56074919886bf45ac3eb42558ee221943aa404185f61b6c36980710082010c037825506bd29c674c86411d41095617d804100de01c412a45a181de4622020c0710082168412ac24904aa097c7628e2511b3012403a48d5a20a385a2d0c0bb0da61b7c17c8723079a01041ba890123b6464417d83c907b201c48dd87210e3e2c5458c88d911aa1a5c34980cf0bea1a6406881c7039a3a0c53885b10b42058475245a382c6168c75240418e460be41e483cd00e246ec05d871f06de1a5c17d83d90ce21b2c369860d0e32190c1308b250dd61bec399887910d6206442b80408c871c84394871f0b960e5e35a86928083235c38f8b210e422c643918b1505f60f6436986dd0a962c5c2cf8efb05b60e5c75291c90082398a1cbc4e302c20e5c53886c70396190c86d8b1a80e345d417d800905f246ec39183c907b209dc13880ef009201c28dbc6170d2d464616d82dd1db545d617d800905f21c7c3919177079a08cc77cd1750d1d) (ReplayFast.packedGroup 6 0xbac39dc081239d190e0b287230e76224417a806f0792190c1ec48918e76113c21e872102ca16c42da815d0e46473449480f91dbe020444881a502c22212494cf250a52175a39dc44f087a1c840b2859323da397439d85cb125245fc8ea49298ce200247708f03049647c41ec89a48e7701ec390871f1dce3c247928929049644c40d88f2d09661cec73d8ef69cbb10f439081650b6a057436f86d30e4647348f582eb01f20f348dd8375019e14ec0408eb71cba06940c28884a3db1c840b285b10b6a010c8f6839717bf010c17c872307921c845ef51ed8e3e1d8417691cd0a521a4c35485d696db12ec39486b10db61b4c38f8ee11e06186c125869f16d947ae39085b10b6a1b7c369872305d647341e685d70a5a0dd28eec0c323da052a1cbc7290e3e0be41cb51b782ba1c8c7238f3386de0f32683d1e50e4216c42da86d30e461b7477b85c7079a0dbc2a34b718e421c7c3cc4b6d96da19ec5b84d059a0a19dc6854d058e4634146834eef85be0b9476e4edf80ca0ba40674eb18e4239842e58e4c9d1b1c8475885cb1e111d8636d86d30e3e1d8270fc2f7072d11de04387210e3e11dc1f2802508e61ca41748e0d019e03ac2524a7d85ee4812494c7ad1d151d8617691b681271d84049475d81ea175a39fc7290e3e0bcc349841b0d69052679f82e3096e01ec02c872301861da442f87790e7e3ba417a83cd06ce0dbc0a48e8c8e7f0b8c25b807b00b2077c3e38601125248620b2c73f0eba0592494c24b1e211d7638f87211c3d059639f816501b603743ae45a385ce47aa0b2c1650e7e3cfc79884b300f6057402c87230eda3bec17186410b463ba417a83cd06ce0dbc8ef91fb2449168e0b2873f1e7e1db477d82e300f6057438f87230f8e3c44004824b0e76168c59e47c780f6016439182eb239a0f347608367035629f23b6c07b00b21c7c3918085220a0bc405d8ee905460f341e482a505ca07640f28367079e3b5c12282230f4e1e7c41288630eda1efc061830103561d7678891cd1d811cfe0b2873f0eba1f1c06d80df05ea24a403747c782ca1d740378165232e01ec0d987c70e7e1d7402182e300b2030c3b4885f0ef21d94431878f0e460ba470691fd079a0d9c1b78e5382923a2a3aec73f0eba394c06e80df05d63bba729c1650e7e1f1c3ae8043010e1c8438f847707ca0b648989197036601ec17592171dbe1804905475d8e7e1d7406d80dd01be3bbc494ce0d239a3af23aec7c702ca010c171871f0e421cfc8988087232e06cc03d805901861d943b4886310be1d743d191dd242e10dc79991b121f611cc23b8479004a033c49480f70c02394c756521780863b847678f02a3bb05948cb807b03661f1c02182e300b2030c3b4885f0f461d94431878f0e3e1c8439f91311c1a47748fec71f0e4244c43918597086e0f248e683cf03863ada8eecf331e49383604387210e3e3832799c2e300b21c8c77381df0c020f341b382289c1b03e470684768f8f1f1c17887c70e7e021c390871f0e463ca6151803108ed3c7638f86750cee34140b08b088f8f1cfc04387210e3e11dc1f287c69ddf39648d88f088ee3008c067473f8af605948cb81b300f63ccc39f87711de60bd41758f011ddd1dc6178873f82ca15ec799873f1de60b8c8cb81b300f601643b880c31e03036c06e921d1d711dc60b2857b1e661cfc77982e303660164391876910be1de43d187708e7f05942bd8f33232e06cc03d873f01ba034c78291eb1cbd3bbe7718f051d9f092c39d473f80b21c7c3918085220a0a8c7718023006207640f282e51d9e091490c85f5084a1cfa3b8c3cd06ce1dc47778ee28ee3016412791aa82cb1c8438f877102ca387e04391311e3929de04387210e3e11dc01288db94ee1a4a0b2c2f91e021dc4798816500f601a438f87230d261aa4788841b04c63bec70f91dd0356018c76083cd01ee0dbc067827711b5387e16d826301ba1c7c34b85f500b210f479492051dd2077c70f92190f46116c42f87af051d3c0617c87711e6a037c02c871f0e461a4c34c8f011df647f405e91dd03563b041e683c9239a0d9c1b783cf1e223ba4893c24b0612449c8d551fd8e3e1a5c2fa87711e62129c06f807b00b210dc79492051dd20b840ef825324313c0638f86930e521c8c042829f0546008c06783210d693bbe1b7814924493b7e02c84b523fa24a272cc0dd01a63962494c0590f4610c476f8f0103be092c11247c78af63bba3b8c2f90af606cc03d80590e3e1c8c3b886930d2e1a6435485f5083624a47798f050792037416d8263079e0c243e187c710be20943d1876d1c3e030c77184b5240a3c82494c7210e3e485a3b8c7210e521c7c49480870ee124a638f869302ca15ec3918f2d079248a48e692230ba63ae42dd8928a4531ca435a5223a376452290ed1cd1e09485e0438477004a29da20dc71f0e4602141518023083529de390871f010e29ec239441b8e521c7c3918085053e0a8c06781e5245505960b1816102ca106c53b82f91d1a1c7c39183cd07920d9c1e786cb1d8216748e691e51e223bec06e825f05b63b6441287c71bfb1a4c34c830894ef0be453b87210e3e1a4c6fe808708e611dc2658e0d804a033a6fec57b08361674902921c94ef0be4394871f14ee021c390877188e611dc1f284a5004a033c075877094ef15ec20d816502c2)) (q (ReplayFast.packedGroup 6 0x1c84898806b16e200bc1f2917d1d3a10c474f47439e0a3bb43208f128e7703dc07681a88e3717242a3447781b603747368e5886071c84391808302fe042c7768e6b06063b6a231c4371d45106e3d88ea2872b105c795806b00b23a9c74b8ea105fe18041f091e3083e3a543f581db048a20943d3822482931c84391814885ff01ac538428d9cfe1b2c7574149810647040bf802102160524067416580d6036c06980df1d7a39848e48ea2829303ac07a81a880d71c8438f81650292034406e80df051a3964784808123623c0417f804300121db4776864100d62d7a17fc2f9239d0a360a480d301b6034417591cd0e763932111c9fd0fcd05260b28149072a0304111804300de002423b8743096e0bfc3b68efd04961c6a111c395044605240b287210e3e1c8c33882f907920f3434b8693079e0d9c34c841b16c229dc146806504660f6407b85cb019e118c13088dc851b03045ef84630e7e0a34774473f80b2449a231cf0509623c4220dc2f90ce2106c39f846314ee3bcc2588bdf1df51d0e1ca919704461c8438f8f371e6a12dc2598f0322623cb223bd1d71e25106e7848eed05e6106a1cac14902ca0e543b3804300de002423b874304be1c6e02c80690e421b6c369871f0e462ce45af867b050a190433a8b5d0e3644c430d474382921d9c03784770012010c1ca822302ca01ec0ae80590e421b6c369871f08c61db476d824b16be19ec33a8b5d0c36105c3a18e6f2396030c3c0830488c73bdc17884628ecf0e54111814902ca1c8438f872305f20f241e687bf16da1a5c3b3806504660f6413088dd235d1d9e38f82f90292088c39183950ece0b6c3df8b6d0d261a641e483cf0ce201ec02c8bdf1dd2098c0d991a096db259477347bf872a1d9c16d879f8e460be41e6836707920f3c02c871f049646ac3cf88630f7e37f23f7c6990d251d9e17c839504460524231876d0ece48147634767872a052411182f908c61db4131871f0d2e17d453b8ef30e460f341b3867100f6057402c86db0da63b6c5ef8617232219e473791de88c71c8c1e6836707920f3c02c871f1dee021488280bb05463b9c15281d904960b7479d4395844605240b287210e3e3c243b38f1300de002476e839508c61db47768641049e2d7a3b6c2f108350e560378edd00123c4c39086db0da61ca438f8723082e180430d8ddf19f22d74122839504f619041428f0517d646c416943959dda0bc41ca476784460524784807b00b21c7c391867105f2106c1e686971dda0d9c2fa843d244e3b745ef825305c23c440d986788447052425d8223095212b425383972329118e390871f2385088e25d814902ca1c843948d070d62010c004876d086e0524683806f008600245b6847709761ca4358807b02ba016476e8223018606cc8e8917f1e21088e02c871f0e461d9c3b4886510be1fbc3d184631dda021417882a3079a0e540ec8367048a088a231c71f0e4244c4782816500f6190423184bf1bc9341e25d8b6182920e5a4b2c7290e3e387a4adc7210e3e379433d8de08edb1a7c12f8b6088ef3bbc021414982ca1c8438f82fb0eda0194174814912b6341c9138043096611dc07c80cf0cfa2592683c95b05d2105c25784771c1a382c795447788ee3cb24adc4a9095a129c8ca8a7d08ee3c820a4c76d05d23aac227876d05d2479403282fb02ca01ec0ae80590e421c7c3918149239a0f241e683cf06ce0dbc91380431a0e0b8c061876910be1de44ad80f91c1a033c0408965034a19044618eb9030a397a683cef71d5e39fc07c8105019e1b2c04081851ca9256e02c8e528293113c3b682e923ca059403d87210e46105c1e6836706de257c021895b020a3a240a485b51a0e145c17181b892bf1c8c1e487210e3e1a4c911832512bd3a2620b86d30dba164c2a58eac92b71db41748723079a0dbc22791e502ca01ec02c8e8b1cfe38341718e890186256c72e87669d5b01ec390871f020a14746da867f03713aae8e691b692bf099446e495b87c248320a4c1491df51db636f86d30e460bac1e683750eda22443d6876122fe3b823d6c2eb0086465c25b84b30f5a3834795917f1e61224625d84a923d622423b6c2eb23760594390871f0eda256c77380f91c1a382c0678ee3008602144b286411db5256e3b6872305d646ec36986df079a0dd48e681650e421b6c4ad80431d5606ac7928ebd0b6a14ec07c8eb70c36033c300895e9d5705944ad8eab0085256e39182eb07921c8438f8f268edb1c8c17583c9239a0594390871f097647ac2e9876d1d5a3ba42dd8dd112b6488c3498dd30cea010a3b6d1cd1e4a1c8c17583c902ca1c8438f876d00863c9e3499223064a093c46e47c780b21f1a755c72305d60f341b3807b00b20b9406187650ed2218c42f87530f461f1e127806d000a088a3b6c2e500f60164061876910be1e8c75582eb0e460f241e78f270f8e1db477d4eab85d61c8c1e68367239a016412782232356076c7554f2780f6016417291c48cf319e40614f25836606ac7604f1785c246aa705c71f05da382a781c7210b623cac79290fb0b8e3c5c2238f269dc31c8438f876105da1a4c89886a91e6a12c47964eb181f224a2746c7e71cbb21943f74929810a0b9c0674473810e11ca448c7210e3e12ac25390fe8c870c84067416582ca190c06880db01ba034c06f8e8d1d62) (q (ReplayFast.packedGroup 6 0x1e9e0358e3c8f4701ac71d479f80d638e23c0c06b1c691de60358e328edb01ac718476b80d638b23b4c06b1c511d9e0358e1a8ecb01ac70a476180d6384a3a1c06b1c1d1cfe0358e168e770be4067468fa3c201b22d1c063230116762f4803288b71994396442990a61ee21cbc66d05a1092608281b105ba01741b4824923cd0e56024910e84db00c410f417f80ce10a20afc24b242904a62d885b309da1642039c369151501be36f86d300de24041cb406f85d61c8c03783cc80e3166c5ec406f85d61c8c8dd83c900e203c4037808501760e5418b807280df01c439182eb0da61b7c1ba83c92376473436d8129034a05fc733806f22fe1d8430d804304da0c940af426d8e421c7c22d826d0e3e058478e8b0c84db1c7c3918d0482bf03c403b406f9cce47340d280f10e460bac1e491bb0e3e01bc8fc859d1cd22332037c2eb0e421b6c369871f047e0c94136806f0c26010c0af857b08b7256c33b8dde82bf3ba477d8e631dae0b8415685fb174504a636986df06ea46ec09482eb01e20114391815f079105fe36986df06ea46ec8e682eb0e421b6c39481a502fe45fc3b0861b008629c43208edb1d5e395477881850c02232457a809308b2128456c417fa39a069403880f10e460bac1e491bb0e5205fc7488ea51d3229c47248e0b09423a8c2e985bb08fa33bc56a82851cd22efc18b91f882ff47340d2807101e21c8c17583c923761c8438f85a302fe3b04757857b0c82230c0218e690d260c948fc417f834a03c4390872302fe15ec4618927030a39a472a91f9050a0c5c47a417f8e3e3bec0bf845b1cc5168e038859d81e239c223bc2eb019d118e3f087f280e31c8c17583c9237601c404280bb063a033a038d1cd0e460bac1e491bb06ce01c4231808101d6033a231d1cd00d6386c70b82eb0e521c7c0d28e0f030a23340498e39094211f456d407180d638a470b8e1b03561c7c0388641010238fc0d28e0f08b71a4c0c2831f117a22ea038c06b1c4a38a4170864100e238fa0a4c0e100fe05242de91b90ec905fe0bf8efa8837020c04943958e3e1c8c8b5430381e22dda037c71f00dd030e024910680e301fc02e806b0e3e1c8c1768e0b1c7201c425380c30ed2217c3d18303045207640ef82a31c510c0e176871f0bea1a5a17fc1e304350a3602590fc850f1c04879421785e61a5a06bc2b101ae46920bfc6411e7d05b602490fc82cb1dac0614149894e2082094c0e71cc901ce00e80728173138c87b409381f2033a038c06b1c36038c71c406f8fae1a3a035c723012601ac17a83cd06de01bc8e681491c8d01be038806f00d501c603580b900e2020c17a806523821c8c39d83c8817301c42d1806a80e301ac39182f5079a0dbc8f280930e42391c8ef82ff239a1e02035c7210e3e1c8c0948087236a04a4043806b0e421c7c39180711d320bc47944071817201ac74d8e9704961c7c390812922623a7c22980710db61b4c0b280430012186c4238b3b163e1f148d8846282cb024c05880bd0f3d04a6390871f0e460594041817f005a45e4390872302ca020c0bf801b005a240405c806b00e205b402180090e860a1c8e487c500822c8c10b834d025219041548e5e82531c84391808302fe03f48e081811cfa02e404980b11cd60c0c01c8128850f024c03580711ca2190473b416d92020be42ce41658172024c05880bd00d6016438f87231d2e3a6c1258165010a02ec17882a3054a0f241e681d902d905960358093016202f438f872305fe3a6417c83c9079a0f3c1b387ef0e7d02e604980bd00d61c8436f86d30e460bac8e680b9079a0dd44808e91035e3a948bf8e9f0ec20e5428b85b480df1db403740938ece024a05cc71f0e4244c403586df0da61c8c17583cd1c1a0dd4480841a812701ac03887210e46024c8f282f507920f341e7836706de0a1c0b28f010172020c8e0817f08ee060407e91cd1c160a343208042850f024c39182f507924794032845b050e020c8e0873b02920a1e39183c900d601c438f82ff1d320b6c14382811d361a4c911831f11cd116e049872305ea0f24032845b010647042d1873b87b2071c06745a385ea052222dc0930e460bd41e6836f06ce47940358ea105fe476c739845b1d3646742578a7d1d3d116e39183cd06ce0f241e7806b00b21c848e68e0b1d223a8c25380c30eca1da4431885f0f1e1de40e1814f0b6e16ec8cc40938dbe1b4c04980b9120211dc1cbc375241102e606e80db00d6462474840938dbe1b4c391839705b20f34049890106e9024e05c806b1d423a5c16e82e105ca3a6c74c8ea723c6168c05d8e0b1d2a39241528ea30076484c23e8092872f1eb40358071072e19f402143978e421c8c3d3808302fe00848e08e7d08b60be4067873b072d1eb63d387ad05e21ec403e807f1de51ec6035807108b61e9c3d682f105f21d0c021805901861d944318753060619047678ee28f5b24042ce47a788b601ac74d8ea11d2e1e9c25884b3094e3a945ef8ea28f4f092c0358ea100fe016439180c31cf61da417f8e9910be0be43d189610799116e035807100b21b7c369872305d60f341b3837512023a8474b807f0f4e030c448845b12be1eb23d3c7650ed2218c42f87530f461f1a3c0c5cb12c9088602c80c300b21d943b4886310be1d4c3bc822100d91db6032871f05ee236c4b247678e3e) (ReplayFast.packedGroup 6 0x28c0d45127a24e0f62894d0e30e61449e70985d6a247136c2a784fea1e3136c87851198a9e166c883cec5220b170487fc82b10fd43c62a78ec509fe201c43d50e589da16320a3c10b02f105060a3801b028143864208ee2a1bb0bc41e550d989ce143279fc6630e593cee1f584249e6f143479ac6d722ad3cc60fb912e882b0154207440b8816007c20a4f2d81da02a2795c80b10b53ca638491569e4f1fec2414f2589ce143a790c33b074d3c7627385129d3b01e403e8e9c9e2f1c843964f138e3e1cb2788c33b06c53a9e0518ea69e130cec1b04f058ce21cc2781c7f710513c068b4883b0c913bf6388854a9df70c943574ef9900e140a77bc8551de721043254ef189ca143a777c83b0f653bb637b872c9dd30a541d34ee78a9a173a771c6750c913b8641d87f49dbb20a42df4edb82ea163276bc5970b013b3e26e8ec790363b0e40384fe9d830c941ec4ebd85e20f2275cc78d0e4d3ade1078e2c9d5f04dc2894ead907645a2755c55d09fe13f408e83f71d4f06a425281b709761712752c4e70b15190e18786429d471b2439641c98392033a750c1b70ba53a7e09c83629d3b0bf415b4e9b88521f6a74cc12503293a5e3de82b89d2b0c7c1ec4e91a2d20ccc786839e9d170c7c3584e8986660e7a73bc07f00f239da73fc07f00fa39ba73dc13906c939de26084829ce706ec0c94e71899a033a737c5db0c9539b609c850e9cd7199c3964e6989ba160a733c2f1074a0f323c4c07b00fe01e40c784830ff61e223f5c05d0fd61fa45d091f7001a0892732c08101d2033a731c051014d380e2398e030f3139862f186589cbf3ff43008ff89cb301140534e55822205e2729c66d094539462c287d69c9b03244af85e30d25392627685ab0b15391e085819902f138fe10c821b067a0d822cec5eb0b39180e30186090dcd38f6175832c9c770fbc1f686e69c7303c442f4e35849e230a719c4e50a1938c640d857c9c5b0ce48974e2987220f32712c7cb06b5387e332865e9c3700648864e178d561cb270ac66b05a9384e17580929c1f04fc0a3810d225d3836078910c9c17145c0ab4dfd8cd21cb2683c03900d934162fa842499f3055c017911a99df0f9c2084bdf86be0e625d1c3e322352dc61b9836d0dcd2db616e85fb0d3a1a0a5b0c77b044d2d76331865e8eef1ddc0df49019202230a59dc36911792ce629d911a96470f8c294911a963f0f8c2064af58062103a56ad11d043529f6379872c94ef0b742fd869d22520892538c51d02a125863f2919a92bf0be434a47638ec6023a4adc02d043d249e88e821e92031e943e9838a91eb0be41e548e7805a044c1b0821e91bb0e441e783c491b706ac0c180390d1d125e0768497015123561f18410919b199c16948c980922dda43bc45d00d90f9e1f483e70dcd0b3602782cd093602a23d7c2cd0e591e76102879d0f5d21ce43a873090e320ac2df486f97421d6c036486b81ee1342432c7fd10b5218e024910c84430194110426d803e09b206bc07901ad218602e92188cf3017433c485f808e443242ec4b122312166033809290a706b4910484d835a483a035c06b11a9212e0648ec280db016403645f38dda17ca0b3c07b02cd05a603d816882df01ec0b7408f80f2023a230c07f08c1107e02f841e82d701ec0b5422980ba08a2112c05d0449089e02e822682a3016c0a8414b80b6052a0a6c05b0299053e02d814e88bf01fc22f409180f202421adc6f106b5140e37785028a031bbc28044ff8dde13fa147c07d051d119603f846489fb1bbc27e484987664362419c86110b120464308810905b218441947f790d61fda3dac86b0f691d0642f8740902b217c40a47d190be1f423cec85f0f391dce42f87728fcb218c90f473990c61ce23f1c7e50fc51f7e3f287de8f9b1f943e647bd8fca1ef23c6c7e50f1920ae416882a903f20b440f480b905a202a3fec82d0ff91e2e416878a9083214c42047fb90a61fea41ac85310691d1643b8744907721dc41d47e18fc22132413c7e1104d20063f08800904b209442547d5904a1f5219bc849066d208e42488228fa721243e9479590921e5239ec8650e791e6e432879a8e4f21cc393485b90e21c9a42ac86f0e4d1b1e42e86c68f93216c363474590aa1b1a19bc7c9066d00563a280148e831d0400a473d8e7a005239cc73900291a3e06d80590d1d230e02e8f16917b041402d91929177039c0228b769123019477c48478e1245ca410c08522791fce042913e815b020405640a9810202a21b1c6f706c51fbe03290e4846b019411a4471810e11c223ac08708e9196e38f865a847b019411e423980ca08e211bc065046d08ee032823a854702141514299810a0a6214ec08505390a7e042829e8fcf021487842a1810a0a82287c6f50a1d1636390858c8cbf1c7c32f458f8e42163a2c8c7210b21162e390858a8c9b0214326442580ce10920aac06302a9056e031815a80ef018403b40a78102029a052c081014902ae04080aa82b3018c0ac415780c6055a28ac6f50a29144637a85108a1b1bd428645138dea144a32ec71f0cb9198638f86608cb31c7c32c43618dee0d821b2c6f706c91c6637987188faf020c870417b810605ea0bcc08302f1109e033842680df114c037430780d60c1a3e3c70722ad1efe37b91228f730fac88d47b18096443a3d6c06521b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e403e89490cce23bc4a283b704020ae43dd878b0ffa120c25d85d3036e072c0c988c092ef15ac317863912ed4bd6333897092db23ac03f807900fa25b433388f712d64bce1db893d84020ae497787ba9227244c475807f00f2210c3fe893b897e120a49cc17525c1246e3788eac922f3c9c42a48eb91d61bc449c866d0cd2199447c897512e20edc756891380fe01f477148eb80f201f4317891311d619a433289811206245673f8201076e3a5c42248eb922601e403e893d11d6198c10083b712760ae47778e7e922719ac336893c921301fc03c891b122e198c33489151212244c978ce7f10864bbe3fe83ff0909246e489861d0c5a22a48a8891a8473078c11c51c38dc6185a437d1c30cb502c61b4824f01fe00e49778ba5017a02c44378226a5df00e4127877d224a2e843ac8227016601b2976c6e506e930161338c04a5d703b4055527383be49ca4e8c38513a1418e20191ca9fb30ee41dd8b8a8307060c7ec9062a5d329845128403146944ae31786270c7237ea84ed09d22550af61d382bd226d427621e909ca5cf18ec31c8b6aa5cb36a42018d7ca5c714d42da45858232161272cc0e71cb14b86273858ca5bf1b9c1f392dd8bce00ca96dc3df08f6117a96cc3a7079920860f58820a5af06643eb52d581de01da969c0db00d94b462c385b0a59f19942f484690cb14b360f1823c9d973b2c0b752cb80a20292964c04b22194b1e1d8833121e54a063009280a58b10ac7d652c389ba13f2942c1db25094b063d0822490d321a42e252bf8302476a95ec58702f54aee0d680e123313fa61b383c49fa701e403f8fe88307062c0c18fd2a373112422790c08e7b01f40ef873c92b346e44ac52b9807e061c09552b78aea15cc95ac4e50a254ace03380650e1a185a82ac43520a91dde3bb806ca56319dc8eb52af8dca1b642a552ad81ba092c16e87e523321d4c001806ca55710e42228f9aa553112422890c2a54f077c430497f85c225fa952c79b0f814a8e335872ca50b0904942529180de1e028efc48b09a542762278451219541562178f9c8c331b8436a85468c2b186436a8614a0731bec398497b8cda028c2524957804a255a4b9c1b123bd255e334866308e1252e01280170822019c0328063129625cc4bd89570802107482a836921393ebe94887191f5e4a727abc0671eae10dc22190389eaf019c0308f5908563d5a950c6ff233d4a7e012801708214a760338061086a113c7d3529b8e121c6294cc4db09f94a5e3859288a52b1c24033806309ca151a7d7c7090b653dce033806300c23ebc7b985191f4d4a46948871c8ef708a43bd8150a52719a4268487190e21cd2948d28f111e227c2a6915d10e321c443f528f8e161c62946c017004619b410f528b911e221c1bc888aa5130194031833906e94a1e44588870706224a942c2dd10c14a0e2988156a5030b941124075809601d2799c2f51e6549fe06486968b0b16148bd527da2e208d293dc57b02dd49e6074819b014949de277927587e61b9a939c2e1045149c637b90e8a4df073426485d2a4db1944935c3f308e149a626481c90ba5499e42a88410c894996420881c912b277c4ca8125145d22064408895024a222a931c7230e594986272925f8e221b9a8b5c59722d61b0435e925d8c8a46a4398516b8b2e45ac92944fb8d8213ec2f952598776496292dc7fd106d4966046925790aa1fec24352558e221502929c5970af9494633680a305a5493e02880aca49b083c167524b8196021c04286d50e0e48da469c91d024a234a924c0870106163a923c4c122cd491625e85bea48715a47945241a1c61cca91fc403247b1b1c91dc80b09f948e619286b4a46f197c33086630d2948d63388732a02719a4809522d8102020c9165233823a069a918c5651de14076393878d0329404e0438081098e12827eac08520263f540c2818720393f568098081010a3eec0c18fd4a45f032c1e6522d8396069244cc087010648a2446c885111a049444c480d8f9a2032915c08101060692914c4e70b21489e01b806ca44b164c2bf50618cd60b4a3edc8410fb5404e040808501063f3c830818b2025488e4208646a44321d439951eb875a47aa90fc8550e9e1a8a90ec0c307b1486626b84a0a42f165c2bf5215810e020c909c4ed0b21483e419887aa41b031426b520b89ba4816761886ca3fb3cac27e4fd9830e3f628fdc2ef03d608da8fcc2e903c6099c11b51f180a202a25a4cb5507fe2d228f6c67b0e9a21e48eb51eb850a2f7a8f3c1f103e61b9a8f2c6e703e60e9a746c4af07c2107c7468464a3c717242d951e189660f84300841ea3bf04148cc51dda1ca1e6215fc0eb057e02a28edc3a502f1475e37e8732a3ab03d406751d185ce0af40f28298a39f13bc29c83ef0dcd46e603191b8a39b13b476d4e6d89ca39b28e5c5db0be547268d080cf01060e9a8e2c47d08f63efa590cb210afd470e330866508dd46e60338542a36f03dc0748fc4a0af11342219056a36b014c0a151b18c1a08f28d5c0c903ad059e0d8810502cd468604282f1019d466e07f81051f65466602d91dca32f015c019519583ba0ab414551938bca1c3c373519181360b4a8c4c01d16ed460634f8308a2ff14a421343c5874a0bc41e25179874a1fca8b5c81f10fe207442086750c8a1aec39842cb859644fe07580a8a27b) (ReplayFast.packedGroup 6 0x1e2603c804500fa01fc122864d9fde19ac03d8fd101920e9414f458380f201fc3268ff900ce01e403e807f1fde160c49486b28c9b01e403e807f1fde19ac41084171fa601fc03c85831cbe185445445838cd601ec03c807f1fa201f47f783a50c990916022807d00f2242447584790482063c44182450b0601fc239847111d200c400f83e507d6232c10f8feb1fda3f6c3c484bb09061fd42f88f0d1183238c495478980f201f42158ff08b0711cc238803107e23b6c15042459212063c4418789121223ac378807f00f209142c184bb122d160e022890911d611e42c14897821604f22c1c07900fa3fc423883e507d63fac2158fec848b24240c78883104209cc47584790b060bcc23883eb0489160e4758479118d091603f807d0c2a22a448d81fb8bc2192a022c909031e090444b804501da03a42e980eb04e6230403f807900fa07ec85990b120f616ec47b891512d507ee0648821053a0a7c0f28244837f01ec03f807d102e20ec73f864b12ba1b042c1404584e6230447584790152013405591f100f601fc02283b7119623e44678e7f11e6210c40f85831cd2136428988ee808b11e4054804f008a02ac0c086f1015e000405b807b00fe01e403e88df216641c48438f91033607ec83d806d0eb21e540df85bb122d233e0ba858e912f24240c7824104e623ac23c893301da11cc2388031003e0f941f8858d119e235c056819d0a2624244758479015a23a4465821f112d233e378866b012e233c1dc88e4926723ac23c8883124702a4489c01f08e123a60ba88b98b1a1b941d3489791d601ec03e88b9112e419484590890336174c83c85bb12d6100c4a04897912e0ff44a248978402225a0fdc1ff03f623e245cc07b00fe01e403e848520da1fd43ff81751e1a1ef447188b891072304139c8eb00fe01e403e8883076e09ca471c07b00fa3a2246bc0c9118f0a7401884708483063c48488eb00fe01e403e88e30482220c139c93d12e10906484818f11c61bc403c807d1226090413981f70e4e3a5c463427380fa01fc84380791fde1bc447588e508f2235c056804d04e5235e03f807d00f641c403c8fef033a09ce1ab902c8483244c484818f11d21bc447188e500fe01e4410824101920a7414f81e5048a0c9c0758fd31fc2091c46b424580f601fc03c8245074a3f42122c07b00fe039c1d2906b20ce091413988d684832424378818f11c62394410891300fe01e449189330482079410f804900ae3d442248ff692670b9c14e80231251090603c807f1fc23f4c7f9824111ae09cc496c0612341249617980ce924723ac46fc4790152007447f48d791be080446b4245848a3e14125908c848b09041228f96922724240c786f111d6238c472847900f601e403e847108e600c400f83e507d6161c47f8fcf20da41bc796842b20e523fe178829c91d31bc447588e311ca11e433748e58cd625d47568e7e91c70edc44188c791d601fc03c88c125e223e2460c8eb00fe01e433588ada5e225d2441c9810cd623fa0c7c909031e22b2432c7270f1a064a0c7c18f1212219433388830b260eac1db88e511821fd487183bd22ba238a460c91325ee199c475807f00f212144608897880623ba432c9090de2219448488eb00f201fc24288c11292225a460c07f00f223ac24184bb090a0fdc4898e7712da199c03d807d12ee175c28a850d0eaa139c96b8fd10c9e3f3a441c91311d61bc403f8079110621543fd893a91070ec44b18667126d063e484818f1106230446383b10756248a463c8831182244c03d807d118e24dc4918667066623a474d839e918f244c49288ad0cce231a492c7fb1259231e48988eb00fe01e473b8485090625b425d85cf12ee252449288ef25f610a474e488391d601fc03c893b1226220c46348e980f201f447489991265231e3fd88c6915b244c45648c1922623040ba858d0b1e1b941d3864f1159230647586f100fe01e4460866712c621544aa8f2692c70ec41db88e892ab12fc47549498806228a460c913118225b447586f100f601fc03c8963126e0ec442a885b0ff6207c2418e69097625244bb85ce9183244c4758e770fea1fec40b88c10cce4be2460c6f1126e0ec442a418f9212244c475818f12da39dc3fc87f50ff6201c8718817118224b497e92f525f205d48e6858d0b1e1b941d3864f1d8a255297ac07b00fe199c97a8949080639a44b18175239a16344aa84d90a9e13f297ec91311d639dc3fd892d11821fd440b807b00fe24e497c86671dae258a97cd2f9076e231a97cc07b00fe3b5c479492da5f64be4333892ca5f71bc41d58854a5f3231c465c3ab076e2392463c6f110a9230648986f11106215245cc07900fa24ac4cc88e491070ee41db88cb0cce22e23ddc6f110aa1e261dc83b71171063e484891311d601ec03f80791182173c2e884bb036e03dc0e584830ffe1e343c487bb031e232c1dc8192831f01fc03c88eb0976120c3ff87bd0f1a11e403d807d0cce02ac441811d031e231c45c83b71333080415c488380f601fc03c850f0a2a3c943eb90fb1fa11e2623c890909f205043c48667015626640928882933301fc03c807d1f76193c7e14789919626643c448c1922625dc3dd88c111454bde97a88f89183153447586f100fe01e420184850ff21fec41688070a0613f427d835910a91eee475807b00fe)) (q (ReplayFast.packedGroup 6 0x2be2767c6f1077204947fc8ef710da1574761c6c11d852cde7678b3716093b3e37883b9024a3fe4484855d1d9e376a586cb0d1b5636b43168da2961b295c586906b161e41b63168b02a0d71bc41dc8125191e157490590658c5a3762647cef31bcd2c366f28b0d1c122b8659784dd0aba3b1a1afcad115c227741af8c8f0c5a220c6374c8f910631da1afcc75190e0d7c5974ad1992232143168c8e959f1bc45828e7f15a1240e4818acea0ab49dc3cc502d9d72065a793c55b1d9f3b3c5974ef98802049426e8f2b0a013bce87a8b2e99cf167c6734d518dfa19dc3984ae198a631744418c5495bf3fdc1dc8adf15c12cde37885db1212192c1dc8843166e2bda685c54d22c533f6379926299e31c1c3084ceb9aae19dc6a84ce987623fda673c41d21a12c3658681251b553396378889506b2242261ec7190e3a1c242b64adf95be220c5744c298cea19ec6454b3d87062daa59bc81f165f13749294b2980660d24593c4f10dcd24ee26e893b1cd12ade6398c7d192213742ae92531277453427e4937870a379a48ac057082120760b9881d0f3200940438642903b05cc3cc80250522021c06784cb0d6919261c1838516e518c61c48b2e873b131c701435f8bb63bcc40e4173810e119c49d80a320ca4154835839d02ba05cc1af86310c911f661789269234118c683780a3010e1f6459486f104f6021c22981e5205a084448a86308fb3021c83780a30fb20b9c49482a309922c9a3ecc0a304f60b5c0f2902d042224dc3ec4649810e119c0519055073a05cc832864920da0b5a318cab7076233ac59b863119cd24de37889148fb3342c67f8631167919261af808708ce028c82a839d20d641bc832872114fa24a407a80f9227a129408e893707ee1bc40ae827b08a619241d58ff71f0a3fe43ec8e888c9333c43248ab7076219d46754ab78de224244718d008c931bc455b8f0107621924672883f100e30f255bc6f11a0639fc676493787ee057413d8ab718520eac67e89371d111f662ae8ef90fb124de3ec8807126e30f62ae850298530e14674435f810e119c051905506be0e72594c2d705ce49a4494439d834e163427a839d05ae0794029902c873b0b9c151801d02850d7e835906520aa119c0ae8173014609ec1af8b2905ae0e7437686ef18ad2ca683780a305ce24a415180f9164f0074793439d84f6021c22981e5205a08447e9839d075230f45948631186d0e766148c250c622c9a1afcc5b1876309c37783a906be0e72836c1e5054640b4064906ca0d74154051808720d534361d58e8893630e1c4d84ab78de234341d58ab6a0d741bc178906aa0df008c06682a2a0db015c26b897aa0d70a8c06781e5063a0b5a832c0a3010e41548324cf18de233c473f8ce2a0cb4194833c2f10545419601181e50c860b5a82ac17521d61632824cfef1b4d3f4e4848fd31e0124ee49d8ffca08b12ec358502d854603340194ac195822f7e1998bde9ffb16343678f169ff324244718e009fef24244718da49fe724244718dc49fdf0e146914fed9ab20ddc6704fe186ea0f2a7edc87d1d893f4e33a8c8698cf3b146334fd1908221f43994fcf911600ca7cbc37f182d3e4e7568d269d231bc47488cf29f231bac3778c5e9f0b242442a90e11bdd2b267c283b907622b227c2cf851be20e146a14f858de2242267ec6f11d2233f255ec3ab07722af27a8c37b199d3c9e20884a49d5b0e146d64e9d87560ee45604e9b954e0ebc61446c38e4e21543ef88410d853a5e4168e5e9cff0ec44844e7787720ec456749598a9a15742a789589cbf10048e54c238702273a60fc37b070e268a55bce911a192a7e61b83b5154129de53b83b907622b1a53bca9b076a30ba4c0c6ed1211248e440892292ef2a941da8c3a92eb06ec0c8493b874a24ea4b8c37b156125b61bd8c9a9277255449d496b986e18cc61f496385e61aba4aec1eb05de0a8a4aac0c9054600b40bc494986f632ca0a2c10b0289251651b8557145124ae2ed864b107e20b420085f2921b308c63c8a9f125631f2462c90d118a23e449f4941870a2b1a49ec3ab07722ada49dc08705e2476c01080ce926f1bc448a8cf29267315c54d8c1f18b624ae37685db075e3bda491d01f208a16ec824491b93ce245e4e9837f139d24561d58e909213176c77b4903870a2c3a47cc6ef0772049480e48f79dc62a9a361c64b0d86176c1cf8c2491df30941d78aa0873b0e7461348eb876a0ea454a48e7984e0ebc55248e595520ebc61548e39d5a3b8a46fc55d13cd1dde06d877691af04244734073849e01ca465c0e52301231e1268a7682bf0b740af48c181e6217a080c10125711cf602e873c915b10f482a48a9887a4aa2441c67522d521760d9927a90971bd493047e785d647523ddc05f10b91e2625392da8c9b0bdc8d8458381d6212a139c5672529091617787e68483015c20741bfa15e42ac2188f92831f235c4914045808a198c0c78975121223ac03c807f00fa199c9798902815f013c10f4045831e2424139804500f201fc45688ea808b0904022824500f201f403f8fef0cd620847e98909031e09cc475872b0e5202bc00687890c9a160c25d86a51c2e120c7fe8ff30fea0934786883b037e29dc73f88cf076e2302326c07900fa01fc3264789808a091403c807f0cd6242447587890b0612ec24187fb0f75) (q (ReplayFast.packedGroup 6 0xddc65a48c587062d9245fc3771999028602180a110cb0e9c368926281430284561817a8b13165c88541d58b2e467a0a2c17b074d028602188b902ee05743918a7d08ce021c5888afd16ce05140ea893f1b32367c32180a105a2082431a8b5283ab29dc3788b37125e22fc49181bb011221920a2c087008622e45888afd0b1205743918a7d1686005c0318067019a05144918089091a23141e58efd03a9248e00b802305a60b5418d821c83ab25640ea856f12452bf626392630da21b2457e806300ca03347f04afd8c862bf417c86b096cf010c45c817708ce021c5a18023002e3f3a5a1c043166f021c3218afd05a60be424686b28143190c01980a105a52cce31a8b3296230c7c169848d0d692c362ed926695fb190c8c880ce95ef0e947fe4ad181922b42579c63d0c522d9a55ccde71c12373455c8e0495df1bfc2cf919e95bf19246ac49779cee25da44bc59b1b6505ce00f83e502e50e4e2048eae82e7225c289404382e6010c0518393158645ec0d391b502860b5c00e82e705452b0e01787989583206476e4abf991e37d255cc67719cd2ade1c48b2a952b0e141c38b4291c7062461a4569870a06246a24393808605cc13d84530ad2207454a8ab711c60e4c55c4abb870a282255cc6f11fee2ae41d8862d1a452ae63788da51cfe34a21c9c8e3156e2a542b4827b08a62aec1c98ee308a60e1455c4abb8de22b0455d83b10c5a34e24b6c38512d92af673783851a712aee3788d3f1cfe376a471cab7152a0a4454e827b08a6238c55d8abd157e220c3168d98957f09ec6d28d9d1cde1bec2cb884110fa1cd255ecd950c5a364255dca9d11c6028c2298abb072639bc77181891bdd2aee31c86331bb52ade54a85690de20a443918a9d04f6114c55b8abb19d229f46954abb8e46114c53e88e31b5e365c4418d9e957339bc6a64ab7952a09ec3918a7d08a62adc1c9864b0bb63b8c7004ab78e4629f46ee8aab8c5e37a254ac56911ce2acc1488a950c7236aa54ac0a3153a238c2298a950312295a54ec0250f312a566ec862d1bc924f618b82d6926713bc019490d8a0613f41ab84fa91df0e1450848eb82ba39a2473c72314fa29b22e0c5c109fe06dc08e913c8ad31c8c13d84530ad2278c53e88e711d60e4c62b8c5d0c5a317a475c64b0bb63b8c64348e798de31dc3168c748727028c2298843103e39a40ae839291cb1c0439948e3810e49bc06747dd9f2e30da3e4c143034d15a614885688e4b131c35646c3846618522b4c0870f3200941f28a7b12f50e4e3cc81a703f700bc00f814282c331cc0b08c5a83131374597881b1032201c4148eaa82c3324463e8ab70aba2cbc57083f7103204744148ea6808705cc898827b08a607ec36187dd008624f41dc83ab157605842ed8abe82c313741d583b90e4a192c41f8843103e15f4597859f157a2ae4875856915861bec419906f0662153492a8aaa8087058474d88e30fba1c9456f827b08a624cc47784dd0bb6192c4218841103e39a40c48a9507261f2433a86fb008629f4472418988a6238c13d87dd11de176c3258843103e39a441f880709ba062457b416191c623ac3ee8adf04f6114c49988ef0bb6192c421881f1cd224340b088e7152d243660e88e7965e3a2c263890c91c730841d78a9c8fbb3a7447346c382e607ec13d84530d862bbc3ee88e315e52bc6386854091c71bc448488e31b4a2c145788d0095e71bc413d8453158324244718dda8fbb07ec361827b15e61f743788ac08fbb09ec22987dc8ad315a457dc7090a811f763ee86f119e63be467f4af7880214023eec1611d121f7440f8e691d212bce0b981fb0d8609ec67d86f117bd2bc60b08e69229e3a22577cadf0d5e0b9c5684ae9901620da56fc2f315a11b0e0fd817304f6114c49986ef22d2205c56f89090d863094637816115412b7e6138c73154a05847344ad1854600c43cc4acf89ba1574597906f10352ace1c28a14954f157452b49538dc21b542a0492b81ee135a47bc37f182907ee67e881d052205cc89884530d2607ea1afc3b907622b4a1a7caa9076a30fa0fdc27b069e1c8c875872d0dd21b24366835f11ee07ec4958ff707722bac3168ae292571b24374892b12a6238c2af8af309ba41c47714953877204945538ef71d8621b2495c6c90dd23fe41dc8af9160e13747718675107e3cf4403859f15de15042a684ff19ca24aa0fdc27b12a607ec7fb83b915d107ee13d81fb159e2c1457b86fb0bb61374325883f10660cc41de8ab283f70ee40928909154e376c26e84ff101221040fd86111bf12a9e2a685530a823fca4a9cb1107723fe247bca3321d623dc553906d21d60ee4092906509ba21b440384ff0a9a154c2e7854112a613248d04aa79bce2c3c26e83b9024a21b48b48807102e13fc2be854d0b3e15046e648f79c120e141bd8d57077a337a1afcad11fa60d7c62e8af118bd0d7e8758aa706be2aa456f88f686bf43ac1af8af19dc62b7e33a86fb1fa10d7e63b84dd1dc620fc4218807103e39a42be81890b3e13fc1af8c6a954f31d45538c8709ba176c325883f1086201c40f8e690afa06242cf84ff18d20d7e2a68540869f0d7c3788b0d15be1bc459b8f8507722bfc57d8afd15e23b8c37d85db09ba20fc1a78832966f2cdc767906b11062bca838c83f20df201c1aa84fe95e718b4579506b9106) (ReplayFast.packedGroup 6 0x1b0457684fc92e309fc57b88e9023e29cc229897114e62ab41db8ab096630fe48a88b0095af0cc41434ab18dde2154420874d10f22b0c2298ad70ff22c1c1fc86f3160211c438383f107e62c443088ab115b319c44724ad790aa2104561845315ba2b5c58683f908e219c456c83f319e12ab63918a7d152525c64748b31076e2b141de8aad0ff225c2562c3b7158a1fe41c28aca966323a41c28a81950a0ef45404a7394fe114c5528a73157733f45544a978db21c62539ca991542100c2ed87f907662a5c31a8a73064a3bec35a86710976191477084808ff3100c377885b10da24243fe882d090a0ab4831411f84fe047c3fc8ac308a62aec3a3c12507721bbc561845315f61d1c59849358dde100c49a4b318e4635dc6bf8b310de60d04385847116270fc493a4afb8dde2f145ff8c0d0806216c40585030a02153426c84db15f62f8255dc715024a0ee437787ff153e023442d87fd06f612142018cd9077a2d0a54fcd7716620ef460e47ff824a0ee43778bc517fe100c42d837b10162e6428185010a9a154c26c925517c11fe63778453189a2e241dd8747811a0652091c85510820fe208fc11f15ee09fc09142b7824a0ee424287f90ffe201c3c685011d3213640ae858c824704941dc86ef08a6216c3fe8747056e2a7c0468122953f1bbc42a884110b6202c39387cd1586114c1fc8a7704022c341ad86710d8a0cc427f854d08e21c741f98d7d19521c3c3084a779af645446ba42b787721bbc42a884108a629dc15b8c0307f245445fe42b78dde0ada53bc85510822b0c2298bc1178e2c341fc86711786244e9358cf08e8f1bbc1dc87270f9a04941bd885b1016114c3a387f512260ef465288b9011a3642489c3b9024a1bbc39387cd10b6202c3fa87fd0f1a114c60a808d11f2120c0cb815d097606dc2c690e50ba6136427f890f8aa615746dd47f584021e761ad86c50e2e13fa3a3c6ef07720dec3a383bd172e0adc5c6474787721bbc3a38385056e2eca3a3c38517510ade20182b687f3178433d8644856f216c58687fd0ce2456424042838e32322208fc11f04fe1c8c56686ef08a6216c3fe8a7d1912313c5c5840305030234242419590b61ff4091c3fd0909047e57b8ac304fe0e4422982b71226498c45c815d023e176c36686c90246100c3ce83bb0df606542428481031a12ec14091ad0e650a0633886b107ae102c75941958df61fd487187330c6a19c477d8b1282471bbc5bd83bb18962c343388610823f01f43778c49170a243c37d83bb05020a0c046919f0e4e216c3a6878d0ffa21e40c98195090a120c39981af01c6048c08f83f9095a1d1a489c45315860adc1c8891314ee1e741dd83b516f11e7620186ef10b621b458687fd105a0b8c2429063011a022c0ee91950c6a1e7253bc91308a62b0c377808716f60eec6258b0d0ce21ab430a86af14eb03e476f491383021bbc2298c3718922e1454f808d0e4e216c3c687fd090612ec489896b82ba16341f88470922739cc0c98ea118f10ade15b926315761b2436683bb16650ade3778a75076a2424780872710b631245c286710f7a1ff404682b709060bec822418f92d6244c0c78a7699ff153438e4c21905a418a540c37b15012cc65e28ca704022bf61988e24959b29f47ec493f97120eec49f4abb970a2dec2018e6f10861ff4240863509761ad41928b1294ef05d43e44a7596f230ec61b83bb121124fe377893e92d700bc238493f971232146268403011a24d642d87fd090924be02780a684ff1c8c53e827e861f317c4978d2a84ff0c3c49f895915ee09fc674893f12b20c3c57b827f14ee2b0c22989350de22aec93186c90d9a369c58686710cf618446d4493598be248e3198c568c9320dc41c87cd101636641ad430f95ee24fc1878649127e256457b827f12ee1bbc0438453126a34646a584030c863082324c95904fe25dc377845312460e146ff8d7f0806308418d864892471bbc6428c91189a100c610831b15f90c3e49f895915ee09fc1878ac308a6248c4b58ad324c61b243668acb079618d430f8a75159a08cc30b496b8dde25ac1d8885b10aa1ff441a8385160e2b742018d0092d7355c5544923927e256457b827f010e2cc445c815d124625aa5a2c38716892cc649f8af7010e0ed493188b90d921b340ae8b31124723e404482d31246190a598c6ef1586114c67f86fb22d2438c39986710cf60e24357861106362cc2187c0c9061e11c4169801f014d09fe18f82d105a6013c13f80a69b331b142804d9182ba23e267fc6ef1912313c42d885508061ff441a848519fe472a6abcaa10c6a29cc18d82d105a61ad410880ed014d353617d83d49a8b19c48ac4d299016140a680d063090a33fe0fb808905a933ee831925b0909150638785750a81312e6248c4b19e719ec58645ed87e617b2674cf9318b5339668d8af186ee32a2562c385158925261de894895db15342a98af115d92ab61bd8aac99bf29f46ff4c5d877a25c2613ca7d19212bc62768af0984b19ec8eb4c2190b61ff424084bb0d6930761c28d18982b0e1468b4bdf9bd6153c6e04b678b3621e437f873496cb3cac2814b5389b648125a1cd4b070a37fa59bc40325312cce37789091e0219c433d861119052c46391834123252bf65998c8495870fac238495982ea16343679262927f010c47480a0925f)))) (q (q (ReplayFast.packedGroup 6 0x1bbc3358a8d17fa0ee40914195823e19ac334818f08a60a0c0ca83d508061fe41598e6f055e0aac67d42b3880620fc421882d0ffa418c159848487ab114c1ea86690c664544627419598922a841dd808d0dde06521eac5c50f920f5455187e387f2210443e8c248f931bbc3348a990776312a2e2c6ef19062b6455043d587761fe2141c11f0cd60a0c1ea811f0cd618cc5c243d5a2a22e2a141c66b170a18845c3418f831e23a213fc20114f1047e1ea8283023e09fc22985c5098e25645448ae715362b8c1db87c88b8b33f4229828307aa1f8c2e2895911db2bac563837b077a2aba2e2c45305060f543f18ead08a60a0c1ea87e3070a2bac6d38d9f239a23a42ed8d8d04f6171432547e398b62a6c62b8c55239a23a4628827b1cde17164208fda87ab0a0c08f827f0e46171453e84c70ba6021c22983d50fc60ee4476890b040236744a38d751a4d242e4a18d751a4523b64768d7517551f8e4858d75185d0f561da83d51d5a1f8c1c28da70f9308043e443d598b60f5462b45c58e4629f42e24acb979e33cc5e845c588a609fc14185c515960ee46a68da30c6636b26a6c6f1010e114c6a68da7129a337c6954d4d86f618cc65883bd1a452b2e229827f023e0a0c2e2808716fa242c62d8c57185e3e441dd8b0d0ce20efc8a49155019d17162e28ead076a1bc45658d4d10aa20d41c28da7040211148e54d4d97ae15845e64acb9d5a0ed43f186f110aa20d41c28da71b3e08040dd91cb088221a23f1c38517ad17161da8c5b18ae315462f8f9103762c342b0867110b620ac39387e30b8a12ec6a686b29577480c35a4aad8b36467a468c341108b1c3c1ba42838506047c13f8723108a23444ac8acb15762ab41db82011b22367626384530f93176c3e48a7887ab176c1ea4a7f8dde47f2468c845050609fc3918a7f11a225646c8ca7d161d23464ac8acb15762ab41db8cfd0dde021c22988d115a6337e58686711a012b2e4ac8cfd160d29fe42282830dde09fc39183cf14fe337c56591cd14fa37346068c911bea1bfc2cd8b09876e467a565caa515222c3c4bb820108022c2253fc845050609fc3918453159629fc8e688e914fa09ec737884110fa2aa41d88980955332047628c6a94ff114c53f83b1155208041d88c898dde2cc642a88351cbd2aa63778a93161a19ec8a88a8e94ff1bbc5548a7f07662c3433d915115452b2e37787231596473453e8dc71be2322437f859b15fb0ec48cf4acb8dde2a8458383b110aa2104598484595fa2114141863312b231745654afd870a2116141863312b22a821eac1b70d5a1ad433882fb0c8a21143f183d494f3176c8e583f7094a1ab435a80890ce20bec3228eef05751f26417883b14f219123c6c0990f910a0e08f827f05061e3409283b90dde36446ce8cdf1b42080467e8afd19c136863918a7d1819337e3918cde9b3b4a3c5364d9986f627da6c8c6331b220dec66c4d91870a0ef46a54d75a4de24423c6c27f023e0a0c1dc86ef08a61e346ba8b0d10da19c44168807123e049467e88ee9aeb33f4531491f8402397a477c4010a06156c35684c717f51e3613f811f0506021c4778633024a0ee4377896d24c61b3c2c6815d0e4e1e341bd8191123e06dc653d14907b123be319827f023e0a0c1de88ee984f131c77342838e460a0c47bcc850c66309a141c453194e0a0c47b86ef0e46021c2298633159a2c3433889d314fa2464680d1490d5d2f1667e8c1c92230efc06748f788a60a0c377808712222e1460b8c3707761c043a6914910f248d4357428385060ed43778909161a19c447b8725076a1bbc39387e310da20b43388bc522a245646804bc5876a474c5e281bb08020f5415391ca983b19ec64648f78ce2307439288f685070ed43778c1723da320c1bf8c890e0e0a0a6abc3270626033a653c72308a6355c6ba8633159a1bbc58683bd194e30fc38787189aeb0ef461b4d5788a6277c31983b50dde2c343388ca70e1e1ab425d84c70e3234061da86ef190206ec2ad8868994f19ec9478c8c983b1bbc1da855d037645644344bc58cf631ea5ccc48524b617ca49ac08d12692bde1bb8ca694f319c43564923972e0ddc5d9491386fe30da08fcaf711d209fc08f892315362a24571845315ce1bc41db885510820fe45728ac3161a19c453c891315d529e631a8a791df62502491c27f023e248c5e98d63011a316c2298da30de20edc5bcd2ef10b52b661dd81229247047c13f892294e7013c056492388a6248c56c8a72968745446d04ad98de20ee4229885510820fe45a1874d10f2216c3fe87270f7a2b641008b0d0ce22de4046897189060aec25d897096f32b0c6b089131ac92b665618da71b421bcc23883f107e62c446788ad919612d0e5618453179e2f5c5e88b0d0e0e19c4935861094e72df46208c57077602343768b0d10b619c43fe91590905248e375892307721c9c42d87bd0ffa29cc59983bd16f2023424184bb16862e361bd8cb096f30dec64e4b338dd60ee442d87fd0e4e1ef4599808d090612ec7f78b4384022c3415d867112e12cce1c28d1094e70e145d583bd06f62e3a4b8c2fb0d65047e57b88e9158609fc08f8a7312e22b6c5488b0315630edc100840315622c3c584c6ef10b621b4405882d0be61b042ec84fd16122bb62a687c695631bbc42d886d101620b430f85f31612) (ReplayFast.packedGroup 6 0x114c0c984df031e13845dc8d47076e3bca270c63309c10656377819489c31bbc0ca8d42831f137437783b1070a0f542ed8b0d130245a413d88170afa39a4397818e89bf137c6a086331a71137e898845307621bbc1c283d5161a137c338867b1bc60ddc30a82331999064e2708193187e047c61a41938dde064c5c58c8107663bca0c9c4dd0dde1bec08f8c791706176c1d98ef722d243cc13d8817065e064a270c6ef18de31dc6198b8107662c3430f863506fe19c46388b2d0d86304a101c3b310b505160228145063e11cc0cbc0a1008649420a2c08b008a0514239819704062bfc6a3881d24a20c6c4624203808a114c05080430146494416a831b03ee080c26f8b2f1d2e206a26fcd4107062d8a0cbc1970142010c928831b070a2d120cbc04508a6028402180a324a2062418d8a94832b2b3c7794145808a114c23980a1028a31dc64084dd165e165c40d8819100e20a446f85c0828b011422980a10086028c928831b028a062431888e2828b30cc1c48b2c823f2cbc2cb881f10fe45b2045c1450116011426f81810dde114c32481250772047c38a83bd0e8e07e40ca8197040221b48b4914b102e0d6c1988cd1165e33220cbc45309c106566f68dd908a63c9a08fc649077204940c086ef2262114c08f81f9032a1d1c54f83bd06f6065c66c411f8dde047c55f839d8dde0e74100886d2296201c3ce411f823e37fa324c1810dde114c6398b89127e0eec0fc916918fa205c59745c5898e11ca26fc181011625dc02281450e4623dc53e84de89c32fb47938bf689bf04943778453156630346ff8de7032e13744368c8f1afe201c6fa8c2709fd0e765f68ae117ed05160228181014211ca08fcdd915c237b2045c11f0302011414180a1011607e40a283b90dde2a74043845319be114c1dc872314fa0f520a2c18103f20ee409286ef08a6051443691692296201c41d837b0fea0e7433886450d820ef427f855d199d0e7654e80871a01051609286330739022e0a281810506028408f83b9024a1bbc022872308a6022c26385cf0a9a29f426f8b0d10da19c4416880704fe23ba26fc6ef24163772045c3b9024a1bbc22984df161a21b4338867b100e022c898845311de1e641f98cf117ea3c9c5f544df8dde44c422983d50f320fcc4369169100e20ec1fc84df0ce2191436084ff0a9a3ca43e38bde89bf33c46eb8f271bd5120e5f88b2f17f50f563778df11de63772045c2010802022a0a2c11f008a114c31983d50ce21e6401783b903021bbc4b681451e010f56022811f050618cc0c084530d5a131c4b68799005e0f540a2c27b068205121eac6ef077245a441d8715024a06045648ae115790e765f48ae117e50a0e022847284072cf46a741f98f32007c1ce926f0149047e0c0804522621c8c0fc84730142047c56686ef08a62c343389263178a1b24366861083f318cc08f419391d60e9a0c7d0f302ba0cbc1d3411f8302011423980a1023e0eec5c2411f808a11cc377845310da45a44038817030231bc26e8b2f18f2131c2e7854d112a13fa022c045023e19a43358453031e07e41018d6315ce2f4c0468da304020edc378885510b610a43fd878b05720aec241827b05f612ec45c815d032606dc2e98d9b1ce60f64693420383f2047c3358669031e01141018ae30cd62a241db845305062bac3788b0d0e3219ec3838ae485071c544a083cf11d9080e10181f907721bc408f804508a60f5426f820105060ee43348d650de22c3438c867b0e0e358226fc3b90de219ac2298bd722a22b2a1eac3b90de2369c8b4883b07f22d0a101c1f9008a080c08f4283811a215458684290ff619c44b842038cd619a43198453179e2ccc1de8b8c83f3047c3358669031e01145be8c4115360eec0468c570dda19a4620845316f1064613d8e6e808b047c3348ac30cd6114c0c7804503222c0c5528a9115622b6a0c8c6690cd61bbc0c8893f024a0ee40ca8201032e216c436880b22960d6c36284ff0a9a1c5c38e8d7e832f0ee449a4195877204943ff8afa83231bbc6bb8c8517fe023409283b911f2215442d815d0ff61e2c40590e50906065c6e184bb036e448c2e98dec808b114c0ca8045076e06443fc811f0cd619a40c781f9032a01141db86ef08a6215442083f91602080c8a88b068407114c62e8ac483f306440ca8045023e19a4046896b11f1064608f866b0cd2063c0c88669131906460ca8045023e19a422981f9040204941db86ef1212216c436827b0f16202c8a588b90fea0d6c0ae86c50d7e064427f81b70a9a1c742e8919f0b7235ca0fcc3b70dde114c42a884107f229dc1bd8ca5077a3052045c1250c92472a022c195023e19ac334818f008a022c0fc8283023e19ac101915115250ade69488368407047c33584530722080c1d88a808407100c3778b0d10aa242433f88350ff6418c24284810406465406c87628507022c0fc819508a604941dc84030dde215442d87fb10161204225850283f3047c33586691375022e08f866b0cd2063c0ca804501160ef45cb837b22a2300a045c9230e1e022c38c8c0281170e145d94045808a19ac229828307aa022c3108a8e8117100c335839108a604941dc82b70116100c3778b0d10aa242442d867f0cf620d440588fb20c614040fc919509be13843a443d58dde19a43358bc3150e19ec1dc8b0c8507)) (q (ReplayFast.packedGroup 6 0xbdc93e4bf782ea2ec25fad0f117c92fce1d989c097bf0e044f54bd185fa0ecc90f4bc589de1b9a2aec59709ba0cec2ae8bc510f645b25e2c807156d2f0e0ae8b8c956f2adc27f4bb186762e3689b87be95db167c40b857e958334b41d98bd8956f04741b04123956e31f462a8c6d0f3a0ff422c86ef03122bb40914ab793b6011623c8ab718b6116455984bd008a1ae45768ac0956f156c55b4b8982862baa5c1c3fd097a156c88f92c296b732dc1bc8b5a96a332b41bc8b50969732841bc8b4a96ff01440d34b7b87fa29fa5bccde1198e2d1633a88e491cf364c4738cb2968743741d34b41803a00b456d4977995e25dc26e8cc2909f213c8718736967b0ecc61f4b338cea1c043984b19823a068a583c3fd22752ace6208b7d156630ba580c37b13dd2ade26e83fd097a2c049618459100a2adc76e4ac18b2e2b049294b0389ba11642ad8b0187fa12f427e848115ff1fec4044afb89ba15fa575c1a3034e03a40544ae789ba439a572c4dd242d2b8e4718c3f07662e2a570c5a322052b6e0a189b095b30e141c389a4959f296c2ad8a36959b0e0c4da491b94ee246a565cec522ba3302564c5b300852b1e0408087018a486255ec4db14fd07d601181f5052e033a4a2cabd0ab6251255ecac70abe2af2563cd850ab2367a562d11b0c292afe04180290f152af62a88dbe956f165c6394ab387662a62558cb7b076630b2557cb81076630ca552cb7f076630c2551c6170c2208c43494aa186762a7e09c8360953b166c2cb8c6095372e241d98c3a9533116449b4a959d8a31a2548c0c503ae48aa547c1710f152a362ac8a3a95132fc48e38be4950f0d1c1a480329503020c04081a694f727ac1bc89a494ef29dc1e7876306ee27ea53bc763143126c60d181a701d2075a4c6c2e705391cbe1d8872e92ef330c6518971a2d2205c873496b87ca11c24acc37b13e1252622c8882928f120478185be9287166c696494189ca159c286493fa236185a49cc377195924de8b488170b2e494c49ac6bd233d248e33a86ff0e651aee33a86450d761cca485c1a71cca068a484c6f110da21548a5842906b60ae404492329207047447fc1b7034523ee3918033068e4b7a47cd1690dfa19dc2cd912891ef432486684311f5923be1db89c891db0ec41db8bb691d719ac931489788e2139c1f2850c8087010c475472f876e2ec2324c3b7040219220b9c597112d010e021893909ce163439784e702e611c2475c72f08e5239e2cb915c91c70ec41db8bb8918b1c3c2f386e6917f03ac05248b98b3e165c6df481d917e35023ffc70d0ae51fd62cb87d98df60fe23e4cc3907662e1a3cecb83076630d23c5c8ff074d1d8e1c2837b13d51d261008b188e8f1b141ea472f80861b0e37a867f8cd2498a324c86d07ab452c416835b07aa17ca270c4e709c118c61ff91ca8c3f0fdc8e545c18e1a1b9a2b4c4df070a15063198a1089c3143479283e50829137e31989de87ab0fdc08e85128507139c045c05700a6144a021c2830cd21c8c53e808b0086316c6d689490116010c674427f8cd229f2021c043050619a467e41978de61c8c1a0870b0dcd01166298c55032e3162021c0430506011454e8087077e29ec33486b50652033a0cbc5970739010e0458a0907aa011426f85c5032e0ec427084730cd21bc4045845310aa010c41a827f17ad13861c28196808719a402144df8116065c022845307aa176c26f8d1f1a5634842cb839d1a4a150433884e08a8319148d4903889c3022c022913106f60e1c64b86c31681137e378913108a60ec41c28d971b3e165c1ce885b22d236a440f90e321b6494c8ae8d8d09b2150465a448d86360b5a1eac08b2092065e0458c5f008a12342e28c2f050619a42e9819707a912360458c55008a314c2cb8c5f0df630bc7c88283032e2df41fcc3b3233d065e045866b032e0c6c55b439d87f246a40c74161866248fa0a2d23b106d047e26e84db1b71022e022808b0cd211ca050d0f30662328a045ccfd0142022c022811f14da05840a2847282c32acc4f1411f814229b402289e308e6065c18d89b081170284022808b08a60e7408f848d02c237d2246c48d0c6637b2246c6fb165e165c2ae881f103221fc41487311a8a16fa1cec6ef17da31cc6ec8de71ba20edc10086fb0aba0e7442d8855101620d41a8890d09f617bc8794195880229fa0b0c6ef032a30341db8c8e811701142398197063e011422980a1011612340b080a309be15a447344df926e34f208fcc731922047c63e448d92062a920fcc40314fd028667e80a0828b17148d981f8814302840a280450506131c2e983d5953a021c3cc8e03003e03a49319279014a1b443ec83a683270f9448a40a1828a011423984c70087010c050897b01460f9448a82d4824730d45c18c7b0766048a0c7c67b0dfa1cc20c4c4dd14fd051604586ef008a44c42298145031e06240c983d50bb6123426e84df165e15f424183b7077a2c348b48cd50e5e0cc43a244df8bb6207c42d83b7077a2e6c19887010d8d12363778bf1076e2c34338867b2282378c93186c90c210f5660183b707a9064e2298633032606541de8f5083270dec1de8cc48313114c0c48c7719022cbc2cb881f077a21fc8ae8c1a831311cc31986fb08a62a846378c79165e165c0c4881f091a21fc78286ac831f051437780452262) (q (ReplayFast.packedGroup 6 0x12063768481128e165c3fd8a990e9a21e48ae89bd251e32fa4dec6ed15591fee1d887fa8c630804318494789021bb4558874d10f2165c8ae8aad251e327a240c5970902251c5d68bb708b20e7486d8bb510321f1c414854d2489251e376894715321d345b38d32928f0edc3fdca9b154a116469490da8903165c3768ba91a262c246164123813e270404f824907f212040918c7306ee4a3c6644123813e09241fc87fb0902251c42386ed0766215441a8a2b20c608040914947988a0ddc9478ca08ff70fe43768249013e12043fd807117b22e0437f8afc8ff71bb41d9874d10f23b1451c44818dda30cc68a8d3d175e0edc1008855106a1fec831848087f31bb4124833b128e27ac1fc915b0b2e286c588845915320e741d989c7137a1f1c2a6819096232e0c5194a1b9376286c1d98a6b89ba156c0ca49c988b21fe21fcc6ed0b2e0fe450683b3139211641ce9151138d28363a68a9910f23b1452043f98b2e28744dd86ff07f127de41a8f3120c527ae94d89ea93df04740fb836293d7251c376809f1a4227ac94789ee93d71c045f9919e928f09244fb89eb22b6165c4a38d191706349a4a3c5970676281c22c839d141a34943e3854d097a0ffc4a349eb942a27dc12485970676281c22c839d141a29ac4f5870b225e0d84029812f0272055c692837504660bfa535c5970e02282409c89b102ba353476b4a0d8ab606424fbc09f141924d62cb83a702ba24d2498c45913750926391827f14d629845e88a6b013e29241248c850de233cc4fb4249813e29ac5e88249152224c44e28a490cea1c241d9894322e628ba498c7090de6352c69c8931186e165c33a86f119e61d344a188791a462ccc6a884e50ace25047788131026e326c6a48b1111f52f465358249013e456c5088a49145e297c33a8943156f0ecc4e249438dde250a535c72304fe18bc535809f0e4609fc124862f149e2adc50b8a910b2e3ebc5e889cb09f2165c37683b304061d3449b8943103e21e43208ae522ba05745a0832f06820d1c60c4bd18e4609fc4e585970dda1c24391827f0de60ecc3a6885510f220d40c78a3509ca159c4a08ef1026204dc1fb8407239623ec1008c8a956f1c8c13f862f13961c8c13f824922b60cec04f862f149e1bb455b8203103e28d45e1cbc315c92ade391827f0c5e285a532c6ed0e9a21e44df49f78b2e1d3443c8d5122ba45a440b8faf04922a445328a3315ca05745a0834113ed299638486f309ca159c4a08ef1026204dc20388fb14c926fe2cb8d449287165c3a688790e6d212622982fd07661bb439387bd057602244248855106a472c32083f719462f4235bc7090de613944a08273026e331c674424984920574391827f013e250c0b986b71bb6371437f8d4d238d1ade4a1809f049205740b98cfb149226fc55b86b70d7235862bf8d4d903e21fc39a4cfb82e634c467d8d389a8f3b146da8d458cea1cda6a1c08907ee114c6514c67876e319a4a1c24902ba027c4a189bf938226fc8e38d29903e21fc76249438dda09240ae809f0e4609fc4a183b322d2205c55b8d29126a293a694c5970b3636da55bc3b322d2205c6908ab7126b24d42bf4ab787661d3443c8a391a8629324a1c72304fe285c4a186ed156e1d348b48879102e351467d857f1a661af46944d459a5a34f46a1c6ff1a5319d43984ab78e4609fc50b8943076e283455b8cfb15492ade19d8943141a33ec55b83610272347267dc6ff238e207c43f87310cea2852633d0f5238d304637f8701197501c62cb807089ef1bfc3808c10868f080448442498492027c27b833b19f5092627b86d922ae092427b86e506760d041a3856d0726087c6334d218b2e166c51c4b098dfe2c22633c3cb0192443417a82eb1a41250e2cb89428493027c27b833b0dda319c54e8349068205642d7872304fe0f2c4f286750e6e21e441e8d1705ea0be417590a720ee417c12490be952b21d454a4d2184de0e0a67dc9df0de233cc0b98cfa94f73f4468b44f78f160e9c0f984f7032e2d0a1c1ca7b06ee0e0c4d144f7813e26c43c58031005a13dc28385091e6d345e2ed86469a03055c1ba4cfba54228f2679c3b1076e2eca633cc67153621d2603c67b180d027e3798175013e2b6c38484ed0b2233a4238833b0692007c1f28aeb1282050a04fc1750de62b6c3849215239a13b42c985911f5e119c6748341150e027c1e591ab034933a639191e50f152b6e0ba8cd10dca1e2c00e913709ea139c3df8ada99bf361c556c6ff155933563de883899a316cc76d4ccf82ea0cec5a1449389260692663c407150d32be20092c2994b10040c44ca38976127a64bc0ef0351323e42a85db24452e360ba8b8c96832d043c54c7d9a720ecc5f44ab789ba1bbc2bf881b103e201c42d8ab70a9e26fc1d98a0a956f137455b4481897a0ffc24091cb08a608045d58baf02ea48a263cc459090131a61db89b898bb159c3e34c219a2e2c0c6a5493b984221b2476c93b1876156c20088ed031124ee5818a068323116420192c3127620240ae884103220e9a62cc3e7081d2abe6378c61188a2abc55ec40315792ac61d88ab098971c8c3c583a7005a312a62ace3b02fd312e01884f723cd30e6377840320c620dc41a880b10aa13f426d8ac0986304742a684fe985f16c42a24c27803a00b45c44c1583460694026814297fb) (ReplayFast.packedGroup 6 0xedc43643f98e4609fc0388249077a011419d8bb106c2057408e8139148e0d4c65c8dbd1b0a1c0433a84dd0e6621e44028cff09fd0d4e37f84e30b3e3582124c071008a0d4c35183f90dda215441a824915de2f6c63186311ad109266368be7040209248e543f9808a0d4c03883f889ef00b454743f98e4609fc35186ed09ee0fe45778a3a8d471cbc3ce43f998da2f9c6e983f90e5e080417e8675090113de69b8d2f186a1bfc2cf872f233d12062ed887910fa20c43da883d0e9e472c15d86451a861a8a1cec6ff09c6167c1ce43f99b62248c6e9435386762a7c02289c307f20114038833b06a6283c37682030766207c523848102ba2d0a240d16921c625dc2408ae722ba167c6b44481857236121a9c33b153e1c8c13f8071008a0fe45d8835302ba2f9c5e68b9517b62fe433a88e509ba167c59043f98e1615b48ab4353808a01c4391827f141e0ecc19d86ed10aa45a442090e306a644bc0fb88490d750d4e6698dd31b7a0ae62cf915c84930ffc6b740718de61c8c0ba80710e1248548e684ed19d2164c094833b06820d247d786b9239a1bcc27681750e1233a41a4834106761c8c0949215079603244d8815503ce1adc1a941e783ae3052038c1750de62b6c5d8926309ee334433786e522862afc3c583bf0ee1011694d8071008a09240f383f913be1bc415c84811bb10ae602283bd00e209240f383f913be1bc4608817314921c8c3a68a9910f21cc433a8aad1ad609fc6e2424980e2011412487050b5e0ae23e4c3310dda170c23fc4d907a90ae615c89bd14810ae637687230572299454c8aad148609fc50e42b994721bb442a8429106a1d3443c834d077a1c8c37f859b0e62351c527827f00861fec5a582190e92472c84a847f0c820ae44e0474983fe1d22240c3bd0e9a21e42cb848089ef05d466886e50f16139c39184f68e0b05d466886e5074e09ec02282490dda01c41de874d10f23b143828be1197e080419889088e0b05d4376874d10f23b141d3827b1302309422988cf0b2645748a88cbc8b870cc4382883289ef09fc613424980e2011439185c304922a7427b827f13c61bb43a688790f92063c8a88c708f931bb454c8aad188513de1de84f70dda1d3443c873113c61bb433a8a94849301141de85c309ee1bb4038817519a21b941d3878b0046092456487c884931bcc9318175049219ba3e4c8cf0b26467a1cec3310739159e2b38ef080e34a6c03846b982aa0d4c30fd14312210d4e3848ac308e2151c00f8567171101c603881e713be0edc4e241e7808a0ef419d8bb106c205740ba8139149205cc608873510f2206457d91c71b0d01c602283f90b5e01c42e181e706a6165c1de861f076e1ae402187c903fe20a45c88b170e021fea414c5970dfe1fec4cf47c98b2e1f245dd8b9108b21c0484a87fb04311f262cb86ff0ff6086449890948d731bcc33792628c3f0ef42cb84f70c3e1f243fd89a103fa26da30fc3bd09ee165c30f80430ff6086435c47fb9d8206dc38e854d220a1cd235cd09508b227520f3c5c303ce0d4e47789e283cf0fe403885c30b5e0114391827f077a0d4c0f3439da41e2cca0f3c72304fe1ae430f83b722a21a344e585970cea426c1aa904b026e087c0f38199033a0f6417d839c8d730ef435c835386a61f263e4915118511f2627b85970e6221e441e8d17055626da35cc5970c3e0edc4e5867522a21a3484d8355209646d4029895a8c3f165c1de84f722a21a34614909b0e6221e440c87190db244dc0ae91c713b1170e19d8361027230f2240cec522ba32fa1cec597110619d42298737109e1a8c43c84bb1062187c24f407187f20114391848100e21f2431786b904fe0e741db89c0873b2e04622915118e2063c1ce867b10f221fc418883d1056188c68b8b2d05563b048e581b708f6170a2a7c54f166d1f2663983b717d91ae663a83b717dd01c603883b7153912061fc833b225e0d840fb811d0272120435c87190df2348439a887910621f248318a2a8f93359c8788d5e8d731c8c13f862f149d12066da90f11b250fe6022817519a22ec437284e707e70e9c3c58023184e05d4124d1432341048e88c890321e1027e68b91a90e6d011604f8249008a048c1f98a4907f2165c5108481190a1bc43a6887922ba4a3c66c44818b2e116454c839d0dde1bc46418c5d18ad0fe61f98a4922b628841fc86ef145d0fe654c8a5e87e733cc63e83f307662e145e08bff22b62c0c5e743f3986e456c6108d228247027c12480450b5e048c52483f302e60fe424086f1190a11644a48f2f0086321a240c74d153221e47628dc287f335ac62486ff0de2467a1f9c09f049201142d78a49067605cc51083f90dde0fcc54f8da287e71ae4379872308b20e749298f2f103e11d41f883f310fe1b9c0cb915d0e0e335a1fcc09f049201140918a49141a2882091c045156e2842022c249013e1bb41fc812309021f24022874d10f21fec54c85970e122e0c8b9928f11cd1fee3fd8c4d251e2bda3fdc9bb0dda165c42a88350e9a20a438488470ff608048e591570a9a11042df47fb8dda29ac559404595620ec41d98a9b0b2e1164022839d0ace1f1c5c347c984920fe409184810dda1f243fd8a9914291fee42388ed1a211f2612483f90246027c2408c690ff6165c61d8459008a0e742b387c70f911fee5d483b71859)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b2322c09f03ce0cec4f141e78c66079a2c0c64524ca16021fcc6ed0c91079e02289cd008a1bb404f832f0676176c0f386e50c92279a04fc84107f21aec04f83bd12b121061fc86bb070a027c50748318dc213a449f43f9813e0fe240ec70d0dce20662f292dc902321e443d88310a3f204428f91ca902719d417e84810e6108b62f3822d0c2d1fe646280328fef1bd427381750ff233a438882aa85670acc15547b5870227c235dc6330d751e3620385128d77027c02286bb19011d1e02b840f0d7f00c410d45219026148235dca9f03cd0d1e13d883d1a2d0ace27b817509da1e2c2c883c3003a008c01884710f1a472204fc633013d0aae0ba8b42813f1fdc02281e705660d1c15583bd0dea13943768597013e1aec0ae874704020edc436885b103e1afc2bf47478b2e1bd46068b9b0e021cd443c88191dae11645e3867f0e5f18bc60746bb8dda0e9c674827b0df21c3439a919f10f20edc41e8c0d181219ec68b409f8dea13942cb8c9118361c0404f815d0e6a21e440c8ed708b2313c33f864b8c5e324a04fcc91074e33a413d870d183a027a155c1e7068e139415986f5008a1fdc376864b0e2233a44f388e310b6207c155464b808a1fdc23fca7713cd0d1e1a383bd0566079c02287f70dda192c0ae872f0d7637346608be50bb60cc43808201076e21b423f90f28e5f0d4c635464b8b2e1bb41d3827b159621e443d883d0e9a192c1db8c0d17362f942ed84e30e5d192e6488c1b0bb6192c3da84590e8e324a35dc57709c61aea3a3c6c3189d0d1e159857703ce01143fb86ed103a238c4369169102e165c49a827b068e0574544857f0402136435fc6c10e8d0d1e376874d10f22bbc39a8be50d7e0d1a40ec6ed171631ac4208aac85670114159881d14a207d655f8175226e1e2c1d3882103e9207602281e70ff22942159c1e70dea0114159881d09ca1c44674817514a12126376887910f611fc42b451f885e147a40ec1e7008a1bb43fc861f155a36e2159c7f7008a2d0c0ba82b28ff3139c66847f7953e18cc0f3474fa396116441788170b011ae669a83b317c9187e6a083b317e1120e105821300650fce89b819906c10aae1d2893483cf0114531804503ce2fec40e8c8104020edc6fa8c890d71079e40e80450d721bb40f382ab171630342ed83f30dca1b441a08b9b0c3e2fc426e872f103621ec24189bf08b2303c33f8bc68c3f01140ba8edb0b22164c2298907120a0efc8ae80cf10f2450c0e387f7178e0694201808909090fce02283f317e213742cb861e8e5f0cc438088328c3f0ef45cd83310e02483c8ae43f3808a241c0ba83a7226e1e2c41083f303eb05d41d381f3006213b42c881f5228611c21f9cbf517ca047447f91188557079c35c881d07e60d04368832f0dca0114155874f14d90aae02286ed1922306c2ed8701055631dc26e85971066206c43d857d137e1164649867f189d0aae0228c910bb605d42c884530c3e313c20182ab0ff1187e48c891d0c3d0fce0f386b9103a011437683f30e5e32446f383b70b2e1d3443c83bd22ba3382397c3bd0e5e1d3e10086ed076e2cc2397c045183631dc2cb915d10f2201446f8cae87e705d41f941e7808a27340f380450d722074397832f06821d3c15986ed108245a440b8ae502ba13742ed90f3126e250c3808641068e306a397c04514da1bb402286b9103a21048b488170e9a21e40f38c25109e21243978d711afa250c57289350e1e19c40ae88210c2607cc3c54849808a1ae440e81e710821bb48b48855106a205c424815d15ca247c63b4849903a13dc55f83a7226e1e2c4108848909f1bb454c86b7040231da397c841056627243978d1a90930e9c0f9801d0f1a07d20f3c81d109205d41a08349079603240f34849903a05d45a0484191c62cf240ec81d07f120ae33484a4903b20741de804514da011435c833b0dee20ac2cb87bf03ee44dc0ae8ae51036207c416887f20c627ec5998a270cfe29ba415c04517ee294240ec6b9008a27345fb833b008a1bb440e8203103e2f0c528482989de464a40ec04514311fee2cb8a508f9321ec76247b58cea2ccc8d486468f3b0114531474f9fda3242397caf1189d0ace40e8c76855f100c35b89ef0a050aae159864b05560aba382c49d08a629e235dc6ed0d76176c6068c671bcd1aee38283b715121aec5cd470590da216c2e1881f238e333235dc5c310351ae60228a368d6f1bb449d43f9808a296a1cec32d01d603d40d2414595d2472a038c14520c50116038804514a501c6038804514ad01c694d8070855f0abc5cc42498dda212458640a186c230c48ab407180e2176c376804504920ef41ce83f90d6e1ae40508bdb1972318c6b482010e020cc422c886d21e61fe426c83d51b0902862ed86ed0dfe138c2cf90f70142311a35cc6b917b60edc63146b9877a176c376859f13ba138c1db8bbf172a11642e18e308d6f176c6368be71b62330c35b86b887f30e74038804506762ec41b0815d02721c742a68a4706a635a40c88d84873b01140388249077a1c8c13f83f9073a1aec2ed86ed22d2438c5778cb918c636f438083310cea2ccc879857916191aee2ed8c6d17ce36c466186b984021bfc19886ed10da43cc3e484db1b1d0e762ed86ed0d6e1ae41db8bdb172a0e745fc46b998fe454430e8c7a8d6f31b41db8be68d47) (ReplayFast.packedGroup 6 0x19bc08181cb077a3b040b0815d02ea07840fc81fd09ba065420092c31006205c2bf859f1481065626e819109c62eec62183b70329138e26e87c884070edc65241fd83fa2d5c62d8379196507f60fe8b4f18a20de465541fd8b3e138c101857f103620b431891cb16fa07f4595420389c6167c2bf881b0c620ffc62041f983f2080c5af8cc906f231ca101c20316b63182101c40109b613f4404883523961d2431b8b2c83f32d4462941e1820601143918a7d0cde05840ba815d03961bcc1ec8361225e385c08e81f723661c642c986f903c207e426e8ec70afd07e651981f91aba0ffc3a741f989c607e443d873483f320b428f41e19456100452687512395058602281cb157e1e2c0118ca68207040c124817502ba058451984012586200c40b81e10fba2f820f0c4e30b3e15fa0b0cd3d1b6a2fb40f08d92820709240ba810302c207e410181911a262ac465242039a3a31441bb928f195507e6124815d06a505860b08d8317b2359c6308201187105862ed8203251e136c37f86ed02c215749638ca1076207e20b0c6ed1a2a32640b08c328407347c629928f127101c626d820100e1040e124817502ba4a3c08182031452064468984051775080e376859f09c61aec271859f0afe207c43f915d0c8a2e3a081c6ed0206360c5ec8d2d1582359c101880b055d040e51584db02061cc45de410382063454398cf3118710cde26d84fd13ee2022124d1370f1644bc6134015808a005412481cb01420cdc26384818b6a174a19bca6d0492120419b862f1b9d170e2e1833110361b1c2bf880b02ba2c6427f47058dfe176c3768daf18be19d4398887b0b860ef465a43378dfe0cdc35cc67514dd12060508aaa849329b455f804504920ae43fb87230cd23bb457184c701321ae4091870518d636345f2820109011c1657186b90dda2bba35cc9672229120633486ed14fe21541fb88350e09092637688050572120409182491ab6303c3ce8dce849319d412486ff066d09265f28d350d720922240cd410c3e2fc46dc8de905fa1bfc33a884118ee08042408732908336e437f8bf10c3e350433a82fd0e663cc42404249849217c453f48138dfe1c0466048059b1a2f5c6958daf0dfe0ecc15c8d970b3e204c0fb8201225e317a3fbc6690feb131c1a3ce0309410ae60ba83a705e21dc200ac015068e1c8c13f83bd0fb2137438c87070c5e100427e86211006372466e90e305711f663178a34868f00541a386ed0e4609fc3ec87f50df21c1c3fb862f18151fde26e8401031213f41d9880319d649023fac6ed0fb213742bb86f3189605743ee87c917c11f7626e8401031213f41d9880315da34ca3eccd2717a61e746c447c98b3e1aea1a3c72304fe00541a3862f0e321be438387c917c6301c19b47c9880206241d986211aa51e761d98aee880b0ecc65243478e4609fc376862f17aa2bbc6c543378b3e0cdc398815d10f20d1c1d343378dfe167c2718b210e610056391827f002a028438c87070c5e18846f040a1877e1dc200ac72304fe0e443ce80a106ce0f0c3b887c9002a36d45f681e189b6040e1d98194802b1bb42ed87d911e223cc5ec8bef0cea1bfc26d873310f2201441e874d10ae13f427f8d17076210141fd810303c20cdc00a47d9876618bc6db84db03290286391827f0dda0aac05087070fb21f745f68de51bbe0ecc43a92b08fbb1f643ee8bef0c3a2faa3eec6ed07661d3443c8c2516f11f6669f861d1a7502861558a4d0e4609fc15587c90f3a02841bb83b11726332c100867504910286391827f0f921bb43ec8b93196e304c10184db101602823ecc72304fe1f2437687d90d7a136c6db8ac10cea48823ecc72304fe270437683b304061d34405887909fe04741b08b4518e91f263178d3e8f3b1c8c13f86ed251e1e723b8cabf008a05d43c591450ee11e761558d951b262f2c68f8cad0cea0ecc43a88e48c63176c376882d0b862e3c3188c9c8d7715fc40d8807195d19266d68d591afe0ecc0fc46458afe207c1018a088b1336e455e8d708abb2abc62941738dda215441a8a7f239636b2091c4dd09c6363204fc4c9019d01160228a53008a048c04f834106760aca091c173077a048c04f80450565048e54f8173077a027c0228123056727cc1bd89de824705cc09181f50565048e0b983bd008a048c04f855d0dd629244ef837b172e32ec1db8aee8abb048c159c045013e29242ae8a2e8247011404f879d02e605d466883bd09b22fdc09182b3076e2f3c5ee906f0f910ace88b837b0b3632ea091cc57024631920b9c09f008a191404f804502e61fdc2c48a9f02e705cc04f804503ce0acc2c4c5890dd60e145c287f518dd16263758bb3186e34e41db85888567192415986eb0fb2165c52442b3979e15745f441e78e4605d427682ab05661e2c1d387110dee479a0b9c1730fee027c37580450d762a7c0b9c09f008a079c37581730d771aec67983851a622bbc69c41738dd619240b987d91389079e0ba878b0046079c1e18cd109b2011404f879d0dd62e3435d8cf310b6337c40584ff023a242a35dc6eb170a30dc632859b0fb1079e04f804503ce2a7c022809f03ce011404f8b8d0c920dfc35d479d921e155c6c346bb9962157466246499a46157469c464586820cec0f3c96d0fb9027e3ce8045813e079c322804506823662022c1e7008a)) (q (ReplayFast.packedGroup 6 0x2e436c834103f903660ba85908173005437a8045061e19fc0918723017248c427281370a1a03643888c5881b3064439180150dea0c3c022867f017248c409b812309ca143423f870918b102e600a86f5061e19fc24984f70246064437684e302ae058457182870172092423f80d90a1e080c0ae832e81b3011434c85b703020e440cf8199226e1e2c8348fe520a60f0c011803102ce078423a8787212e424c40080d908fa13120b0c123061e00540b086f50cfe124c27191630739138e02284d98b6a1742249c4e702ea1e2c01882be861f0c3c202c62f14dd05162da8144873b06645a1430f824607d40919163008a1c8c53e866f024600545a1830f246225040cc8393892a175a187c045002a1c8c53e81230cde2d0c0a281750b69058679a850e8247064400a86f50dda01142b2856b15c6048c33f816106820c3c1018175050e02e412486ed0682080c0ba828702ba0cbc28983f72242472a197c28709b229444b88a26861f064402280150aca1bd4091816106820c3c0ba8199026e0f0c1978480866f1bfc37e8dca865f1c8c70b81e100460194943821f04e102e66358c770b3e31ac63b80b9189d0c3e2838341157e011437a867f0aca1e2c1e180230062078415f81c909010afe238859084932b8c12442af81920f2a091c19102460054022856b068211fa143cde715de3732124c6ed04022f945778bf082472afc00a80450ad6064437a87230e5a19bc091816107861dc412483a7055e027c1438513093607240d442af8c5e260a143c56503321202124c3c3072601142b586f50e4609ec41083a5053a44dc8a28ce9073a231488686f904de092456f8c90849329ec33a867b1c0d058600a80450ad6064423f41238e46011400a86f50e5a19bc2b284e70a0e05840d485b5024505860c88045002a15942b586d70dc2139c124847f0786141474785c90336127c89886930c222ae402280150ad61b5c37084e70a0a127c898861108a60582124c4f70f160e9c14b88211a020f2a101c78b003a2baa0fed15708fd05160a281990ba107d636c915683cf0f8c0bf41e1899a47220cac27710c609c20c8caa1002905ce31786211c0d05863f1862f1c0d051628a84950b9d02860ba80a103c1040e17583ca802b18cc00a4099890644ba00ac0450e460054372832f0da20cec1a08a97013219fc3968103039605cc0b08191028a33841bc8ec116e505160e586ed0bb6065426e8401028a48f410087011735065666683791d822d8a0c8c6ed189e324460d8c770806176c26e8701247905860ba859112ae05820b9c045129a058691681cb194d040e368867f06820cec3768ae302060c3c0b08fed0bb6064426e817315ae2e6a0c8cbf103fa35c20b0cae302c105ce10081450806339204cc015152e1b44391809903f105866278c911716272463b409986820cec1978045013205840b9864b032230341018de6832301140b081e682e71bb45eb8dad18be32d46d78d97076e176c14386750dda1d3458688790af22cca091c72d0932174a04cc34106761b4419786e5008a1c8c0c881cb0e5a02640ca81f5024630346e683b70402136c2008172824701140e586ed0bb6204c55581230e8a1b1c401881f09fe04740d481a30932057491291b283eb05d42498590832b01140e5833b1b1a36b40ca8d970246167c382419586760d240ba8c1483230d0419d832f01320d0453b40998dda317c6488c9318d6306c2ed867509b61bfc04c410386760d2437281750b2211c400f8b888133483c4724015802a01c45368195002a0264038810303222f1c200814503ee08048978c4e8207065404c801500e201140b081f5157e1c8c4b381030492133448842498cde3bb41244103802a0264038804502c206544b381f503962afc39181031dda329c337424997e235c463b83b703fb080435b41f5808a05840fa8191178e101468d41f98cde1cb20fac6ed0c3e2fc46b8886d0d6e201c10082af18ed065600a8071146d05862d591cc81330054038816103ea065404c8dad181a379c1018c90813306540b081f5008a026408184c703cf2aac200862f028a303c1008c92820701140fa81cb09ee46cc2c98c1502ba294426e86ba8133011404c84c7020502664a6804503ea2afc081866922921fdc35880990e75065637b867f032a18bc704419582c21bdc33f8103008a07d437b867f155613743918eed0396065424c81a9023a13fc404883508023cc48e5419589ba01140e591b30bae164c291852b19d2057435d416183ce28dc0b08c0d1ab210146f3416183ce28dc0b08045098e19a43918eed0fee06545718ca4828b0514961419581122b8c5f88c77040210048e588390f7a0aec17d86b482c3079c51b872f02c20ecc6528aaa82c318bc6ad41038c5e36ba038d2430089005600a810302c207e40ca80711b9a35fc6f384db0806167c27e8803102e15fc0ae81e080e301140e586ed0bb607f4124819108062fc46dc807118ed09266b88d6d189e048c2cf86ff0b860ef465441fd944e064420183371b7106560228015020605840e58175032907e600a8103146d078602281cb032b1e2c1d381a5003a0afc1ec4161832a05840f081230dda07e40c88649181907e65e38d6d0f3a346a0f0c61f0b1106563768d8d17ae34ac1d9816115de365a0b0c1750491040e022872314fa) (q (ReplayFast.packedGroup 6 0x95c0364a4f9ec6413c21d904c949b470439f4a398e5a1254515ce17031b03e426940258dea28340db85d70a1628ac2e98b23031606140c08089142a06343368024831b28340db85d70a161bd42b5818d145628e43348a41880a298a515c18b145528e6513808d139928ce21b900a804b00940bc8a0f8036283a515c7610e5906360db85d30b26063488b4025810619b4519840f004a28aa519c083002e28ae48180fb1221286e23c840e942b405480b84371ea9232e16f91a311950a6e07f829a941f00bc20749f7806200bc4fb4a0d836e4b2407883d8853706b40c5803f0536070a4fbc34b07cd27c603e82db054e46924f7c2db061127ae3338a7c85df07ac177823493c704440ab49db808e44b24e4c357031626224e1c0470285075e07781d693830fac0bf49bf84320bfc4dec33900a60d824ddc00f0026218239ec73d258126c6741826e934b19ac168499f88d616424c1c10902b125de1ba827707820c8c900497580ae087a4b9ca97225d25c611880ce92db1794210861692cf04e48b2495783ee38b24a8c6e124d61642124c2491399204e37b8812929b1c7c3328a7c928f1b6489749438bc6184a49cc46d0b1524c63908eec8ec7015c3b1489f8dda323a365c3691c6916360798061019d155e04282ef019d14860da8a708a370c6c10f40b18a3602c438a85728a37148444f40b18b66227c28d80b10a4324e445940b19136018c03380650aae24c47b990cf214a417488985ff0161146e01080170286226c2c689371f5e16cc4598021002e251c44586ff113e155c03290a500c6417403390cf0a3614847b98943035a0e141c386cb00061a3a4a1c89f0aae441a2c6c5b31286226c4458faf113e22cc7b98021002e155c4a384e70b1a018c82e8021002e04f40cc819d210a40040d68037070a0e1c3474947830204f24a0c59b113d248e4a08923128e16cc44f86f9253a21c24a0c89f1282248c2ab889a928f248c4a1c931113d14868b683690a41250645989231277227c49cc9311f5d24de44f859b0b2e254249ac3d704ed24c62cd889a92471c2449188b28a070494281492391161c441bd888e923f0194031891d8dc61b541ba49198cd60c7c35749178e1e4a221afc3b512e90d3e1af834e91970b7c465415f86d2057a400c6631001243e0518e5292171bb48b049098f4a1d6403680050449241e03d8972920b01248af4903863a0c3406748ff80aa44e409f48f3841e44ba478c33f06c123be10787be91db0bb48ea48e795761ab205cc0b90b562a9c51948e593ae0e1c4d348e38102021c25148df8106021c2c846c791521b1c7cf48cf8aa2173a45cc6d70db2046a43fc6d9185d21f63878233127d21ee0e58ec0866f1bec19b460b8c161b9a43ac1cb0351215e26e8500909f1c3c30b4849838e0f62420c1a9034a042c8da473580aa050a271c8b909c6375223fc711178911d623f873515b211d240dd1eb1b99205e5ef89a490270ce48c942b5850a0ad2408c5ab21c9202622c87e285370a6c09548058ed601043a148018d0a196a3fbc70d164d1f760418085074d1d8e04387628fb313b492f476983222b122c7c72d22ea0692094c1290b1d02ee1738298808302ec02082a90ed11f260f282a08f7b16c492a479d822205523b8c6710d5d1d8e1f280328ea30c7c16b474f863e419c16843f187e211ba3a4c5130e8b1b941b04737898e3cb239acad913a51cc617c86968e5f1e8c77647059f3242dc21890b88d8f10bc7d246bb8e1e1544373467f9076191a325c3e30afd192619991ea8c8b1584546463186ea0454373461f81920f222e7c711164d170e32f86870531162609780328aff0cf419f80328aa30d0c2a84579819a0f222aed27f0d61125e02884968a4f14cc29386e68aa30d14019451f8d2e1aca27ec19d025113de02e92ac89c7166c6dc44d98e6e475c6f185971be5131605184a08933276c2cf89d889273484523859f147511fe4f38acd143111d61c489a087e728644fd837d13690d1e1bf838913450cbe132826104a23e1a187c38313410436086810f0dcd0ae608581a48393025c0d2419b8cce3c4a050c3f3225d01c63198045002a153403881cb0142175c263929b08090286022854d039617442eb85b502ea02840d286d10932498a038c0150a9a01140388341157e0ae41878669098e175c1a3819b074e1e2c14b802303910c3e31980710c5e29bc685801485730d0415c41238c5a290a038c0150a9a01140388669098e19fc2eb86d105722d0c0cd834680e301c41878aa102450c3e03880150abe1f62143c5590abe28a2124c55f0ab22f2205cc55f0ab23622038c07108fe33fc00a4071802a02e4038840483231c3430940b98a9a02e40228ccf09b1051651b8551148902e619d839d06c1005631980b9077a02e43918045002a1bd43968191028a19bc0e58249008a072c2b58ec1040727ec0fec379136905161de8045028a15ac536856b1166159437a867f245a072c1ec82eb013e46cc2c988130e6a1cbc2ed83b7040221243628331102233020c8c723002a1bd405c872d0322080c33781fd008a072c39182498bae385c1ec41fd808a00540c881fc8407080c0a2c723008a1bd439681cb0bae125424c850d034a139c2728144840701140fec56b13cd05860aa8546817318cc05c41238ec6245a05cc1910246) (ReplayFast.packedGroup 6 0x39d429884371d69233e37983d31e163c1c740852d0ba63c3c2dd8a5a919738641e98e2a911b04744008e83035120063798801024a2672411c6f31431048e091872b0d6a223441144398892113c21e8f1b08723c8a07fce1d01fe39e2446c1231119225637b8a11070a277a446c72b0c6618e435a8a60902b18cc15947918c662252091c1230f211ebe70e8ed11cf2099406f80ff9a0e03fc22e814c8f2303d437988b30f5e1cac88a88228247048c1c2863307ae2842366c6331359048e3b5881502461b343c892b30fcd1e4637b86330c52320a091c6f713b21bcc5228791111a0c9409147918f221bcc522488d8de61bdc4ec8a45070a282a3c8c3871351040e1eb81028f1f037c06e8f068ec303fc0a64717858e08622e8c387135915862b08a2c8873015c46541058ec21e3c38b888d0a9a1e4437986f50e561ebc21c844b08a211144678acf099a131c2058f151c5e4434741801f084a04143bb85d1019d041672d811d03520412467c6f51e3638dc791804b11a9232e37a88d48ba30c4c3574105898e1ebc3c886f30e56174475985ab1ce2062c899831315ba3c64357868702092236411855f0dea18cc51748238de6290240ac6f30dee279a407c9e70402298a400c6f30dea28da3b5c11d0dea1bdc3b547af823a1bcc37a86f71502234c4a747918d921b3c03180670a8d1e3e37987171489048e0918a3c8ee723b435647618ec2157c3b986f313691dce31b87728eef1a248d747738ec21bcc2af8a628ed72a0444647618de61bd43b086370c7a369a3b0c6f30dea2d543198b5881cb0394465458188b216021cfc333050a0e7a3afc2f5231a08d40f6912e8eaf14a43dc474185ea49f2327c10d006518ee37a83750c62212c0ab4563828e164215ac3ad0569141614983a689f3007457a4497809a02b223ec8cf0065115e0d881ab0366414222ac05900b6017c7b54423836206ac7b2420581ba0b6c0ee803b054e095c18092a504091066020825714e10fc637a8f168537013c796427da4621594116c0550a19071694c84db101d07061938237030b178c400417d8e1a08b44b6803282d70bd411a416985e60a8a095c23304e10416587845915f1035e7e39019030a407a048c09116d618bc5ba40918c7618dc70040418076295a01fc7af092d00de17c8692804b035c0db803f004a03545068089079e16dc0e287930f2247cc3af8037020a04ac04881690ed61f140204169825645ba0b3c24b121104b6016813c8123142c2eb80f90dea04b426984790122000c39687a323d21d943bc8519029504b609687a308721de2096c3251dda1c744ce816b130904ae0db803f0a16175c37a872914d5041e015840e820b06dc01f850b0bae022437a8106806f04141f1803f00aa035401283cf0b6e07143c8875f006e286c0484105804a04149168884820b06dc01f850b0ba22e8c2d5851722020f8c2118067079e16dc01280d5038a1e4c40a91f301ae142450680890dea13e409581a5020a158c3198994820b3dc47bb81ad020a052a095c055021623ec8bd4107826206948be8a6a820304140b440d7836e00fc506850b0bae035c28585d70dea29aa06bc7230e4243ec799929107b1023e8f38298807f03545068025011221d406b803f09f216dc1e7829b020e06dc91886f5038a1e4c3c887730ebe04ac0808091011e03f423c812d0a0a059c2e98157149a3d8c0bd858b12d605e49318a2b0c9e3da41548f6682cf171c8ff8f6f1ec611f495e8f6c825b175c2e88a6514ee3d8a083c4f90b6e0f3c06a80d7053600fc0db8a0d011221d49188025038a1e4c3ab877300da04040968387133a15ac8b18a651746056c52740d7836e2834918802501ae175c2b58107036e174c2eb8b23011221d401b8167035606b450a89e3146640320b3c3cf02ce1a3a0b5c3871311041e50681b701ae175c2e98b231eb210d47ae40d7836e28340448875246200942db86f5020e278c532856b0a0a171c0b5817d01ae3d4c4f88f6081af05ac4c787610832035a0b5c9e317463d648058037035a1ddc0b3c63d1339041e9188ba301aa28340448875004a01e41e785b7104606ac0e087930f221e3c4fe875f020e3d6401b8091011e059c970904321f628e481f4167854a11e402c81ab0b8e29dc2878f2520160fc40b38105207e26441c8845708aa1d043f281d904fa0b6414c902a820f0f3c06a80250b6e28349188823035607043c8875f1cba27f40448875087a041c2e38a7714f1041e70892e11ec243ec25a8f5b07c215ec232816902d6000c08391eb011d29e67af8f530a32263a53bd2310b8e143c2758156947315ec4c848239746022443a8f55202a10ec80c85c72036208c80189f18a3a263a411c06302b6055c1e08027003600bc04f840e82fb06bc0d6900e81af278c01b8ba301aa0f3c41180d703861e4c3ab806d02fa162c24483e5147209044f8851d2066095c81149f1a06e095c81340d780b20f3c0be858b09120f944b58a3904824024802825701ae27c453c482393c6016406a8079079e29dc807817d0aee162c2d4848912d6208c51c816520120b6c53cc2df200e1954808417d82fa05ec931801b005e12542074a77806e03540e18a450f261d5c8f9806d0702053a538d211060100960db81810dea00945068185149a29ae51c83d894cb1744728850e94af)))) (q (q (ReplayFast.packedGroup 6 0x20e07e802f005a020c28b82f500ca39147218605046e08f411f836712aa3eec0a6877d0e9610947e0873b12be49fc068869903823ef44bb8a339f6a286e4a791b692ab0dac17a81eb074a0a8c32987d90b9e45ea2dec7750b7a0d9c1b7814f1f6116f63f78585887a3f02230c65507bf16442da43c5874a161417883cd1c8a390c1b5837105df38ec3738607084905261d2858500ce46840688e451c8605247de80f11e820bbc18cc0731f710bbe122831905de47ec387836b0c0e1b9a0a4c3a50b0a46847228e4302923f0c3dc858715a214e48bd865722a5052650d83a50b0a468406882f100b63914721807f094e1dbc23181491f8e2c8c2948fbf238a446c1ef8461006218fc151414981a2016c253807f02ca1e541d280850b7a05240e18181079e476c4aa83c5003600bc2f186ba9437016c79d842522fe3f0c0178fc723b606040a447a58a2e1e942fd8a1a8f4b1e948928369029d286e1728369044d00460088224848708fc07988c90485285603080f1019d28361b3836f117a3ec2503c43708763f142e38fc682f306040bc49f185ba0b847de8eb11f7527562e385b293230f9c8cb498580ca3914721804100da3edc01a81e3007a00cc1f38fbe92ef0f4c4f745d586de3ee212cc3d3038507b60f18fb703da46220f7cfbb1f6e3ef416782a704b107b67218e45006207bc0f6897703d607dc07780f301e23ef416785d484b3096458e45d583d63eec1538fc71f8a3ed42de80311c8a390c88d85350baa096458d49778a4a446a4b5c7b111f5253e21b842b1e821ec47df4943886e3d0247dc42f1f7d23b603e92a691cb06bc0d68fc91f62171c29685b291b703840d7829e91a7018407988cf82421cea465c4af09523f0c7e280870b1922ee2448fbe853f1a742fd824d05ba0c1403e807b001a3eec7d988c7044a0e9417882a50f520a7c3f0863f0d050c1616e805d10c22c5418281d903be20941528fbb0d0645e43f9863f07421e2a45ac0670d3a17ec12682dd23423eec0ef897f118e1ea415387e11f6e1a0c31f8ac309123efc22488631e8122c62278f4082bf057c7d848a584ae3eda44ac30907a63ed2446c15b02aa14b400d8fc7086610ec7e28885a1fa3d02419c4a9096e3f147e5873b24da132c72648238186090e1218fb69003048434d869d1f8a3ef417588588f7718041ee84b7083d1c6e38d854a8ac315847cf8437218d158621584311f55157e567855f0ac11ede89791650df7014c09f44d98e661bec26c40698cd60c6c03447b3a04240a415390308a4b14bc29286e68a6b14d429c91708f5f1ebc11d41bd81b606f23d7d2cd04f114fe29f86e68f231834213478f944e27541c28a068ed74b946fd473d86360c7c379873c86430c6c19080768ec30f94208473d8dee11d239cc68512851c5e12e82651efd15f6371865325b1137626e8ec70af91ba608b81788cff03c496445fd89ca17022fbc32504f1146e09c8a8089f717dc28d84fa8307021c0428b5c81af060c06b4121824218cc45245f78102021470a451b803200a428d821c82531c8404380830251104e04080830342104a2f8c6ed161917be36c86e30c21177e0f2922e856b0ad4142867f0f651776119827689f7020404290608243048445b42b181960ac41e54439887a46e2209cfd511090ac606582b08243032c9478120855b17fc7d4412382460ab47a382a71e990ab615482ad1f050fee36c91c287b7031470d43559f6e17c47df42b187920d043ee42238196021c0429236843313942b2854683cb02140418f20824f1eec111885c82473d2c7c082b11f1d048604280830e321b6496c4105806200bc1a540ff84660c6c13840af82f21642034c20f05a100e605781230e5600e41ec889500d20e1431686b5142d01a605786f709bd00e637b803913be18cc0574039815e048c1ab803900d203fc70e863304d603c43b586c90da21bdc159889506ea0c4490040ff8ed61b2436886f70186099c31982b312ee2252034c38706ae047437a86f711ca04944c281a911761c5c70e4039815e0e1c091811d0dea1bdc01c812111ca086409282c70352261201cc03900d202bc1c3838506f60d5c09181051d523b4c76888db01b64b4c74980ff0eb2278c29687951daa16ec0d781c2824302bc37a86f70f2201a4057837b06ae048c08e81a30242099c3d7836f0f390486034843904e902be091811d0de61bd437b89e7146e298c45a88b106aa0d5c1a88801024e04840d480890ec20bec3c78e8309f6036c2098ed1058e2734057821903b2078c0f2823f05763b9477a806d0f6e1d4c416873907f60f6a27dc2fb023a1bdc37989e7100206a404486f5146e04840938a630dd2387416389cd015e08640ec81e303ca08fc15d8e231c4e1edc170882d09f60f6c1fd85ef0e7a17f441943db85c21bcc53183db0be617dc39e441382461bdc37989e706aa0d5c3b0878f082609944da441381c6110c37b86f313ce1bd451b8127047e01b43a982fb023a20040d48089024222c445a8a6307b61ce42ef8823139a44f4163840b1d990f6e17d81a901121bcc53186f507b6177441189cd227a0b1c04e84131d99208e15d8cd50be51e3e75d8ea90186113c70c476182461bdc37989e70dea28dc0938a45020a0f6423a891b104608fc1b3888d11961e3c03687530eea1d844678ebf1d76) (ReplayFast.packedGroup 6 0xa3c0b184648613208c34a86991c8639140888113022a1fcc3288fc30d22009c01080cf01a23ecc04180fd06e6182c1e683cb07220f3c8a48fbd06121f044fe885d1f9214f423048239c8639140888113022a1fcc3288fc30bea180c3f08fc08ca3194432a860b0dcd1fce0138021019e0454089802f1c8a390c39886930bea180c7e087e11f8611c426588c88fc31a440138021019e034402f8fb902223ecc04180fd095e1e0c7e487a5035628ca3d2c07b0cf20d9c446478380ba01ec0d9867902ca0d9c3c283cd07222172232c63f0bc611940bf83e11f811a46013805f0a7e3ee2305c37325b1173e21d8fc68b5309347de824f10463d0229fc24d04a63ef450a8f4086ab391472183551f9212d42588fc11f8605fc3d2853e86ab391472183551f8212a47e285a9095e3f0a2d4c6950996133493686e70a7a16ca1aac53b02fd0b8e010802701a2033a170c0c31e8109ae0898111005e12e425b8fc91f8244d488d405f86de017a121c94f1f69017e08a8113005a3914721823d00be3f040f7c6070c1e1b9a02fc115022600b411e823502223ecc0418e431c8a0b944aa8fcb096e017c20b823f00f606140f78fb51f7a06ac1e980e1162a1d2c45a4083804e0b6401080cf01063f0421a81279f8a03cc4aa40b384d62552041c12705c2391472180831f86090c0598fca848700bc016864d0c1a19441a283548167009c16c8021019e0b8401682df1f7a02cc11a8323055d02ce0418fc3024e0b8c7dd8657005e391472183450fc1020e09382e1017a02cc16c80fd005a114c2d48367068a0dbc1218fb101063f2c17182df1f763ef43f991d10cce3edc730823704ba08fc7a0803b10ee2e92041cfb1005e18340bf84f10106046a1aac5cf02fd090e1aa82431e8118161d28fb284870b84017802704863f2c306842486ab16a4170836f068a00bc013844f1f8a0d547dd83a5023613c488d45a985c20b64013802d046a19347e582df1f7a216413582c191623f12093c2e105b200b40938fcb05be3ef4160823504d63d044b580e28af73f2442e8fc285830b840938fcb05c63eec4ae83a51f6600bc013802100362a1c1c880fd06ce0dbc7d8811b09ea0b047e092e322623f247e1885d0f0647cc45e42c1805e009c010801b05c2049c7e582e31f76257454383a506de046c27a82c10f323f0a160c02f004e008400d82e1024e3f2c1718fbb12ba2a1c1d2836f023600b486f82df1f7a208416082d908a6024c2508fc5085644e47df431d886a3f02093c2e105b20084013802d019e049c1518fbb05b63ef450a8f4105161a441938236824f009c16c802105c200bc00d8e451c862a1c093869705cb18143054127805e0e4417082d901fa045427a811909e23ec43cc8fb31f861a5c2fa860d1f82049c2da8fc885c30b640108027005a3ee417282dd05c23f2c7de8fbb063a0a743218692863b3ee41708fbb063a0e9401780270042006c54382e51f9600b47228e430ca615ec7e4846109e22ca429e811a88c3118427a85b48af73ee41708fbb05ca3f2c32a8fc30c7e0c741d28fb307220b747de802700421f9c7da89f11f8a030405e80fd005e16ec2bd885d0f0e118c41384650b520f8428b911b1f810c767dc82dd1f7a009c16c8021019e0b847dd802d0fe60c7475e48c9886a3f121aac35505c23ee23d2c65123b9175602d805d0baa3ec2347c4ad096e12cc7e28fc11f86021c42c4179835a03f4001919b02f21a3a3bdc44d1f8d155e1768121142907be1358614829305241f18fbf0ef605240798a3882930184212911b0a523f1c0a48fb90242112c7e280f312e207ba121c2d905be234a0f7c12100c203cc8c188c90aae3b7c0f741498f4a090c7e281851f6a0484123814905b20b74469ca151f79052621285f52236145c29d8fb1035a037c47689071f7605247d947a5830a3ed488d853b1f6206b428b84250bea0304123836911b9091e123824d1f6e030c7de4243a23614ec12188d31f95090e0c28fb51f6206b412187a481c7113c7e240df81be038c53b46a98d52135a53cd1e70545037607080dd14ef3ed40c28f40916b0b7c45a4a759f7e44047e04a71884e3f02535c4511f8d29961308fbc94af09947a04a4f896e12e42598fc10eaf3f243ab8fc2916b1a7418447e18b9e446a006c0670242033c8d082d905ea0bac7dd8fb91f7a077c006822501ba1ea43f0844f16da3f1432088b51f8529365bb8f4092d7048416c88591f8209744aac43d1e810d5616d8a751f790976078826b16ee012c02483551f6e09ac12e89ac90df096c7db479b81ea4802103c4371f8106164aa818483df0d540f7418581de3ee496a823f149a3f1c3d8896b1f82061488788631f76007c01a8fb706aa077c21285f512fe1e843cd8207054e21bc7de4a4d8f6211147df4a39803e44324bbc94f1f89255603080ef02420bd4067492d88823efa46ecb61029d21be3d88fbf07ae3a3c3bdc4411f8919f679d8fc2830b03bc496400d824217ec39d8fca8017002c006877a81733f2c06484ad096e12e42598fc51f823f247e184210a523f1c05c85e3030a21bc2d584d6817314a48988ef10b561f1c33e80b91bea156c6d6477d889a3d0220cc1ad06de3ec2145c60d0b0907060aa8fb0829b0b6c153841911ba0a2a041c2f51c8a390c016811701061b9c2e7870d0479)) (q (ReplayFast.packedGroup 6 0x230a08cc1111f82020c300824d044d045e0598fb902223f0402f8fb100b6020c17682e71f963eec300807d234e49ca059c2f50296003c7e482e300263ecc0888fc100be3ec402d808301fa00bc0108027005a3f148d78fb5019e06b40798f410166145c28c8fc70b8e16b42bb85871f8601fc1f082550442397401e803b08be3efc7db8479048102ce0078fc900263ecc0888fc100be3ec404180fd233201fc2188fc31f7e161c87d400f82223f0401681271f720bd40078367046a045c06e80b31f79045e0098fb3001e0d9c7338fbb00fa05b2007c1271f720bd402f8fb1036a04447e0851d00263ecc08c8117010603f40168e451c8614843bf87ed05c606e403e807f001e3eec7e1841f074a17d44ae823d0cae05be1b886e6824f0c240938fbd02223f040b78fcb0c020bac02f8fb1036a147404180fd05c6002c0dc416f824e3ef4176816f0237004c7d9802f005a01f403f8fbb02363f0a0b7c1271f7a0bb4171816d80be3ec40da81111f82147404180fd2331049e02f8fb1036a04447e0851d010603f406e816d1f964664016807d00fe3eec7e181270caa05a20b6c0dd00be3ec40da81111f8214740418601049a01d2093c0130c09046e32a82a302ee1e6203ac7eb1376107a009c1111f82017c7d8805b010601ec0d881271f7205b47de835501ba17d408d8fc90a3a12d43b787ed083e004c1ee88611f7e08fc12580751e81046e013816d00420d54093805f02ba22e40888fc1023612bc7e188330c2d046e013816d1f7a0b0401080dd00be3ec40d8807b02ba016c04180fd005e006c12a89fd03be0d9c1e68391150e05bc08d857704a5077e0b68fbd01ba077a0b6c16d1f96049c7dc805f1f6206c4041802705da0b8c50a80731e810d5602f8fb1024e3ee41b48fbd0582049c7dc81111f82017c7d88021004e0d5425488cb019e46dc7a0884d1f690d567de80dd02da3f2c02f8fb1036201ec0888fc1010603f401080270372145c28e85191f923f1c39d895f24fe2754182c6630d690b060d9816d824e3ee402f8fb1036201ec0888fc10106180425b82c106aa3ef40b683051e810d5617582c185c6017c7d881271f720da40888fc1096e077a129c4f10b69077e02f8fb1036201ec04180fd167d049e0a582f502223f040108027024d052e088831c824f049c067411180be3ec402d814b1c8639140ef82531f720d547d981b1010601ec1b98b15104a09544fe860d1f960b04118860f0c0e17d4088836701fa00bc00d8021004e00b440083cd07222a1c59481ef09ea1a0c31f91310b6a15ea1b9c2c103be094c7dc823105c50d5608b811903dd0c2602f83691f610b06088805f1f620b040a8430585d60bc47de8fbb01ba092c47642c182220d9c016816a84a7017c7d883690221052e0a58f4103be00bc010802704a6033c8d082f90172446a129c0f302923f142558fc88297052c0888367004e00b416080c904c6094c7de8edf1f710b0611f823504a63ee20a5c0b5017e077c2fa805f1f62020c07e802f2236145c0a5912512123ee414fc60d051f3f2c5278a6a84d700840138e1283bf00bc212415186d23ee2088c01b03be3f1444281111f7a00bc88d84f10a2e109402f8fb101fa29ac2948fc9036a054489280dd0bea017c7d880831c8a390c0b38fb903de183408b8fcb1f6612e448341df805e446c0ef8fc90a523f1c0a4877c83bf037c01784250bea446c278851700be3ec404180fd1c8a390c0da84ab037201ec0058fb31f72045c0f7411185d6009c42c8a150581017e02f811103670be47e5411180be04440b1c2eb1f79044602f8111022b0bd47dc411180be032400d8111022708fc1258a4c82230374089805f02223ecc03d8083005e04547e484b902c63d040b68fc11a0a037447681ab85e23eea0b6c0dd0c024a147db843502cb05b47e24163822601740888fb300f6020c8fb87e9162a2e840b18fc10c024a0433c801306ce107c28b815a82c733e42988a6a822b00bc08a84b716723f0208ac11301ba0a7a089c05f019204447d981150042009c05f81b303563f247da873b030a1f9c17a8fcb1e823ef47dc824b001a3f0421b843b0862281c7e28fc71f7e1344296848907bd017e0888fb3005e077c7e0805f03662ce47e4405f804e008406781131f6a46dc0b18fcb0f363ef434f84ad0d22034402f8fb902223ecc03d81650609044e0b18fcb04d6044a0b2c1df1f8200bc682411382223ecc0d581df1f8200bc682805f1f7201740888fb300f6020c0138021019e034458a882502ca1e140ef8fc102263f0c0b18fcb0d2203f4017867906ce0f341c8816f0aee1e6431f88010d05077e0b18fcb0d22009c01080cf01a2017c7dc805d02223ecc03d808301fa180425b8a1b1f6a06ac0b287a50cf21fac43087851f920d9c009841f0b3e38a40b7411382c63f2c25980270042033c068805f1f7201740888fb300f6044c04180fd03be3f041478153226a0f347e4839103661fc442e428f83be3f040b18fcb0966114c34880270042033c068805f1f7204447d98115010603f4017817f0bea1e0c1ef8fc883bf058c7e5805f1f7218043f041638d22009c01080cf01a2017c7dc805d02223ecc03d81150226020c0178e451c861fcc31f86511f86208c18483550dce194c2be8fbb06ce054c0ef88c30f4232545858e5d23ee) (q (ReplayFast.packedGroup 6 0x1605c8fbd0b5200347d8800701a2002c7a0805923ee3bac27b8c95000a145c112841d0bea29c205bc00d1f62001c068800b1e8201f403d80b71f763ecc7f48a8a817300347d8800701a2002c7a080f51f6a06b4039409383c6001c06380c500163d04007803307c6161203fc00b1e8200f400380d1001601b47a04075974a1174020405f83c62642006c007001a03e47e280df00163d042268fc70a62081a006c0df001a3f042988fc71f7a03f47dc82dd00163d04125800701a211347e2805f01261e542fa890880bf037c0068fc10a763f242988fc71f7a001c07b8fb5035e16e4071400d80163d047de80fd1f72037c28b800d1f9214b42e7400d85ba002c7a0824b000e12d400681af1465003600380d100e9001e02f8fcb000e3f0405c807f02223ee40058f410496003205cc0071f82017c05c8fcb096619f205cc0071f82019c02f8fcb09663f0c8fa91a101721ee202fc0071f82019c4674007801e001c05f805e800f003c00383670382001c0888150800f04447dc80e51f8a17fc0058f4100fe092c16e82271e3e1d4c3d487ed022a037421d8fc7001e01b400388e5083e3ed428b81571f6206d48f18fc8822b003c02fc05f1c16045c25784b51f8604547e4411780fe04447dc82dd00163d0412580dd00eb17fc03a411581ca3f140058f410862281c45d84d080bf01fc0888fb90016017a089c0c11f91044617a80650242033a03fc07f1f7903c687484d281cb002c4a1407f80fe002c7a080670b0901fe090847680bb45c411b400b80ba3f04005807f01e23f1203fc31d00bb017407280f31f8a0444212405d80fe3f2c2ab8fbd01ca03cc7e2812100c2003c2fa860d1f720b74126805d0f86325411281d903b63edc024803302230f8c496405d80fe3f2c2ab8fbd0c1a3ee412682dd01ca03cc7e286a100b9039603f8fcb0242018439d407f81ca3f1403f81111f8103c68c188fa81cb0c7403fc07f14ca01fc09080f11dbe091c7dc407f824201fc7dc80e51f7a03c476f40e5801601fc7dc81ed0d3a0bec338800b024206147da82f50b1a08d47e286b30832175425688e107a6039203fc1491f9212e409081851f6a236c7de82eb1429002e090800b1f7a28540b1800b80163f14079886300fe3f2c090806100163f1407980cf1f6e045406e81db118e0a9c0d5407f824201840058fc501e6033c17d82f700fe09c2088c28d11f501fe0b2800b847e06147da800b1f720f4c0888fb1035a0c7435080dd030a3ed403f81c30f261e5c8f9874b13de0c2c45a8fbb054a3f2c0f587ef22f228347d9407f830a3ed42dd807e8223002c7dc80fd801e0dbc0aa400b801e002c7d884351f824a0c2258fc680bb03740c2889480170c740c28fb5035a0b7402e86a101ba08fc005844b1f8e486c25384ab0ead01fe0a48fc8801701fc7e1807b1f6601f47dd81851f6a06b416e87b91e76145c2fa800b06ce399a071c0dd04b1037e0078156818345fc3bd40b39f763ef416d807d08320d9c06e800f06de0dc41b580b31f6246741e980c1130a222411988aa81830d9c3a987590eea1e540a781c30a2e16dc2cc85b31f9102d61198fbd07a6097c20c836701ba003c04280b306de0dc41b58fb1130a284c3a983bd0eea05e45d240b387a6097c20c81b706ce0374007836f06e20dac7d88ed90e961f541c680b31f76104c4c287530eb21dd43ca88bd037a4afc7d940b387a6037431289ee813f03e407140938876111c53a40839f76476c7d9405f82be3d0202dc05b08623f0202dc2e904ba04847a0885901c5004e7a080b5017e030402d812100260bb4049405b80ca0c62009cfbd1f6a3d0402d8fb905f23914721805f0b6616c400992d11f8612bc7e0860d0a5214d411e8fc71e4a4a3c2af40138b66145c17c80b5001e466c7d980130722214c1e6912506d60dc43ac825f1309017e7a08e710516257a02dc0b5017e03040394013817e16cc2d885170aee3b2c429400f804e008401781111f82004c7d9800f096e12d425784a91f963f247e18fc50b0e11bc96882f9013d003e0098fb300be3ec404180fd0042009c02d800f01663f2c08d80cf01be3f148db841b1f6a4aec7de40df801e02cc7e5811b05c6016c02f8fb1010603f40898fb5035a4662059c00f00263ecc0888fc10036008406f8fbd08363f14059823f086e0c0c7a041138222253c7e040b3801e00840098fb301be3ef420d8fc502223f040598fb90c020b8c02d805f1f62020c03a81ad0485037e0888fc101663ee4300800f05c6016c02f8fb101060084013824d00ea06b40898fb4801f016c0598fb902223f0400782f91f96180417582f11f7a3eec126843512fe3f143d487ed23c21eec7e190fb1f7d003e0d980131f66003c7e485871f8615dc02d80b31f7204447e086011d1a19040d5405b80b6037c06e8fc504d63ef202dc1111f82017c7d885191f8e145c0078fc900b606b48f18fb4822746bc4bb405b80be3ec40598fb906d2017c7d88517010603f4089805b1f96046c59f405b822602cc7dc80131f6604447e0805f1f62016c04180210c02045c8fb8679192a09341148fbd03b6106c7db8fc5086e0b8208bc00f1f92004c08b8fb28227003c7e480131f66044c08bc07f1f86161c2da4113822e3ef406480b31f72017c7d8805b0106006c8fb8c9502323f2c1798fbb0226) (ReplayFast.packedGroup 6 0x1334358441988463dd40d68f628827171c26743e1852a23321efc20f06c90f76042892487470e8c37442a9a1123f8c154908e87a70184023864e878b3c248b283c6873f300c607861d18110e662f4846d0cc10e4686a869d21750e361e38a8716850dce26386b5094203ac18e435f9d720d7a1b5c6e509d213ac2418e9e86ab1b643718612863b1284965849c820f0064083431993a22812185c633168d0c263458e6084130824108803281a7034c91343038b961394881850c860328dc4ce812513cd0bee26386b485c720341ad42e18a5a395487242df8db21b4436f86e514f105a637186d90dbe1b948f3895d02d2184a16ec6f51bf90b6e07b873a844f068411342c18dea17f215dc0f90d510ad6336893080ff1c3403f42a38f8a201214fc71f13d50a3e18f89a485171c344b642878cd61d42026c19f009909f6272827c84d71c7c01b426380c2241212fc66b0e9d09761a2863084b7198c2e140a18676028212cc01b11ad095e39087d8828b0a1c0a241fd86f607f212ac3431189094e3198af2849b0f8c1f68512849703a4731424780a6457a121c05107ca124420742418b0e1e6211ac6d725d901b60368561087610cc2168f9c80db01b411a8447087e3e8a11ad0c1089a3e6a036c06d218508a6335916e844f07ec022422586462122110c6ef2409081e03a840e83f719b493141f595c214320f6c4db16f501b603690ca80f301e4703867b1c1101e633a86771c09016603c805923b107ae1b785a283bf0eec04690ed057507763b986b48297142c0a541db8b9a21aa0ecc1051c7507062a3810902c106f619983ab06b506e60ba878a80bb0dd417a805c836b09bc0d9c2f5047906be0fa912e835715ac38e41a18cca498a0c3c55b080224320c2c00f0dc2267a0bcc59d16b905b61be89d282cf18d41c089f282cb16d40ba83cc82c7257c05a873082bf1a9c39641518aaa16548b3414f829e2a141d48a82829f0ecc1d68ab4829b019c32541198dde2d92089c11302322d320a5c05503f610420a4ce3b2235049e00e802d027d046e06481ce82330ff45a44117826a04bc40c411580aa33ba089c401169104464cb8a31024a2782087c10f126503f632387db073103ee19c88130ff103d633583f081db042c0bd404d81d2013405340e584a21c5a071d12b01be18cc3148df881bf44ac0b98e0081bb1b2436990e881a300c414c82a105e64b3a060c5eb001d02fe016801b043502f6333829505a902e63358211091902de27284e910f902d638f8f3e816719ac18f86b4813f1a1c06740938812144a041c9bd1c5901fe2f284210c2101f633682d680f70f943cc4075805e007c09e406d8ac2110c7d2405f9c9640b202dc0f909ad010619983b904020e7c1428999030e0d6a01ec171074e0b0c0d0403b82ba343201ac3f703ee472a009c31707b1004633382950cbd003e2358e1e801b085409d8362801703b405240078cda1312002c6730bc20ad2001c6651cc10006001800b1e8200147de80010b090016003800b013e3d02001c00b14ad000600082db1f760b7c7e582dd1f7202f400380d1018a002c7a0800f1c8a390c30687ef06d60dc462a8517130a16f43a94001801a3ec400380d100163d0400080bf000a000c02d91b6800b017c7de800b1e82092c0028fb880070004005805f000e03ec0098fc31f6a00ec7e0800d1f623d0401a8fb900061d4c3ba8f1f0f723cec28b85f50022214a009c00d1f62002c25984b10025000e7da80351f7200347d8800b1e82017c0038fbd000200ec7e080d100da01fc0018fbf22022e8c2fa851702ce4494429403580163d0401e800100763f0401a8fb703c61934147403580163d0402f8fbd007a001c06880c900821d4c3d58075006a3eea03ac75b0e96017c7de803d000200ec7e0800701a21fbc7e588b5079e0aba002c05f1f7a00040058f41000a229202fc001017e00347d8800701a2002c7a080f91f8a016e02d8318807b000405f800d1f62001c06880c9018a002c7a08367007a3ee429f8a8a807b0d9c01d8fc1017e00347d8800701a2002c7a0803d1f6e016c7e291b701f23ed47de8257008201d4059875323361dd40a7851700be1e447e5405f80763f0425c83c51f91016e01d8fc100163d0425584ad1f923f2c30680c0807b00ec7e0800700163d04002803d04ce08cc02d8fb5236e12ac089405b80163d0405a80b2807b001c064803b1f82078c0058f41053e08da01dc00d1f62001c00584a9096e12d47e291b700273f2c0098fc8800b078c00380c900163d0411f8237000a098c7de4005800e032407c868f1f8a3f2c254860d1f81000600380c7018a002c7a0800f1c8a390c0008fb9000a00ec1b5837104be096c7de8fb700be016c7df403b847e002c7a0918d10dd001606e8004806b07740a6400580023ee4002800701a2002c7a080591dd600d401e803b1f7e024c7db40059c8a390c03e807b1f763ecc0f583a522f239ac4ae40018b5200347d8800701a2002c7a080591c8202e47de80b7079e00043a987590eb6020c3ca874b1f6a0c040d681bd0fca0eec03d901c800316a400380d100163d0403680dd00020012041cf1f0eea00347d8800700163d0400781c70d962cec04140b78b5202dc00280dd800e00347d881ad1f6a46dc0da8fc900163d042218fbf129e11347e08b231f8d))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc16946799d2a0b6e090891905b602ca32bc4cb019d180e8a3810c87130e2451845538e4612ca1c4c553147d053e0a78389075e0eec5ce45d18062007c10d425984b218cc3148a5c8ac713942a5430b89ce158a12cc63f0616195c12c86031d0e19f42e8863f0e1e0c2c12c86030cf219f609089190a8e3a52301c63f0616195c12c80b31d0e19f42e8c5d10e1e048437b83391c5a020c05f89bf0af60dd4309884f078215a430180cf0962160c151467d84b218fc185870f016619e62e88673867238b44df864c8caf09648b285d18c6617444ef447fa26e011423f4655808e144a328c6510d65194e1e180ce8ca32594172864f8e561ad2326c3750672055c084836086e719a41b945038242140c067875d0d6518d609d86348c971b842f2822d081e14321c4c3b5029d0c2e12c830b07121b32321c6690e49173e011916484fb09f4321422d845a143a185c63d061507760908669098e07742e7464784fa1594321c40f1c6515a63708537109d096631f86430ad208cc12c4643864a04ac2ee8641872a3b0212cc2590c3e462c0ca463f8c6618e45304635826600ca12cc7bf04263adc37b83410e460484387823306ea0964033857b1c76213a318c25d1a010b8e26d812505c613fa2e0c4831c59064e263807d000e064c4bd41179e120cec897820b042623bc37b8723021e17042bc81170bc604cc30545c1821e1702277c4ef0af118b60e6861986460f62305c33b225e084c89b8f090c0b042c09f4601895e01822ffc09d081d130626092588bfb1c846fe45f5864a3bec359866910d517be3428efa8bd7463c0e842fb8cd20bea0fac4e503e917562b28e3283eb48c42b281f48b9f131c2eb45cba40e23f22e1c28514f515fe18b89b1127906ee0e5922d0afd017e0dd808d00bd16f61949154896b08a425a45bb80ae12ba25ac6f5096916162c291368b730c8c18880ce8b5b13942bc44ab8a2612ac27584e9042a083401945a980a20b2a2ced17b034d16664fb840e8b2b09d470682708b1b09d433f8270816f1b8405b458984e2285413a4363824e0d8a2c2c17b01da02fc78843dd81d602aa00bc01707b910ee00b843a8847005c211442d802e10b2123c017048d0dae00b836a8413005c104438d802e0e3216dc01705b515fe00b912683bb005c0ee457d802e355a0bcc01702f1043e00b810e8af7005c40c4579802e207208bc017022d03ee00b80fa813f005c04f4561802e47d22adc0171321155e00b87628aa3005c35d417d802e05f22a3c0170eed14fe00b89028a7b005c488453b802e15fa0f0c01703c114d600b85508907005c241452d802e2a1a290c0171251147600b91a08a33005c3f34517802e190a28ac0171cc9140e00b8e708973005c39d44b7802e384a258c0172291033e00b80ce8067005c01944af802e437a218d2a3016a00520fdc1fb034201c216ac6f7016903f614280fc84e719b453e421f8cda028c16a421d841e0c5c1b28279230e0f620e7c6f50169050e00b899f02ee11ac33183a502f2197439d84cb012b025425040cd8dca0362007c00f074a267a007c66508d6003c32e85e312bd031e00b8423127200ca058c89912a2026600b859c80cf005c04c4065802e23a476d82930845018e0cc81ce80c3101c2864023802e04d42c440218212055a00bc061002e008c010929706ca06bc3df856b240e10c2010c021018e0182011c0610046005c8978faf0b26018c0d783650ada04e41d192e100c224dc7d7402380c2248c38c4017802e226c030924304e630f200bc0170a2e018428a856b1275005e28e801700431c64030401780c2008c94b8517019a008400b86d90e0e0d8409f81cb097212c425b80648047145c03080b100ce008c063c70b251612bc03087070a31019e03080cd2376005c53e81cb11fa210494682ca8047018494f9157002e00840a186f32376031c011888100ce140c10e84b101e2087a28ec06112823eba28cc8a71142187445745158e3a01821c3c2cb035101864598061019a0e1c19288af0c5a2282032c94b12410186032806104ee0e1a281c0c70b9a07421c3c387110d13163328eec896f228430e88a688630334010801711fa04fa033c06700c23d5c820903b08623d721c3c8b3047e12dc1c3888b1c5a245c26288b3115e189445344ab89560d8a27bc13909563a7a27ac1391d3e1b9428744c5a376005c011821d091a086a25cc0cd2376005c0118eed07b20b2410d406380ce018c95744b78702223a25ac0b5008912ce3348eec843b005c011821c89633b0406644af819a031c0328325032912b609c851289571b9428944a98272145203ec0a300f9129e09c874889231bbc5a940cd894e12440668917116618a445344a79116224c248838511651246066806300ca08d448f81970af1033606683ca891b19ac77641c9838e0722244c05516fd11fe27387d688fb11f431586371bf511f65b5862116dd11de02b8e3e88cb1b8c36c86df0dca185c5fe85ee88c30bc416f44478772111a22fc69b0d4242f222ec0ef07b10246048863325ce18f45b4444d811a0002223c503024a0b8a134c26911b110fe0f283c888771c442a386190dba1b9421644358dda1bbc6d344338806495a216c47f08f9108e27a84f30065107e20f8cdb166a0e2464d441f883e2dac1be8d4e883f0e041bf8b468837) (ReplayFast.packedGroup 6 0x4544230802f02fe102c2db871d0e2a099c1448159047e0f3c1a6841301aa112421e81c308ae41d2397c0bf04ce0c94947841901c517ee94791510ee902fe05f82d501ad02fe04880bf12e515262fd8426889f3e849628fa6817f02fc048440d8a92196c32e8087013102fe06b87190db20d84029813f053e02fa072c71f0dee39aa06bc40d01ae03942278ec10c83461c1b2444f8f36039606b840d0bee035c07243a1a18e113c7cf43558c6e01a453140e5866a38b40b5897301ca01a44da42db851e0e8489740d7881a035c32088d881af035c16d87d3081a0d54192860b04ee0bd439786b30f224272397c0f7019e0f34013838886ab0b6c3e9835506c60cf410d801f223642721aac2db0fa61c740a287a3081a1bdc39786690d4a0d8c20586e50db20ce43a083550eb11cbe16d87d30e3a1cba3e9c40d0ae21c648a8928f0db21a441b142db81ae0b6c206472f828a1cba3acc4270d8d035e3ac83d906c20a241d186d90e3215c40a280d700d226723acc40d1d820d7474a836288e7131c355872d0e4211cc94845fb8f72446c30492911c750ab62fd82ac836b44bc19e81b481a7034c1b4905720b5093e1278f8a8717014c56a424fa13e110c85140d3849e24041c587d30eb2034c7f584431fe11f660bf84388d7f1afc208440d80d210323ebc6d90dc6011c08647d587c642723e8c02f003e04fa3e7c0c903a11f0e8c784d68ebb1a4c1aa464d872a4872206c40d148105660ac83390ee5106619c870f0c99103620c879b22a24a3c38e87190db244bc1b08053187a04fc017810b02fe1f0c3ae840d08711f0e2e683d9057a46f23ddc18d0f2717341ec4775836609da20cd151187a18b4947871d0e32087436c860b225e0d841098863027e00bc208817f08720e3e2e691bc83870e3c3e887d30f261d6406981c3087a3f5a0e1c0db038503563ea879308320e3c3e787750f761f0c06a81c28fab1f441c7405580aa015c1b247c39e863d2459d8f448f8317ac1ec47bb9eca3de459d8f748f6f19bc45f849e8f57218c886813b06c91d563aa861901491ea6285875b880e1d6a2aaca5b0aaa29123d2c4cf241a1e86275850d0a1e101c09984c500cd1e6e74388d906c9141e37b85068f2f13ac16f872306761efc7849137041604cc07686fb14fa19bc3cac4670b66162a283c1e506763c242a085068bcb17ac8de42379c5a0ce438583c1046e19322a0c6e30bca15023c6c62f14c51e163138a5c8f070a145eb477f897a36023bec05b0ef724ac1ec4777893e19ba3b9d12f06c2014c884476f8c0e0dd2162cf090f7e0cec0768585058a0e9a3b1c5b31d49141e28386e68bcf179c1b2475d8e321b6406e83628ab3156444e42e789ce0afc1f28590843f01f410f82e714f113263aa80a50992175a3adc4c506c10afe27382be8eaf15d40b047538db21ba62ba867c80ef01dc7418e87192d11de73d813908ee129a301c603027d16f6174823c898b1b9437444b58cd216f223ec72309690196924806484a7094c23e41698da205a2230c71f098910d6375843487430e8423046a989d21e32328c8df0a7903ee37b80fa87130ce43db403d869200f21b5c38914d102a609c851b06d621ec05445e780aa383a0acc98311e205621efc8ef062e23cc10786f70d52179a16fc3df027623bc18b82df12ba19423a8c6351de11d3e3a78bab075a338a3a7c3b307522e7a3a5c98b077626e239dc3b3076a261a16fc8f3041e09bc741910d249a032416f469b88e20c2a328c20f0d364932006c6f7001a31622f3c27902d23964926436b86d61e3434140ef83a203bc07b865104ed15062f385408e57079419d8f0902660e1221fc0cb087d1c9619c870f04660dd437b81531052120a08bc1e5022d1c5e28d8683080e129a37dc63509060d9208ac33b0dee33bc08a82131e211ba619e8635012614ea365c54d0bae2512275c6e509d613a4033445f862e09e21c8c45f07210ae60e582b910e91b262c98b328d5319b435440a9839623f43418317064600bc00f866f01523bb48be81a48d77013c163c2c7227d1aa637b820f062e23bc479816905a11a9e6bc8b0524b23002350c6e50db249f41aa40b9813a02e2232c6d108c91a7e3d782768d3b058c35945858f7e0cec2c24691864a09e413b82f525991a0e31482130416008a33ec6e5067e0582314d12f06ca04d429d40238a76008c1b04363a25e0d8405f86fa866b0cf41b140fd866a03f2242caff090901a6314863300d229722d5c5ab03e918f633e82d08b5b0c2c792437f93f20dfc50b406980d218fa1c2c6f50b5901a60348384887310e44568f9b08823e8a2fac9a306f626822a3c53b0a8318d41b04385870a18cc2a0447f864a1a3a1c2c68502420e1434183251d82073434580ce870b0e1412c81210d060c9476085f509721a2c2a380ef079a09e413b833b08fe194220fc14100010b8e1dc82e2870b18fc34e80698c6619e412c871500d2107c348406984b218f464d838500d2305a34ec6330a821a1412c86831d820c9434583cd0142182a34dce8304f1107e20f80698dee083c477806902d244ba348c37b122518f612c863d1669150612c89f306fe1502347c3cd0d17032411881948d0b096440a468384b2059e0b386cc846f078c11b467f85da09da086c10d027d013e0278053035112de25b85d68cfb)) (q (ReplayFast.packedGroup 6 0x13413a8003017e009489786e50a1a38b42ef80fb07b207342e680ef09721aca07dc003017e009489786e50a1a1b7c3df8e2d0dee0e3c077831502be1a8407d40ef817e0094001912f0dca0ab4286404d804a1efc71682f50799009600180bf006e009407785df009a084c192862d09d602941518277014f0c9410586f703660bd423f833b03c206cc17286b2809b00dc0128003017e029c02680570e8e38fc2648114814f03bc8c68003014e143436b86e109d2455c49f8252814f009405f803701de1bdc8c680a702b3174488d843881df009400180bf006e1bdc8b280830672032c0778509022a1d1c207832507d20a8c373837104ed045633483f10fe903be01b800306721bdc077850d22c61b5c36e8673022a13aa077c025017e03bc76081690b9a03ee213843881df02fc01280370dee26fc2e8841902fe10e4053c4730f25009601b81590bbe000c05f80fb00ae03bc0fc862d0f42029c3378eed0e86009415183d70ecd07e60d5809082b3000c07d803701de458c0ac80e302d308cc20c4159800600dc07d80ef22c602420a4ceed092a4272077c50b22ca0d842ef86df0f5203ba07dc00301f614340a485df09d6143436b91570121052628686d722ae1b8436e874906ba04ec37b863103c612bc08ac1490d8e156445b40fb800602fc2b580691481032e1448b24817f000c37b80bf1c5a44bc3df83650dbe0cf4917813b0a8e03ec16e80cb0a160f8c84e8e1702b103ee00180bf225e0cf41b2813b006e38b43df922f0a8e1b7c065840701df19bc77640cb817e032c001912f0dca1432065c0bf0195035e3db8b24817f000c08a81690ae6034c3d182dd017e3b0419287cf10d6074406284eb0d66143c34b835d01dd02fe08a800302d215cc06987a305ba00dc3a3800302d215cc01b80bf01f6035a0b4c11522a205a4947869082d3045401b800302d2455c36986d90ba209fc1b0813b081e3cda0b4c115006e000c37b87190da61b6413f83610a161cb42e8816922a21f620b4c6ab02b321ac1ec4115822a038c38e8115006e000c37b857302b2084c10581690e324a3c36b86d30db21b542ef83610a8e1cb4337850b03f203dc3db41f9884e122c1fa41698ae60f64947800303a203142b987970bd505660018573006e1df408a804d0e321b641b0813b043600c43ec4115806e000c15d87c701a60454109820b0f4a05640b485dd0bbe1f542a34169800600dc15d87c701a604540ac85dd0bbe13ac28641598f461bdc13384190bbe1e840fc41158576056207dc13b0a1a1b5c37084e905fe24fa026c0570a1638fa01bc00305be00dc026897304a50136001803706ca44bc19e86df05b61efc71682df24e205a407d83d9009a0b3a07dc30d11221d72065c9730ae500de00180cb006e0b7c0d5825281ef1ee421c40cb806e0854106800305be03dc07d80870f72151c1f280d7019619b4267843881ef0c7c3358e9503a203dc2ae40fb806e000c16f80fb01ae000c16f857301960f6494785b30bd63a9416240cb8ae6214406540fb80060b7c01b82c923f24a4406580d78e3a094a065ca7d0ae500de0018037010e032c06b80f5063e19ac74a85c5039a12e435840d7842a0834043854707ca12bc286856b05be0242065c0370006035c18f80ca81af000c1068215010e151c1f284af0a1a04541ec87290531032e18680870a821ee434986110c2a1c3c60240378cf2035c10a820d00060b7c065823f0e5219b40838a0f081e12bc07d83e3231a00dc30a42bba2a215ca125c4bd0986289211fc20d00061bdc39683d90dbe219c1b080810496101c31a40cb81ae0854106800305be1bdc11f87290cda0f6414c874906ba0aec286864b0dae12bc0a480cb0d26184215dc003055b15ac0484299842a083437b81d1018a150425584af06ba143437387070ae508fe06b820d00061bdc11f872d07b2498c36e88670b06419c286863d0b9a127211fc0d7041a000c08a82df02b31f1c0484115800615cc1ec87070f9e145416988670a0e419a06bc00305be0c7c8a8809081a719142aa40bf8e8a1442001c6f701ae1c7c00180bf225e1f5c1b240bf8c9a000e06b82d5000602fc13c80bf01ae084c105820f022a034a06ac0d5099d0456205841107ca1994967802f0bd2197c179815881a7045421380d300da02fc10580030bf615c208ac003017e09e405f80d70426082c10781150bc6102c20883e50cca387c017830902b30a6409f8f08822b034c05f820f0416084c8a881450ae2035c001806d0f72045413b806d0c1a0e841c892e8822b178c3328e1f093e0c2414c87551e11034e05f80d701a6118406ac62d09a5034e3bd8003817e0c440018e2d066a179c1b28e0f003e446c069823d04e9034e8a88571017705143634003817e0c9406a80e307ae02fc06b80d50ae21cbc2ef8311062e0c8c1928159079e12dc11f857104ce178c0a282890416084c37b834d213a1ee4001840b049e02ec19d8f090a9204fc017876881770e8405d80d308823eaa001c5e30e3e000c70f849f0c1204548e8423f899e0aec2b0800281ab02fc10980d722a21c6438e8c3d0db211841b0840b027e00bc0bf80d50b9a10e206ac0bf22a2084c38c86d906c204fc017817f01ae118420580d50871070e1568f890bf23e3206ac0bf187a1c6436c8361042604fc08580d7064a) (q (ReplayFast.packedGroup 6 0x133c1b2850b087102ee10280b10aea157c05d4205840a3c243e04205835e081419e835d04de06cc0d7820506ba09bc1188050840b04cc09d85df000644bc1c2820b0ee906be04880b181624a6c00140b1800602c4192831f035e38b48b2833906c61c4437b84e5071507e62d185750a85078e386857b0c3506fe2058156835f02c40d1c3290bbe0c54067416b94c6053631b89b480ab01540a640b187b2000c37b87cf03a221ac06280b10aea05ac19c884b0a82015a0b5c3d90f9e0f341ec8003016215d443587cf0dee3c243df80530e56015a058c3d903a2031400186f702d638b48b2808306721c441de8e47033a44240a9836f09ca18ec12383ef01621ef20cec71106ea078c21d810f05dd05ae1ec87cf02d60f320b7c5a311e205520b5c3d910d6000c0b581170d2105ae3df833b0d6a19ac33183630e8e43642c2415f9cda157c3d141598faa1042091c12302af15d407741499456175a091c4e5095904563bc842f0ed9044e28588fe81f7149421c40f7a13a2c7c077c04f08a211142258f9c81cb1b1c45492aa817f26cc4da8625135d02ee267840b009d023e3fb84ef006501c60918071088610dc85a90a9040a4242038c1230e0a06fc10282a880af02d428f4037872a1902001c003006e19341b24003806e000c09a91871d0e186488640519c5a1efc1e640378006014404780bb0ada23f401b91651e12481a01bc057251e000c0288057011e02ec2b680bf06ba23f4175894d006e067415e83cc806f000c01b805100ae023c05d856d11fa253417581cb034a39f49389151079a01c43c28a60817f23f471680a88177146c3d484a6811f000c04780bb11fa072c1b286bb10e902ee02b928f000604d4028808f11fa0bac0e5803701760b1c0d283cd02ea1eec24040bb91fa02a63df9206811f000c028856d0272129c73d8aa106c2283c27c86df01aa3bb404781c7059a1d8c2ce408f82720d8436f8eed094e01541c383d880af014400186f70ae6072c91688fd0ae204e4253896703520154904872d0f520b2a028c71d00a202a402b8003011e02ec20883e30376034c3d181488177146c09c875a8153014402a800309ea05143d1808f08220f8c0a4408f80a2000c205810709f204e427a85bb0a1d014600181bb000612a40a2804f006e1df2027c3a1088211247d54037809e000c01b805100aa454405f856d0816104443d88fd04fe00c41f29291046e06ca028c0030ae215cc09c887500a202a420783e3011d02a628d87a8811f04e40e581a310f61bdc507808f0e8e45f4951408f827221d4028840f07d2459443d84f902d61bdc05a8e9f1e221b7c36c825f22de1cdc16586170d3900de0278003006e455c36986d904fe0d8409c840a806f013c001808f027213d401b850e811f013c0a2840b0f4612ca027c08f009e02a48a884268153000c2b88139049a446a027c08f0dee02d4001804f22a2129c2b6887b11fa0c5411b823b08e610e2027c6f7016a000c2b885730152146c09c84f70a26072c43a84ab0dae1b7437084e9009e1cdc16e8eed05fe0b2c49f869c811f19e404780bb01ca03bc0b4842681df26fc2e8841902fd039604780030e3a129c0a287a31dda19a433c86f7016a06ec02280e501de0c94347869081df0e848c6811304a2093a072c6690cf202d402280808177000c38e84a70175023e001871d094e05143d18eed0cd21bdc05a81bb1c5a44bc363808f074217dc1aa8112811f385c13c8669084e134435280c90d4102068c784d0806f1b742748057004b0b742074003800600943d5879b06461172012c6f7004a02d401b8003010201540478e2d225e0d9413c85df029a14ec2858323080e134c84e408f810200940478461020d023e01b80030102082c06a808f04ee01541fb80ef01ca00942a383e3080e03dc3ba868b079a3c24285909d0976290437586390c661a9a07bc02f0e3e1bdc19c83710ab5035602a808707ca151a047c03701ca000c04082670646023c2ef820b00aa151c1f1840701c60fec26983610a164272047c0370622099c0408055004a000c8b28419077a04cc8e8840d0cca041c04c86950cc1020601b80ef004a000c0408e2d225e0d9413c82750bbe1b9419e813b06220c8c2a3823d011e1ee40ab4081806e009438f80030dee084c10580fb04ee03543ba916506720204099808702b1020613b815f00560204062817f01ee04520afd16502660ce438f86f702b313ac04c816e81ab00dc07d82770416084c01280ef0006177434585df09d6151c04787b908d2035421c408f8bc61c7c37b83f503de183c3c8833b011e198207dc0370416084c0128003064603ec04387b90a8e055e234811589a610e207dc03706460c44133820b0426009400180fb0bbe033a07dd165083204cc0ab833906ea08d436a8223084e0fd42a340f78cca128a077c20f08bd039601b8025000625cc0d5871922a2253405f82130416133c36b86d52496151c07b842707e901361258a59097e287a01bc0250dee02d401b8973012100de01286f7016a0094026803708c21d1a05fc7190e3a1b642858360809b0244012800303562534267829f02b100de0728025800600dc0128e2d225e0d942ef86df067a04ec7768547009a101c33785f7004a38b41b280030bbe44bc026850b035e04ec19e854707c61194129404d804a) (ReplayFast.packedGroup 6 0x48b402dc62d019d009e001800d004e1b7c1b081392536013e2ba815e804f009c24680032536009c10e8090804718a410682150045009e2ef800d004e013c1ec81c709721abc94986b2809f00340278361026a04e40138003253615d43bd805582b203ba027c33f0db21b942ef800d0006013c94d875700aa1df4091404f867a0cec37186d9004e177c00684a708ee035402a8277009e2a8c0d9404f848a0f3417b8660804f068c2ef804f00de0034001802706c204d403886bf00b64a6c0914071801a0d8409a812f00061bdc34184ef2536038a013c5df00de0cfc36c802680df00342dc8476809f177c258800d225e1b641b2812f0bbe39ec013c0030e321b64372855f0aea1d5c02d8055009d003600180712486009c0068eb700dd0036013800d0dbe44bc1b080710006490c0be80cb0546049c0484027801a1b7c897800300e2490c013820f00df19e4048402780e2003436f912f06c2032c15180030da61c7c390806f2262009c006871f0e4244c436f912f06c2014c00180712486023c08986bf0229023e38f872122621b6c369809106221a4c30880e2804f168c10c400d80e2000c04791650106009c1ec800d014e1bdc6fe8711067201741c4877306c600bc27883750e3608cc212405d8aca17541f3827c801b1c4419c86f724e23adc00683890ee613c438d810d00b9003600685d4814f023c71680030e220ce403880a706ea490c4df823301c5029e0018e2d0e220ce437b81530ee613942ea911d0242156a013c3d7011e01c400186f7014e1c4419c8e2d07121dcc013837504ce14fc08340a78aca175405883930e59023e37b808f254601c405f83d90dee023c6fe810f014e1d7c0b780030ba21d1c2ea83630dca1b64371833b0e360f3421282f90ed1043e03880bf07b2029c3af816f0bbe000c1b2912f00a21b9436c86e3067e0be438d80550baa04fc00f87690849029e03880bf07b2073404785df0006055c1058213022e0d8408780a6822f000c03880bf02ae0f640e6808f0dca029e0538194817f0f5c047831f00e20c9400185df035e0d8c19d9206811f01c40019243029202fc0a480710006177c08b83d902de023c1b086e50db21b8c19f833d0e3606748c685d1084a073425c8190833b000c24184210ee9023e038811707b205bc2ef814900060d74029808f0dee086c1b181e909ca15940fa85ab06061b9c29c909c811f014c1ec816f0006082c08787750e1a023a08bc1171e12067208bc1490bbe01c4001835d022e0f5c1b181af8aca12da08bc0710006490c903811701c505260a480710006490c048419d87ae46f20a4c071000605240abc5df225e1b64372836507b206d42d1808f811e1c6a0a4c31100a102c62b2814880e301c43698719016201c40ab817d063e3a543e280e903a105f636f912f06c2032c15181130dbe44bc390871f0ba226fc3cc929082af024405880710dbe0d8489780531d6e1d5415181278e421b6c38f8267252244c442780e282271b7c1b0912f00a6083c3aa8325054502fe1078090816301c439185e480df1e041518c0500dd01c6001929b016219e403880b11d6e0242058c00300e21c4419c808322ca38b405886f7017e044c16e8575221233bc0ce802b084a0392089c0bf01c5041e19c836281af3b041198934817f01c419c80831c5a000c37b81bf05fe086c422856904a901c603884b3016101c62ef80bf00e2035c784836100aa1f0c0ab40d7817e01c406b805311aa1df40ab40d78f7e1f0c06b408f8dee09e4029835d0416023c303827681af44bc02a8156817f01c405f80b10cd224c400180d70b6207e206bc75306c102fe2ef80e3000601c406b8361225e014c09380be81af000c38686e8817f1c340878575038102ee34981e280e302c400184b300e202ec2ef80bf1e76041c06b836100aa4ad206bc003017e3cec25986f70276109420385d101ae394c04d80f0820f177c1b2912f027601543be80d7893a127c336866501ad02fe2108541098a0b0205dc0710162000c27286f70bbe1e843d4852f256e04cc05d80bf048e0d7471d40bfa25e0cf40d78774817710840be40718bbe02c425980710176041c11c811300b60cbc05f4113a13a1ea421c410780061efc897922f0db219f43d4877d087102ee259800309ca1bdc38680bb223a11941b082c10276150410d866d158d02ee232912e80e302c425985df0f421ea403880bb04161dd419184d7087102ee2ef87a10f5244bc19e81070ee901c605885df0f421ea495b813302761534259800309ca1bdc1a681170af205f42a0833d06ba0fd423483df00d20a8405d8071020f016c21c40718e1a1f0c1e781eb0ac6164c3aa83d900e206dc6018a9317f62e9c1d7890a8177177c13781e306221a4a058c00301761c4419c86f7022638ec21280030162133c05d8e2d22ca020c08981070e22043619c86f7021a1dcc3b7410786721c4437b8e3b09ca04cc1238425020e07bc422853101dd044e05d91650162133c08941bf9c5a000c09087248177000c94d80bb0162038a0d7c311035d044e21c8113213906be8978275067a08f205dc1af0bbe02c42678003017610840df817d8a820b0419f833d0df502ee05884cf0176102c21c40bb835e177c05d80030a820b0419f833d0df6007c1028c0502f908162ef80030a820b04386867d0162)))) (q (q (ReplayFast.packedGroup 6 0x314193811483470294075811480bb1c44501805c8343095c2f68e48833b10fc01441918c3e02920c6c09f0cb5060e8b2800c82fb099c357417b805610444714029813200a4019415782ae060a0bcc03308da05e20a4c1e502921a0a036c20b084601b4241416f9c5a00320acc2590019055e37088de8123199404841278dda0754528412389c216b208bcdff1af637ec4048ddc822b49fc20d40fb89ca01843a840d581aa03ec5dc41079e763a9421291cf084d03b6076878a81f7035408340e99d4a171c2be86b280f701ec18e84a101d2120207bc6b914d903962878ef10dae20c2065c1570245031626384a50ec20c72054cf3b084a00c408b407f94da1f8c534407185c214cc82a40698232047a00acd03050a300a006c003002a01c41e587bf06260324105800d0195013e6d6874f23da36a200ac01500e20cec3df820b009e01fc47987230dee02a403481b91482490c53e84270b6a19bc0fd868d147a292452f8a6114ba19d467340a980e20cec784804f000601fc1ce81e50d061bdc0a480a903420abc26984808153013c0388f09025e1efc10981e50132000c3418aa1002a031496780a90f7e102c19d820b0366084c391827705d623cc00186f70d3e0cb407c80fb01ed031608a8015809e03148a8807106762a8447980e500d2051400a8a6281cb013c03881e50d06000c03f833b1e120e743df821315421c8c8a880c50dee049c96780e507da07bc2b880f71182175a072c61504d215c420580e482af0eb41d98cec818b013c37b80710e46079419d87bf1e121a0c109812f09dd01fe02786f700e21c8c0f2833b15421efc784868311e6047402285e9024e052406286630cb2114c58986f900fe055c389871d0d5a153425d849310e228b426e8a4682af01c419d804f154207943418f090b4623cc02285e9024e03143318659029216c41f580af0a8501fe1f283eb00fe33c430a856f023709a407240c580e20cec47987bf0416000c062811a829305d4279846d0b2103160a4804f00e20cec55081570f8e2514479804503ca1a0c09392cf1e12047400182af1c7a13541c8837f0189055e0a48071009e2a842b64149824e01c419d804f0f7e082c47981e50d06000c03f811b83660abc71e8194822b046c0068114824f000c47a4123974e0ea45dc411f9b5a1e0c67a40d18dae1b541fa402981a200a208dc0c90d29045e2f48082822b1a5417b867e81ef03dc0c68276820f0ed454940ef81de041c6d341139c024ac46fd410f84f216f413a410d8c42472c702410787fa10046bd40ef87fe10046b240d799ee206c5f240d587760ecc56940c59b5e37dc8788dce81631b8411184ae809f000c054804e80a318fc520404f80e20cec78487bf0426000c06280710f7e082c00180b100e23c240f287bf0416013c0288213095e18d4030800301aa046c1e540d58bae0abc269405180e20cec78487bf0426000c02880c5827e042c5a1405180e21efc105800300a202c61e58313019501460388f090a16013c02885cd0b9202c421c405180e23c24285813303ca1efc1058635009e084c19d88f30e46000c37b82af014a03142e388f507962d0c028872d05e24af41cc8776818b01c419d8003055e3c2402781330e461bdc2e980c50e59032e13b868b0365031602891df1d4902c6784813303ca1efc10586350676000c1f58ea500a1029e38f845a809f000c21f80b1009e029c3058070814f000c0278069019601c419d87bf1e1244dc08e815d018a1c74053899d14b6286453186ed06bd031600183cb0f7e03243d58313041603143ba40cb809e000c038833b0f7e3c241e5820b042604cc31a80c9095e029402884d70196018406340cb8a16032c23380c68197127c063c66f07e103163918507017f1c1c3ff40b191e60cec03840af8ada4a6c2ba40558c5e1884533404f809e084c1058055000602bc017813f078902be29d803306c2042c1c640a9855e0032053c73b0e9501560e7805481231c7c8b7408f8dda0752041c66304b6196202ac04f0416084c2a3800300aa01c419d802f010616cc0634083805e0142038c003078d01be017806d88da02ba02ac003009e082c10985470bd212bc38f86f7078e0cec39586e70e12038a028c17b1685013e00187bf078d00de08f8220805311a470f40278b4616c42a54023880636ba006c863221a011c1b24003801a000c061803707b100360018365230e0f640018e3906c9000e00186f7001a009c01181cb245a23f41e080290e52163c07580ce80530f0447e922d1c5a1bdc39682c900b60142011c003004e00344b38023251e013a011c00d004e008c2468e2d00061c444b3833901061bdc677806f005200ac062821b0e32035c2ba8425096613440364023804e000c388800d12ce0ce404186f700aa33bc01180c501e24a3c0914023804e020c19c80030e2200344b386f700aa33bc038802280ab009c0068967010601bc94780c509ae15d402a406f804e020c19c80030e2200344b386f719de4594716808f07160bfc37083750a4e14dc8b1806e811f009c041833900061c4400689670dee33bc34180719c764a3c037c57501c9009e0068027039646fc0068003004e23f437b872d00de014416480a880a31bdc91688fd09620bac0dd832b01f203ac8d988750a4614ac1c5805080df003401388fd05d6) (q (ReplayFast.packedGroup 6 0x37cc6f18d7d1b9612f40a840d784662112050c71f01410346119828b0b2a14d4068820881ab163413a86550b2903460a9884481970ef411983170afe09bc39486671d06095483382ce805b00b41a1822b1a01031e0a581a8818b127c0cf85128163399c92840118da63a8a007c46b00221b8400740a980a6256c09e40a589f225d2050c5e30aa1023e002891a80ff096403f8166810700144ee407f84b218cc00282b280f7198c2f7407987a6012c78e4075864a04aa038cc1f184617d2037c50f045a081c286402b8056033a036c4e700dd01862748060806300c449340698dde10ca007c143001d019e37a819a80bf0f7497580ab0d660c1493f405d9e3a01d434d404f95fe0a0201bc03707720edc4c34037936e0eec4c44031800a1bdc56a402394a21164513401587e60d1c40b400d850a227a004c7b5135500160029151001a00240ac88b7000a0ce437b800304662114501882902a6019a004c00502d20032002c147001200542a9800480170cdc0938a5a8013056406f4005802a000c37b800900160014006833922ca38b43888135025e082c071866900622a442e785750046057c216855b24ee38ec4a984fd094500c60d78014800b002c00a800902b2000c0068eb722ca38b408e8135025e10d40fb820b033a00140188a91128a1a0c01b84230f2900de0658037009d00c63349165025e38b419c8eed00ba1b4c680400580f200146878c0f1c02382419b85c2800b06d403c800500621874702833714f5015e87192b08063001402b839f0c3a0a1470240059a0637ec6018dff05fa0012005c0150e2e002607180090062002c0b7800d06720d841098711002a19a400186f70c06020c8bb817c806300240718003001a3adc0ac80150016060c08e816f0426017c4a2803080bf19a40624031829e10d4027822109221b1406b400b81c6005437b871f1bf9002607180030062060c02f843f001a38b409d806904ce08bc1058711002a19a419c8eb70dee064407d86350f52002c2518697001249da034c00d1c5a082c38880150cd20ce475b80030dee0dd430f843f014a03ec3d48a0300e2128a02fc183027604cc00a8031001a1c4407180031d6e053c19c81590dee02c4036901312fa25e44b4896f0dfa023a018c0e3002a1bdc2fe818302de084c1058031001a3adc07180150cd2017c26381a300f6129202fc1590ae622dc08a4031801a3adc00a83390006060c099813b087e0674018806680bb099c17d40579a12340c30e8d0e802b051c02e80150f7e084c105833b11e6079434187230dee003402f842d0bd2015c071405f801a056400a833b11e61efc02e8f09023a082c0fb8aa10e46000c37b8069014201140dc8a6300be0f0c0f086cb086101a602e801515421efc0ac833b11e63c2408e81f70e46000c0a4805f0cc63bb202fc435037e017c1248a6f06d60ecc17e90ef04f60e9c30e815d1bba0d4c6e3405f80be0ecc1cf405f806e36a46d3861d1b5d0056006928f0029008e30f910c802b008c0068eb700ba38b43e4820b03ee459408e89670672056400186f7019603bc205801500be06842ba855f00d242b202fc0cb01510056205814501de15c4856811f002a0adc086402380be056400186f7016a003475b91651c5a04740fb928f0196008a02fc05d12ce003202ec05d0f7e0cec4798117226e084c784860500ba1efc19d88f3001a3c2408e8a7302b2000c03f928f01aa017a03fc11700ba1efc19d88f301da44dc0bb800d07863c240f2848302b21bdc063807f0e62140a03fd28f0e46041c28580e900fe034208bc2d50236003402e87bf042607dc19d88f31e120564001928f0c0a0e9c13d811682371bdc05a805d0f7e082c1098f090236038a076c0ed028f4a3c006411b83ca04cc2578099032e003208bc43501aa06fc1cf8a6f05fa43ba076c6f700ba0cec3df820b11e63c240768113816a038a02ec00d251e0172036c00d09ce226403781330b8101760068eb700ba01b40c18497023a0564001814f00be051c408406d82b2000c0068eb7029e01b40a28571081603bc0c1811d0fa205fc86181191b1a10746d4406d80ba05640c18133027601b4185807f88a601fa036c899001a01b47164083801a0ce43b9837480bb017400680830e221c6202ec15900ba03bc08b8003001a3adc4ab8112822f01740c1811d001a000c75b814f05aa05640068957004502c604c80b080bb020c423800d0106000c75b814f0672056437b9165023a125c02e805e81070034947800302b2020c0b7800d1d6e07dc0a780a9022e0ffc3108d7c8227053c054c1170dda0702011c4350e9a21e408981c70ed618740114083801a4a3c0c1816f039a003475b80e30152003475b820b08160ce43e887730ae2046c1ba86d508de020a0e6c71f039a198c8b740b18e3e18ec373822b0161073e2cf8872839b060c09d8003001a04cc21f80990e3e0ce437b816f041602c4373800d0e16038a011c0231b01071e42d8855101620d42f986c10bb214046d44015802a37fa02fc1d300bd0706890810c80bf28644e68a27133a017c52d41bf9ab606d66a7861d1aa9058e38782330e71015e1e1833903ca1bdc02281e10afa015a074cb1302c603a20c8d165026604ec4b380030b82101c0c8882a835f19a400184c71dda45dc35641158276180431a40c58346) (ReplayFast.packedGroup 6 0xfc50989e113ea0df400289ae807f115416c81810b6e18ac31088a3083a015c8408fa720b206b406d803f00e61a0485082f721a10166050800513b1015e31582d90b4e169401f8f7d12c203847ca82ed05d2070a01fc059016e015c01f8fd680eb002c03a406f80da005400587190db244bc03a806d002a1c6436c912f0e3a016c2e681ab017601bc13c40bb85d6026600583cb00db002c47e81bb039648b4175806d2366033c50a80eb0352069415c8165000614a404c843880e3002c038820313cd01b647e82eb245a03e40674015802a01b2037ce8300dd016e005805b0b960f1a02dc0bb0e321b6492187dd00b623f48d981cb0a7a16d407581750349016e00582af07960bac17a82ab032a0cbc2da830f0ba6016c78440bb83563a0c05d91871d0e001403740bb8e321c740d580bb01ad03964fa80df86ee284a06bc0771d060f6c00581a9221e0e5400e81b30a3209c2055c0ab13f1035606a89df22a218844f040d589be279a069c3cf00d901d61c18074804b009448a40d18bc219ec07e4053828204fc02987be8197195c25040bd80221c6205dc7070e1a15c205cc17702f1028600589ed135202841be8003141502de06d8960816b28f451f861d148500560028014815727941bb8a16814326a41bc89d88133142c39a40978f5a19ac31e4091803a04b2047c5770b5d01e629e8175039101d64e7816d13410056005801480df06a40d2810b138501b6005891a80af015c21784491ef9019604783f280c7100c83181f7016624641478287097619c413d80891a2e3b8424340618da20e9a02ec6f10772215202dc0631685015e83e843d1ef5013e40789cc80934a6402b8802808f23dc22784370886431201ec209059d0086261802080632c1c1fe804e805b3a141ee8a7304f100a64e68a2702820c04055844d1339002e12c928f0016298a010c5bf21fe3542006c6571055002e005928f04b20532005c121000a0964005802d251e00c41a78ae3005219ac18d80ff0e460034396916f032603b42058eff07a22862006c259000a002c0168031251e0d3c571802901fe00345368341063602e452d802101f6011c0244021800a4a3c01480ff06822b8c18d834f01721c3c11988d10bba034413881d7004200f468040498bb619ec0c78879107a345c13d83a724a205740ba878f0b022942023c5930b2e0194528400d86820c6c33583e11dd20a5404b800d031900c69478005077a19e405d402d84b24a3c202402987520eac61f400d8bd205c404c8209013a02f2005c00d00160f0402d400b801a02d40058259251e0014180855f146e100408c400ba51e00341de800b001a0964014802d0cd20c941e086570d6900b605a803109ca00b4192800507b201bc39881db0d6500b619282330bba00b42d08194806301e42d784e30ae6034c79c80df005b0c9437a870f0cf201d42ee80b7009200c2014c00b001a096408980e300ba00b427282330dea02441e08061108a0d0c1a280290126011c2dc85dc80c300b4119800502a60db403092b5027a276c029827480c310241c2826b230900b6387802d046615cc0308107095e00cc06b850e80bb038c37a805d09ca01b4048c10d019501b602e80e9099e08cc036866f09ca1bd4002851301ae04f4023879f0e5901b600280a50b190176079800500ba0b9c72a80d501c5002e048806d001a096400580a1001a0c9433186ed0e9a21e43b884d88143038c005c6f500161394388871f0dda058c2f185b916e203a4617854d07b206dc4348a5a8017002c0b180f280db0034089806d01c901e62b9812280db139c38f86f50e1e08cc1de85e304aa01b4050828300f216e413740798dea01e2089c0b50019042609b84890a2503ce2d784e3099e03a4069857321a5039637a811281ab08cc1d18844816b08941e080ce801b4a3c12c80f304b2035453680e5001a28dc05a810904660a2c08a8a51000a1004376818910b6153422587fd03ba31e43c741159c9211c42be82fa81ab0964084816301e502d612c80f304b204240b18a6d001a28dc52280e501aa2944002859f09b61bb487b878f0c8619c405a40d582c608cc387872101aa1a241e486530682234426683271a02278c17d864f12a2097206ac70f0c86184c48e89e312a102d637f81ce801b039400680b504b203ca05ad23109ca1c4437a823301ae0a2c06a8a03048d0036006825901e6096400283410e461bd4387823311a200b431d80210dc2144c3178a6f11d625d406a400d84b204545228a690e061bb405a8a6d0cf600340e78a50801b0014536811b0cf603fc37a8721001a045a05ac6f5016a05ca08dc6ff0dda29bc33a85f110e6114c2c9859f1d4a294208bd2a3139904561e482eb0d1503fe18c8cec81cb096407280f38c4229a2072c70f04660394084828b01fe1c8c46883c30ca6054c2b485890afa1774079864f04c503fe12c800502c603fc53686ed140a279c32489cc81ff03fc086c21101a103960728259000a1bb44369169105a201c8718aa914b6061c51b40e58ae602dc387802d04660394083850d01ae340401983e307f5042612c840481af0d1408480d6820f006c11686e51a0102ee05d8b8b075a30aa05dc3b707562e9a014c0290066108405d40ed880203b207dcd5507623232076cd2b0762317a074d0d70efe37da06fc6ed0c42))) (q (ReplayFast.packedGroup 6 0x1e00380dd0c8d001e272801f021204c4005802f005648bc019850d000e0afc02180a30a7e020a003c03d09ca007c0848131001600bc015922f00660724286879909ae001c27c402b89ca00bc2868131003e042400580570392194401580750b4648b443f87dc80af0ac403a83e302c21b645a1403d804608a2017c02f0262139400f8109007a048403a403d908e00bc00f8015039200ae1df802a805f142c00f84e50212009c01181390262211c00586f5078e463c11480f1002e0c5c917803d005e067c009403d887214bc0ec8424805f002c27286f50e1a0e141a5810523ce00f2013d187221a039c0d24023908e007c00584e5005e15942858015005e1c8436981c90046009c3b6873f0e421c7c0c084170a6214a489883070eca01ac487805709a21e1c3cf84630f1100be39086d30e46168c1e38545037616c200fc847003e06640428014803f48c4043802f003e03d423e917a803f1394289808707c61aa400f802f012e000c28785672462002c071879d0dea02fc2b1917d0b3205d42d8408789ca144c04c8087081d008652d8a6f0ff60082043c00b012e021c272809d0116399c16740878ace021a04cc0970ace021c00580b0812f159c00a4095908e0052043c317002d02160098016810747bc16b4075806614b428240738bfe144a038d11107b101be24a84ce80cb139c78e82430b21012e0ba804a80c30ddc016405f93fe017c3108a0080bf454402dca05001627a41bd838101aa001402cc05b22a2016202dc9af0c4226b202cc6cd1369015e0d8810080ab002c0324053875a0342021c4e70b22123c173402586b6002c19889fa80473a0c8c381a4803727dc20a4019804629b200bc015000601c2007c6f124ad0036334800f00a600343908eed0086119c1208016801b00343348018801b003432b800f00a6006c39086691dda09fc1df8474801b19a4250800d001e009418e80eb0d69014e334846b02ae0614060865d01721a1c04f86570129006600c889902f5006e00d800d0cd2003c01283730252014c19383130cae0c72029c00d0cd2003c012801b06e604a435786b505f2195a012c17510c9006e00787210cd23bb40218587002f0184396400f8cd2003c23580170e42161c39686f70085005e334800d001e11ac00d829703e6208404280250c86131c40882fb042e005c25880eb10562e8c42783ca804b0034007846b0cd2119c7fe801b004a1ad447381f303e2007439085210b6603ac160841110550096006800f08d619a400d8297010a195a00dc29d131a258a007c6690e421cb436783a50b2100363348721056a1cb427d873d001a0b5c168809b0522005c32b86b0801b003433487210e5a0ad427d800f05220b0c065400f8e7a13ec33482d3013612e4357400d801e19a43908587001a1cb4368873d074e147404d84cb00a5003600784670b0e021c3348349074e147428b829101360b5c006801b0e420092007d249001e162c36785fc801f003c15a804280a719a416982d710560a4c2ab404b819a0e9a024c00b13f5002600080490016296c004895901050126000915114aa1884529403f8f9e444434f402d805a002c4fd863313e500b6005802c8003002c03f800113f600b638c870713ea18844f94001807e000403f899d0e321c1c4cb862113290006000802d0e321c1c0248a230c422882024c02d0e321b4c139802d0e321b4c38e854d0356490c02480d50662012c13f89cb146a290c171820114c1012e0168049007e00dc06a81ab0e321be438e854d0e0e490c029804b1462044424840538c5e28f2025c04b0c4228ba025c12509b6015c27f4049805a1c6436c81ab007e002c001894d078e1efc78491370216014a016c015000601fc00a8001144e01c402d80508003000401680150cf20142016c00108f206ac205802d0cd6490c38c8707084e012435a83210871012638c87070cf21b4c01f800b099a123403a831b012e0652016c7190e3a153438381ab248602d4016803180aa2982016c055145e29741fe8048800301fc00089cd0e321c1c4e386211389000623c807f007e023402c8005005a000400a806d006229bc02f8a63064a023423c83ff00de18b4886886300963f72037c00504f2029413685d51e9e10f488d8ff480bf001403f804e8063000434c8050800300fc23c8059005a001404681ab0e321c1c0a080010222017c4eb837706ae2824313803080bf00fc00281ab02820234000871d0a9a490c1dd812503da2762018c7190df21b5c38e854d0e0e06ac9218059000a023423c803f001600c45148a31146a1074348805f02b6109c7e68fdf06d209a47f3403180de27644f083fd0062107422981c50b26162c24c406f86620ff42234059877601fc0398059136a01bc0d5880b134e1bbc42d405983ee0de404c92430e3a06ac38c80590a9a251c0f689d6813301fc00a800313cd01ce046847900e601fc01f86ef013226d40d589a68133002c130809907ba393c1288265180a030c71040999cae29cc7644073877601fc0ef885b10160984037c9b5248606ac4d48b07134d01b6180841e80b70c9417d40579006438c33b8732807f01b400a92430e321c1c02d871d0b9a171c2138099001601bc36981ab0de600fc1a680570c4e02ac26392a30536210202bc00b01c900fe06488630016056c00a86f300b2) (q (ReplayFast.packedGroup 6 0x4e4cb898f133623e44c9401180220f640078011001a1c6436b9151000e000c0d5803d06460c940098e831c1a109c061885f0126009c04784cf009a00a401c90831ffe272484c4013801e1c6436b8513001e0034947800922a2001c00180910152043a008c3d7001e001c0d587cf001a454494780710d3d00260079151251e001c0d58317007e004a003c00f251e00540d5803d0e32454436b85130012001c00f803b237a031401189c10b6600a40234007801e06ac01e928f002e00748de87190022005436b8513026e0f6416581a5000e023c70691510052109c022401d801e002400a87190dae144c0d5803d230e008c0478029009a43242248fac802f003c00a87190dae144c8a8928f035611f48c7885f0d220032004c00f005e4a3c0d5800904fe11f40404009801e454401e871d0e320044017928f000606ac2a684cf002e007c00e848b0b6646f401281b70012035402f8029006a0eac4854045899e013447b402f801e00540d5803d0dba00bc0068513011e089442f8044802b003c0d5803d002a29f4017808f001a0894964804580521e9a00ac00f0e3a4a3c285800322a2003411292c9008a0bd400a87ae808b003c38e800d251e08942858003032a005608181a9002a16a2021ca550b3628fa014c59f0b2e28ea011c03d033216cc011402580520092020c669247100f6423800e807701dc112885e8073410c81e842b208d00d652e89c514be014c4f940338016463a016c62f138900160079151001e00cc0168367001a00141468691006a006c50840358c42037c4f04033806601bc05e40338356003a003c175000d00be390800680574544007402989ce001a013cf1d000d00962c5800680474b84003402193e60ddc5084017802e029a00fc017044d007600b90e88037018406a400780160074580801b000d007600c801b18ee18cc637401ba2a2292c3108a488033001400640178dee1bcc3428006801f01fc003400d80b20034001802d0702001c016837d142245443118a12801b03541bc802c800f005c06a801f00020034007801b09ce00641db83b9075627344ce805b000e03642b988968033006400f8a6d01ee007422985f114c5007600f8019002e035437880f7001a006c7528593004221ca00dc00114b60064537800f144e007c536894914a100660078a27001a000452d801f14da005c06a86f1003229443fd801b07720eac4ce847d00b5006e87b86bd03a9006600f8a6d14c6176c006801701aa1bc427380f5139a013c1db86a307f2452c1a88024801f298c00b80d5001a006c50c80510d86017c1d583330cd2007c53686f10bb6003c87c886d07f20f544e681f7063e01f2007c01f14da005c06a800d0036286402886c300be0eac378899d00ba1c9c21487cd0fbe010433c89cc801b00ac00b80d5004e26741dc83010de2003c006866d0036286400b80d5004e26741dc8301003e29b43788a630e4e1f3401281ff136a0c5c168827b113e19c448c80f6801b005c06a8027133a0ee418086f1001a003e0fb8022801b00744e6801f001a0064536801701aa009c4ce83b90602114c0008a370036286437880ef0052003c044828714de1d3408c8879128a002c27689fb0d92162a014c01b1432000425d80b301d1003e513801701aa009c4ce83b9001d00765138017004e0504180899d001a007c152808d005201b406480eb249e4bac53980ad003a0a743d9847b204a40d4153902e804f005c06a801f0002009c022805f066600ba013ca63080a298c00d8a19001a114c0008a3714b6007c00b80d50cd60c7c013883710721ff440587cd006609ec92889a505a6289c00c81f70112100c2a78f170096121c02f84bb007206f2019ca63004e20dc405882f10763c3400d8a19001a114c51b800114b6007c536801701aa22dc68b86710066289c00c854f148a01e4909803b00bd00ce18f9251096a1472013c01b14320c7c0068453146e007c5368063144e028c03e80351ca50036015801b14321e34537802704f6000451b8a5b003e29b400b80d514c6260473783ab107e210c02d882d103e018c5138b2f001a2942013c01b143200ac51b8001002e035445b803303ee0a3c53181ff136a0c5c1cb82cf144e03a4044840300d20ee41d58359133a016c03c80268067006c50c802b146e007c536801701aa298c2ed816b062e00f41dc83ab133a016c9288033144e19ac20182d301122e6201ec01f14da28dc00b80d50de21c9c35b87cd144e009492883008067298c00d8a19077a27ec537801f14da176c0008a5b002e035407b8701110617c492e8a510772164c474899c8057005c027801701aa00ac02f8333003e00be53689cd0de247aa015c01f139a005c06a83b700021bc402283010045009e513801f14a20064242885680471f2c01240218e02012200fc0510016007c534862114c5007e4fd801b1432005c06a807b03f9006e06980178006015200ac49b018d001e00f8007002a1c340d380a309ca144c918800b00e6283c032824d02aa16c42b14015803e001c04a800309ca144c0d380a300ce0b9c287854d2462211c00580170d0a0054114847d073500560108a68800f019c4238015007a1394017850d003e042401380230dea072400383e301e24272003c00b005e00ac91784e50a1a008c09c81310dea001c123821f0035) (ReplayFast.packedGroup 3 0x1901aa00ac00186210036000450940038002002c0104001801e000c38e8001015d000e0078003000e004400292cb249e126c67e80328007000c002c0090019000e0088005001a000c00a800b001e454400889cb064a1acc182801324fe4b2200ac02d0007002c0018041001e4544018862f0f09000e001800f00221ec400381ab0f9e45441eb869e8027003c8a886908007003c38e800301aa1bc40038037007a00448a881e70a160fdc0d5854d1d8201340098015002e10745218a3b0982287200bc04314ce29549238a22802b41047fd818b20fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37624 : (runProg 6 (evenMask 217) (s37624,get4 s37624 0) p37624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h94 h95 h100 h103 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7031,(R u1 Z4 1)⟩,⟨Z882,(R (R Z4821 u12 12) u76 76),Z882,Z882⟩,⟨(R u36 Z1726 36),(R Z5300 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,(R Z5860 u114 114),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3974 u12 12) u76 76),Z7471,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z4922,Z1027,Z1027⟩,⟨(R (R Z1945 u46 46) u54 54),Z5401,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2842 63),Z6190,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5042 u114 114),Z1203,Z1203⟩,⟨(R Z2161 u46 46),(R Z5574 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6504,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z652,Z4711,Z652,Z652⟩,⟨(R u28 Z1403 28),Z5200,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5750,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z6794,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,Z7087,(R u65 Z25 65)⟩,⟨(R Z916 u114 114),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1805,Z5332,Z1805,Z1805⟩,⟨(R u52 (R u36 Z2669 36) 52),Z5977,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨Z292,(R (R (R Z4026 u12 12) u76 76) u114 114),Z7615,Z292⟩,⟨Z1074,(R Z4946 u114 114),Z1074,Z1074⟩,⟨(R Z1974 u110 110),Z5456,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u52 Z2897 52),Z6272,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z450,Z4358,Z450,Z450⟩,⟨Z1224,Z5069,Z1224,Z1224⟩,⟨Z2212,Z5610,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6632,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4752 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1484 95),Z5226,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u63 Z2415 63),(R Z5774 u114 114),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z6860,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7153,(R u1 Z41 1)⟩,⟨Z971,(R (R Z4872 u12 12) u76 76),Z971,Z971⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5363,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2735,Z6029,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4083,Z7798,(R u7 Z316 7)⟩,⟨Z1106,Z4975,Z1106,Z1106⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z6340,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4563,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1274 121),Z5117,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z5630,Z2236,Z2236⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨Z782,(R (R Z4776 u12 12) u76 76),Z782,Z782⟩,⟨(R u95 Z1584 95),(R Z5262 u114 114),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5802 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3546,Z6894,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,Z7295,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1894,Z5382,Z1894,Z1894⟩,⟨Z2771,Z6084,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z342 7),Z4179,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z5504,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z6424,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4633,Z609,Z609⟩,⟨(R (R Z1337 u92 92) u94 94),Z5169,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),Z5712,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3375,Z6745,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4794 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),Z5281,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5829,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z6953,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,Z7042,(R u1 Z10 1)⟩,⟨Z891,(R (R Z4828 u12 12) u76 76),Z891,Z891⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨Z2656,Z5869,Z2656,Z2656⟩⟩,⟨⟨Z247,(R (R Z3980 u12 12) u76 76),Z7507,Z247⟩,⟨Z1041,Z4927,Z1041,Z1041⟩,⟨Z1951,(R Z5406 u114 114),Z1951,Z1951⟩,⟨Z2858,Z6212,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z415 65),Z4271,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,Z5047,Z1207,Z1207⟩,⟨Z2171,Z5579,Z2171,Z2171⟩,⟨(R u121 Z3047 121),Z6516,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z658,(R (R Z4735 u12 12) u76 76),Z658,Z658⟩,⟨(R u28 Z1412 28),Z5204,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2339,Z5757,Z2339,Z2339⟩,⟨Z3455,Z6811,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7110,(R u65 Z29 65)⟩,⟨Z943,(R (R Z4859 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1817 u103 103),Z5337,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z5984,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z296,(R (R Z4031 u12 12) u76 76),Z7660,Z296⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5462,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z6294,Z2914,Z2914⟩⟩,⟨⟨(R Z461 u12 12),Z4396,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1228,Z5075,Z1228,Z1228⟩,⟨Z2220,Z5614,Z2220,Z2220⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4759 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1504 62),Z5236,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z5781,Z2423,Z2423⟩,⟨Z3506,Z6868,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7167,(R u65 Z64 65)⟩,⟨(R u28 Z975 28),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5367 u114 114),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6040,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4104,Z7809,(R u71 Z321 71)⟩,⟨Z1115,Z4984,Z1115,Z1115⟩,⟨Z2071,Z5484,Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6357,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4575,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),Z5138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R Z5638 u114 114),Z2240,Z2240⟩,⟨Z3325,Z6718,Z3325,Z3325⟩⟩,⟨⟨Z799,(R (R Z4780 u12 12) u76 76),Z799,Z799⟩,⟨(R (R u95 (R Z1603 u79 79) 95) u127 127),Z5268,(R (R u95 (R Z1603 u79 79) 95) u127 127),(R (R u95 (R Z1603 u79 79) 95) u127 127)⟩,⟨Z2487,Z5808,Z2487,Z2487⟩,⟨Z3559,Z6898,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7316,Z141⟩,⟨Z999,(R (R Z4896 u12 12) u76 76),Z999,Z999⟩,⟨Z1903,Z5387,Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z6112,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4203,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5018,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5517,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u28 Z1349 28),(R Z5180 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2274,Z5718,Z2274,Z2274⟩,⟨Z3385,Z6753,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4799 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5286 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z5835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z6965,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7052,(R u1 Z15 1)⟩,⟨Z902,(R (R (R Z4832 u12 12) u76 76) u114 114),Z902,Z902⟩,⟨(R (R Z1762 u100 100) u114 114),Z5318,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2660 u116 116),Z5957,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R (R Z3996 u12 12) u76 76),Z7539,Z269⟩,⟨Z1051,Z4933,Z1051,Z1051⟩,⟨Z1957,Z5413,Z1957,Z1957⟩,⟨(R Z2874 u103 103),Z6236,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1213,Z5054,Z1213,Z1213⟩,⟨Z2186,Z5598,Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4743 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1447,Z5213,Z1447,Z1447⟩,⟨(R Z2346 u110 110),(R Z5762 u114 114),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3470,Z6823,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7120,(R u65 Z33 65)⟩,⟨Z950,(R (R Z4863 u12 12) u76 76),Z950,Z950⟩,⟨(R u36 Z1822 36),Z5343,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2679 52),Z6000,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4041 u12 12) u76 76),Z7673,(R u7 Z304 7)⟩,⟨Z1088,(R Z4960 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5467 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),Z6308,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z473,(R Z4446 u114 114),Z473,Z473⟩,⟨(R u57 Z1239 57),Z5083,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z5619 u114 114),Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4764 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1513 62),Z5240,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5789,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z7199,(R u65 Z68 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z4881 u12 12) u76 76),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5373,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2757,Z6048,Z2757,Z2757⟩⟩,⟨⟨Z334,Z4114,Z7831,Z334⟩,⟨(R Z1124 u94 94),Z4988,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5490,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2953 121),Z6382,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨(R u28 Z1291 28),Z5149,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2244 36),Z5643,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4785 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u28 Z1617 28),Z5272,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5819,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3583,Z6926,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3878,Z7337,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4904,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1920 u103 103),Z5392,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2825,Z6168,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4221,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5029,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2125 121),(R Z5545 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6468,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z631,(R Z4679 u114 114),Z631,Z631⟩,⟨(R u95 Z1385 95),Z5187,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5730,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3413,Z6760,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4806 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2576 52),(R Z5841 u114 114),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3666,Z6977,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7064,(R u65 Z20 65)⟩,⟨(R Z912 u114 114),(R (R Z4836 u12 12) u76 76),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1770 36),Z5324,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2664 u116 116),Z5970,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z288,(R (R Z4012 u12 12) u76 76),Z7558,Z288⟩,⟨Z1070,Z4941,Z1070,Z1070⟩,⟨Z1966,Z5435,Z1966,Z1966⟩,⟨Z2878,Z6248,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,Z5065,Z1220,Z1220⟩,⟨Z2198,Z5604,Z2198,Z2198⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6606,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4747 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1469 u31 31) u61 61),Z5218,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2406,(R Z5768 u114 114),Z2406,Z2406⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z7145,(R u1 Z37 1)⟩,⟨Z967,(R (R Z4868 u12 12) u76 76),Z967,Z967⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5347,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6012,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4055,Z7713,(R u7 Z309 7)⟩,⟨(R Z1101 u54 54),Z4970,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1997 7),Z5474,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2936 57),Z6328,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z485,(R Z4531 u114 114),Z485,Z485⟩,⟨(R u121 Z1265 121),Z5107,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z5626 u114 114),Z2232,Z2232⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩,⟨⟨Z762,(R (R Z4771 u12 12) u76 76),Z762,Z762⟩,⟨(R u62 Z1519 62),Z5245,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2461,Z5794,Z2461,Z2461⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,Z7275,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z983 52),(R (R Z4886 u12 12) u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1879,Z5377,Z1879,Z1879⟩,⟨Z2766,Z6060,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z338 7),Z4124,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z5007,Z1129,Z1129⟩,⟨Z2083,(R Z5495 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4614,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1305,Z5155,Z1305,Z1305⟩,⟨(R u36 Z2250 36),Z5648,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3355,Z6741,Z3355,Z3355⟩⟩,⟨⟨Z811,(R (R Z4790 u12 12) u76 76),Z811,Z811⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5277,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z5824 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6942,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,Z7399,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4911,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1924,(R Z5397 u114 114),Z1924,Z1924⟩,⟨(R u63 Z2833 63),Z6178,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4231 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5034,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2136,Z5561,Z2136,Z2136⟩,⟨Z3018,Z6480,Z3018,Z3018⟩⟩,⟨⟨(R Z646 u79 79),(R Z4688 u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u28 Z1396 28),Z5195,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2306,(R Z5740 u114 114),Z2306,Z2306⟩,⟨Z3425,Z6780,Z3425,Z3425⟩⟩,⟨⟨Z873,(R (R Z4810 u12 12) u76 76),Z873,Z873⟩,⟨Z1717,Z5295,Z1717,Z1717⟩,⟨(R u52 Z2619 52),(R Z5854 u114 114),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3674,Z7016,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z7037,(R u1 Z5 1)⟩,⟨Z884,(R (R Z4822 u12 12) u76 76),Z884,Z884⟩,⟨Z1729,(R Z5301 u114 114),Z1729,Z1729⟩,⟨Z2651,Z5863,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3975 u12 12) u76 76),Z7480,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z4923,Z1030,Z1030⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5403 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2848,Z6192,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z395 1),Z4243,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1204,(R Z5043 u114 114),Z1204,Z1204⟩,⟨(R Z2162 u46 46),(R Z5575 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,Z4722,Z653,Z653⟩,⟨(R u28 Z1405 28),Z5201,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5753,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z6795,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z7088,(R u65 Z26 65)⟩,⟨Z938,(R (R Z4854 u12 12) u76 76),Z938,Z938⟩,⟨(R (R Z1813 u100 100) u103 103),Z5333,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2670 52),Z5978,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z293,(R (R (R Z4027 u12 12) u76 76) u114 114),Z7623,Z293⟩,⟨Z1075,Z4947,Z1075,Z1075⟩,⟨(R Z1975 u110 110),Z5457,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6276,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z458,Z4371,Z458,Z458⟩,⟨Z1225,Z5070,Z1225,Z1225⟩,⟨Z2216,(R Z5611 u114 114),Z2216,Z2216⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6634,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4753 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u95 Z1485 95),Z5230,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u63 Z2417 63),(R Z5775 u114 114),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,Z6864,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,Z7155,(R u1 Z43 1)⟩,⟨(R u28 Z972 28),(R (R Z4873 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1831 36),Z5364,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2738,Z6030,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z317 7),Z4092,Z7799,(R u7 Z317 7)⟩,⟨Z1108,Z4977,Z1108,Z1108⟩,⟨(R u36 Z2047 36),Z5481,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2946 57),Z6348,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4566 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1276 121),Z5119,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,(R Z5632 u114 114),Z2237,Z2237⟩,⟨Z3322,Z6714,Z3322,Z3322⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4777 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u95 Z1590 95),Z5263,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5803 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,Z6895,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7303,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z989 52),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1895,Z5383,Z1895,Z1895⟩,⟨(R u126 Z2800 126),Z6092,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5015 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5511,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4635,Z615,Z615⟩,⟨(R Z1339 u94 94),Z5170,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2265 u12 12),Z5713,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3378,Z6748,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4795 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z5830,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,Z6954,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z7046,(R u1 Z12 1)⟩,⟨Z892,(R (R Z4829 u12 12) u76 76),Z892,Z892⟩,⟨(R (R Z1759 u100 100) u114 114),Z5307,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2657,Z5890,Z2657,Z2657⟩⟩,⟨⟨Z265,(R (R Z3986 u12 12) u76 76),Z7509,Z265⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1953,Z5409,Z1953,Z1953⟩,⟨Z2864,Z6216,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),Z4274,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1208,Z5048,Z1208,Z1208⟩,⟨Z2177,Z5581,Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z6518,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R (R Z4738 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5206,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2342 u110 110),Z5758,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3456,Z6814,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7111,(R u65 Z30 65)⟩,⟨Z945,(R (R Z4860 u12 12) u76 76),Z945,Z945⟩,⟨(R u36 Z1819 36),Z5338,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z5986,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z297,(R (R Z4032 u12 12) u76 76),Z7662,Z297⟩,⟨Z1081,Z4952,Z1081,Z1081⟩,⟨(R u7 Z1986 7),Z5464,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,Z6296,Z2920,Z2920⟩⟩,⟨⟨(R Z462 u12 12),(R Z4399 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1231,Z5078,Z1231,Z1231⟩,⟨Z2221,Z5615,Z2221,Z2221⟩,⟨(R u126 Z3204 126),Z6652,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4761 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1507 62),Z5237,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2428,Z5783,Z2428,Z2428⟩,⟨Z3517,Z6874,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7171,(R u65 Z65 65)⟩,⟨Z976,(R (R Z4878 u12 12) u76 76),Z976,Z976⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5368,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6041,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4107,Z7823,(R u71 Z325 71)⟩,⟨Z1118,(R Z4985 u114 114),Z1118,Z1118⟩,⟨Z2072,Z5485,Z2072,Z2072⟩,⟨(R u121 Z2950 121),Z6360,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4578,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1282,Z5140,Z1282,Z1282⟩,⟨Z2241,(R Z5639 u114 114),Z2241,Z2241⟩,⟨Z3326,Z6719,Z3326,Z3326⟩⟩,⟨⟨Z800,(R (R Z4781 u12 12) u76 76),Z800,Z800⟩,⟨(R (R u95 (R Z1604 u79 79) 95) u127 127),Z5269,(R (R u95 (R Z1604 u79 79) 95) u127 127),(R (R u95 (R Z1604 u79 79) 95) u127 127)⟩,⟨Z2489,Z5809,Z2489,Z2489⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3875,Z7326,(R u36 Z160 36)⟩,⟨Z1002,(R (R Z4898 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1905,Z5388,Z1905,Z1905⟩,⟨(R u126 Z2813 126),Z6124,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5019,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2119 121),Z5518,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6448,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z623,(R Z4651 u114 114),Z623,Z623⟩,⟨(R u95 Z1378 95),(R Z5181 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2280,(R Z5719 u114 114),Z2280,Z2280⟩,⟨Z3386,Z6757,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4800 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z5838 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z6974,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7056,(R u1 Z17 1)⟩,⟨Z904,(R (R Z4833 u12 12) u76 76),Z904,Z904⟩,⟨(R Z1763 u114 114),Z5319,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2661 u116 116),Z5960,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R (R Z3998 u12 12) u76 76),Z7553,Z270⟩,⟨Z1054,Z4935,Z1054,Z1054⟩,⟨Z1960,Z5415,Z1960,Z1960⟩,⟨(R (R Z2875 u103 103) u127 127),Z6238,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1215,Z5057,Z1215,Z1215⟩,⟨(R Z2187 u110 110),Z5599,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3069 u127 127),Z6532,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4744 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1453,Z5214,Z1453,Z1453⟩,⟨Z2401,Z5764,Z2401,Z2401⟩,⟨Z3471,Z6824,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z7121,(R u65 Z34 65)⟩,⟨Z952,(R (R Z4864 u12 12) u76 76),Z952,Z952⟩,⟨(R u36 Z1823 36),Z5344,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6004,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4042 u12 12) u76 76),Z7675,(R u7 Z305 7)⟩,⟨Z1093,Z4963,Z1093,Z1093⟩,⟨(R u7 Z1993 7),Z5469,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6318,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z476,(R Z4447 u114 114),Z476,Z476⟩,⟨(R u57 Z1242 57),Z5084,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z5621,Z2225,Z2225⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6672,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4765 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1515 62),(R Z5241 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5790 u114 114),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3527,Z6885,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7211,(R u65 Z69 65)⟩,⟨(R u52 Z980 52),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1871,Z5374,Z1871,Z1871⟩,⟨Z2758,Z6052,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z4116,Z7843,(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z4989,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5491,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2954 121),Z6386,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,Z4606,Z535,Z535⟩,⟨(R u28 Z1299 28),Z5150,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2245,Z5644,Z2245,Z2245⟩,⟨Z3351,Z6731,Z3351,Z3351⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4786 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u28 Z1623 28),Z5273,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5820,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3585,Z6928,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3879,Z7338,(R Z190 u100 100)⟩,⟨(R Z1019 u116 116),Z4905,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1921 u103 103),Z5393,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2826,Z6172,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5030 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5547,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6472,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z632,(R Z4682 u114 114),Z632,Z632⟩,⟨(R u95 Z1386 95),Z5188,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5736,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3415,Z6761,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5292 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),Z5845,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3670,Z6986,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7065,(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R (R Z4849 u12 12) u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1771 36),Z5325,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z5972,Z2665,Z2665⟩⟩,⟨⟨Z289,(R (R Z4014 u12 12) u76 76),Z7565,Z289⟩,⟨Z1071,Z4942,Z1071,Z1071⟩,⟨Z1969,(R Z5437 u114 114),Z1969,Z1969⟩,⟨(R u52 Z2884 52),Z6252,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z436,Z4307,Z436,Z436⟩,⟨Z1221,Z5066,Z1221,Z1221⟩,⟨Z2204,Z5606,Z2204,Z2204⟩,⟨(R (R Z3120 u92 92) u128 128),Z6610,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4748 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1470 u31 31) u61 61),Z5220,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z5770,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z6856,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,Z7147,(R u1 Z38 1)⟩,⟨Z968,(R (R Z4869 u12 12) u76 76),Z968,Z968⟩,⟨(R u36 Z1827 36),Z5348,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6016,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z311 7),Z4056,Z7723,(R u7 Z311 7)⟩,⟨(R Z1102 u54 54),Z4971,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2030,(R Z5475 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6330,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z486,Z4539,Z486,Z486⟩,⟨(R u121 Z1268 121),Z5110,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z5627,Z2233,Z2233⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩,⟨⟨Z774,(R (R Z4773 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 Z1520 62),Z5259,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,(R Z5796 u114 114),Z2463,Z2463⟩,⟨Z3533,Z6889,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,Z7283,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z4887 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1885,Z5378,Z1885,Z1885⟩,⟨Z2767,Z6070,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z339 7),Z4136,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5497 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4624,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1313,Z5157,Z1313,Z1313⟩,⟨(R u36 Z2253 36),Z5650,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3357,Z6742,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4791 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z5825 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6947,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7428,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z4914,Z1023,Z1023⟩,⟨Z1925,Z5398,Z1925,Z1925⟩,⟨(R u63 Z2836 63),Z6180,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z386,Z4233,Z386,Z386⟩,⟨Z1182,(R Z5036 u114 114),Z1182,Z1182⟩,⟨Z2145,Z5562,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6484,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z647 u79 79),Z4698,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u28 Z1398 28),Z5197,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2310,(R Z5741 u114 114),Z2310,Z2310⟩,⟨Z3427,Z6785,Z3427,Z3427⟩⟩,⟨⟨Z875,(R (R Z4811 u12 12) u76 76),Z875,Z875⟩,⟨Z1720,Z5296,Z1720,Z1720⟩,⟨(R u52 Z2620 52),(R Z5855 u114 114),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3675,Z7017,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,Z7039,(R u1 Z6 1)⟩,⟨Z885,(R (R Z4824 u12 12) u76 76),Z885,Z885⟩,⟨Z1732,Z5303,Z1732,Z1732⟩,⟨Z2652,Z5864,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3976 u12 12) u76 76),Z7483,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z4924,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5404 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,Z6204,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R Z5044 u114 114),Z1205,Z1205⟩,⟨Z2164,Z5577,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6512,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,(R (R Z4733 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1407 28),(R Z5202 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2334,Z5754,Z2334,Z2334⟩,⟨Z3446,Z6800,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7090,(R u65 Z27 65)⟩,⟨Z940,(R (R Z4856 u12 12) u76 76),Z940,Z940⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5334 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2671 52),Z5980,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z294,(R (R (R Z4028 u12 12) u76 76) u114 114),Z7627,Z294⟩,⟨Z1076,Z4948,Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R Z5458 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2907,Z6284,Z2907,Z2907⟩⟩,⟨⟨Z459,Z4383,Z459,Z459⟩,⟨Z1226,Z5071,Z1226,Z1226⟩,⟨Z2217,Z5612,Z2217,Z2217⟩,⟨(R u62 Z3190 62),Z6636,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4755 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 Z1487 95),Z5231,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u63 Z2418 63),(R Z5776 u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7163,(R u65 Z62 65)⟩,⟨Z973,(R (R Z4874 u12 12) u76 76),Z973,Z973⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5365,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6032,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4094,Z7800,(R u71 Z318 71)⟩,⟨Z1109,Z4980,Z1109,Z1109⟩,⟨Z2054,(R Z5482 u114 114),Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z6352,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4567 u114 114),Z491,Z491⟩,⟨(R u121 Z1277 121),Z5120,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z5634,Z2238,Z2238⟩,⟨Z3323,Z6715,Z3323,Z3323⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u95 (R Z1600 u79 79) 95),Z5264,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5804 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3548,Z6896,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7308,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z4894 u12 12) u76 76),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1897,(R Z5384 u114 114),Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6100,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4199,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5514,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6430,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R (R Z1340 u92 92) u94 94),Z5176,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2269,Z5715,Z2269,Z2269⟩,⟨Z3382,Z6749,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4796 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z5832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6955,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,Z7048,(R u1 Z13 1)⟩,⟨Z895,(R (R Z4830 u12 12) u76 76),Z895,Z895⟩,⟨(R Z1760 u100 100),Z5308,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2658,Z5950,Z2658,Z2658⟩⟩,⟨⟨Z267,(R (R Z3988 u12 12) u76 76),Z7516,Z267⟩,⟨Z1046,(R Z4931 u114 114),Z1046,Z1046⟩,⟨Z1954,Z5410,Z1954,Z1954⟩,⟨(R (R Z2872 u103 103) u127 127),Z6224,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5051,Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z5582,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3058 121),Z6520,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z666,(R (R Z4740 u12 12) u76 76),Z666,Z666⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5211,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2344 u110 110),Z5759,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3458,Z6817,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7112,(R u65 Z31 65)⟩,⟨Z947,(R (R Z4861 u12 12) u76 76),Z947,Z947⟩,⟨(R u36 Z1820 36),Z5341,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2677 52),Z5988,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z298,(R (R Z4035 u12 12) u76 76),Z7663,Z298⟩,⟨Z1082,Z4955,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5465,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6300,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z466 u12 12),Z4407,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1232,Z5080,Z1232,Z1232⟩,⟨Z2222,Z5617,Z2222,Z2222⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6656,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1509 62),Z5238,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5784,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3519,Z6875,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,Z7181,(R u65 Z66 65)⟩,⟨(R u52 Z977 52),(R (R Z4879 u12 12) u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1836 36),Z5369,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2749,Z6044,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),Z4108,Z7824,(R u71 Z328 71)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨Z2076,Z5486,Z2076,Z2076⟩,⟨(R u121 Z2951 121),Z6370,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4582,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1288,(R Z5142 u114 114),Z1288,Z1288⟩,⟨Z2242,(R Z5640 u114 114),Z2242,Z2242⟩,⟨Z3331,Z6720,Z3331,Z3331⟩⟩,⟨⟨Z804,(R (R Z4782 u12 12) u76 76),Z804,Z804⟩,⟨(R (R u95 (R Z1605 u79 79) 95) u127 127),Z5270,(R (R u95 (R Z1605 u79 79) 95) u127 127),(R (R u95 (R Z1605 u79 79) 95) u127 127)⟩,⟨Z2498,Z5812,Z2498,Z2498⟩,⟨Z3570,Z6910,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,Z7335,(R Z162 u12 12)⟩,⟨Z1008,(R (R Z4899 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1914,Z5390,Z1914,Z1914⟩,⟨(R u126 Z2818 126),Z6128,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4214,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5025,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5519,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6452,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z624,Z4659,Z624,Z624⟩,⟨(R u95 Z1379 95),Z5184,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5723,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3388,Z6758,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4804 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u114 114),(R Z5839 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3651,Z6975,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,Z7061,(R u1 Z18 1)⟩,⟨Z907,(R (R Z4834 u12 12) u76 76),Z907,Z907⟩,⟨(R (R Z1764 u100 100) u114 114),Z5320,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2662 u116 116),Z5964,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z286,(R (R Z4010 u12 12) u76 76),Z7554,Z286⟩,⟨Z1058,Z4938,Z1058,Z1058⟩,⟨Z1962,Z5426,Z1962,Z1962⟩,⟨(R (R Z2876 u103 103) u127 127),Z6240,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4299,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,Z5059,Z1217,Z1217⟩,⟨(R Z2188 u110 110),Z5600,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3071,Z6602,Z3071,Z3071⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1455,Z5215,Z1455,Z1455⟩,⟨Z2402,Z5765,Z2402,Z2402⟩,⟨Z3472,Z6832,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z7123,Z35⟩,⟨Z964,(R (R Z4865 u12 12) u76 76),Z964,Z964⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5345,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2681 52),Z6008,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4043 u12 12) u76 76),Z7705,(R u7 Z306 7)⟩,⟨(R Z1098 u54 54),Z4966,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6322,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z483,Z4454,Z483,Z483⟩,⟨(R u57 Z1248 57),(R Z5096 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z5623,Z2226,Z2226⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6680,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4766 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1516 62),Z5242,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5792,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3528,Z6886,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7265,(R u65 Z70 65)⟩,⟨(R u28 Z981 28),(R (R Z4884 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1873,Z5375,Z1873,Z1873⟩,⟨Z2761,Z6056,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z4121,Z7845,(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),Z5005,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2080 u103 103),Z5492,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2955 121),Z6390,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4607,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 Z1300 28),(R Z5151 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2247 36),Z5645,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3352,Z6732,Z3352,Z3352⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4788 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5274,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2505 u128 128),Z5821,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3586,Z6934,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3880,Z7370,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4908,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1922,Z5394,Z1922,Z1922⟩,⟨(R u63 Z2827 63),Z6174,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5031,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2128 121),Z5549,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6474,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,(R Z4683 u114 114),Z635,Z635⟩,⟨(R Z1391 u92 92),Z5190,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5738 u114 114),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3422,Z6764,Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R Z4808 u12 12) u76 76),Z859,Z859⟩,⟨Z1706,Z5293,Z1706,Z1706⟩,⟨Z2613,Z5848,Z2613,Z2613⟩,⟨Z3671,Z7009,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7070,(R u65 Z22 65)⟩,⟨(R Z914 u114 114),(R (R Z4850 u12 12) u76 76),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1773 36),Z5327,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2667 52),Z5974,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z290,(R (R Z4016 u12 12) u76 76),Z7605,Z290⟩,⟨Z1072,Z4944,Z1072,Z1072⟩,⟨(R Z1971 u110 110),Z5454,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u52 Z2885 52),Z6264,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z440,Z4308,Z440,Z440⟩,⟨Z1222,(R Z5067 u114 114),Z1222,Z1222⟩,⟨Z2207,Z5608,Z2207,Z2207⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6620,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z683,(R (R Z4749 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1471 u31 31) u61 61),Z5222,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),Z5771,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3491,Z6858,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,Z7149,(R u1 Z39 1)⟩,⟨Z969,(R (R (R Z4870 u12 12) u76 76) u114 114),Z969,Z969⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5349,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6020,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4068,Z7729,(R u7 Z314 7)⟩,⟨Z1103,Z4972,Z1103,Z1103⟩,⟨(R u36 Z2041 36),Z5476,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2940 57),Z6332,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4543,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),Z5111,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z5628,Z2234,Z2234⟩,⟨Z3319,Z6706,Z3319,Z3319⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4774 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u95 Z1580 95),Z5260,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2472,Z5799,Z2472,Z2472⟩,⟨Z3534,Z6890,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,Z7287,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1888,Z5379,Z1888,Z1888⟩,⟨Z2769,Z6076,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5500,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6408,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,(R Z4627 u114 114),Z599,Z599⟩,⟨Z1322,Z5167,Z1322,Z1322⟩,⟨Z2254,Z5708,Z2254,Z2254⟩,⟨Z3372,Z6743,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4792 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5279 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R Z5826 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,Z6951,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,Z7461,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,Z4918,Z1024,Z1024⟩,⟨Z1928,Z5399,Z1928,Z1928⟩,⟨(R u63 Z2839 63),Z6184,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨Z1197,Z5039,Z1197,Z1197⟩,⟨(R Z2157 u46 46),Z5568,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6492,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z649 u79 79),Z4704,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u28 Z1399 28),Z5198,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5745,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,Z6786,Z3428,Z3428⟩⟩,⟨⟨Z877,(R (R Z4818 u12 12) u76 76),Z877,Z877⟩,⟨(R u36 Z1723 36),(R Z5298 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 Z2622 52),(R Z5857 u114 114),(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3677,Z7026,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z7041,(R u1 Z7 1)⟩,⟨Z887,(R (R Z4827 u12 12) u76 76),Z887,Z887⟩,⟨Z1743,Z5304,Z1743,Z1743⟩,⟨Z2655,Z5866,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3978 u12 12) u76 76),Z7506,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5405 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2855,Z6208,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z404 1),Z4248,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1206,(R Z5045 u114 114),Z1206,Z1206⟩,⟨Z2166,Z5578,Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z6514,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R (R Z4734 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1409 28),Z5203,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2336,(R Z5755 u114 114),Z2336,Z2336⟩,⟨Z3449,Z6807,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7092,(R u65 Z28 65)⟩,⟨Z942,(R (R Z4857 u12 12) u76 76),Z942,Z942⟩,⟨(R (R Z1816 u100 100) u103 103),Z5336,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z5982,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z295,(R (R Z4030 u12 12) u76 76),Z7631,Z295⟩,⟨Z1077,Z4949,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,Z6292,Z2908,Z2908⟩⟩,⟨⟨Z460,Z4392,Z460,Z460⟩,⟨Z1227,Z5074,Z1227,Z1227⟩,⟨Z2219,Z5613,Z2219,Z2219⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6640,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4758 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),Z5233,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2420 63),(R Z5777 u114 114),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7164,(R u65 Z63 65)⟩,⟨(R u52 Z974 52),(R (R Z4876 u12 12) u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1833 36),Z5366,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6036,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4099 u114 114),Z7808,(R u71 Z319 71)⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z2070,Z5483,Z2070,Z2070⟩,⟨(R (R u57 Z2948 57) u61 61),Z6356,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z492 u76 76),Z4574,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5121 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z5636,Z2239,Z2239⟩,⟨Z3324,Z6717,Z3324,Z3324⟩⟩,⟨⟨Z798,(R (R Z4779 u12 12) u76 76),Z798,Z798⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),Z5266,(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,⟨Z2485,(R Z5805 u114 114),Z2485,Z2485⟩,⟨Z3550,Z6897,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7314,(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,(R (R Z4895 u12 12) u76 76),Z997,Z997⟩,⟨Z1902,Z5386,Z1902,Z1902⟩,⟨(R u126 Z2807 126),Z6108,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4200,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5017,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5515 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),Z6432,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,Z4642,Z620,Z620⟩,⟨Z1341,(R Z5178 u114 114),Z1341,Z1341⟩,⟨Z2271,Z5717,Z2271,Z2271⟩,⟨Z3384,Z6752,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4797 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5285,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6964,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,Z7050,(R u1 Z14 1)⟩,⟨Z901,(R (R Z4831 u12 12) u76 76),Z901,Z901⟩,⟨(R (R Z1761 u100 100) u114 114),Z5310,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2659,Z5956,Z2659,Z2659⟩⟩,⟨⟨Z268,(R (R Z3990 u12 12) u76 76),Z7517,Z268⟩,⟨Z1049,Z4932,Z1049,Z1049⟩,⟨Z1956,Z5412,Z1956,Z1956⟩,⟨(R Z2873 u127 127),Z6232,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4289 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,Z5052,Z1212,Z1212⟩,⟨(R Z2185 u110 110),Z5584,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3059 121),Z6522,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4742 u12 12) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5212,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2345 u110 110),Z5761,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3469,Z6818,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z7113,(R u65 Z32 65)⟩,⟨Z948,(R (R (R Z4862 u12 12) u76 76) u114 114),Z948,Z948⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5342,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z5998,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4038 u12 12) u76 76),Z7668,(R u7 Z302 7)⟩,⟨Z1084,Z4956,Z1084,Z1084⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6304,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z472,Z4430,Z472,Z472⟩,⟨Z1235,Z5081,Z1235,Z1235⟩,⟨Z2223,Z5618,Z2223,Z2223⟩,⟨(R u63 Z3228 63),Z6661,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4763 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1510 62),Z5239,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5786,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3521,Z6878,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7184,(R u65 Z67 65)⟩,⟨(R u28 Z978 28),(R (R Z4880 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5371,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2755,Z6045,Z2755,Z2755⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4111,Z7827,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5488 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4584,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1289 28),Z5148,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2243,(R Z5641 u114 114),Z2243,Z2243⟩,⟨Z3335,Z6723,Z3335,Z3335⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4784 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1606,(R Z5271 u114 114),Z1606,Z1606⟩,⟨(R (R Z2501 u110 110) u128 128),Z5814,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3581,Z6920,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3877,Z7336,(R Z188 u76 76)⟩,⟨(R Z1017 u92 92),(R (R Z4901 u12 12) u76 76),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1919 u103 103),(R Z5391 u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2821 u114 114),Z6148,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z365 71),Z4215,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5027,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5535,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6464,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨(R u95 Z1384 95),Z5185,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2291 u76 76),Z5725,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3390,Z6759,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4805 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5289,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2563 52),(R Z5840 u114 114),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3663,Z6976,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7063,(R u65 Z19 65)⟩,⟨Z911,(R (R Z4835 u12 12) u76 76),Z911,Z911⟩,⟨Z1765,(R Z5321 u114 114),Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z5968,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z287,(R (R Z4011 u12 12) u76 76),Z7557,Z287⟩,⟨Z1060,Z4939,Z1060,Z1060⟩,⟨Z1963,Z5433,Z1963,Z1963⟩,⟨(R (R Z2877 u103 103) u127 127),Z6244,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1219,Z5064,Z1219,Z1219⟩,⟨Z2189,(R Z5602 u114 114),Z2189,Z2189⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6604,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4746 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1464,(R Z5216 u114 114),Z1464,Z1464⟩,⟨(R u63 Z2404 63),Z5766,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3473,Z6833,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,Z7125,(R u1 Z36 1)⟩,⟨Z966,(R (R Z4866 u12 12) u76 76),Z966,Z966⟩,⟨(R u36 Z1825 36),(R Z5346 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6010,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4044 u12 12) u76 76),Z7707,(R u7 Z308 7)⟩,⟨(R Z1100 u54 54),Z4969,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1996 7),Z5473,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z6324,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z484,Z4455,Z484,Z484⟩,⟨Z1256,Z5102,Z1256,Z1256⟩,⟨Z2230,Z5625,Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6688,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4768 u12 12) u76 76),Z758,Z758⟩,⟨(R u62 Z1518 62),Z5243,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,Z5793,Z2454,Z2454⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7268,(R u65 Z71 65)⟩,⟨Z982,(R (R Z4885 u12 12) u76 76),Z982,Z982⟩,⟨Z1876,(R Z5376 u114 114),Z1876,Z1876⟩,⟨Z2764,Z6057,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z4123,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),(R Z5006 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5494 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z6392,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4610,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 Z1302 28),Z5153,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z5647,Z2248,Z2248⟩,⟨Z3353,Z6740,Z3353,Z3353⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4789 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u95 Z1640 95),Z5275,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5823 u114 114),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3589,Z6939,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3881,Z7396,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4910,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1923 u103 103),Z5395,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2830 63),Z6176,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4227,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5033,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z5557,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6476,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z644,(R Z4687 u114 114),Z644,Z644⟩,⟨(R u28 Z1395 28),Z5194,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2295,(R Z5739 u114 114),Z2295,Z2295⟩,⟨Z3424,Z6775,Z3424,Z3424⟩⟩,⟨⟨Z864,(R (R Z4809 u12 12) u76 76),Z864,Z864⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨(R u52 Z2617 52),Z5850,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3672,Z7010,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7078,(R u65 Z23 65)⟩,⟨(R Z915 u114 114),(R (R Z4852 u12 12) u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1791,Z5330,Z1791,Z1791⟩,⟨(R u52 Z2668 52),Z5976,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z291,(R (R Z4022 u12 12) u76 76),Z7608,Z291⟩,⟨Z1073,Z4945,Z1073,Z1073⟩,⟨(R Z1972 u110 110),Z5455,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2888,Z6268,Z2888,Z2888⟩⟩,⟨⟨Z447,(R Z4346 u114 114),Z447,Z447⟩,⟨Z1223,Z5068,Z1223,Z1223⟩,⟨Z2210,Z5609,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6628,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z689,(R (R Z4751 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1472 u61 61),Z5225,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z5772,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z6859,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,Z7152,(R u1 Z40 1)⟩,⟨Z970,(R (R Z4871 u12 12) u76 76),Z970,Z970⟩,⟨(R u36 Z1829 36),Z5350,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2719,Z6028,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z4082,Z7731,(R u7 Z315 7)⟩,⟨Z1105,(R Z4973 u114 114),Z1105,Z1105⟩,⟨(R u36 Z2042 36),Z5477,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2941 57),Z6334,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4562,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),Z5112,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z5629,Z2235,Z2235⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4775 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u95 Z1581 95),Z5261,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5800,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3545,Z6893,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7291,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1893,Z5380,Z1893,Z1893⟩,⟨Z2770,Z6080,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z341 7),(R Z4167 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5013,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5503,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2960 121),Z6420,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z602,Z4632,Z602,Z602⟩,⟨(R (R Z1336 u92 92) u94 94),Z5168,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),Z5709,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3373,Z6744,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5280,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z5828,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3596,Z6952,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,Z7469,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨Z1931,Z5400,Z1931,Z1931⟩,⟨(R u63 Z2840 63),Z6188,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5040,Z1198,Z1198⟩,⟨(R Z2159 u46 46),(R Z5573 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6502,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z651 u79 79),Z4709,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u28 Z1401 28),Z5199,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5748,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨Z879,(R (R (R Z4820 u12 12) u76 76) u114 114),Z879,Z879⟩,⟨(R u36 Z1724 36),(R Z5299 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2623 52),(R Z5858 u114 114),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3679,Z7028,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37624 ok37624)
