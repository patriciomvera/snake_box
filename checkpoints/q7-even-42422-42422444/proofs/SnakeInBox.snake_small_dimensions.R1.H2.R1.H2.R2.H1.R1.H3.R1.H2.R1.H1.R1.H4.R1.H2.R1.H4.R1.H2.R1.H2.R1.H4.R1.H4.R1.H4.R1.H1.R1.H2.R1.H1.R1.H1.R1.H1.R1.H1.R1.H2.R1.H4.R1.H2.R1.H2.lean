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
private def s26815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163071557696) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 954862083760619572) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 385041) (lf 6862963500321660567580) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 9150639002936354357302) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868826) (lf 1130517867088445482) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162439)) (node (node (lf 50031738724379) (lf 8043618178033072422952) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8634085144969901506636) (lf 1597507) (lf 1597507)) (node (lf 7584145509) (lf 7674728314962298044424) (lf 7584145509) (lf 7584145509)) (lf 3506557)) (node (node (lf 15235113123) (lf 8265060173910305767468) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 9150639026026098540640) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 7969687076654419230742) (lf 811091) (lf 811091)) (lf 112160655638556))) (node (node (node (lf 1409359877) (lf 128656551526476) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1008905279289163828) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 1130494776270176282) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 1204243) (lf 9150395794262824747036) (lf 1204243) (lf 1204243)) (node (lf 134152566636692) (lf 8633995066380284166208) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 1103496271203270726) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 18143888236557) (lf 8634058103580927934504) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778691653) (lf 8634058127770183745620) (lf 6778691653) (lf 6778691653)) (node (lf 1925227) (lf 6125012663782550487052) (lf 1925227) (lf 1925227)) (lf 954848888546885643)) (node (node (lf 6641602578041397330052) (lf 8855401020266358947884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 7453250305681208459296) (lf 1859763) (lf 1859763)) (lf 126455112319016))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 8633941017687197483062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 1103496268653133856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277089)) (node (node (lf 46732801122323) (lf 954848889621086236) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405158271735988264) (lf 8486484164185122619456) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 7181475939) (lf 6124949611188743929864) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 86321998758028) (lf 7527082324569524437036) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503909063) (lf 1008923970986836054) (lf 15503909063) (lf 15503909063)) (node (lf 16175177933) (lf 7453232280287582666764) (lf 16175177933) (lf 16175177933)) (lf 1080958476085461003)) (node (node (lf 100066833784994) (lf 8634112148975479734316) (lf 100066833784994) (lf 100066833784994)) (node (lf 1958091) (lf 1130514566271811592) (lf 1958091) (lf 1958091)) (node (lf 7986667575) (lf 7969930278730879074340) (lf 7986667575) (lf 7986667575)) (lf 136350985551916))) (node (node (node (lf 1155085) (lf 16643981412) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 8265105215404137693238) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930391) (lf 1130525563267301412) (lf 136904298930391) (lf 136904298930391)) (lf 3178801)) (node (node (lf 954862087519248530) (lf 8855491083462813499420) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575925) (lf 7896161338824648720460) (lf 4362575925) (lf 4362575925)) (node (lf 7449927719) (lf 7453160220494521352200) (lf 7449927719) (lf 7449927719)) (lf 3375473)) (node (node (lf 12886220956) (lf 9150404810258172526636) (lf 12886220956) (lf 12886220956)) (node (lf 5973254153) (lf 1035947767908565082) (lf 5973254153) (lf 5973254153)) (node (lf 7584210993) (lf 7674521155976508391444) (lf 7584210993) (lf 7584210993)) (lf 116554944118795)) (node (node (lf 335909) (lf 8265006135112823734324) (lf 335909) (lf 335909)) (node (lf 1728595) (lf 792710508083281932) (lf 1728595) (lf 1728595)) (node (lf 958525) (lf 8191291225207982391364) (lf 958525) (lf 958525)) (lf 112162400469046)))) (node (node (node (node (lf 548883) (lf 123158187999296) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 8043744285419708792884) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 1130493676490096662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178761)) (node (node (lf 385055) (lf 7895981168451274506268) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 8043744288718243676218) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 1130512369932877872) (lf 53332690034775) (lf 53332690034775)) (lf 3260747)) (node (node (lf 85232590831888008332066826) (lf 864783494143279144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1080976068271964236) (lf 13624713411) (lf 13624713411)) (node (lf 8121098343) (lf 7674755336560062316552) (lf 8121098343) (lf 8121098343)) (lf 3408255)) (node (node (lf 55528357437477) (lf 9150503889449974857772) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 1117019159478976612) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 7969786155846221561878) (lf 2056437) (lf 2056437)) (lf 10469802012))) (node (node (node (lf 2483134469) (lf 119860995244116) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 9150593965840568942644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311441748119) (lf 1130514567479771162) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 3422773267) (lf 9150404801462079504412) (lf 3422773267) (lf 3422773267)) (node (lf 16577388711) (lf 954868680830386240) (lf 16577388711) (lf 16577388711)) (node (lf 1585320401457315920) (lf 1130517869235929162) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063)) (node (node (lf 10477894764999764770828) (lf 9150593959243499175976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 116561924366530) (lf 1035944469373681748) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630363545429098538) (lf 7969687071156861091852) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774711497837576199)) (node (node (lf 810742502000967812) (lf 8486484153190006341676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886822541) (lf 1130491476527284232) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 7231871364596804927524) (lf 991349) (lf 991349)) (lf 98967589650476))) (node (node (node (lf 581639) (lf 126458467762266) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8265060179407863906358) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 1130534359092019232) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 10182836931262867980292) (lf 8634040082585348653084) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 8486511185782886891584) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772475619) (lf 7674476113383164837896) (lf 15772475619) (lf 15772475619)) (lf 3457381)) (node (node (lf 6375612447) (lf 8264952087519248678956) (lf 6375612447) (lf 6375612447)) (node (lf 581701) (lf 1035945568885309526) (lf 581701) (lf 581701)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999)) (lf 1080962874132037643)) (node (node (lf 126456052375714) (lf 9150638997438796218412) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978771065159878) (lf 1130522262853320712) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781975) (lf 7969885243834116915238) (lf 16577781975) (lf 16577781975)) (lf 112162266251316))) (node (node (node (lf 81000833945388945089052676) (lf 131957099724906) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607913) (lf 9150548930943806783542) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354476007638) (lf 1130511269750145062) (lf 136354476007638) (lf 136354476007638)) (lf 3473717)) (node (node (lf 10256632915856606773254) (lf 7895981175048344272936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074909) (lf 9150539935839179931724) (lf 4094074909) (lf 4094074909)) (node (lf 131407143526567) (lf 7453178234893030866952) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)) (node (node (lf 1335331) (lf 9150422824656682041388) (lf 1335331) (lf 1335331)) (node (lf 663561) (lf 8634112174264247173210) (lf 663561) (lf 663561)) (node (lf 132507192107185) (lf 8191048004439824875540) (lf 132507192107185) (lf 132507192107185)) (lf 1053962166686400523)) (node (node (lf 97318121824421) (lf 9150449850652492824628) (lf 97318121824421) (lf 97318121824421)) (node (lf 5704933395) (lf 1130517865075179532) (lf 5704933395) (lf 5704933395)) (node (lf 16779215084) (lf 8191327255104513048646) (lf 16779215084) (lf 16779215084)) (lf 12214632502)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (node (lf 128654404575394) (lf 8855401024664405458996) (lf 128654404575394) (lf 128654404575394)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (lf 3178765)) (node (node (lf 3288473613) (lf 8633850931400998748188) (lf 3288473613) (lf 3288473613)) (node (lf 4094074901) (lf 1116994970223149114) (lf 4094074901) (lf 4094074901)) (node (lf 6376087639) (lf 1103500667773452336) (lf 6376087639) (lf 6376087639)) (lf 3440973)) (node (node (lf 120409073885339) (lf 7896161319033439420456) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 9150666036628746534988) (lf 15235342531) (lf 15235342531)) (node (lf 8121098341) (lf 6124985642184786214924) (lf 8121098341) (lf 8121098341)) (lf 10469212171)) (node (node (lf 88253503491431971867082756) (lf 8634031084182186917932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920104516) (lf 8855491124144743727206) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 6272631660065350516762) (lf 2056439) (lf 2056439)) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 128657088397396) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672459788) (lf 1116991671688265780) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119311441649815) (lf 1103472079396962336) (lf 119311441649815) (lf 119311441649815)) (lf 3277083)) (node (node (lf 14161191059) (lf 7822284264148849655836) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 9150539929242110165056) (lf 8120623157) (lf 8120623157)) (node (lf 123710025179345) (lf 1103500669920936016) (lf 123710025179345) (lf 123710025179345)) (lf 3440987)) (node (node (lf 10478020867438799912972) (lf 8634112146776456478760) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234498250) (lf 7969714092754625363980) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 864785690750451723)) (node (node (lf 88858040197222780681601030) (lf 8486511174787770613804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 1103473177297993736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 8191120070829955956772) (lf 2040053) (lf 2040053)) (lf 112161729380396))) (node (node (node (lf 11275411588) (lf 15033204832) (lf 11275411588) (lf 11275411588)) (node (lf 7449468971) (lf 7896161326730020814902) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 117108525670547) (lf 8634085118581622439964) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 1053947873035321408) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 8634112172065223917654) (lf 5436399625) (lf 5436399625)) (node (lf 7449960495) (lf 7674728317161321299980) (lf 7449960495) (lf 7449960495)) (lf 102261292744715)) (node (node (lf 22542605918217) (lf 819754094939258932) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1130485979237498892) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7969885249331675054128) (lf 2039929) (lf 2039929)) (lf 123157382692916))) (node (node (node (lf 112711552966797) (lf 6641584557038233780252) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130517866820010022) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 84023517546408279781031942) (lf 8633850937998068514856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1573050) (lf 9150548943038434689100) (lf 1573050) (lf 1573050)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 9150639022727563657306) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 7453250299084138692628) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131948912345099)) (node (node (lf 792726454291169416) (lf 8265060178308352278580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916739) (lf 1130488178797658132) (lf 14295916739) (lf 14295916739)) (lf 25636487262) (lf 112162668904506)))) (node (node (node (node (lf 1597603) (lf 119860458373196) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1130534358420930582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383)) (node (node (lf 5435957257) (lf 7822230220953321111580) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 7822338327135587500096) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321435) (lf 1103496271069052996) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 119859250954395) (lf 8634031081983163662376) (lf 119859250954395) (lf 119859250954395)) (node (lf 1613893) (lf 8634040113371674230868) (lf 1613893) (lf 1613893)) (node (lf 827433) (lf 7453151215494289850380) (lf 827433) (lf 827433)) (lf 15704342539)) (node (node (lf 99517413531813) (lf 8265105209906579554348) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323595) (lf 137999045009434) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 7305793443383040573466) (lf 2056419) (lf 2056419)) (lf 105564391079976))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1130500274231050272) (lf 122609976533143) (lf 122609976533143)) (lf 3522845)) (node (node (lf 12013756563) (lf 8265060165114212745244) (lf 12013756563) (lf 12013756563)) (node (lf 4362510377) (lf 8634040102376557953088) (lf 4362510377) (lf 4362510377)) (node (lf 123709958062240) (lf 1130534363252768862) (lf 123709958062240) (lf 123709958062240)) (lf 3211615)) (node (node (lf 88521223348365) (lf 9150638995239772962856) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 981902373222563926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444022773874507946) (lf 7969732107153134878732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1008900880973791243)) (node (node (lf 100616656707747) (lf 1035922479141126188) (lf 100616656707747) (lf 100616656707747)) (node (lf 1827025) (lf 1103478674856214536) (lf 1827025) (lf 1827025)) (node (lf 991351) (lf 8781532974780047196196) (lf 991351) (lf 991351)) (lf 11543543852))) (node (node (node (lf 106507) (lf 136354475212896) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 8486457137089800208438) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 1103496268921569316) (lf 8120901717) (lf 8120901717)) (lf 3440941)) (node (node (lf 117110136348821) (lf 1116978477548732444) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575931) (lf 9150620994035402981440) (lf 4362575931) (lf 4362575931)) (node (lf 13134604253569890156580) (lf 5682272789415183171592) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539307)) (node (node (lf 87046201075363972919820304) (lf 8264961094718503436332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973352517) (lf 9150666042126304673878) (lf 5973352517) (lf 5973352517)) (node (lf 16175194343) (lf 8191291194421656813580) (lf 16175194343) (lf 16175194343)) (lf 112156897542155)) (node (node (lf 335911) (lf 7527136372163099492404) (lf 335911) (lf 335911)) (node (lf 16174948557) (lf 738667312554737676) (lf 16174948557) (lf 16174948557)) (node (lf 16712106200) (lf 7674737355146901635140) (lf 16712106200) (lf 16712106200)) (lf 131953475846196))) (node (node (node (lf 112161730035853) (lf 8264898035527627112476) (lf 112161730035853) (lf 112161730035853)) (node (lf 12282405043) (lf 1035927976699265078) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 1130500274902138922) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 117659959222418) (lf 8043591156435308150824) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575921) (lf 8634058123372137234508) (lf 4362575921) (lf 4362575921)) (node (lf 1071983720075411622) (lf 7453250292487068925960) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391869)) (node (node (lf 11476983971) (lf 8633941012189639344172) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519691862294538) (lf 1117015860944076896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 958547) (lf 8191246162823429537812) (lf 958547) (lf 958547)) (lf 92369446043676)) (node (node (lf 96768365985928) (lf 9150503893848021368884) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430134419) (lf 1130500273425743892) (lf 14430134419) (lf 14430134419)) (lf 3219847) (lf 126456320278586))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 8486457135990288580660) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 1103469879702585366) (lf 46734814781461) (lf 46734814781461)) (lf 3416479)) (node (node (lf 253963) (lf 7084324429206577840156) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 9150449853951027707962) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331803290) (lf 1130525563669954602) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260743)) (node (node (lf 50031738740763) (lf 8486340035802906968104) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 8121016421) (lf 7969876220142187741192) (lf 8121016421) (lf 8121016421)) (lf 3539325)) (node (node (lf 1351717) (lf 918828888695078956) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 9150666047623862812768) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987)) (lf 117658213859356))) (node (node (node (lf 2483101701) (lf 131955086458956) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 8486511179185817124916) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232641372183) (lf 1130496975293464602) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 1130517868967493702) (lf 53332690018337) (lf 53332690018337)) (lf 3473749)) (node (node (lf 15944730714125) (lf 8855419032465845207080) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 85768618082315)) (node (node (lf 810742502202319010) (lf 9150548925446248644652) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691)) (lf 128654135607336))) (node (node (node (lf 73735) (lf 136353804124246) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 7822338321638029361206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061472918) (lf 1130517866417356832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178789)) (node (node (lf 29139004465157) (lf 8486457122796149047324) (lf 29139004465157) (lf 29139004465157)) (node (lf 1405189058732654632) (lf 8634058116775067467840) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6778806339) (lf 6272523563778688778248) (lf 6778806339) (lf 6778806339)) (lf 3375461)) (node (node (lf 87971467526284) (lf 7822230229749414133804) (lf 87971467526284) (lf 87971467526284)) (node (lf 126458200121538) (lf 8634085150467459645526) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177901) (lf 7231889365801174908940) (lf 16175177901) (lf 16175177901)) (lf 918833285130780683)) (node (node (lf 126455112851618) (lf 8855473077860397006892) (lf 126455112851618) (lf 126455112851618)) (node (lf 1827015) (lf 1103496267042521096) (lf 1827015) (lf 1827015)) (node (lf 16712130791) (lf 8191291207615796346916) (lf 16712130791) (lf 16712130791)) (lf 100067638165556))) (node (node (node (lf 42333143932933) (lf 128658296356966) (lf 42333143932933) (lf 42333143932933)) (node (lf 106114751766697) (lf 963870382527004726) (lf 106114751766697) (lf 106114751766697)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (lf 3211569)) (node (node (lf 954862087049461892) (lf 9150638988642703196188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 8043735291414593568844) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 7674521149379438624776) (lf 7986798631) (lf 7986798631)) (lf 3457393)) (node (node (lf 15033704604) (lf 7084387488397454164012) (lf 15033704604) (lf 15033704604)) (node (lf 565257) (lf 1053962166686482522) (lf 565257) (lf 565257)) (node (lf 62129856716849) (lf 7305604288900155785236) (lf 62129856716849) (lf 62129856716849)) (lf 1053958868151468043)) (node (node (lf 3288670217) (lf 864790091213045812) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 8781587035567761784900) (lf 25502318652) (lf 25502318652)) (lf 117659958689846)))) (node (node (node (node (lf 548899) (lf 12885721152) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 8265105214304626065460) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308436063486509076) (lf 1130496975025029142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227913)) (node (node (lf 9961448981879765155846) (lf 8043555121041219354652) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1482805) (lf 8265105217603160948794) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 1130514568956166192) (lf 6510338139) (lf 6510338139)) (lf 3342667)) (node (node (lf 85232590957989897477251082) (lf 7822338313941447966760) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 1117004865827799116) (lf 14161584323) (lf 14161584323)) (node (lf 925799) (lf 7969930263337716285448) (lf 925799) (lf 925799)) (lf 3441023)) (node (node (lf 55528894308389) (lf 7896161321232462676012) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1080992560946430052) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 7969876227838769135638) (lf 2007267) (lf 2007267)) (lf 126454307012636))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (node (lf 11068316686594672508964) (lf 1035926877187637300) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 135804653084887) (lf 1130517866014703642) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 10134659219) (lf 7084387479601361141788) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 8486457142587358347328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401457315872) (lf 999910175803162698) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599)) (node (node (lf 10478020867438799962132) (lf 1035920280117870632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 954875284410613892) (lf 1053958868151599188) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 8781343810401557757964) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 774711497837576203)) (node (node (lf 810742502202318980) (lf 8634058105779951190060) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062963875027697860) (lf 1103472077786349576) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 7231889378995314442276) (lf 958565) (lf 958565)) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 128657491050586) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 918834386253217846) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 8486484144393913319452) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414163272303001642) (lf 8634085138372831739968) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 2080595991) (lf 810742497637990444) (lf 2080595991) (lf 2080595991)) (node (lf 4765294601) (lf 1053959967663226966) (lf 4765294601) (lf 4765294601)) (node (lf 7584211051) (lf 8191120057635816423436) (lf 7584211051) (lf 7584211051)) (lf 1116991671687872523)) (node (node (lf 1384489) (lf 9150666019036560490540) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 1130525561388253192) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 7969930279830390702118) (lf 16577781943) (lf 16577781943)) (lf 116560312827956))) (node (node (node (lf 81000834017446539126980612) (lf 136355146301546) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944616) (lf 8265123229802647207990) (lf 105564995944616) (lf 105564995944616)) (node (lf 136354476007636) (lf 1130512369261789222) (lf 136354476007636) (lf 136354476007636)) (lf 3522869)) (node (node (lf 10256777031044682629126) (lf 8043555127638289121320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 8043744298613848326220) (lf 4094009373) (lf 4094009373)) (node (lf 127008828350631) (lf 6125039683181291503624) (lf 127008828350631) (lf 127008828350631)) (lf 3424627)) (node (node (lf 2617548835) (lf 7527136367765052981292) (lf 2617548835) (lf 2617548835)) (node (lf 729097) (lf 8855473103149164445786) (lf 729097) (lf 729097)) (node (lf 132507057660081) (lf 7969714097152671875092) (lf 132507057660081) (lf 132507057660081)) (lf 123152013983755)) (node (node (lf 92919941079177) (lf 7822338320538517733428) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 1130525561656688652) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 8781650087062056714310) (lf 210014640652382) (lf 210014640652382)) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (node (lf 128655344107691) (lf 9150548929844295155764) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311307415701) (lf 1130514567211335702) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 5435957261) (lf 9150359765465805717532) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 8634112156672061128762) (lf 3557072917) (lf 3557072917)) (node (lf 6376087583) (lf 1103503966308384816) (lf 6376087583) (lf 6376087583)) (lf 3457357)) (node (node (lf 120409073868947) (lf 8043735271623384268840) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 8043744303011894837332) (lf 14161633475) (lf 14161633475)) (node (lf 925797) (lf 6272559594774731063308) (lf 925797) (lf 925797)) (lf 14227767307)) (node (node (lf 95119098552483) (lf 8855392013067104190508) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495239061920104460) (lf 9150639029324633423974) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 7969732114849716273178) (lf 2023651) (lf 2023651)) (lf 94569274638376))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8634112153373526245428) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415255) (lf 1130493677161185312) (lf 135804250415255) (lf 135804250415255)) (lf 3326235)) (node (node (lf 10403111059) (lf 864776897073512476) (lf 10403111059) (lf 10403111059)) (node (lf 4362526761) (lf 8043744292016778559552) (lf 4362526761) (lf 4362526761)) (node (lf 123710025179297) (lf 1130525566220091472) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 88521223397525) (lf 8855473075661373751336) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366468) (lf 9150639019429028773972) (lf 116561924366468) (lf 116561924366468)) (node (lf 9224444023324234498218) (lf 6272631652368769122316) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 918828887084204043)) (node (node (lf 88859811084653856798556166) (lf 8634085127377715462188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 1130494775062216712) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007253) (lf 7305793448880598712356) (lf 2007253) (lf 2007253)) (lf 116559775957036))) (node (node (node (lf 1122436) (lf 126458870415456) (lf 1122436) (lf 1122436)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 1103489671851704356) (lf 8120901719) (lf 8120901719)) (lf 3309867)) (node (node (lf 117110136283283) (lf 1035913683048103964) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824091) (lf 1116998268758032448) (lf 12550824091) (lf 12550824091)) (node (lf 1053968771877191842) (lf 7674512142180183867400) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3441003)) (node (node (lf 53330676293661) (lf 7822239236948668891180) (lf 53330676293661) (lf 53330676293661)) (node (lf 729159) (lf 8855473100950141190230) (lf 729159) (lf 729159)) (node (lf 13503521126143666995246) (lf 7969876222341210996748) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1053944574500093963)) (node (node (lf 3288670247) (lf 8855256909476329340980) (lf 3288670247) (lf 3288670247)) (node (lf 7584096337) (lf 1130488178260787212) (lf 7584096337) (lf 7584096337)) (node (lf 991321) (lf 7969930285327948841008) (lf 991321) (lf 991321)) (lf 12080414772))) (node (node (node (lf 94568470126724) (lf 6862945485923151052828) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691421747) (lf 1008906378800791606) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1130522264866586662) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277113)) (node (node (lf 118209782145171) (lf 8855211866882985787432) (lf 118209782145171) (lf 118209782145171)) (node (lf 1573046) (lf 8265123241897275113548) (lf 1573046) (lf 1573046)) (node (lf 135805189808295) (lf 7231871349203642138632) (lf 135805189808295) (lf 135805189808295)) (lf 3187075)) (node (node (lf 11476967587) (lf 8265006130714777223212) (lf 11476967587) (lf 11476967587)) (node (lf 12175256454401242972170) (lf 9150666044325327929434) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132507124760752) (lf 8191237155624174780436) (lf 132507124760752) (lf 132507124760752)) (lf 136347495727115)) (node (node (lf 96768366002340) (lf 918833286741590068) (lf 96768366002340) (lf 96768366002340)) (node (lf 14295916691) (lf 1130491477332590612) (lf 14295916691) (lf 14295916691)) (lf 3162371) (lf 119859250413626)))) (node (node (node (node (lf 106663500726404) (lf 123158993305676) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 8634058110177997701172) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098995421161226388) (lf 1130491477735243802) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211535)) (node (node (lf 3288604689) (lf 810733701544968220) (lf 3288604689) (lf 3288604689)) (node (lf 134152566751396) (lf 7896125303430559924288) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101321431) (lf 1130525565414785092) (lf 15101321431) (lf 15101321431)) (lf 3342673)) (node (node (lf 119859250946194) (lf 8043744278822639026216) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042021443) (lf 8855401042256591503444) (lf 55531042021443) (lf 55531042021443)) (node (lf 991345) (lf 7674512144379207122956) (lf 991345) (lf 991345)) (lf 16643981319)) (node (node (lf 95119098552453) (lf 963864884968865836) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 138004682154094) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 7969885237237047148570) (lf 2056403) (lf 2056403)) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 14362116182) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 9150666023434607001652) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061571270) (lf 1103490771094913056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178785)) (node (node (lf 14161240211) (lf 8486421093999130017820) (lf 14161240211) (lf 14161240211)) (node (lf 8120705077) (lf 9150548936441364922432) (lf 8120705077) (lf 8120705077)) (node (lf 123709957996704) (lf 5460866824533992112136) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 9150666016837537234984) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430036163) (lf 8634058128869695373398) (lf 14430036163) (lf 14430036163)) (node (lf 16175177963) (lf 8191093036038052151308) (lf 16175177963) (lf 16175177963)) (lf 94564711235595)) (node (node (lf 127004935774371) (lf 1053936877919043628) (lf 127004935774371) (lf 127004935774371)) (node (lf 1958097) (lf 1130500272620437512) (lf 1958097) (lf 1958097)) (node (lf 974951) (lf 8191246171619522560036) (lf 974951) (lf 974951)) (lf 126455380754476))) (node (node (node (lf 221195) (lf 15435874404) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 8634031089679745056822) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120967257) (lf 1130517866685792292) (lf 8120967257) (lf 8120967257)) (lf 3457325)) (node (node (lf 117110136283269) (lf 8634112140179386712092) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124085) (lf 8855491103254022799424) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 10625756967207516225552) (lf 819749696892747820) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 663621) (lf 1008926170010091610) (lf 663621) (lf 663621)) (node (lf 131957436268774) (lf 8191327223218675843084) (lf 131957436268774) (lf 131957436268774)) (lf 1053954470104891403)) (node (node (lf 3288670245) (lf 7822284277342989189172) (lf 3288670245) (lf 3288670245)) (node (lf 16175079633) (lf 1130493675819008012) (lf 16175079633) (lf 16175079633)) (node (lf 2056427) (lf 7969885260326791331908) (lf 2056427) (lf 2056427)) (lf 136351522422836))) (node (node (node (lf 918828892453707908) (lf 8855193845887406506012) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550840499) (lf 1053942375477182518) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 1130512369530224682) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 14362787991) (lf 810740298614734888) (lf 14362787991) (lf 14362787991)) (node (lf 4362477601) (lf 9150566957436944203852) (lf 4362477601) (lf 4362477601)) (node (lf 1108012517094375590) (lf 7969786148149640167432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3416479)) (node (node (lf 12013854883) (lf 9150449846254446313516) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 8634112177562782056544) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 8191291198819703324692) (lf 974947) (lf 974947)) (lf 94568469331996)) (node (node (lf 1400875) (lf 7896161325630509187124) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (lf 3252619) (lf 128655343566906))))) (node (node (node (node (node (lf 286725) (lf 117660629778496) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 8634031088580233429044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623812) (lf 1130491477466808342) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3482023)) (node (node (lf 385035) (lf 7527046286976412385308) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 8265060181606887161914) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 1130534359763107882) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195211)) (node (node (lf 50031738707987) (lf 8633913988392851816488) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1035940071327170636) (lf 5033746499) (lf 5033746499)) (node (lf 843877) (lf 7674737322161552801800) (lf 843877) (lf 843877)) (lf 3359103)) (node (node (lf 55528894275619) (lf 8486421102795223040044) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173263995074) (lf 1053968763756265572) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13651122103079349665842) (lf 7231862349700968775702) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119857237147676))) (node (node (node (lf 4630585349) (lf 136353133035596) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8634085131775761973300) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 1130500273828397082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 1812111379) (lf 819740900799725596) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 7896161332227578953792) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 1130525565549002822) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 18143888187405) (lf 9150566937645734903848) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 8634085149367948017748) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830516477995) (lf 7305604284502109274124) (lf 58830516477995) (lf 58830516477995)) (lf 1053928081825431559)) (node (node (lf 774711505958748292) (lf 8265123224305089069100) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724033677) (lf 1130488177992351752) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 8191291205416773091360) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131952670539816))) (node (node (node (lf 188423) (lf 123159932829786) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 7896125297933001785398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 1103500666699710496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 46732801187861) (lf 8634031075386093895708) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9150566950839874437184) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 7231754255613330292744) (lf 6778806307) (lf 6778806307)) (lf 3391845)) (node (node (lf 2214846491) (lf 7896017206044386557996) (lf 2214846491) (lf 2214846491)) (node (lf 5436399685) (lf 8855446079352376918102) (lf 5436399685) (lf 5436399685)) (node (lf 15906480301) (lf 7305676342096147333132) (lf 15906480301) (lf 15906480301)) (lf 98962757812235)) (node (node (lf 1035927981128999074) (lf 9150620983040286703660) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1958087) (lf 1130517864806744072) (lf 1958087) (lf 1958087)) (node (lf 16712130775) (lf 8781650068370359042084) (lf 16712130775) (lf 16712130775)) (lf 102266661453876))) (node (node (node (lf 42334217805837) (lf 131956831289446) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833321) (lf 8486466144289054965814) (lf 132503030833321) (lf 132503030833321)) (node (lf 123159866687700) (lf 1130496976098770982) (lf 123159866687700) (lf 123159866687700)) (lf 3309873)) (node (node (lf 7822230220957683957892) (lf 6641602578033813061672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 8486457149184428113996) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 7969669054559328321544) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 123158188531868) (lf 7896044227642150830124) (lf 123158188531868) (lf 123158188531868)) (node (lf 729169) (lf 1080983764853358682) (lf 729169) (lf 729169)) (node (lf 7583965233) (lf 7674539170375017906196) (lf 7583965233) (lf 7583965233)) (lf 1053959967663112203)) (node (node (lf 401449) (lf 8486367063997741006900) (lf 401449) (lf 401449)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 7969930297422576746566) (lf 2056429) (lf 2056429)) (lf 119858981978166)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456722931776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 963869283015376948) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530437) (lf 1103478675795738646) (lf 119311307530437) (lf 119311307530437)) (lf 3260681)) (node (node (lf 1140957193) (lf 774704904525938716) (lf 1140957193) (lf 1140957193)) (node (lf 3557187605) (lf 8634040099078023069754) (lf 3557187605) (lf 3557187605)) (node (lf 6510338135) (lf 1103496269726875696) (lf 6510338135) (lf 6510338135)) (lf 3375437)) (node (node (lf 85232590957988797898440714) (lf 8043699242826365239336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 991335) (lf 8191291192222633558024) (lf 991335) (lf 991335)) (lf 3473791)) (node (node (lf 55528894341157) (lf 954857685714108460) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1117021358502264932) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 7969930271034297679894) (lf 2007251) (lf 2007251)) (lf 128653330300956))) (node (node (node (lf 4630814725) (lf 14227898452) (lf 4630814725) (lf 4630814725)) (node (lf 11068316686594672508940) (lf 1053941275965554740) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122610110881943) (lf 1130525562596212762) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 10403094675) (lf 8043618171436002656284) (lf 10403094675) (lf 10403094675)) (node (lf 4362526773) (lf 8634031095177303195712) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401457250336) (lf 1130525565817438282) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 10478020867438799962124) (lf 1080956277062664232) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112163408068740) (lf 1117009263874310228) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630361895557480490) (lf 6272613637970259607564) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749693805658123)) (node (node (lf 56628540153895) (lf 8855419034664868462636) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 1130493675550572552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958549) (lf 7453250307880231714852) (lf 958549) (lf 958549)) (lf 102266124582956))) (node (node (node (lf 2751602697) (lf 131956025983066) (lf 2751602697) (lf 2751602697)) (node (lf 7449485359) (lf 8633995060882726027318) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130496975964553252) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 10182981059645553156100) (lf 8634058096983858167836) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1414163272303001626) (lf 9150593972437638709312) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 6375596059) (lf 8486313016404165951532) (lf 6375596059) (lf 6375596059)) (node (lf 5973352519) (lf 1080981565830103126) (lf 5973352519) (lf 5973352519)) (node (lf 7584211047) (lf 7969786150348663422988) (lf 7584211047) (lf 7584211047)) (lf 864793387331960843)) (node (node (lf 26940786663461) (lf 7822239241346715402292) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223437) (lf 1130534357481406472) (lf 6510223437) (lf 6510223437)) (node (lf 16577650871) (lf 7969876238833885413418) (lf 16577650871) (lf 16577650871)) (lf 117659824472116))) (node (node (node (lf 95118293049477) (lf 136355548954736) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953275011240) (lf 981884781036519478) (lf 131953275011240) (lf 131953275011240)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (lf 3178809)) (node (node (lf 10256777044238822162438) (lf 8264916056523206393896) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953542839) (lf 8265105227498765598796) (lf 12953542839) (lf 12953542839)) (node (lf 135805726941383) (lf 6125057697579801018376) (lf 135805726941383) (lf 135805726941383)) (lf 3506547)) (node (node (lf 2885984291) (lf 7822284272944942678060) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 132507124990160) (lf 7231862348601457147924) (lf 132507124990160) (lf 132507124990160)) (lf 1053965465221333003)) (node (node (lf 97318121824393) (lf 7896125296833490157620) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 1130534357749841932) (lf 14430150867) (lf 14430150867)) (node (lf 25636552814) (lf 8781623070961850581072) (lf 25636552814) (lf 25636552814)) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 116561923440716) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 8265123228703135580212) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1098997070630109380) (lf 1130517865746268182) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244301)) (node (node (lf 2214731785) (lf 7084360458003596869660) (lf 2214731785) (lf 2214731785)) (node (lf 33538661720085) (lf 8855473085556978401338) (lf 33538661720085) (lf 33538661720085)) (node (lf 12913153249393756520478) (lf 1130525564072607792) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3490125)) (node (node (lf 102265051635858) (lf 954855486690852904) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235375299) (lf 8265105231896812109908) (lf 15235375299) (lf 15235375299)) (node (lf 991333) (lf 7231790286609372577804) (lf 991333) (lf 991333)) (lf 819211)) (node (node (lf 99517145063587) (lf 9150539918246993887276) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495237412451287052) (lf 9150666050922397696102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 7231889373497756303386) (lf 2023635) (lf 2023635)) (lf 98967321215016))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 8855473082258443518004) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 1130494776672829472) (lf 118211661586583) (lf 118211661586583)) (lf 3473693)) (node (node (lf 12013723795) (lf 8633941003393546321948) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 8265105220901695832128) (lf 8120705079) (lf 8120705079)) (node (lf 123709622460577) (lf 1130534362313244752) (lf 123709622460577) (lf 123709622460577)) (lf 3490139)) (node (node (lf 88521223397517) (lf 9150620980841263448104) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 9150666041026793046100) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 7231862344203410636812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954857684640038923)) (node (node (lf 88859811120685952419553286) (lf 8855446056262632734764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712331) (lf 1103475376321282056) (lf 1712331) (lf 1712331)) (node (lf 2007221) (lf 7674728330355460833316) (lf 2007221) (lf 2007221)) (lf 117659287601196))) (node (node (node (lf 11275411588) (lf 128657893703776) (lf 11275411588) (lf 11275411588)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 1130512369127571492) (lf 6510288981) (lf 6510288981)) (lf 3375405)) (node (node (lf 99516339626117) (lf 1053928081826021404) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550758555) (lf 8634112159970596012096) (lf 12550758555) (lf 12550758555)) (node (lf 6778806341) (lf 7969660047360073564168) (lf 6778806341) (lf 6778806341)) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 7896026213243641315372) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973270537) (lf 9150621006130030886998) (lf 5973270537) (lf 5973270537)) (node (lf 132507192090855) (lf 7674737324360576057356) (lf 132507192090855) (lf 132507192090855)) (lf 105559827677195)) (node (node (lf 26940786663433) (lf 9150404814656219037748) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755344) (lf 720652914045222924) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712122612) (lf 8191327243009885143088) (lf 16712122612) (lf 16712122612)) (lf 126455917625396))) (node (node (node (lf 112160656171140) (lf 7527028272577902870556) (lf 112160656171140) (lf 112160656171140)) (node (lf 3959857203) (lf 8634085132875273601078) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 1130525563401519142) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309881)) (node (node (lf 12215050386) (lf 9150359772062875484200) (lf 12215050386) (lf 12215050386)) (node (lf 1523894) (lf 981896875664425036) (lf 1523894) (lf 1523894)) (node (lf 1108016365720846534) (lf 7305658325498614562824) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3219847)) (node (node (lf 12013838499) (lf 864785693166534700) (lf 12013838499) (lf 12013838499)) (node (lf 12175328511995280900106) (lf 1035951066443448416) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506990543024) (lf 7453376399873705295892) (lf 132506990543024) (lf 132506990543024)) (lf 1080992560946429959)) (node (node (lf 92919873962120) (lf 8486421107193269551156) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698602707) (lf 1130494775867523092) (lf 14698602707) (lf 14698602707)) (lf 3187075) (lf 123157785346106)))) (node (node (node (node (lf 1089541) (lf 13691027532) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8855419039062914973748) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070629994644) (lf 1103472078994309146) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244303)) (node (node (lf 5436088337) (lf 8486313007608072929308) (lf 5436088337) (lf 5436088337)) (node (lf 134152566751380) (lf 8043699256020504772672) (lf 134152566751380) (lf 134152566751380)) (node (lf 14967070935) (lf 1130534361507938372) (lf 14967070935) (lf 14967070935)) (lf 3375445)) (node (node (lf 1286173) (lf 8265123222106065813544) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 9150548947436481200212) (lf 5704884293) (lf 5704884293)) (node (lf 925737) (lf 7969660049559096819724) (lf 925737) (lf 925737)) (lf 16643981323)) (node (node (lf 99517145063557) (lf 8486466138791496826924) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871749) (lf 1130480481410842632) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 8191327230915257237530) (lf 2056371) (lf 2056371)) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8043645207327418089526) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191327264458147414166) (lf 1130512368859136032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 8633995046589074866204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120606761) (lf 8265123235300205346880) (lf 8120606761) (lf 8120606761)) (node (lf 123709555343520) (lf 5534653800828964536328) (lf 123709555343520) (lf 123709555343520)) (lf 3408225)) (node (node (lf 87971467575444) (lf 6862999537914772619308) (lf 87971467575444) (lf 87971467575444)) (node (lf 15503777987) (lf 8855419057754612645974) (lf 15503777987) (lf 15503777987)) (node (lf 15906726093) (lf 7231871351402665394188) (lf 15906726093) (lf 15906726093)) (lf 1035922479140667399)) (node (node (lf 127005875314855) (lf 1080958476085919788) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663175) (lf 1130511267736879112) (lf 1663175) (lf 1663175)) (node (lf 974935) (lf 7969903257133114802212) (lf 974935) (lf 974935)) (lf 128654404042796))) (node (node (node (lf 352267) (lf 15704342628) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 9150539923744552026166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 1103500666968145956) (lf 123709622509781) (lf 123709622509781)) (lf 3506477)) (node (node (lf 810733704834072708) (lf 8855473069064303984668) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094124077) (lf 9150639008433912496192) (lf 4094124077) (lf 4094124077)) (node (lf 6913024039) (lf 7231799291609604079624) (lf 6913024039) (lf 6913024039)) (lf 3244399)) (node (node (lf 10625756967207516209168) (lf 8486322023603420708908) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5436383241) (lf 8634085152666482901082) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 5682272796012252938260) (lf 1974385) (lf 1974385)) (lf 1080976068271767563)) (node (node (lf 26940786647049) (lf 7896071253637961613364) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353741) (lf 1130494775330652172) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056411) (lf 8191246189211708604484) (lf 2056411) (lf 2056411)) (lf 102266795671606))) (node (node (node (lf 139275) (lf 6641602571436743295004) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 1116992771199893558) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 1130514568553513002) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 1269787) (lf 8486313014205142695976) (lf 1269787) (lf 1269787)) (node (lf 12953460897) (lf 1008918473428697164) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720617126) (lf 7305793433487435923464) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441021)) (node (node (lf 15235080355) (lf 7896125292435443646508) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 8855473106447699329120) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 8781650059574266019860) (lf 974931) (lf 974931)) (lf 98966515908636)) (node (node (lf 32438747504683) (lf 8043735278220454035508) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 1130517865612050452) (lf 14698569875) (lf 14698569875)) (lf 3285391) (lf 131953878499386))))) (node (node (node (node (node (lf 286727) (lf 119859653066816) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 9150539922645040398388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 1103472078725873686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3383707)) (node (node (lf 253959) (lf 7822194192156302082076) (lf 253959) (lf 253959)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 85231410240267290920763402) (lf 8855274917277769089064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1053954470105088076) (lf 13356277955) (lf 13356277955)) (node (lf 6913040425) (lf 7969885227341442498568) (lf 6913040425) (lf 6913040425)) (lf 3383707)) (node (node (lf 29140078370853) (lf 8633995055385167888428) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1080990361923141732) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 7969732112650693017622) (lf 2023669) (lf 2023669)) (lf 123155772080156))) (node (node (node (lf 1409392645) (lf 117661971955796) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 8855446060660679245876) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110882003) (lf 1130512368456482842) (lf 122610110882003) (lf 122610110882003)) (lf 3162391)) (node (node (lf 1812127763) (lf 8633895967397272535068) (lf 1812127763) (lf 1812127763)) (node (lf 12282290327) (lf 8043735284817523802176) (lf 12282290327) (lf 12282290327)) (node (lf 53332287299617) (lf 1130534361642156102) (lf 53332287299617) (lf 53332287299617)) (lf 3539285)) (node (node (lf 33537319477261) (lf 8486511172588747358248) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 7453178237092054122508) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1053928081825431563)) (node (node (lf 810740302977712260) (lf 981879283478380588) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323533) (lf 1103469878763061256) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 8191327234213792120864) (lf 2007157) (lf 2007157)) (lf 136350717116456))) (node (node (node (lf 319495) (lf 14630551642) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 8043699250522946633782) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 1130525562998865952) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 33539064422427) (lf 1008911876358930496) (lf 33539064422427) (lf 33539064422427)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 5973270597) (lf 9150593984532266614870) (lf 5973270597) (lf 5973270597)) (node (lf 1080994218401956012) (lf 7453250294686092181516) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1053941275965161483)) (node (node (lf 126456052383911) (lf 8855491092258906521644) (lf 126456052383911) (lf 126456052383911)) (node (lf 1958111) (lf 1103500665089097736) (lf 1958111) (lf 1958111)) (node (lf 16712130743) (lf 7969876236634862157862) (lf 16712130743) (lf 16712130743)) (lf 105565196386356))) (node (node (node (lf 80999653353768227677749252) (lf 136354877866086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 8634040096878999814198) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354006221012) (lf 1130500274633703462) (lf 136354006221012) (lf 136354006221012)) (lf 3424565)) (node (node (lf 954862087519248516) (lf 6862963506918730334248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 8634031101774372962380) (lf 4094074925) (lf 4094074925)) (node (lf 61029808136231) (lf 5903651732698609958920) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 15033958561) (lf 8486340038001930223660) (lf 15033958561) (lf 15033958561)) (node (lf 5973352457) (lf 1117012562409193562) (lf 5973352457) (lf 5973352457)) (node (lf 1657386792661942320) (lf 7969687075554907602964) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053962166686400519)) (node (node (lf 335881) (lf 8633941016587685855284) (lf 335881) (lf 335881)) (node (lf 5704933443) (lf 1130514566540247052) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 8191291226307494019142) (lf 2007277) (lf 2007277)) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 128655746220096) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 8634040095779488186420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311307530389) (lf 1130500273559961622) (lf 119311307530389) (lf 119311307530389)) (lf 3293449)) (node (node (lf 2214731789) (lf 8486276978811053899804) (lf 2214731789) (lf 2214731789)) (node (lf 4094074917) (lf 8265123232001670463546) (lf 4094074917) (lf 4094074917)) (node (lf 6510338079) (lf 1130517867491098672) (lf 6510338079) (lf 6510338079)) (lf 3391821)) (node (node (lf 102814874558611) (lf 918826689671823400) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 9150639015030982262860) (lf 14161600707) (lf 14161600707)) (node (lf 843817) (lf 8191327221019652587528) (lf 843817) (lf 843817)) (lf 3506559)) (node (node (lf 55528894275589) (lf 8486457131592242069548) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 1117024657037197412) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219)) (lf 131951865233436))) (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 1080962874132430900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 135804250415303) (lf 1130534358689366042) (lf 135804250415303) (lf 135804250415303)) (lf 3195163)) (node (node (lf 12013707411) (lf 7527136358968959959068) (lf 12013707411) (lf 12013707411)) (node (lf 3691421737) (lf 8855392024062220468288) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401054597152) (lf 1130534361910591562) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 10478020865789331144716) (lf 1116985074618499112) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 116561454579844) (lf 8634112170965712289876) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307900137643) (lf 7305631306099873546252) (lf 130307900137643) (lf 130307900137643)) (lf 837764092583575563)) (node (node (lf 56628540203047) (lf 9150566939844758159404) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 747672312786239496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958517) (lf 7674611236765148987428) (lf 958517) (lf 958517)) (lf 105564659515436))) (node (node (node (lf 9740061023700435124228) (lf 136354072559706) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 792723702222815268) (lf 6510288983) (lf 6510288983)) (lf 3162411)) (node (node (lf 99516339626131) (lf 8486511165991677591580) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414163272302936090) (lf 1035933474257403968) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15772442819) (lf 7305577260705321746440) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 6375596055) (lf 8633886968994110799916) (lf 6375596055) (lf 6375596055)) (node (lf 663623) (lf 1117010363385938006) (lf 663623) (lf 663623)) (node (lf 7449960551) (lf 7305793435686459179020) (lf 7449960551) (lf 7449960551)) (lf 954865381221548043)) (node (node (lf 2751782949) (lf 7896026217641687826484) (lf 2751782949) (lf 2751782949)) (node (lf 7583965261) (lf 1130484879725854732) (lf 7583965261) (lf 7583965261)) (node (lf 1117028512710705334) (lf 8191264189316566958122) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 119858847760436))) (node (node (node (lf 112710479093893) (lf 6346436651858344083484) (lf 112710479093893) (lf 112710479093893)) (node (lf 131954281685164) (lf 8634058111277509328950) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232909905995) (lf 1103496269055787046) (lf 52232909905995) (lf 52232909905995)) (lf 3211577)) (node (node (lf 10256777044239291965446) (lf 8486276985408123666472) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12886425782) (lf 963882477154910284) (lf 12886425782) (lf 12886425782)) (node (lf 135805726941351) (lf 8191093033839028895752) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 2886000675) (lf 7896071249239915102252) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 8855491117547673960538) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 7305649324896429572116) (lf 132507124990128) (lf 132507124990128)) (lf 128649974808587)) (node (node (lf 97318121808009) (lf 8043699249423435006004) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698586323) (lf 1130485979774369812) (lf 14698586323) (lf 14698586323)) (node (lf 25636552798) (lf 8781650092559614853200) (lf 25636552798) (lf 25636552798)) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 117661435084876) (lf 1597587) (lf 1597587)) (node (lf 128655344099490) (lf 981883681524891700) (lf 128655344099490) (lf 128655344099490)) (node (lf 1098997070630109332) (lf 1130525562327777302) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293453)) (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025196665124454420) (lf 8855491099955487916090) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123710025195735) (lf 1130534360165761072) (lf 123710025195735) (lf 123710025195735)) (lf 3539277)) (node (node (lf 119857237680274) (lf 8486457129393218813992) (lf 119857237680274) (lf 119857237680274)) (node (lf 8338874188302428700867) (lf 963886875201421396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8120999977) (lf 7305577262904345001996) (lf 8120999977) (lf 8120999977)) (lf 15435874315)) (node (node (lf 99517413499043) (lf 8043744281021662281772) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 9150666053121420951658) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 7453250302382673575962) (lf 2023603) (lf 2023603)) (lf 100066832859176))) (node (node (node (lf 10000375941) (lf 119861129461846) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9150620987438333214772) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068487) (lf 1130496975696117792) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 963875880085143616) (lf 8120623145) (lf 8120623145)) (node (lf 123709958062288) (lf 1130534362850115672) (lf 123709958062288) (lf 123709958062288)) (lf 3162463)) (node (node (lf 86322065875085) (lf 8855491090059883266088) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912925767) (lf 8265123247394833252438) (lf 6912925767) (lf 6912925767)) (node (lf 9224435015574619766954) (lf 7305649320498383061004) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 981879282806915083)) (node (node (lf 88859811120685952352403462) (lf 9150593961442522431532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712327) (lf 1130496974085505032) (lf 1712327) (lf 1712327)) (node (lf 2023543) (lf 8191237164420267802660) (lf 2023543) (lf 2023543)) (lf 119858310889516))) (node (node (node (lf 1376393) (lf 131956428636256) (lf 1376393) (lf 1376393)) (node (lf 62126769446957) (lf 954863183272247350) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 1130514568150859812) (lf 66526963769429) (lf 66526963769429)) (lf 3391789)) (node (node (lf 117108525670533) (lf 1080949679992897564) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 8855473088855513284672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 8191020976244990836744) (lf 6778560549) (lf 6778560549)) (lf 3506539)) (node (node (lf 10625756950164884652048) (lf 8043600165833586163756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 581641) (lf 9150639020528540401750) (lf 581641) (lf 581641)) (node (lf 16175194347) (lf 8781559983183671934988) (lf 16175194347) (lf 16175194347)) (lf 1053947873035026443)) (node (node (lf 2751782921) (lf 9150422829054728552500) (lf 2751782921) (lf 2751782921)) (node (lf 15101206733) (lf 1130491476795719692) (lf 15101206733) (lf 15101206733)) (node (lf 136905708437720) (lf 8781623053369664536624) (lf 136905708437720) (lf 136905708437720)) (lf 128654940913716))) (node (node (node (lf 112161729912964) (lf 8043537106642709839900) (lf 112161729912964) (lf 112161729912964)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 1130534359494672422) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359035)) (node (node (lf 14362534034) (lf 7822230227550390878248) (lf 14362534034) (lf 14362534034)) (node (lf 1581121) (lf 8486484170782192386124) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375485)) (node (node (lf 15235063971) (lf 8486367059599694495788) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519691929477130) (lf 1053965465221365856) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 974965) (lf 7674737328758622568468) (lf 974965) (lf 974965)) (lf 1080992560946429963)) (node (node (lf 96768366002312) (lf 8633995059783214399540) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430134467) (lf 1130496974890811412) (lf 14430134467) (lf 14430134467)) (lf 3195139) (lf 12483067962)))) (node (node (node (node (lf 872488965) (lf 126457528238156) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 9150566944242804670516) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 5436219409) (lf 8633886960198017777692) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 918839883811356736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269373654) (lf 1130514570432561222) (lf 123160269373654) (lf 123160269373654)) (lf 3391829)) (node (node (lf 18143888236565) (lf 8486484150990983086120) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778626117) (lf 8265123246295321624660) (lf 6778626117) (lf 6778626117)) (node (lf 991273) (lf 7305586270103599759372) (lf 991273) (lf 991273)) (lf 774704900767711243)) (node (node (lf 99517413499013) (lf 8634040091381441675308) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 666607519493423112) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 6272631663363885400096) (lf 1859795) (lf 1859795)) (lf 11275108392))) (node (node (node (lf 13221666949) (lf 128657222615126) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 864791190724673590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 1130514567882424352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244321)) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 8120705065) (lf 981890278594658368) (lf 8120705065) (lf 8120705065)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 87971467575436) (lf 7084360466799689891884) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023044291) (lf 9150566962934502342742) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 7305658327697637818380) (lf 15906726061) (lf 15906726061)) (lf 1053936877918584843)) (node (node (lf 127005875298467) (lf 1116987273641754668) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827019) (lf 1130512367248523272) (lf 1827019) (lf 1827019)) (node (lf 974903) (lf 8191264186018032074788) (lf 974903) (lf 974903)) (lf 131952938975276))) (node (node (node (lf 614411) (lf 16107044964) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 8043744286519220420662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762043093) (lf 1103503965503078436) (lf 136903762043093) (lf 136903762043093)) (lf 3522861)) (node (node (lf 954848892909928580) (lf 9150620974244193681436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 9150666030031676768320) (lf 4094124061) (lf 4094124061)) (node (lf 7449927751) (lf 7305586267904576503816) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 123708011454621) (lf 8633895976193365557292) (lf 123708011454621) (lf 123708011454621)) (node (lf 729157) (lf 8855446081551400173658) (lf 729157) (lf 729157)) (node (lf 7584211025) (lf 7305586274501646270484) (lf 7584211025) (lf 7584211025)) (lf 1008922871206674443)) (node (node (lf 2751766537) (lf 8043645206227906461748) (lf 2751766537) (lf 2751766537)) (node (lf 131956429430988) (lf 1130496974353940492) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056379) (lf 7969930296323065118788) (lf 2056379) (lf 2056379)) (lf 105565330604086))) (node (node (node (lf 253969) (lf 6715389547731715719196) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 8855473083357955145782) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 1103496269324222506) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3547567)) (node (node (lf 50029725442067) (lf 819747497869492264) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953452704) (lf 8486511192379956658252) (lf 12953452704) (lf 12953452704)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473789)) (node (node (lf 12013887651) (lf 8043699245025388494892) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 9150621011627589025888) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 7305604289999667413014) (lf 974899) (lf 974899)) (lf 100066027552796)) (node (node (lf 58827026571307) (lf 8265096207105371308084) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p26815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184c033801d003e110c5e648718dea18ba344c02b058e177c2ed8233042e004400a817918ee0bc472b8c6300560b1c743859d0b12098c14d81cf17da3124617813f024221c414980dd17fd0b1e2f285df0bb6090c123810d82e6085a015c0c9190a2e6c7438c97005608745f6821b18c600e40398135185e047401580c9190a2e6c7438c97043a2fb410d8c63007201cc09c8bff0492017405282c7021a3064022814b1cfe1a06074862b087317ec1cfc61d0115043601580c9190a2e6c7438c97043a2fb410d8c63007201cc03b810d073e32bc2388cb9077232d4340842d196e0d3421c8ca68d03177c2ee849f02be0bc2318c6f30d01043664b821d17da0434657839f877a0e7c1cd8ca7193a0d1465a410d992e08745f6813917fe02941c3805d0bba176c74286890bfa18c4086820110953a1602e85df0bba0ddc10087f2858f2e6c7438c9700560b1c657809f196a0ee465c84711d093a1e2ef82fd05e13a162f285dd192e09642b7884c858f177c1788b9b05fa325c1da82c69cff177c731c2a305e92e6e6248e630192321473c8e7f054e31dc1278047189239ac02e8b9b1d07177c17882f702aa3a060458e670c752e6e624808f012a2e6a73fce790546312473585df0b3a164460c804505560bc417b82ff041e03a431385f50c76398c0aa808f012a2fb45e681ed1cfb00bc02a4e63823a39ec7318c2e9cf7177c2ee81189cf3177c17a4e77815603d273ac09701d2013c311c6270de61822043c63d0dea188a015c02b0396021c0d18e5983c2318a043c02b039616742c4829b053a00f40d2817118ee074c0eb8bcd0886325a015c5dd0f6e03246428e51005639d465c805d05ee177c17a82a3054e31dc023816f049e06c432286490bea17ec330861d010e325c72c825a810f021c17e8c490772022c04e8cb49ceb0174728802b010e177c17a82a3054e31dc023816f049e06c432485fb0c3a022c72c82fd1892027465a81ab185e0ed42388cae9cb3325c048809717372fb45e68965805e014a163c09f196900ae2ef802b05e1083e05080a71cb100ae17b802b197230643c980870f72177c2ed859d0b220bd415182ab0372083c64282c7185e029c7398b9b12ca0efc6574b9b8c5217e42fb86270bea1844053805d008a2e6c00e800d02da318c01e803903d62ffc5f68bcd011a048c0334e73808a03a25cdc2f7008a189c31485f50bf219b42fb8e7303520b045cd8c63030a0032739c2f705160b025cdc1a90582063c6314965860a0f0c65342c7808a177c2ee859d0b12046c00780a1015a2ffc14e81a901d2318c31382930bea19b4160402b9832011404385df0bba16742c48491058e11c4617811b0192003c00a80a1015a32145ff82f5054603c414e8627035217d4631864302da0a4c0158190858f122c24884870f722e6c2ef85dd0bb6166c2c88caf077a03242228c85133225944cf84c10a4e1b3c30386f7058e30bc08c83b505e239c60af84ba858f0b1c2f14e6f8e121b4637d86d0927b193404586010c3d06ae2ef85dd1cd103262ef85db0425021e2ef808701120324617814b183206ac73882f50cc20a8c15385f518ee19140d88e6f02d2083464241ab819230bc0a58c190f72072c73981ab01ea0a9c63b81cf03ae318c5e6803d00a106ae0e5859d0b1224f414e81a3834600440d5493d8bbe17742ce8589127939ce0e5814b1832177c2ee859d0b12003c00a80ab034a24f6631829f0316251c081893c819339ac624808300fe1ee42ef85dd0232046c099811d026a003c00a80a117fe2fb401380670c2618542fc85fb0cc6189473881cb034a318c0c580c89ce339ac624808900fe177c17882f705fa096c64b4e6b8bbe17740a281471cd539be04480871cdb05bc0d84e6b983230bc734c0b30235399e37986189ccb096c33085f50c32022a731c11d023e04845ff8bed1cc300dc0394e5f82e2070272ec5910b121752371c41301c5181630286e29cb70bfc1784e59985e395e2ef85dd023539561e184b69ca716742c882aa9ca3177c17845d78bca09a42b783bb0ae905f62d9845f0bad05ee0bd817d0b49393e2d985e89c9b16e42f74e458b6a3912725c6071c931bdc2f14e478df212a2722c2790539390e2e38e389c8312ac37cc6bd0c07180c37c85e29c7f385c00d4e3b8b620fb422f8e3a9c7b16fc2f74e3b81b2105a70cc4a90d3e1bec35e46678bc638643334e398b62175a375c6eb0b091a8637886a09c6f16c42e185d49c6b1a74356c7070d5938ce0af84bc9c63161435886f10dd51aa6212869d0e0e1aa2717c6f10ccd38b62d6844b07c61012715c00f002e0caa0bac17502e60b5a714c2d702e60842713c5b5053538967128d0b069e341a712c36506a63412711c25d1c431914379866085af177c16b4e1f8dbe18b270ec27b0535386e2f186c71c331bc437e4e1782ea05dc2d24e15878e15b2709c5930b3e10fa708c3b91c191ade37986b69c1f02ac06f45d98b621762221c1ef00a910f62218595087938365e084711795382e1db843c9c13166c2c685e89c0f0dc42398e058bc61ab4701c7070ded1b1637d86c4845708ac700c5e30cb61b9437f4dff8a8a17a26fec37108f137ee3838704955f02ec08b4993955e0b8c4c94df987e20fcc00d4df782f207226fac48907d611ca6f9c257045537c61e783d31605) (q (ReplayFast.packedGroup 6 0x19c12d86130dea198a314c02b04a2017402682c70bbe16742c48be317360bd415182a7181e199464a862f044218a46288c2502e2395c73d8133001e0a740d04665981e0114128805d0bca0ee42b88c8f012619946128e6717fb029c34046658b3a162472b8e7b0266003c00a829d00a206845dd8c5103be1992317cc0f04a201742ce8589192a18a46128e571cf604cc0078015053a01440d08bbb18a2077c3c94629829e0114053862f0c5618a42fd81230c3a2fe4045808d17762fde01880508c5f053c73946298c5218ac2fc85fb0c5e1874084808b08e2024c6458bed876a323a472c6ef0c5519962ed87a30a961e9214dc62b034f1bbc30e40bd9c3e03a2026c0bd02e200e4016802b0bbe0bc417a82f705fe0a8c1538e8b053608643ec81a70396070c4728ba30cca31e46078251008a029c02a8bbb01d218ac2fd861d009a022a332c1cb0b32164427a83b700aa1b6c02281e3049a129c5e286018116158c12fc61f04be18043324ba3839630940f18055174923960e58e6700aa1b6c0a581e317491b6e0f18ba2834f17942ef85dd0bb6069c03f80891cc2399c12d86610bea1b6c31383b907860efc2b888e50296305460985630a462a5c0818b6e91cb30ac6148c270ac6148c26f85528c4f189c616814f1801189e0a5814d182d069e15185e50bba176c4728c2518f2303c05381a7077a0edc1e18c8b0ae2323c64a852308e2157c5b741a79912069c0f583571775069e022817101d2189c2fa866d05820a2c0d348e58fb205c42cc8591000e027c04b88e5176e32040f583b709ea070a472c09f0bba176c47283bd076e0f0c65484a7185632cc29181eb08e22482472c0970bca177447281eb037a2e945df84a70ade0ed4708856109be2daa472c0970bba176c02a8ba5094e0ed47088bc10a462482003c24d04b639943308007008a01242fa8c0b1822193c1de82070a46304a3ecc05b00ba308a253c09f012e2f1214dc171007216742c48c63053a06a205ec02d005617942ef859d0b12090425382f105ea0bdc15182a705360bfc745862d18c61f645f688e5052616742cd80bd17f22fbc5f8824d02962fda472c5db11ca253c0de854f12992fde02d8045014e399404f80971892166c2cc8ba117fa00bc1da83b700ee006c1d2831697db307c72c8c188fb3179412082ff18c60bdc7358cb70fb215c41ec807717ee302460f80a717d92fde10d8c23181632745fb4e6b9cb2398410d8e67984a052c6074e619846052c6054e599812052c60f47d98bca090417f8c630b3a162414d82f7196e1f6460f8c1980b6306265bcc2518a2303c5fc8c9d814e3122631c1391cc131260228293058203a4341866c8fb3086c6118c0b008a029c3ec8073003a00bc73a8bb68fb3176c09c8bf705261f5c2a587d898331794120859d0b3631446048c1f189a01140538bed00ee01cc1c38139017a006c180837b01d2315c31485230bf22ffe342837497db011400e802f1cea2eb2341c6f30c4d18b6341802f0c59240e0ed8c248d13013c0458e670c11129e00884a70d07072c028862d8bfa31440f18bac8bfb076c0ef8bba894f177c25381b905e9129e00885e5005a090401585df0b3a162473c81bf05360e6c2fe84a7189a01cc17882ff02722fdc14987948bfb00442f285db1262153449b857107b201da253c5df0402153c481439b8bb623c42a788ee805b177c2ed820e805717942ef85db00562fb463b802d0482083e0bc8216805b177c17a8e5918ee3a1c6248e6b17da318c15182a71832011410780e90c4e17d4304802d03da2f340118095009d00b601582190d122fb46318235190a05b463b8e5905460a9c60c80451d0e3124735820f01d2189c2fa8643073618a42fc85f700ba129c65a802d0bfa008c02a8bcc8bfb17742ed800d06020e146578303065a32721cdc01d006e06441498bfe805b05b402e83a507363274657802d06060032253c5df094e0bdc17844a798ee3a1c6248e6b054e30641518045041e03a431385f50c76027474c8c2f0d122fb47488c9d007618b42fe86830b3a162414d85dd02b6055425084a7094a047408f8cb719722ffc209849f07860efc072841f194e32bc00a83050386136c19c4e998bbe39ec178811d05ee0552748ce7d06ba2f3272ccbed1cb131de5f68c6318ee073c5f68c6318ee05ac023802b0432177c748807f011239ac6248e87192e0bd41788e9585460bdc7104e9197da318c63b816b008e1a2401585df1d22325c11a8c8500ba093c74a82f505463a5e49e81b09d2b00ac3448e91192e3a1c6248095179a3a4e01785df05e2098c02a4e9197da318c63b816b005608642f285df0bb6095412082170022005472b8c2f00b63a3404b805317993a3e21d80f69d1b092c02385df0116399430e82f70bf60bbc32482a303613a260e581c1054603a273fc14b01d12fb62ef82f10d122fb46248e8b185e39e4151802b0472325c73f8bcd012e010c11b8c850492017410c82f703c63a242fa86451cca39b40a58c77054e3062745c1351cf53a260f1809700861824330825b05ee058409c8bff1d0b00840274e7f8d1200e40294e2184b638840d84bed82a21a2401582391737177c72d468980561794344824500560b1c7438c4917da08642ef82f105ee2e6c08e81211cf630ba5cdc08f1cd601640aa863d0bf2) (ReplayFast.packedGroup 6 0x27c1db8ca8817b06ac015804d000e17942cc859109fe2fe431780bd073e15bc12e439f8436086402e864f049a072c2ee85db0ac62a4c12c820116d20e7c1da84a70116040c24983b91859129e02e864f0c3618742fc85fb0d0a19240288c6b18da312c182837500722f421cfc05d0c9e31c46158051073e192212ec5df0bb62e8c5c840bd97f20174003864f0b22166427f81ab0056013412681cb0bca02f4610816f00a2191432385f50bf2198432882070a4630a41da85711856027c2b1825c817b17945fc805d000e193c2c8859909fe00ac026824d039632dc2b880bd0ac631c40b780510c8e17e4328854b040d02f60d5824d0bbe177446e8b6b152a306425380bc996f2fe402e80070c9e16442cc84ff035600ac026824d03960ed465b8e1118da05bc02886470bf21944103854b11ba30644b34e118bb6148c2b08b90996f17942b7496798da2f0402880971c4518be5fc805d000e193c2c8859909fe06ac015804d049a072c163862f196e08740488966996f01745ee8bd317ae014404d8145127918be026862f0356166c2c8809f012e02445f48b9d077230640298163001e12d4747462f858e2fe400385910b3213fc0d5804d039600ac2f28cb70ae218bc10e8be517a62fa42b1835111ba30645ce462f8bb627042a5862e996f017432781ab049a0ee45cd821d12cd2e6e02e8bdd17a62fac5cd805092cf09342ef85dd0bb626a44b389c10a9602f264ec1450242022c03486190de61842624c03b00ed2fe60268c49000e240c5db8097005631ec632864f049a072c1a88bf91901240e2ef85db0426240c1634c498bbe176c62482170022014a624c0070b22166427f81ab005601342f28c23183215842b788dc987300bc0394a938bbe176c2a58a9291bb177c2ee8b6b152a040446e4c1980a600bc018814097f7152c4e1439f8bf6040c1cf4bf98356308c3ec85df05ea0a8c1dc81b519062e6e324814d0871240e2ef85db042608dc0f840bd8356177c17882f505ee0a8c13086610bea1864322808b036a02f212ec5df0bb62e4454a820104b9193e023804918d502f60818c2080a305bc0d9404d800e00ac0268903017a25946338b9b18f206ac612807d04a6072c2ef8bbb0132323c1dc8c9500a217e43238e630c9d0146342805097a30e1c03b40bd920601fc026802b000e319c12980470396303c5cd8c7902de2f445dd809518723a2c1528c250362029c05e864a97a325940264ba384022a52481c00718ce00ac0268b9b18f205bc4818253008e072c2ef85dd0bb616742cc859105ea0a8c15581b10356192461285fb0c3a022c0a68c9507860efc27f8c891916139c2918a9302062da25cdc5df0bb6084c11b82170022241e02981f09207177c2ed805b00ba309463c8e570cc7005410b464f808e177c2ed81b11cda05a410b8c788c033a2c61c404d8bbe013417a45fd8066014a026c007005601346478c67058e032463c816f04a6072c02382a30362191c2fc86850b3a164415581ab184a0b1c0648c7917c601641dc8c9500a30ed41db8c8b1912148c182847106f1013663382c7019231e40b782530396011c15181b10c9217ec30e8be300b2024c0458e53035630940a68c9500b2191c2fc8685077e0f0c6458c890a460e2c1828374800f00ac2f285df0bb6013416380510bfa001c17882f5054e06f43008be3181e053c64a83b9191e0efc64583af0a460e2c410460185fe0bdc03f825100ba072c300821d04b6198433185f50bf2193c30989030772189c73d8133076a04740338005004e081c2918bfa920717942b885610c5f176c4e1854f138d18062f285db17a2053c5f583b90ae22fa42b188650a9e21a2003c02b0bfa094402e80510396013416380c90bbe2e6c17882f505ee0a8c153862f000e2f44300821b17b607ac4798b9c8c032f44022825100ba176c2cd85910c022fa41dc8beb076a0edc5f38be5088a148c211899e800f0bdc003462f97c6303c128805d0396240c5dd81eb0c5e314472b8e7b026602846248bf89207011400f808d0d1118be0e581eb196e18a60188052800f017410e8091000d17f6028804d058e03240158c7917be17f40488059049a072c2ef82f105ea0bdc15182a71816001c4798225176e07ac62645fd809a0b1c0648bdf18f200ac2f285df05ea0a9c605814f19060ee42b88c81077e158c1d78c7d0716208a028c04d058e032401585df0b3a16240288c7917be093402c809117360bc417a82a3054e302c2fe862f1cc2395c73d81330052003c00a829d044a068462645fd8142029c72b8c2280a3177c72d86290056094402e804d058e17942ef85db05e20bd415182a700a22f442fe821b17b6240c2b88be90ac619945ce81e3126e0804483490387722fac0a788f30cca2e72479c045012e078c04586190c3a17d42fd86090c56013c00180e88bfb011417b825100ba17f43008be903ca176c4788523076a2f9a300c09f0c01097e12f808a8bfb17940a78beb077215c45f485630f7d01462f285db043a17f402886818db6076c6048665806601522fec21d04a201742fe809104a20174053814b0c5f011434045fd805217f40f18903174a307c0198ba28bfb17942ed805191e2152c2b788f280530bdc2ce85891cae39ec099800f002a047414e8051034200a45d681e30f2500a604880290bfa))) (q (q (ReplayFast.packedGroup 6 0x79c0fe465386a2309a30bc6530d76185a12cc23904b119de7438c248ceb20c4062878c8bff02fc2ff81fd0b121644316c5db0c5a0af42ea886a8c5b176c3eb45ff8b12167414e45d78ca6003435d85fe83433a1c2c4859d0e0a395c745829d002a003c16381a08a4b1c2426dc6fb0d5d0e6e74382c6859b30043828bee84ef1bec34f41fd83fa176c3d141fd84ee07f4166877518490b362f285db0bbe395c178801505fe085c74582430f7909de0fe859d0b22176c2ef8277035639e417882ab04c609a40de89c70ab60e6c4e0427783fa176c2ef82cd04ee0bba166c1fd0b1216442ed8e5104c609a406489c718460b340de85d5138214244e442cd8bb63084127820709b615342ad8c7684ef098c3de422989ee0f1427d41fd83fa176c2ef87fa83fb16742c885db0bbe09dc33b87070caa0b340d58e7905560bc40de81fd0bae002a0fec5dd0bbe046408e8e79037a0bc40ed87050356176c74381e903da09a40a1855b00c200ac31681fd031a2e142a68b8a83fb0b74604822918662eb4022814700ba07f404a8e82859b09dc33b87070dee0b7416642cf8b7a12342f742cd9732178a13bc2dd059a0b3c13b827503fa1492307cc6305fd1496292862d174a25945e98221043a307c0f78c248a4b177c31682f100860bdc29282fd1836025416086750ce61aec36f860f0c96013c7368023184207a460f45258432309410e8bd30b1216742ed82ff18c61492316c5890b3a176c3828525853a1f5a1cdc54d0055076e0d5859d0b22176c2ef825500160bd417887670555027e7258676805309542cc85910eea00a40158007013e0e6a0e9cc230a4630a204fc2550052001c3ba81d280531dd4014809f03a7074c0ed81e3189619945d944939c1a2e92164c3d106e232a204fc0c90b2216742ef82f500520aac0d587d912060bc417b87750bba239c475872907820eec1e3825f1cca027c6598ca908e230aa12fc103092630b2014c5df05e20bd43ba80c90bba16442ed859b054e00a42ad81c30aba0f141dd83c7002a05c42228e570fb2189c12f88eb11d223bc24883371949097e2ef82f5054e095417882f70d0218b402281db189a2f6c62d82490126097a014c5490b12164427885d5078e079447a85a90b7217b438486fb0d5e1ba439585db11e2177447585df11ce095417f85910b3611144748491190609241648c2d1d1600a45f542c987d60404164886f0b0a057c2928df511d91dd63ba8255172307dc2fe81f2920709241258c648eeb095400585db0bbe394417a8767837a175e2eb855a8e0b02b472b45fb8bf61c145e7811f17a51c16092812117e117ee5f98c1b02462f5a2facc3f028e304a10dc21b180205146024225986e05140a38c230356302a05ec225017a2f7a028cc7d077a31ea026c047049a022c30e85fb0c9218642fa86610bbe013402846fd8bbe176c1098217043205a474646dd82de139c0db46b9808e39b40da84e718f519460458613834e39b21cdc4f707350896112821d1899182e31f84df8dde182a078c04501160a6c07843038e0e19da12ec4b502cd086e0a3814b183502f610d8bda8017002c003809b8bbe16742c882ab05e9002e00385df0bb6097405e800700160c0c04d8c6c84c31bd4309409b800e00ac1de84de809b0984736400b835602f4003802b00161384610400b8056002c05e804d000e0c0c0d587d90a46026c63a83c309bf137c635409b849a17942ee85db029a11c42a68b6f0ae2026c2fcc3b718d5026e2ee85db0ece0c1419b83790d0a17e430d86b90116125404d8097094230d45d98c1902c5193e2c285e31c061b9a317c4a70bdd181e2d485539c9a129e2f18e030e090e7e36186070e0a17ba181c0bd09c200aa048c6fd0bc5002e0d587d9017a00ac026824d0396001c2ef8c651846011c2738c7b077a0f0c0488c7d19060534238808b0c32186c30e85f50bf217ec33086850c92002c0d8826185460bbc17b854d04c1002e2738c7b077a31f4005854f06f1096601c8072817b06ac015804d049a072c00380bd077a09641818c65184631f402f8091008e0f0c64185df029a0e7c0458e650c3a0bdc2fd82ef0c920a8c0da4091812e02445db896517bd0e7e1e18c83029a017c02381ab04320e7c045809701222edc5ef83a5983230e21cfc0470bbe18742fd86491cc606d2181c5df0bb60976109890312ca0b1a12cc0bd078606ac015804d049a072c003825904ba148c1038c21060631d2103c05d008e05bc02882070c8e1bd432843038056001c0e5804d017a096412e85230bba176c2cc859108e213dc5b4425d80ba0f0c1de81ab185231b4656814d02de3a3404b8091178225945f3425980ba0f0c1de81ab049a072c10c821b043a09742b1825704b20c0c6148c6d195a0534023893d00a1069e0d386488607072c2ee85db0a460c0c1d28047073e1d9a1d2c1cb0a460c0c02e8b9b074a17ec3248051076e31c2247c15f05fd0e962ee85db0c3a022c0a6848f0292124c60f8b5d18362b0c01c815f00e50c0e02e8beb18c231d46598039008e01dc0288387074a191c64d85f906062ffa12ec3c3035609340e5825d0a46154c36e85fb0c92129c63a804700a1129e0e585e50ade17742ed877516de01441cfc4711841097602e83c3077a06ac1268c2918da32b40238051029a19242fd861d0116) (ReplayFast.packedGroup 6 0x30f40a285df05ea0a8c1e3802b077e016c0218c6b04a6075c07f808b034e1ae230ac04d078e00ac1e183b90b3216442f285db06a218546478571000e002c63884ff09ce0754498854b126518562ef804d07720d4417a82a3078e00ac02d80431d0e310c0a28615005a0a9c6408c150c8709445fe461586a201341dc8e87188605141e3802b077e016c0218c7104a6139c0eb80ff0f4605bc64046118c22153454b46118bbe2a4c54a424d849a094c633443987720f0c651436f8772323a12fcbe90dee32020eec3b9078e32d20c8c61500d5040e30d86f50bee1864379864300b6010c2ed85df0426085c10c8011002a05a40b98c4b004607740068191014a0a2c1aa834b17ea31cc3718c6881ff016c021808b009a176c2ef86af0dee084c10b821902d203fc1e18c9f0c361bd42fb86190de6184402d804318aa2f94011836e81ff016c021808b0c361bd42fb86190de61844081802304be31b45ee830501fd097e02184e703a21e8a081c61b0dea17dc30c86f30c22016c0218c5717b60c1400f80ff81fe019a028ccb904a2016c02185df01161874377862b00a231d417a82a3054e1a0460b405184a2016c021816f0c8a139c12f87a2809b0144081804c84bf075464a4103877a32941a883b519650136028804d012a025c21c404d8206014465c8cad00b603f402185df04b6320c1288523009a31d417a82a3054e189c5fe88ee809b040c0288cb904b6320c128805b01fa176c2ef8645192a002c0ea804d04be2412322c05b0086177c74382f5188e0a8c0a288f484b7016c02185db0bbe00b40648c75042e0bd4178821904a605a40b982a305ee31840e881b10c9a191435d86f30c3e1984045825b028a10e664a8e87188d0dbe545806706de03fe07f800c80a3040c43a843900a2025404c8699000d01460818439000e040c02d814d00a221d421c802b04a2010c045861d0dde18ac30c86f30c76177c1da87fb05ea0a8c15388f18d02305221cc8750872237604a809701322fb434cc3b51d0e310a21cc051020600ac1288875077a053402d80430116187437786490d3223741a883b5087123760158c6b127a322234cc10300b60534028802b04a2010c045861d0dde192430c86f30c7621d41de83b50d321fee1de85df09160d441788e8705ee056c61e4699994610e612880430bbe31c40b784e705ea0a8c0db40518bb621d41de8103029a016c2c885df0b3600ac21c802d00a20bd4178800711e20a8c15382f71d0e302c2228c37014e108c2c480f10202154454644398872040c015887501fa176c2ef88f10426085c0b983b50d32093412982f118ce312c63882630dee3a1c5ee84bb027e30d40ef87fa8d3317742ed85df042e00641c28387076a084c10c8591077a166427f814d00b6010c2f2808b0c321bcc30886991516240c37b80710ae2122c5cc88dd07aa31c42738ca29733176c2a5854d1526040446d443990ea0ef4081814d00b6010c6428c6504a623c421c8b8b8c92094c2ef82f50546075c35c48f1812e023404c88f1076a323c37b8be89517007c035490397d20d445f24875820611c4657890318fa09440a6805b008621d40458873812a025c4398c3e90eb040c2388caf120631f4128814d0086177c30e86ef0c56192443a490388e2240c04b808d19161bdc5f3493d83aa013243ac2f5054624f443a8c6c927b010c0eb8e6c9207040c2388caf029a016c02185db0bbe00b410b8c6d02d205cc1298c570116074430e86ef0c92398c0d841038776040c65983c506a2329243ac2a70d0223ba082c097011a2f8a081c3bb02060414238814d00b616442ef859b078a0f0464f890319520bd422288ef01320a8c0538423091603c45458249097621ce7438c8a820b11c40a6805b01fa176c2ef83c1195231f41788099005a084c10b8c6d02e6315c0e886fd19161bdc743826317ce30fc09f812110e5040e0818101020a21d449e8c1700b6177c17a82f105460bdc2c48c4701363a1c0168c9510f2320a49ec3c108e221d408281010206016c2ef88ef05ea0bc415182f70b1230fc04d8e87005a322c63e8879849223ca43ac1010206177c43c82f5054e31d41dd81d70bbe0bd415182f1008632cc04c8651078232b2328c05b10ea320c127865090eb32cc1b6805b01fa17942ed85df04261bf464a86f71d0e098c5f583af027e0e2c43a48798776040c080847110f2016c08184710782240e02185df1952026417a82a3054e31b412788f582de075c74b487987760f0402d80fd0bca176c2ef8c7d195200b410982f10132085c636821902d2075c7468c8b0dee099c7438263027e0ebc43d84bb10f20f4443a48f19906320423883b518f923be60b84711825014602884711905074e0fe81d3185d23b6291837891cf108c078486f86a2323a3fdc121094a21e23d1c93d03651ba637d86e90b091dd602181d10046013a3b3c4a508462a2a0dac1a703691cae61b86af186504362ed85df18a2043463c46af82e61aba394c42d01ed1bde2ed85df046a084a357c5db0bbe08cc10a460b8c16055234fc5990b2208a230ac4df0c291a0605380e889130fac2448474840b0174102462d9cae02b40a14589808602540a3815501d2239431f41fd8b3a16442ff81fd0b121c1414e862c8bff17fc5f881fd03962fdc3408ba4883f107c24f8c2c8d03)) (q (ReplayFast.packedGroup 6 0x142ef80430bba064408d80a103c603a4045805d00be0202074c5df05ea0a8c02186190c3a1bcc37786090c5603a42ef82f5054e002c021804b059a303c36d8e8483c717742ef811b0142005473d811d0e0a0bd415382a305e20bdc01680431d0e043402e8e83011630145f9802103c5064600285df05ea0a9c151802d001606c43ec8c01032223cc61241918bbe0bd415182f105ee002c02185dd1d0e0eec60d8c2b0116186430e86f30dde18ec315815b01de1284252841e800b16742c88005004602160d582ab1cf1008e04b8095001619dc60d40058b3a16442ef800505ea008c0d582aa804702140058c291842092c1278253184a308c61786af0dee03241dd8c1f17a6086461580230eea0e2c0c8409b8356026a002c00b008616742c885df05ea0a8c15581ab1852308402f800483c7010c30c861d0de61bbc304862b1d12013a0efc4b30881041604a80970c0204120eec351185507461dd83c5036b194c61541b18016074a086cc0b0b1230da081c00b03fa17742ed85df077207741df8c2b1952046c2918015042e3202078c00b012a023404c8c4317d23a2c615404d878a0d4400585dd0bb6177c613804d18f5020600585dd0bb6177c6148c7d009b198c08d400b809a002c04b80990102323c1dd810c8103002c04c808d012a01fc040804d00b6010c2ef8e870d320bd46218c3f17ae0a8c37b8c37076e0eec61e802b04be1a1c377862b0c921ae461a82a70d023012028c4e716d1002e028804d03a203c401580070016077c08181e30086012c2ee85990b22176c2ef89011242153c10085230a96247c4b383bd09fd040e0d881d1049a0144078800703be00ac02d80430772040c045814d04b5040e2ef82f505460bc417b81b103a209341db805101e2001c0ef802b0c3a1bbc19a81b5020631aa0dac04303aa06d219acb8b18c903c60e881b10bbe0bd419a824906ee0eec151805b18e20a9c60a80f10c86029c0a588e686ef074419a82490bbe0bd415181b100b6010c0ea8e6d0c9a1aec30f808b029a190a19ac1d103620eec126c5df05ea0a8c17882f70086176c640802d0192085c638821902d207541258e2082070ed4081830518d907460d88051009a323c126810d821a0edc644410d800e319c0058c970bba16642c885db066a139c27f8b69123e07440868523076a322a126c1b100a20eec64741b18796014402685dd0bca17e42b8800718ee002c126835100a217e40038c77001618540ef83cb0bca15c402d804318ce06c4045814d078632520d8c0430bb6177c30d861d0dea1bbc342864906ee31e410b82f5021a05a415181d103610dde2ed85dd077a322c026805b0a460ddc1e78b6e8bf30d44028805b01fa177c17a82a30ac617e401682a7078e0f143138c1110f231ea2fcc0510ac6177c17a82a300b6010c1e383c518d632940ea824b029a1bf4045861318f5158e1e28c88887317742ed8b6f0a9e2daa126c56303c6248a0efc24d18ed06d62ed85df042e084c0b482191c4101460da843906d206d401685df00a20bd415182a700b6010c0ef866104a2022c30e86ef0c561b8c1db85f88dc7010c478466181e232d41db8ca683bf32041db8c7a81e30eec1e28ca280a306d42ef82f5054e0a8c7438369005a013402d804303be00ac37180f100a20ee41df8c811952094433040f1866a16442cd8487088a03c2371c1b50bbe0bd41538369005a013402d8043182a302c1da825118261986045825f01fe186a078c05b0bba176c05384231676154407841df866a016c2ee85910bb6166c1e383bb0c8612ec2228c81182a077c05384231676080c0784643878e0eec65944399d0e10e22fcc6811821097e18288ec80a3014464141df8bba177c547848d151106d6743872b036a05143218644836b1cac12f802b00b606d40ef85f918e1077e2ef82f505461b8a0dac72b04be00ac2ef82f11d0e013407e85dd0bb606d46388c35076a31b4182866104a2319435786f70426312c5ee813f04c6077c0908876836b097c0da802a8e573a1c1a8872b028a19141e18c3c8e570d441e5825f0056177c17882f71d0e013402d80430bba176c3958c6b186a0f0c25d8c75094a2d740ad85511d011cae2ef82f50546016c371c04304a6001604586190c3a1bcc37786090c92075c02780050361096e12d8c828d73177c17a82a31d0e010c0eb81b11cda05ac39546619d0e30d412f802b009a016c021808b1d06186c09086f517ba1a1437b88ed18c906d62ef82f50546016c021825309ce075c0da425f8bbe0bd415182f11d0e013402d80fd008617742ed83c707760f14322866118e2310c65181d709ca06d4127825f190201840908213027e098c43b41b5836a022a330ce87078e0eec25d83c50bbe0bc402685dd0bb60d446528c6b187a12940eb8a8f16ba24741318213134a080463d4645829a0514623436f849e39b207fc6f50d09013602680ff012a025c04c836f1d0e190e1dc8c428c2b0f2c2f285710b3216442ed8c6b191213fc0ea85630c850a6e045829b01d510e607e85df04360a9c17a40ff809a16642c885e50bb60ee41e183c70056185421c80ff191215c4003800b0ac631ac27f81d50c8724cc2a7893681ff177c02683c30c2a0bd415183c70056016c0218e87187a051407f802d054e31ec3218c1081ff01341e186151d0e) (ReplayFast.packedGroup 6 0x161625385ea8ac7106415044d9808e1e8a027c043009d0dd62d584d8820f016c083406b80b201aa084c05b0211019e02c80668673017c1ba404980920ce2085c05b021506ce02381b281d7011407540ed808a03b2077c04501dd01a602c80688a730f441c842978b5e0a5a205c5ad081510262d68408880f16b4203437980be0de2202c5ad080914de1718df28a6b1bc437545338de21aaa298c6f10d8d139637d868e89271bec32b44858dde19c2241c6ef0c49096e379825a890319fc33d447f8cfe19aa221c67f0cbd10e633f8638883f1b0435f441d8d821ad220dc6c10d4910663608694882f1b0431b44158dca1b521d2c6e50d250dde37286c884bf1c1c12f43738e0e1b3a1b7c67d0d350cd636f8672859b1b7c320400d8dea0032164c7030bc50a8638085e2853f1bfc2f1429d8dda161212fc6e70b0900362fb800c84b717cc006402d812a010c0164253808e0dba126c0a7008a39fa124c5c502f908962da829e8437176c29942078b66105a101c5dd090107fe2ed853683fb177424141e38bba12120eec5dd08fd076e2d9841c83a716cc20c41d18b6610520e7c5b3083506de2ed8534836b176c29c41b18bb614c20d5c5b50539069e2da82a0834316c42ea400786da001a0c8c5c31c7104362da8e1c800b00145e54105800a2f22080c005178103c60028bbe813700145de408b800a2eea042c005176d01fe0028ba880ab00145d04051800a2e72016c60b009d00ae267801a80471b9432d401d8a8a0902003c59d0b2202142ef800705e9002e2468996800f177c178800b000e0324082826300a9001e00585df0b220bc47438599004604fc00e85ff000e0f0c1e384ff005600b41348056805b17742ed807f005a176c0808b9911c100b62ed85df0c21001e2ff85df05e200b42ee85990b22176c0e5826903de001c27b802b00a211c403fc4390a9a2da2028cc7519062fac630824f04421384103402d9d0e17fc322813f00be17742ed8bf70bf62334392847118ea311c6418beb049e023c74140239d260e9200ec5911d0e17742cc85e5027e00741e183c709fe00ac0e9852318ca30dc5ef8c7b0242139c46583b906e20ebc45d401d9d0e04fc00585df05e2179400e8c1b185a308c0e98bd307760ebc61584bb094a0e2c54288b9040217ec4c0826317ed0076743864500be007461a8c47186e2f5c023824f08e2148c63b83bb078a026c6218c3d01160e2c182862106e619f4345401d8016177c2c882f10546166400e802304d2001c27b802b0a9610e2011c00b1d0e04fc2ee85e50bbe008c5fb85fb115a080444581030489008e2ee8c6517be04840ec8876803b3a1c32285df05e2017c238837118ea320c03f8beb008e093c1dd8121011e3274328801d0059002e2ef82f11d0e00142ee8ba517522ecc00586af0dee03245d6813f173a06441318267039e048443b887b0926152c1e38bcc801700145d98047174a3a1c5d481450546017c5db824f021a03c4015802307720f0c0058bbf0116069c36e4023805600145d98e870bba16642c885db0926008c1db8bbf09fe0142011c00517962ea42ee85db178a12ec01141919d0e00145d48ba50bca176c09f8b9d0322048424983b9178a0ebc1c588bc821b00145d28ba9028a04320c8c005175217fc2ee85db027e2e7409088cc821b00145d98bb7049e148c0788bcc80ff01fc64141058bb6177c10b40078bb6001a081c033088503c602f8047000a176c2ef83bb0016022c30e86ef0c9203c40db816902de085c5db40f1800a0f142728bbe81d3251c4d782bb12e102f60b881a48137026c621809317ad026e04e808f17d1022601a8052810316fc327407f8a4632e202ac01100a901361f58e06805b072c02a4023894a2d72005c005175202745e240078d3e156a002c5df000a002c17882f505ee0a8c153800700463a1c10d83bf0099008e00380810015001e00585df05e200b4011807f05fe3a2c16380070052076c0d080bc800f002c03f80070bbe0bd41e382a7000a303c0a78c9480ff008c00585df05ea0a9c15182f105ee00b4743807f009a0f1c01540238016177c17a82a7005a001431383c70361002e04d800b00460ef461383b503b9008e04d802280ff001400581fd044a148c2fa404d8bba177c08d80a11cf604740d58005009a16240a78c46809b30140a48c168047008c002807f0112002c02185db0bbe308461281d5009a032410b821905e20bd40b48e94809b002c0e881b080470014005859d0b22177c74382f5055606ac60d8149185a0f0c6138351020500160028023009a02061e08006809b001446e80230bbe0bd415382a305e20bdc01685dd1d0e013473d811b03c6047405083c1021a0944015404d800a0ed41de800b0369008e00283bd001616742c885df05ea0ed415581ab0369001600581fd0bba177c002802d05e20bd417b82a3054e01340788873004639ec08d8105023a028474383bb021a148c015404d800a177c17a82a7005a0204074800707760644124804d04990646437856281d317742ef80e90236028473d811d0e0a0bd415182f105ee002c0fe8e87021a050c128820303fe00ac3f987ad07760f1c038826709761fc43fe82c90fe903a600581fd0362308c1248203184a3a1c1dd8c2b183630042c885df0b360f1c1e28c2d088a12ec3b38c268103)))) (q (q (ReplayFast.packedGroup 6 0x14ac36c805b00be016439084b709720f2c0a8815f07261a5c21c862b0cba04a439382e9025904a602f80590db20f2c1c98697088610e41c3805b00ba14fc03c8711017e04a4391871f05ce2abe0c6822e8e23016c02f8059040e1b0455783b51a4d18ae1c3874308020384315853f00f22f9c062871097cf017c02c805d1a2614bc68c462b8e4e19d431547218a561db432e87210e291dce3ae873a8e43111c36c85af00be016419183950d220e9429886a1081610142018295053d197636c805b00be016402e87630a7e1cd43b082e7031a08bc32e841708320e4c1e584bb02a2057c09687208edb118c289851b0ee51d7629f876e8eb71b6402f805900ba1db429f87390ed61d66173874b831a08bc5f1865c8a5714ac36c805f00b21b5c20c8749879e0e4a3a3c11117891d162d786728e671b1c14f46d98db216bc3ac85450a8214f439d87710ede0b9c339852b80be017429546d980b2017428987450e66150429e87770e82192c0c682e70cae1b62399c74500b201743ae87330a760634173875b045e1a6c32547458a8615143ae474380be01643a587490a7615043a387430e8a2f9632586d717c7106418f83948e971d1428085110e2e38dc3a541c582e207125efc5a109f52f762d182aa97b707a472f47c585761f125ebc3230de91cae17482eb12a1047e08f872b1b1d2f4e42f8823064620ca5e8c5cd0b960d0a5e7c5130a16146c5c44a97952e3892119c2d7046638a254bc357152d2f3628e851b125d2f2e598832316192f260b981a4978b0fbc1014bc18b4a0c2c5dfc4cd00352ef624d80f682f305e41084bbb82662aba5dbc095009d2ece0b881c88df300ec039464785c209cc32741cd87ca10120b5c16b039906ce32381b2895f1be4257447d88fa045a5d6c05900be350208fc125023e34a25d4c14f084603aa0b7c36306d23762006c05d02de00325d2c0270246032a5d1c46b08d22e861f681ce952b0d3c54a4b9d8a9a1c025cdc35306be33f25ccc36306d6376a26cc5430bd107360e684d89717001c0804b6f9a120e346644a9786d20dac6f24a9586923402549c59f0b26110227ec4fd0b2613e2547c54500e20eca546c5c503412a2e1f184049513171c0d044d984961362542c17b0381259e18a85a4927b0df431049378b6a37fa498c29f082a149a491c4150d651eae3e98789018a20b23bfc7ab00ca1dfa48ec5df0bd124561f6890b8b9a16922bdc48b0af616042be89058a4e39bc2f5457b891615ec47644038b02100c1ba48f585d623d2481c13f027a00dc03b490188321b2a47ac06511e70a7c1d2839691e3173421d48ef84fe034c11248ed891611ca473c54500e2090a470c199047d23761e88e46919709b417f48bb879a12a2364c4610d9122e66fd85ec915b0c8c445c29d10f7106c202487984d215d243bc5490bd919a61bb866890eb02fc0a0487388ba1a7a437c2c9087204ba353c47f0d4d1ff61f781e28ff7007c02747f5890e11d23f9c4150a51027e16e809e8fe30a7c30285668fb3122c70347ad891611d23d1c3f503c51dd629a870a8cff19fc04847678d9e1012395c1231a611c960b881e903851c1e48a831f1215027e100809e82ff05fc0c085a48e0716940c082d6846b08d403b47018b7617b21cec39d0bd11bfe29d81b08dfb08cc0b9820c8df70fd434346f788ba19061f686408deb13041ba45258a4a11d214dc36706ba362a083c03d01c5029e0a580a7020d0116022829a840b010400d416d82da088410246f38996172c2d246f185aa08322bdc41d0e1e1acc20a854b0a4e15ec2f546ef847a01da376c07102851bae6fd85ea8dcf0ee425e46e587c6112420346df87c61b7a371c449091a0b3c255c4ab083e1c3a36fc449059e101c350870a8dbb0fd410140e7815a0452070c0e7001e038236dc53b0bd11b560e885951c710cce0c18e2686530ca400983328d9f106c15046c98b8a38e2363c3a507251b061f782068d7f0fbc0e7466180b2017433046bb8bba17a235cc27b04491ad613d81aa89cb139435e46af84d215ba355c29f0d4b1054296469f87da081a34dc3730ca91a662da85e88d2b082c16b452b8a9614aa349c37f03b91a3e1b9868c8d171af425446878222080a342c48b08ed1a06358867f8d42101a33ec26905fd19ee21c82c88cf3066430d467781ae073a339c3731c9119c61f781dc8cd7161c2f4466381b20892330c2570459197e01186788cb703140974657888608ba329c26705fd194613385708c9b09d4168464980be0164324464b80be0174321464987a20e4a322c1530259190e260852c8c83036410346398a7e17a231bc3e508f118d616a82f48c57016c02f805902520e4c1d286348c4f00ec03a4625899206c2310c49d07ea07721d8c545076111ee23d8aae89a30fd424b81dc8623068c0d2827d035502ee08a811901760772015c4d100550c3e188830f0b49187e1f681d08c3b1ac4239461b84f2389a30cc53d03fd18562b585e88c270bc4308c2f305020b5a305c0df01ce02bc71346018a8217a22f1c021009d0b2e185832e813f027c16542538bc6094a126c2a5049917fe00c832c8bf7385c0d245f98b6217a22fbc0cf032a006a2fac61700cd17ce00a81a88bc7192c19a82c0816b005405a81ab035117560a2811f004200b22c4c307065d0c2e186830b0b49) (q (ReplayFast.packedGroup 6 0x228417289e88ed71a8414884068ed31d8c5b847658e9e0f9422b86808d4b1a943a7467b8cf604c23b1ce050e9d1d5e24887568ec316ec2a685ea8ebf111c721475d8b6224723adc5c309e91d6656d854d15a91d5e19b8dea8eab06842ec85c508c91d4e2a5854f16f91d462a5854f14691d3e1f288ec8e9b0fe42d2416182c212ea3a4c3e50e9218da3a5ca1b144a28e41f2845711da1d2671a84048e8b01041974743855a296a359c2b9057624e2352c4c10d4a1aca326c2db0c991d06596873f85762aa227cc2bb09f11cee56e8739855a2a0239bc4150e1a17b239ac2b513a11c8e3918aac8e670aec565473185762b1a397c2b114e51cb61588a748e4f054c257472385762cca390c2e905c222d238fc3210de91c6615b87c28e2f0ac415e87968e2316ac29746d9913e0b944f3468d82a604aa339c2b11149195e1588a3e8c97278c28a89e88c930ac452d462b8562229a2fbc83508a2209a2bdc2bb1161158e3ed87c7056a1f0a297c4c10d5514ae2d682e9018a21ba27cc2b11481139e22b87da816b06742fb40a5815602d2023c0a517490036023800c89c30d5c54a447986ae2e620f7c54b0af5055e2d98914825301d401d865680bb150c29d85410e2a01e403b865f00260e12000c0010a7604a43b887430db2016402f805d0a7e1d643a04033807206a2000c1290e8613e4000805900be14bc36c40018002016c02c805f0066349c02e8d470a860b5410940338e8604a436c83870a5600cc2a340838612073a019c7430252138429580010db20e1c02c805d0066020c1da83c1077a35246a281ef1a66055c1a88cc283df016402e8d4900b6348c6a582931a2604cc69684bb094a1ce40c6876a8107016c02c817907820ef41088213003206041c28111040634846958d250b2a139a019c743025214ac31587430db216bc02f8059010600cc1e5873280671d0c000805900ba35240f783bd1a8a0d446618033006234cc1498d1283df000402c805d1a921d0c094852b00b6348c1e083bd1a8a0d4466181571a660a4c6898187815a03720abc1a303de15ca041c743025214ac27c817907820ef402f805d09fa1c5c3a2807d898e14b2000c7430252138432484f90ac61b641c38077006e01e4624805b00be000417387230e76198432587370dae107423c863707c2073c39a4001870e01dc01c802f00f204742d7807d0002020c02d805f00b2017438c8dcf1b2e36b467c8135030e3684027860d059a055c25287328cc304440fe46498e8604a427086d9070e14ac624807900ee004400980390cae0e141da82110cbe1c8c324465f8222197610185a305ad192636c805b00ba19743248d911b6236bc09a84bb1b3e12943b583230ebd1926324831d0ec119260c68648830f062c0c3873a8cbb016c02f805900ba0e546ca868d0d2e044418184430cba1c42295c56309f31b6402f805900ba14ac17384f88cbb016c02e864c8caf004c01b86bf0709138609487430db2017c02c805d0cbe138429584f98e961dba270c7430252197c2d7805900ba0efc27084f903060b2432b865c89f3017402f8dad00b2351c2d786d90cc20e1c339807b006e13e2339c05f00ba016c6cb80591a8e04dc27cc2931ae113863a185af0252197c33083bf0ce61c7c390805900be05e45d685691aae084427081810e2e0f0c27c4721878e0ee42b9471f8db21c661c3871580ee1c4e00882108d8f131c35544e789ce13fc38b46738b5e1b6432f8661070e151a330c5430ee219cc325465f85ce14ac32ec6d900be01642b18be50e75158e36c805f00b2150c297cbe50ee114ae3bb85430e7d04a63a1871902521d0c2b1853f0cba121c16d82e70e5e14ac3468dfb05da38f4396452b8a561dcc29f86d900be01641ca852f0c930c8c39a45638e8616bc2b187430db2016402f83950a5e1c54389452f80be016436c839307960e5418c852b0c921d6c29f805b00ba1db425e81db03a2318c1f78bbb1a4e14bc691465d8a561b642d7805f00b2197414f83a50e911976170875d0a7e1d5a094c74302521974363865f05c20b6c3a6465f8cba1b1c295805b00ba19843ab874d0a7e09d4390865f05a11986295871f0e3214fc330471f874a1c9a330c52b0db2017c02c8649072a0e4c3ad83cb096e1db438a874f0e6a1d4401186608cbb1b6402f80590e9214ac32e871e8e43016402e8731155e1d5238fc3a50e411c6629587188d8f14ac3638111040607f42d182d70a5e1c62363c6d90b5e017c02c871f0a7e1d7414f87530d8d1d7617082e70e611d4e1e786d88e2b0c8c38a471f8a561c7c3ad86d90b5e016c02f80590ed21d5c170829f05420e9420e83930c6e0f2c3b1876d096d1c7e29586d90c921a341d286ad0e3e14fc3a9471f8b5e1d5c170829e82531d0c29586d902521d6c32486910d1a0e943508dfb0d5a1c7c3938be70eba1d4c08886fb040607f42d182d70a5e0b3c3b2475d80b6017c29f875d0ec60c8c31b876902221bec101876507c211242024be78a561b6432483a50e4e1c7c34686ad00b6017c3a387530a7e1a143b447538ea60b9c390475380b6017c34287368e4f1d44393853f0ea51d462d782db053d1c9e390872385b60b9c39747218b5e0a7a38fc52b0b5e197414f471180b201743a88aaf0e5d197617482e70e4e14fc38f462b85d20b9c38f41298e86) (ReplayFast.packedGroup 6 0x4c461b80c505d205ac0c681850542024420d8e2f052e160c20384470ba61764587418585d230d20b5c2e9018a23c463141318b5a2c1c51689bb00ca0314174852b053e0a8407e83a5082e106c36e839302622d2c1e581510dca12ec5bb406386da2b1c03182e7030a319445385430a8222c40b58ac700c60b9c2d6836d053e105462388d3045a38dc46c422d86da19cc457416b830a2b1c03188a70a861504458805d0002019406282e70b5a29cc1b6829f054214ac01183a5082e03f41c981310cba051404e81fb02f21c4c363822d045e03940b58d10830b229c2a18541116206142a08780830b2b1c03188a70a820db40c2818d018a0b9c2d6852f054202440fd8417083638bc32e8c51052e03f42c1857f0256101c0a884470bb212e431784a31605061617385ad06da0a7c20a8c4718ae0ac452582ed183d018e56388a70a8615044588063030a0fa42eb88a70a86154471b88928beb30ac3654551914e150c1b682c5031e0b8443f418f864616b4498829f0a5e15441bb83a517ae0e541c8818f02da024c2fa45d7830a0fa4563836d018a0ba419185ad053e0a841d2841b07220d9420543e9914e150c2a087b0830b229c2a1854111622b1c031818505da256c1588e37137d061663c85cb030a06844df4185857625d2031c0010a860db4614888500c6141444740638646150c162836d018a0ba432d806303090f9e1348572830b0c8c2d68931053e14bc15085510a9e0ddc20d873d17ae10240c2816d07ce0fa42eb48858b5a15042a18985110a153c1748930985316b42a1888d13720ba43484ac7914e150c2a088b106da2b1c61c8c730646319411386430446087c614422786461b4c36b853108322f5c113839498e70db444b85410a2a38dc4fc4c3993e6226c17580650b5a30e244bcc73112e327c44e8c27988e10543868700912f16b42a0889705d6309a639c5ad145631cc44d4c9f85d6319264ec2e318c92b1e4538543158e327445385430a2a252a64ece3712a12b1e2a1894b0a0a2532458cac70cbd09ae17683bd0a8613f40de83b504d615ca451c8c711620ac417688a2931f2634612898e993712343174c97850232562e582aa8ecf16b43b34c8f85ce18ba645ca29059e284a644c5ad0e3f0a7c1bb871e990b0b84317469b89821bd418c83b30ada15d4030854904aa149c34d823099070ac43f64c81831a1c7a63ec3dd096d31ee2a78a3692030e544808374986b019461a4a4d855a293263cc95b055a25d263bc2b513c52f8e5f182a098eb0aec3248aac98e70bac3484c71807201ea636ce371651236e1c982310796236a635c2b114ad1cfe2d482e905421064164844318d601941c983cb0e7e063449882310a92236a635c2bb1531236e12a857291930b9c0c683231192238c2d682a10122106c29883750b0212fc20288db18d3111c0c848c98b5a0a84048841b0a62140c1ba88db0b02232420248b384e60202457c2e7115e319415d88b290ff220c176887e98cf165c0d04c65864616b415080910a5e1064298839504422f5a61ac5ad064630d24b3c31312cd318e2d689871376272419182a10836102c204844707c20f8c48a899e91e3031417485ad130e26ec19182a10562106c4af840b0812111c22683e111e2267a630cc4713891a5e5868691853e1054623465b818a0ba41ca86910d2e1a8421c84090cb60f8407e820298b7172c27a4c57961638dc5824c55889a115c5a04c51831a313614b85830ba6101a625c2bb12e5311e263854f0a4d310e032839498730a8420c831d072921de43b856c927f0bac172893e958f30e43898715158d30fe22385d8987b14c45eb487f856221fa61bc94f05d630da563c111158d30de2d68c36987300541084c37929e28b44fb832300ca30d615084190729302e5038c0b156130ce5038515140119a63348296985f06f427d4c2d8482090c01c80749857106c2054c2997ae24041ca4c2793e627d4612c54f1261134e18a84d28e471c8c5024c2395460ab452748af857622ba539c3fd0226080a324c2ed0c9118ae176862a9193111c2268a731191308617682b1149919ce176867294e70fd453947018a9e1c0260fc2bb153d306e24687090b7a17ba367c6cf081530661f1867e895f054c1e684ae982f0c8c5454c158a2a28b2609c5df05021bca608ca310eda1c4451c4c0f8222080c2c6891c98170ab452e4c09855a29c2308c1170c2130161e0856c9803122c3034bff9c621d3a5fec2d70b1e24722a9c48b0aa52fe6245862e926313044984bf58b8613fa5f9c51f0a1a24aa5f8c5c909fd2fbe1da84b697db16cc48e4beb9bf20744103830901a2006a3abc54f0ead2eb65b88b9716ae2eb45c94be98b7a124431740838036037404146b38d662b72390cac31bea2ae236cc7210db12ce62468b3897cf004c18481868cef0c9c33b4187830e073a5f2c5a90b5628c25ddc4db0d152eb62a687568caf0aec32b4ba585762afa5ccc51316e52df61fb801a95b7102c202829308052b2e2df85ec939b281c4ed82b513991cd639a89e2958f038c0a04a9587ba15b2352ca310d4a28a253ac0170026038a539c5c90875118623089158b8a10ea45ac2b114dd229e1e083b50ad9229620d86ca90df0f9422b874f0ed61ac23bbc89d05ca27923b9c2bb15851dc615d880e8edf0ba417088b68edb))) (q (q (ReplayFast.packedGroup 6 0x108c022416b96c62c1c5a58b85063a05aa0c7ca1b145a28cc507832102d7124419b8ddc80fb018c45380e901ca05ac2a083850026005c1da831507820ef43ad84b7088e12ec2a18019042201741b6807d0d4a0b9c0718611028203f42bd85ad0542392420e83730c6e311c5b0407d86da018c1de88a70a8601742a083b5070a005c009801901d20c541e080e50eb605ac25b84470976084403e86a50af501f64d3807d137105ae2a08385076a0ef418a83c10eb60db42a085430446089c738889681cb229c0318541076a03a42a183850032004c0d48309002e01741de836d031e1f5c42e84c701ca19d40b582e70aa105ae0b58890898f12dc223885d0b5a04743b980e3028203f43a48637064610744c382e70541063e0c78063114e150c02e854101d20ed425b8447070a006410880130626005c1de836d0a56131c2bdc5ad058a184408e80e3028203f42bd82e70dca0a8420e8637103115ee2d6857b0c6e1d2420e832305420b844b5457b8af625fa295c18f00c6229c2a1805d0a8203a41da84bb070a00641088013002e0f042d6836d0f720b9c150841d0a561a9617e85728a571844071814101fa18dc5d28b66831f0db403183bd114e150c2a08385003208441da80e9096e179c1898017031e131e73882ed022e03d416b8597088a119a0c7c393044503a6453854300c615041c28019002606a4184831507820ed41de836d01d21d6c0c788c1098e14ac19185d70cb714144e045d7831a36cc1a78db48a5716b44c38b010e262be2263c5ad16c626ec3898b76831f018c4538541070a0c541e083bd01d21d6c2a1801904220c2400b83b506da131c2d6852b0982063c17685d70dca196c1f2807d12ba26c413985bf17fd196e28289a88baf196c2828af6831f0b14308811d0bae01f432d86e5031e0b844bb465b80fa16b444c871315fd175e2d6887f0af71b9432d89708a571d1443783e500fa26e45ba82e7063a11543b344c78446131c2b9826907d201f428c88fc87d3141450c4227928e01f44a642238b5a223c03e89e5129a28ac64e89f481d3018c45385410a860db4074852b04461da44588b80844728b43a5832313ed03a61b68063114e150c02e8541076a0f041c28309002600640d482230bce16b411380e905da15ec2eb83e50f020fa43a782e718ca2c0a2ebcafb0dca26ba2bdc4c10b5a16e42eb83e50af61d941738c650c97193c1398a488baf1d8c1738c650562291a074c31301d20e4e60982f2844f0e4c39783930d8e175c39842238c960bb439f8223145227e44a88a1f0d4a122c1918c65043e36da111c8c5118e15ec4f8832318ca089c321821f044634d2463c5170ae609a447c48c5929215ec4a3473f94620f9c39f48c3879a3782460ca2d0a0a28ca45ecb630a0a2da23b9ca1b16e223347388772916314545bb452b8b5a26ac50d8b6316e22d74173818d0b72115c29582a1053e106c1bb828d15b6100c26a864e915f0c843b347698b5a175c4e482e70ed1228e1918766913325fc4c2807d8a9e16ec03e87090bd921fe54e8af705c23092437cb5b10fe2d823a2caf515fa2c1424585bb00fa1c2444244c7944227cc50b8a2b09160f342a78dee845b0c243a240e986da22642d680e9045a131c566886f16fd131e2d6874f09161074387888515b20b84150422d958a21bc5b640e986da22642d680e918960b9c14f8415188e0aec564407d898e0f942d684db0da21ba431b822d00f921be170869081d316b42eb80e905ce0a7c15d841510dd22662d6888f110e1d3c245857b083a28dc3878884910f27844a488871445223e4ef89471432221e1718690910b153c2dd85ea90ff153c18e83cd1bc521be6238ac08fb30f943b347818982107415082e705da258413985bf05390e4e4df82e707251d9615889588ec70ac44ab472f8ec6175c176872e8ec70ac41768a6c8e7f23ec15b89d08e270b9c3b145d78b5a175a363c6c712e22a7455f86e585ce3192363c2e1057626bc1c98c9d15f5192e363864b07ca16b437287130e9e15ec20e89510e7b0b8c1504713929232744f846e5929627cc51082e30fb11b1e50b89df13de32744a3465b85c2063a2ebc86f0ec515ee3a7848b083a1c3c726452b8b5a14ac0c680911c5e1a8462645518b5a06340488d6f1ada38bc35082970b060d1c203452b93561d944d9422d83f608b21f4c9af0e9e26da1c9c5ad16f21d8c5b3422d81fa09c416b406380c6229c2a0854306da22c411683e915ce23144c880651656063417385af053e0a8401183a5082e08bc118839303f609541e5865d01fa04b40a884bb164a191417f8aac87d308b445385430a8222c403183e91182150c44382e706da14ac46385af126206842a785c3118514ae2e8857b05ee228a251c023074a105411883930a4e09541e585490ae50fa61f4822d05d216bc453806306da14ac2a8818d09460ba42a08ae90b5e24c40d0854f0b862b922a8c2e90b5e150c1b689951c6e263a295c2e90b5e2cb47248373188e31b21f4c22d00c60fa445344a380ca0a7c4988023074a152446d43e98a86150428a836d131a1cfc1768c6a845b229c2a185411162018c4a189eb11320bac0328a010b5615044f5836d17c506160fd8642826309cc5274063914e15041de854306da22c4031813111aa227c44888c9117904c62a085430b5a) (ReplayFast.packedGroup 6 0x1c3c71e405d800201742a18bec80bb01140b6822100021a5c1c283130032004c5f5831507820ef41b6846107261d2c02e82e7184e271202ec4c10b5e024414f8e4900ba1054356876518c2063409644618b5e2c2c4df8b6716f21184173848b09ea381c2e483eb169d1a5e022816d04421dcc1c28017022e006418a83c1077a0db435584610d2e1d2a3b9c2e905ce224a34bc5af0c060a7c34b805d0e12105463080c311be122c4424769891638f23b2c58311d91d8e17082e712f51d2e6138b6c88c32d9c5bc84611711185e2e584cd0b490f9e6048ac4844301140b68385062a0c4c009801700320f041da83e7077a000411086510c2e2fac3e985030726145c2b9826911f9185e1c2801907820ed41358315002e0ef41b681170d56309c4a6889d144628641758c00844301140b6838506120c4c00c83b5000216cc2ef861707ce01140b68385062a004c00c83c1077a00042d9874b04422fac28187d5072713d42e48468844313041c28313002e16a41b68221184e0e4c3bb474b87ce1f4a0dfc59f0b2a06fa39fc48b0e5716e4111472793ca0b8c4a646c792920b8c4f046ab8ce6165c27a4691826e073a339c21105ad0f9e1f3873e8ca339c404143e7876a0f0417682b1057a0f9c3cb464985d20b9c446464585760ac43ef461789761c4c308c1cf026617a42a182110c25128e0c688ea84a3160c09642278502055a0dfc1bf09fd088630881fb0d5505b600081318b6601ae2a0891c808b00042d9836d07de1d1c10180fd123a150c2a0806b008a2f9445089f912a21cac397404580d600041f780450b6624742a187470b5e04c444988d905ce06342608091025a09cc17688a8826301ac00081310b6624742a187c082630004022806b0b6624742a0886105d216bc1b6818d018613042d783ef012204b4176813082c30244096ce2f0a620a5c328837480d700043a3812d00d6145444d406b825a0db400083ef040603f42d9891d0a86150428a806a825f0bac363406b8b52252c32489f305d601aa096c045000204b43a385150ce504b6022800105d216a42d9891d0a82150c1f7820301fa0db414f82c9074a10e415882ed0a2a256c3638a4a82572c1436389b881870ba414f84c100ca0634251406b853e0b241d28439025d01763488b7e808b00043a3822707de080c3a0805d025605843c8881306da1d1c1f78203025a0e1c02280fd058a01ac2d7836d126215242828519055a2dfc4948a77037a0ef427e406b8b5e024415089310e2214c420b82510c8a1a3405f80c3040e073c22383190e4e1bd4049818d02da185c0354161825600043a3822707de080c3a0805d008a16bc0b088bf112606340488531035b0c7c37a416180020fbc3a3820302561304113874100ba0db40b08aa3035a25ea0b0c00107de1d1c101871302561304113874100ba0db40b089b7160606b60c68065063e24020b0c3ef040603f40d6412b8e82218202ec0fd06da2f944a8805d0e9604ac096c3dd02c104ae4508a3113d22f945148091054230440a98531082e04ac09680bf0442073c3aec3190de91d2e45089e901fa1c4c4fc8a290e8b019415084170c891d0e2e485a48e831c8c39fc2bb0e631454405472f8542019420b8419025d1c8e28a87d28e270ed40b046c780ca04be1ca812f0ca30c6405f81ce8c9327cc032894a844f150c5f68000835b16bc17082a1082e0244298868d017e073c18c886105261bd2031c28107de16cc2ef85cb182616942668063003504a62e58bc080c704a412283ef008200f40e7400180c615042ef85f90002089c5028b330c920004113872280c700041138ae70ca226445028063070a0c2418a8313002600641e083bd165606a40c686c7166615ec3ad8a5b165e07241568aad0dca246418f81ac8d8f089c0008c75140919460318001044e0e1418a831307820ed450285430ca22ab415d8b330af61d0a33ac5410bf1089e11386750d4b15043ae4675844e000403183bd070a0f0418a875b0cea1b1c35246e584d207ca363c3bd070a0f0418a875b076a09ac1b6857304d21b1c5948519122d1b1e2d78c47082a0a7c1738505131906b60d68da88d4b28042828a028ceb018c113838506260c5431bc2f30af716c42ef82810b8e16922a8c9fd13fe11845014227844e0f041da85410ad9089e113800100c60ef41b68385076a0f0400c801700260c54184826b04220bb46198551165a09ac4ca82e70b5e24c42a78b310ae613f413481c08aa30ed41e082ed18661544738811705ae165c27a82b114ae140c52c4551876a0f041768c3304d601dc0d482b114ae290c5298a5512a606342458dc31b6e14ae1c78d3a88c3122c0c7426b8a861942113c001100611841da8001044e0b8429585af06da0f04498854f166215b413582f28a570aec11344c784ca091a230c0010e82089e0008a01076a089c2a08c04844f00040318a07077a0e141e083150a06280c62d89cc84470b8c317418f988e39bc442416b84e622b2074cb8116ae37d45b840e590f61b2a03ec3e507c62cfa02ec93f10fa0b8c44a404585c20ba417388828003018c1de88a70a86000402e8541070a0ed41e08019002e004c1898315061206a410880e901ca1d6c23080e301ee01f40c7816b064201140c687bc808b35b46d58db71b6634d46c28db51b7203041288093029e)) (q (ReplayFast.packedGroup 6 0x1b94390c3230e411bae17086ea915b177c33982d7002a00641ff817e915316b41918bd70d960ddc20d829f080a0f8c443488d8022005444648a7827a04fc01b80e29143044444a489f8dbe268a44ec2e30f6d226e15b87de8fe3095c17187f091330fdc2d2445789160f9413d845711321c2c72648998d421eb244bc0fd11211eb63d68406912b09ec448ce290219223e24886ad08e9221e55982e3132d1eb605f81aa8d171a2c51289ff142a1b1c18e83710b5a1f6463488868d171f3c2a8c3870d1628141b88713079a15442bc8c690f591a2e22a868a911b038c3b84889863a0f3422a8e19039921fe52f82af123521f652982af122521ee52382af121905063b8803b028121d618e87668ed32c843b48a5a8e8b004400a87448dc31b846fd85f090df0b8c4f448218a9616fc2f54819817e04f23f3c31d1c591e0624386608e2727ac4a1871313b51c5615887e48d170f9418e83cd0f0207341b882770e2a1a2a3d6c48b177623b23c6c3e506e211543c0c31d079a10141c88777874a1a8a3b9c3e508e91dc603b81408ecb0f943d6475b8ec627a4171895088770ef421d475786822fc23a5ce771c151d1607186108e730aec15e87988e67216422a88348e5f0ae43d345638c26158a396c2cf1c7a29a2031c3bf00c51c861f187668bef1c8422a85f68e431cb422c87208e5b2c542298b268e43112c5a347158916286a389c2e30d191bae4a082e313b11b964a382e313bd1b664a282e313b91b0613d86ab81b206aa352c48d0916282234bc94f05c6279a346c37108c1196e1678a10850f0a1c00d8651821e19ca324c453107119164d7848913450a1e1438289003518ae3ef82af0f31184e30982f70c8a0ab43f746138c8a204a308c1670279061e17081868baf39243568dfc8b730ac43f3452b86e207ba272c39109ca12a2281c48d156513e61f6845f03a112be1568a5288c33924356848b11da10e62be862e882f152c2de85ec872705041be871482db16bc048829f1c5e008c14b822f00c221d2097c0bf01d3054409e40838bbe006c1438bc080bb39242dd854d091a1baa000c0010b66018c02e83b50262089c25d83850032005c00983130612020c1088651039e04cc309405d808a1f5c031816d008a00042ef812f0a860e4c2fc83c1076a09ac2d78385062a0db456e82e11c921ab4074805d0e710e4e0b683c1076a04bc13580450e66018c1e083b504d60e1418a804500020db41c982e1101d0e4e13585af1c920aec356872100ba13e2110cde11bce0d2c686412f8b5e018c0b6838506120c54189801300320f041da83bd008a00041b68077035204bc20b839304421d6c45e84391bea107415082e70cb626ea21ccb4b0a0a2d4220bcb5d170226cc5bb82210eb606345a18b7b09220cdc6dd439396e227245c68b0f031a175c245852b1b8504be022806307260bb439682ed025e0fa617387bc825f16bc2dc862f091622d2061c2e105ce25e2031c00100c6030c00083ef040603f43a38045025e0fa43c6813105d210e4435412f8002018c3a3871280c700041f7820301fa1d1c02285b306da018c11387d70f1a0ba42d783ef0542105c20c8821025e1ef2031c6a500020fbc10180fd0e8e01142d9836d02da018c48e854308c2227c4fb894f17ca0bac39744618b6624742a1874708c20ba4173889088c316bc1f782030b6624742a180fd0e8e0db42308b0f11c61cbc4e444618e8e18ac1f7820301fa10e62d785b3123a150c1f7836d18420ac41508417083204bc176895e80c7011403183e9982a28e2113c5431239018e2d7804500021d1c36c816d07de080c07e82270a86018c58788e315ba2e0415084170d1a02fc3608447095d018e1f7820314e61d1c15d8ad10562140c5208ad505aa018a113c001008a1d1c1f7820301fa05b42d786d906da089c1c98b0f11c62b743a289c8872701143b842279602234439789b280bb177c11340458002011402e80c388c62fba02ec0c300020114098838500260c4c184805300320ed41e085b3123a150c0d48315077a1d6c2bd81c904420db417986e500ba10e41c983e90916063c34b89f4887310e42308611091619244c28697863e230a324c18d1b760d5c67746118a32247a230c5ab0a9e063c498848b091a0b9c4cb44398a0a1464493405d80ba16bc21c812b031e2d8458289b916920b9c026443996822dd43ab8b5a830f0b9c4b9416185ce06340b0412b89162ce2061c0451c6e00041f7804502da0ef411085b3123a150c1b6818705da0fbc10180fd0e8e04ac06183930872141444e44398faa16ac2a7818f1262123417589448727141451140c38e8e030c1c9878b0b56153c0c78931091a0b9c44443938b560ba41c98e49126209cc6fd854f059e2992061c5ab0872118417480c31262153c4d844618a0a233a21cc50515fd04ae02e85af0c9204aa0c3c001008a1d1c1f7820302da061c5f384390659061e1f78187087300442698636872713042d783ef012224c4096854f031a1eea095c29f05920e9420a8439188e04ac469405d944228ac02e8a0c8443117c48a405d891a063a022c0010b66177c022805d076a12ec09883850032005c009831306121944308808280bb01140b68385062a0c4c1e08221077a00042d9836d00ba287c514848b031e28dc60984f513aa17245098df5083a) (ReplayFast.packedGroup 6 0x278c71d8749155105f646480830186127c0be8847044604ac18983150b5e28b41b8852b1956011451743158c061a3438482cf16950c4e57789f30b7a16bc31742239192020c061849f108e09ec095881d044616b418986ab16550c4e2bc85b10bbe0dc40c788ed195610741c28313062a1c3c2d2857b1c7a170c53c42239192020c061817d108e1a7c40e417d8186218c40540c3810623242d5822307220e9406184390c061c2422f868d09161714444817d15121da222fc45f13ee2a24526445f8f6216ac245829f06ee180c35e85c50492117c0c686f51c72111c1ad84a888bf16ac3d6871288731bac17082e30d2e122c1b88551031e117c0c8894c8187020c1118391074a16ac21c80c30d1a203a061c24901862a6221cc08304460e4446483a50f5e10e424589e706e215440c7845f03221c9a21cc96b05ce27621d2c5ab074a139424584390d1a180c3848e3d0c6e2a2453346378b56231221cc2e1087106b60c681ac89cb0e942d586eb0c061c242458e3d118a2a2452243a589160e94272896f12f20dc40c78df512ee136c0c886bd088e22ea272c5ab09ca1a343018c1b1571139617384398d2e1b641b8890d1be90e9624585ab12d62a6c31b89d8872323243db88c90106088c1c883a514360ab45448a6e874b23240418223074a0e4421c82490b560b8c14f837710522f5c0c6868a887327bc1568a89148d0e9611185ab010623241c883a50016265c4a385bd19090e962d582e30c061c241678836872316ac4ef8a9d158625c4173818d053e0ddc1d28bd70721088e2d5808304f610e427282231c76122c3de87df06e21a340c782e30f761ecc0c8844703091f7e44488308f7b1ec440a82e30f5b0f9422a88ae8ec30dc463242238b56122c111869f05c61ef41b8818f1c6e1eea34fc6030d1a1c24167883e8447122c40b87b10b7a088a308c37706662f5a272ca8d09c913e605f81830449139621c85ab1192196c2728a890fc913962df889d0c5d10e604184390c2238ec24584e51542222455644e5891609ec4008371031e13e45558191088e0f3418f84e48c23203c21c8083091609ec4008371031e13e430887df0b8e389c0d5803d019e036407b8aab055606f405e4611891616fc40180d90c2203f448d868489f311540c244399192201a1ffc48b05ae03f421c40d186e21ec2041c5df0cea1fb442f88690fda23244238083145a16bc46d87ac810723243f6886907fe020c3dc88470a961714171853702fa20b2041c5c50b622b4455f89e30916152c2d788db0c0614dc3848aa910421d841f6845f09f21a7c06880d7147e2b3c609808290d31fb41ff88c91c76202c423882d10ba152c29b886385c61ee229bc5ad0a6d1fb62ef86750a2621a446485df0cea0ffc289884d0fda204443187bf0802122c2d582e30e7a180c2308537083a1c2429187651c7a03f43a2827105021cdc4e948638bbe19d43df848b0b5617142ef86750b620b8c301829f0e120ddc442883307da117c27c869f01a2035c18c83250dea020c0c68a348fdb177c33a85130f7e177c33a83ff1c7609ec4648513109a16ac3f6873d083a20cc3f8c8970ec91fb62ef86750a2620423dac5ab0c061c242bb47ad8916180c38487611c7a392435683ff0f5a20c43b280fd0e8a0a043f647ad8b8a16c41f6845f09f21a7c06880d7064a020c43145778916245229bc48b0c061c242f8450386da095c17185ab0592110c11880610a6e0a7c1bb86f50a460c6445e87f087ff0ffc07e85df0cea2324281812b0aee2d945a685bd123612222bbc50311920ffc07e812b11fa211c3da87ad0aee15e448fc4751237107438785ee91fb04ac55b88fd157d245e1678b3b122b152c2f8491380c20c641b688bc91f70b9c47d450387fe03f446485030f6b1edc3da8489121b107438782ce8a0716ac1ff80fd1192177c33a850305c6392435687ad121a10e4426490d8916123459e47ad85c63924356865b0f5a10e621c84748f5b0b8c3018709106e244c42545038bbe19d440885030b561eb43018e490e121ab448a88fd08ea2ae42be890c922b2acc56189138b7a24362a585ea8f5b177c33a88110a060b9c40387ad11fa1b623d6c27b0a06201c47e87ad0356036455248fd8b7a122420e870f0bd6152c40748fb9c0a1222478c5bd0b7e298a005c48b001523ae2de85bf139d1cde0c6816c8cb7122c24688368c6f16f464745038916140a1ffc8d107fd129e253865a8c571cdc47143ff8ce60b5c0c083ff0c6d0ae631582ad05721e5a1ffc8c90c2219cc00c801507fe103c20886d491c7130429448df81ee0aaa46dc2e105ce25d246cc54f17f5235616789a1173a2672469c49d0df5232646785a307de2322468c28105e51c0e2ef87030ce5233e0888687119b0efc0f148c9822238a40868744918f2c5c462c5bd1935230e22186cc87430e8409f48c18642073245fc3210fb122f61e583ac8fe70a7c26087f29123044444847458e8a19ca3fecabf05c6269a3d6c3e50b5a11d4358841d0d420a843d684490f6a0b8c40247ad87ca1eb21c8c3cd063e0e4437a836d031a25b44b881110ff91ebe17387ae916b117c0c84749953e1e345684415987a0242061c41513ce115419080c30fb110563c68800830b0dc419181cd0e921a8c07e8415030a0b5a458c30b06591b9650b8a0913de))))) (q (q (q (ReplayFast.packedGroup 6 0x10743f8884e89470fdc37944938016204a244c48b109d117e38582ce82db04442df827305ce05b431781fb090e197221cc54b104239bc294441f8016218220bc73b14710f9e1f38a1e882b0c8c0c384f908150fa61d5836d0d350e962d583a50982272447d8b70874b0fa41738645074a25821f4c0910542087c20e848914e10e9610f86b0862b002c41a41878b5610520bec00b10b1039645286f480c703945eb400b80c6002c428406380c6002c42a4063951a018a041c5ab0a0624c2031c063098216ac005808305da05f40c38315074a0fa44cc8a6114162bb40c685bf04e60dc4048864f18ca0f840968b1487d313042d585bd07d61244703864b13e10e961d2899905ce282a1d2c2ed098216ac24887d107d60b9c4c0895906e2087c30e4315898228544d28b3714d60c541d2418782fa018c005827b112a06ac07e80d90bb2111c422810715da061458a417d8016018c04182ed0bbe19d40c3817d07d213042d58e491bf62fa45308a0b168a16fc139854b1042193c237893087d3130450a89a5166e29ac1d2c18d0b7a09cc2d580910c9e0e941f18b1e82fb13042d5831507d20b9c4cc895902fa26d21f4ca271c6e14045114315942a0b9c4d2418f85ce02420c3c5df0cea018c04182ed001609ec44a81ab01fa02fc06c8845020e29845a28b150b7e152c1f285ed0e1209dc61f8406820f16f41f58491123d020e031800b020e061c0c785ab053e0ddc0418be91332282c0d68aec810728544d2818d01061bd20c7c00b020e018c0c7428f802a19420c7c5df0cea061c2d5828f031e2fa441c4187830e1b1a0c7ca15134a2d7c0c78187031a095c2a58222851f2af455a89e10b7a12440c3862e84471304384870d0d8a124c36886050dea08c429389130acd05f62de83eb092205f20c7cb37082e2d7a083c27b0d560bcc2e384651c7103462488e3c81070c7c57940638222002c2d88895123a063c46785470b3e168c16b81fb02f20df43308487078e0f0c5fa87530185002e546800b0106018c06881070fa616bc147822316c50a3e04182ed0016018c06881070fa616bc478812b108e177c301868d0e1217ac2a588c515de19d45a64107820e018e005808300c60a3c24f8314874b09cc2d5821f071b0f840964315862a18dc41f43158b56177c18a87b50d1a23144208675102d0c5641b85ab053e008c1bb86030e120a2c17685df0b7a12342f58917109a19d4000841f10f6068c18986f51b7e0e34291822f0f6d0c4e0c584a284470bb430187090916088a0c7c111119e168c33983ef0bbe063a147c111119e168c16b81fb0106018c2d5800b05da180c38482cf051e267c533818d04e605b2147c1110b56180c38482cf05ae07ec388870106da19842438e3d1c6e299210fc2730b8214d20c7c6751119018e00580830bbe0c4c03186a5031e19d43eb85ab0c061c2410f88851c6e286210fc5ab0d1a23144f6418f85da23ac2d586030e1217ac3eb85ab0a96129a031c08305da0c4c47585ab0016087c031818e843f16c448e85ab0a8e0df40c7c661090e18ba0bec273031d002e546800b01a21f4c17387b8820f020c17688f101a2233c2ca85a307de0ff4088867300220b5c45380e302a238e41c984470cc2121c1f440d181060bb413d8895035603f408880d9108e04ac47885ef0e12136c3b98489162d002e041817d093e002c1898107051e122c176821f05ce0c5400080d103160e944aa88e90b7e107a1d2c48b0b7a107c3c940d1891603444be895506e216fc6df841f0345034624585bd083e068c0688dbe862b16c42a3891c843f0bb424588eb062a087c20f879503121ea218ac2ed11d6122c18a8001083e068c1d2441f8cfa05442ec844707d312ac2f743a59b7e0dc43e441078626041c147c3e90fad041e0be800b0626127c04185df0cea0bb41478106831f1dd441041078bbe19d4083831505ce38dc2ad87bf0916152c6e282911afa035c0d48175026604dc17f8255031d041e1768107051f0a3c10fc21f1c6e1d4210fc8eb091617ac38486d111c6087c3d4410789160c5417387bf0a9638dc2ad8dc5052235f4083803d0be50c5624582ed11d638dc2ad87511b8a17ac38484db0342165c71480fd09121f32189c27b035603643aa4223859e38f4533418f891607bc2a5836d0be21b842b3870907961b143ae83ac801705f404185df0446002c18a8513062619d40c782e70f6d063e4a389ef1c6e2864442818f0a9e1c2438786c50da2107c28388e311f2087c33e86f502a20e2425643918892305a18aca1b05ce26aa189ca1d05ce26b2005c00b05ce1a92111c17d04f6389c0d58183017e03641118313034216dc32d85ef0e121b1418a8bd710510c5657586df15c50c4e2ef86750a262132111cb3b0dbe2c820bec0830222233c44a83e10b3e168c1f782d70ce622340bc81fb022222542f082ed0bbe19d41be8661090e0f1c1e18bf502fa088c173899f12be23544e085bd04e61c2425f86e88447283c502812f8dc604bc36f417d8186152c2a7875105ce270a061c8e31cde17c2041c8c90106030c0be8223108e0c4c245881d062a28b42d786030e1238f45448a7a862b122c1b8868d031e16b42d78a2b116a2802189c223108e38ec40e83130b5a20b2189c68d10b9088e46d87fd04460b8c4a58983137638ec3c6898c8447) (q (ReplayFast.packedGroup 6 0x1014282869d16a629fc6fd80d08a53144c419450389fe140c2d585df0cea14a429785b70b8614cc28989c68a670f9419087d9080a0b8c34e8759117114be2d5852907ca11b42d888ad01fa14b4293899e8a5b0f9419087d9080a0b8c34e888f157114a655689910a4a2c62293c49108ad140e2ef867509fe140c28981a10b6e170c29389a111b20942293c3210fb20b8c2828ad68a4b0b8c5f4452385c622fa281c5df0cea16ac289899317d22c6a128c4910a0617ac07e870904a20b5a281c5bd09220fac29285ea89ff177c33a845f0342170c289850516d5124e1f1847785c622ba22fc00b06fa126433041ad898216ac298821f12a606b4521445788ea1ac435088c088a32ccc56e8b0f05c6228a20fc475083a1cf440143a5967e1c8457d412f8dca27f2095c5ab053e0ddc3b386f51665030e1f283eb1639002e0058851001604ac061828104f60e4a095c12b05da04bc061800b072504be355812b05da030c005812f07271fa415887d2825f04bc4698392825f04ac176800b025e030c1d285a9108e1f4c158895b14c60b9c5f443a5825e0e4e00580c3108e115c416412f8016030c228812b0222233c17683e1114204bc1c982e7131a266c3b5845e8727181c158848d14c504be500812f141904ae061800b083e030c005812b09260e94355812b8256030c00588d307260e961d285a90576252c39f8a16874b16a44ba89e3157e0b9c2a9439388ee0e4c2d4872b0916211a1c9c98d08ae269a095c12b0926030c2d4800b074a1aac095c0c300160e4c2d4812b074b13fc46d82bb156e2fa455f412b8b5211dc095872b0f710e4e08888cf07c20b5c00580c308a216a444884ff11b60a84463841b080e02fc09e839302a20e9433044ff8b52252c4f18a0d091a1caa228cc5508a22c5a23bcaa908ae2afa20fc28104f6195c39a40e980c2050a061c41f0017030c074847700160a04641400b81d2002c4354477818603a413d87d6850f063417386690de903a628a80e882fb149c491847682c316ac0b040e980161f0400585ab018609c413d84c101d2168c0b087da818713fc0be828701860bb42dc44ff82fa0a1c15d80c3101113e62cf822882fb030c0be44e78b921694272c4cb177d136e384870b0d8a109629984250de912b62a58257044617aa0ddc4cd037613ea255c61700350a1e28a828688e70c940e742878186002c1438a2888730104196838d80320692143c6ab01d109460fd86d111c5030e28a80c282db1bcc30b8286818711cc00580e909560e340b682ed0b660fb42d5848b018610e407e84ad031a0b9c04882a1083a094423a44ad891616cc4e489610b7e17bc38484db0d0a0dc44c4806b094f144c4e544398b560b5c38181fb0b6e17242f7862f0e120b9c36889c9138a153c47140c38b660fb42458a3913aa16fc06180fd0bde1c2426d868506e227e403583ff8a2628ea061ca3905ae1c0c0fd85c918f6030a0b6c0e9071a0fb425585b3001611cc2d583ff0b9a1c0c3ed8763054210740b643ff801611cc1f3c6130fb50e962438e40871b0ffc17684ab01d2002c23985ab07ce03f421c83a516ae29a44d184c104e616fc0c682e701220e343274439820e284a1f3c48b0b560b5c0fd872d0e121c2c368860308720b9c4e48961134613041f583e6887328e44ea84c10a5a10e41b884a714750e9623683eb0749129e09889f887ff12ac23680e9001611cc2d584a70ec6024472486ad09160ffc0fd84ad01fa191423a818d07c209462c08250895b16ac301870917d217bc4d1857f0e6d129e2d589511426129c46244ab801603a4249884e895316ac384870b071a1ba2212c3490849124e1f788ce88e71aac28a80e888c31bd41b886c30d5a11da20bcabb05c6268a18acac505c626ba167c195033a006a13bce29026606aa0b6c2d507fd03a60058861001603a44db8493145206341738b8119120c52074c49300160c542d582cf02da25444e484c1001603a44d783e5091609da1f3c2730b7e14d213bc2ed12c209cc2df87751c7903a6005811111a6227c4d180bf01d21b8a0b6c315092605b4140858f04e2168c005827707ce21aa13bc00b0b5628e44ea84c10b7e233c50f83e5091614d4358870b08e615dc1b88a3b00d627e20b6c2cf062a124c00585ab02da09dc51c8b7105ce122c301870905da38f4540427785da09dc1f3c18d0b560b9c38f42778016275450f848b1c7a1c2413b84e7118105b62d582ed07ce28e4540818d02d90f9e08882d703f616ac26083e705ce180c39b852f0e1215fc1b687810bdd0f9e0888673111a044417689d505ae07ec1be81e30cc21634243806b087228ea167c00b0f8212a4005831509260b3c1388281082e0f9c2d584a71c921ab43b280fd07ca130432784610a6e16fc291873713a90b3e005886b00160c5424984a9094e16ac724829f06ee1ab416780fd0eca320450f42cf8016124c25482d70ce605e426085ab094e39241b982d703f614a42a486030e120b3c0c08701095a122c31785b70afe1cdc64584ab18f512b65b68757167d12ae1a084fe8953234424981110e89129e3b1886e892705f424982ed001621ac005831504f616d4253848b021a060c71480fd0eca1ac420e85310e1e2f5c3f78821104a01ac43644a7801622844274493862a002c3e088a104f6002c2d584930e7a) (ReplayFast.packedGroup 6 0x2a04157867d127103960af85ab098204ac1f2832101ca222c0c685bf12c104ae53882af0cfa2492074c5ab13f228e44ea8a1f064613041f285bf11150346005815f132a2ccc5748a07031a13040418b2306e20c7c1438901017e03a2040c58f00d60a0413d85ab0eb604bc60580810e76130409583e501a222cc4b0412b935e08d457d40818eb60202068c18d01ca0c8c6114063808a319c2c785df00c6088a040c9f9147225443b08a1e80c70a0413d82710016018c068808107fe04ac4e481ad16e104ae00580d1043d02062d589951666281c52e8b3516460b9c26080810a9616ac30189310e1211bc41040c38bd20e9c25d4063850209ec2c782710b46002c2ef818502be17a403181cd04a2030c4e48b5705ce06341f183210255030e005815f0b5613042818b990186097c14e869d083a101c05f8143027a0e9c07e87f51ce1094608883a103c50736005815f04f62c7459981cd1646030c24883e8839b09ec1448111114d0616140827b04e2018c140861280c716ac5038a391476284c4ea84c10a960f8c2de8062825f168c005808389321a1a031c77515950116031808310d604bc0318045010607340c28989064203940c1818d1c4e27e20e6c12f008a018c041800b01a2177c0e683db0a8e1a6412841cd80c60114041800b025e06240e64251935e2bec50f82e7046b06340c341cd801603440e681851312148c55142238a8e17a20e6c5ab062a26bc57d8091030e1a840c68415143d04be03180831069034624b86fa808b018c04188d3025e011459989c916e206b451c4045825e0114469800b01a207341ee821f97320c8428980e51396063451d41cd8016234c0af828f1ce2121c45380fd109e0f9422b40d1801607341ee80d0839b002c0c4c49b1ce104be2da806b025e144c5cb412f808a16d403580d10016234c2da806b17320f942ef869902be04bc1d38143017e101c351837706420ccc37a412f87ca002c0af8e71097a121c213842b0e0603f422b404591a620d402289c915ba148c5b8404591a620d4097800b07ba15042ef8699008a06243ad88be81cb03940e6418980c21d6c4d78a1f031a0c8437a86cd088608c412a8574825f234c41a84a7025e0b8c45f8b98825f144c56f40d18a262cd2041c6c90015018e041812f01a209440c4806316ae2c3c5b883e306461244202869d0d5a11d407e823480c7002c0af85ab0982088c10f8185064626bc59f8063143d087e57d8af113f2030c24885bd043e0bb45274223904a06141918223167d06260058083025e03440af811103110946041812f106908d6005815f031319cc16b813f002208d417f40d18312034412880c30b560c4c0c2845113910c4e4c48af10a4a2a8a128c315074906262d58b1d132a2ac417180d117d22c8a068c11101a104be00585df0bf2151c097815f05da19f412880fd02220e7c189818907ca0fac19081cd0d3a1ab423a8491107d0fae1f2818507d625f44f682e7115d0fae1f28526835b0b9c45f41898312246450282af14b506260c4891113f60abc528418989220fac20b84750d6214c40d686f51286062447b441787d6124423a86b1035a0c7c4f54313882e0c4c4908a6f055e286a189c31310fe2822189c32107c6101435183770dea0c4c28c88f8882f21f44fe439f825e002c2ef85f90a8e094408880fd02be16c417f81ab1c4e185405f81831ce2068424385b7073e105c1f2868108e9105e418841715c20c7c230441787d6105c38585ee882f14c4212439f90520c84425839f0de90946005816b82be240a097c12f01a2044407e816b10620c840e6869d0d5a0944296899e84a30fac248847482d72b0c59d89ab09262c82097c0d102220944097816b082e061454d86eb117d105e55289fb055a2a24528416b81a203f4083412f825e2c4c4cb8aeb14120634454412f8982105c54483e30b7a16ac0b5812f0c8e291c17088a282d716ac54e8a3d02d6277a20bcaa713fa2a24257406387c60634031425181a2044407e8a8904a2105c41381851536148c4be44178b5612441f5845707d6124423a841d0e1e38f420f895284a316ac1288b13132e2acc4438aeb0e7a106c20a425190520f8c20b825112fd105e23b8a9d04a30ccc454422387c6101430886a281a338a43398e271119020e06880830446002c1ee854102be105a111c86b044609442898b58843f087c13986b1053a11d420d80fd1032101a1f4c5bd098216ac59a8a070a9617ac385821f05da2972128c5bd04a208be2a5886c8447117c5cc408390d6002c2ef80830a821a6411180450bbe150434c875b07ba08bc06184ad14262c744d1818d07d112b63ad822f0b562fa2117c061062a26bc59f8a1f0b7a08bc09a84179c2a12ea117c18d05ae07ec11786551bf621da1f4c5410b561d9c14f831906ee0fa2111c54109fe002a041c5ab095a117c11180c301062b7c4e5852516b1020e2a580830b7a0942041c9a31576105c0414223958a0c544d78b3f16e6095c2de854b09ae287c0c682230bd9135e59f85bd135e0c54562854b04ae17b419982228107020c26b87668a0716f42df8a68895b2c744ca8ab1166a16f4171845f164612442568183031a389c50340458a820f741d783bf008913fe24c8c0e81a313fc28185df0cea0342294c3d709790346176852907ca06842e185130642))) (q (q (ReplayFast.packedGroup 6 0x12a443983b70242049417b84a10b66118c20684b109ae358c6b4814909b63574211849489b703dc007801707ae0cb226bc11d02330464257c3b503b9046608c8117123a003c00b83a30659125600f808f02b6210c31f84df11ca013c15b80ee81d701542548873076e05440478089023a048409282f70942333c66680b31996051c23d84b119ae108c0ad863f0c76239435b80eb092a028423681168953054420984b90772015223dc4b908f6081a093ccd91b020d546bf40558b6602240a884bd0826015425d83c3024a048408e84a7095202240a884bd082616cc231812700aa12bc2a084b38252218202ac12500a912be41280650f8112b61a88d5e892f003c24b405580aa17a2093c1510976121c093860689531514256832d002e12a2256c00f0953126408b44a79ac635941a88ccc810f028c0434497802e0cb2043c147024a009c043815a892714fc2fc40b3816603da23bc293024a1df2071c03101c511d60d180bd036709e401e81aa801b00340d9446f8a860902230c37f03c5117e05580f888af12645f781dc88a701040d4445198ce389a225c27b0b491126265833f09f5110e06c8e448877060c30d42038b3e2334101409381261f021cfc5b5073d10ce2ed853d0bf110ae2cb8e268853132427b421b8aae086a213c5dd0d3110961df843a842716ac3f941b1889214e43bb8a8a8303084c10681810361102e062840a883f16842c982aa882f150c133856e882b1dbc3b6440f807e38ac06f44058332389a1ffc27f03550fae0cc810c87d31f2c15e879a84e311e41388d02846b073411a43e78b9606f411443e582be19f21f0c4ef0b490f560af8142874f0f9420443a58b9613ea143c3f7062d05e62e6889882db05e4143873902d90e8644d8798873f09e4379439d892e1b72045c371184d021e04380ca8053022c0148050843b17243a640c987ea242a042c5e90c5a04fa014c0c900520874042421582e608521b7c0b301e90cce1338246862b0f642b8431384ce085c12042c5839e0a762d181aa851f0f7403b42878e721f1a13bc1050d3109c61a48d0684df0edc12fc3c50ae50976183821e84a3116c32440b7855602dc2d242358b9a1d32111c0cf0035087e13e827f0035073614181cc842310cc21485a4839b0a1400d41bf80e20eba0d6c7cf09221f320c2c65b108a124441c41798fb61cbc409416d857e1e5209cc8130fde0acc3d34135856a0afc3cb412f83ce07940ec8cf0815f02bc05885a4818709dc713406b808a01ac0058447018501ae022844700160bcc140828f025e15041ee806b097a12dc2c3812b026a0b5c0bc8bbd055504be28a82f30a2621b43af804482570efc1d740a788a61164413409388b2114c4c5404d906a112c42140458a2a0134176804d0bbe002c02285b30bd2024c053854702be04ac005815f08c619f4074c7ef01a30abc3d340a785da002c074846310d6118c22e85b300d60f5c73884870a0617bc25384c105ce0634254858304e6136c53440938bbe01142d9804d0bd2034405385470126002c0af85df025712f430a82fe8127002c02280d10125029e05380e98016030e0af8528814f002c049c4630fb501be07a8440809b1454068806f009a165c14080e8810304440f1404d808a16cc00581ad00d601bc2ef804d10e60fb406b81d101021734458408181a2177c02285b3035a002c035804d10e6035c03783ed03a20f9c2e288b0809b01142d981ad00d605b4147806f01a216ac0df80f701021d6c097804d0186024c103812b01fa0612049c00b0aba128408e82c5027204cc71486731b2634e46c38019014e0f6c1c286331b8236f41b7809307160f520dfc00b07b612f20b6c16d001506b604081298a2621b2040c06f1c860bca037c0d1008a16cc2d5800b08ba118c3ad806f00d60204140812902560444097804d018616ac140812b022204bc07e8185039e0c6470d86f4830b04bc1f0884f0bae2092094c0d10016011422e84630b6601bc03580810502061408885ab0eb604bc02680c30266103c06b83db0976121c09481ad0b7a16ec5aa41ad8bde130438484a90d8a160c37a84db063e2bc2026ca13143e12445098a1f009a27e20c2c40f0502002c2d9806b08c61d6c22e85ab0ce60b5c381801903f616dc5e883db02da04bc1c2890309660f242a4862a82db12643a340c38eb6030a037c0d100de0114005846305020f9a097cb7117d22d5a094c5df02d9030e2d5818d13462fa44d7406f851e0114005845d01a216cc2ef85e90a8e01bc33b808101860b5c1eb812f039e0c941ce83a90252050c2ad834309660f22097c413026604dc25d83bf0759030e33b800b08c616cc2ef81fb02f20b541088e290e0609bc30b80530b6e07c406186b31471030e315854b0a9e2e52040c0450016118c06883e680df177c00580450b6617a42a3828f08c603441f8840f07ce02040a180c300de0f0c00d83c7037e020a040c00b008a117423185950b3e0fbc097840d04ba12cc09a83ad077a0f0427a8bad0016011423185950b3e10341d683bd09ea0db4040412f851e0b5c0bc88df05e504ae33980110ee103a671c83e681cb0c1c1a140d18d820112041c5130a0a2e52040cc270a262e52022c5150089018e1678e26808b002c02285a304e2163c13d828118ce018c035808102be034404180e901ca) (ReplayFast.packedGroup 6 0x3f432642bd8632060c37a42a784c60bfa148c53f041607fa130c37f0c31096e0cf80db044906fe2a281be83db14f4312417b82f6070a0efc1ed19760d5c0ef8d1684ab0aa42d2424f89d613cc2d241df86d2077a10bc4e907c105fe0bf8216846b004c02941ed846a07b468b4235876e346c044835b1a290816185820483db02241a48d1483c30efc00041df876e346a0ddc1df0889068e0d18d0306a2377a0d1c3450696342a0b7c73308b20b420b6ce271c8a05a601e80de8043150c132802082bb071c5d981f882b320943e482bb100105265e58b88823f099413385b10b6a05b208ac555085103b60f081e719d902e605c8114818f0fb43a140c184d207e2034c11f00d1028e2d58930813b06f40fb409986ae05ba025c59717bd00ce1f6845d088100be08a81e280430664120400d801a03b42f3802105fe11ec01782bb0a2215d4408402f801a16d439140218b6a00843e985150019008600680ed05260084019809d1756012c28a81ed017e161c2c785b30b6a20ec3d5839308f6050c09e82ab05da0264017409d817e161c2c785b30b6a07a4025851510761eac1c9847b028604f415582ed007201dc04cc93d1cd1012e131851508f500ce15e8293017e16cc2da83e9018a1de40a18e7d06a62eaa010c00d057a03b405f85b30b6a008401983e90346031411c81430ef10086010804b001a0af415d82b1052603b411a8c3118ba31642ea8095176e3074051860d016610b41668c5f094a05240ad4033801a16cc2da815900960034158829301da02fc09e803303d20264153836e8067012c13081f4801b03b405f85b10b6616d43ed883510c21c7438d829105260a340ae80c70182050c03081bb04aa0bec4b2800d012a027462c82390f8200cc0d1816902e205cc0e5823118de31fc02786590c1214c412d831b0661003612a80bf0b6a16c43ed815d028601842d988350182031c43085a7175608e43e08033034605a40b88173039608c45d88bb50cb2093c298840306620c6c26a800d09c614d2198c24f0b622184198837509ba003204ec0ed0b6a16c43ed8291052606ec17d809d03ce1e9a04ec09d06ba16d42d887db0b6620d406381cb009e182412a80bf02ba050c03080c10e361c74430833104b613141bc87c10dda08e41948c52866309540a180610b6221842d9830109860de43e086ed047201b41988c5286f308c4461837485f73104618810306d22e9a0ddc0ed0b6a16c43ed85b3106a031c421823505fe05b42b181bb03960a8c22d847d0802013c304868306f20bec6228c41180610c41a88c3a85f716c417d8c91191a303421684bb1926129442c447d974e0bec5dc445b817e05744b2814282bb16c40ae80c50f2106ee2d8881281db03b42f3857508b606ea130c36306d20d5c64c82611941028e5d580a3180d116e076845a88f716d440582bb0fa5116e2f385150a3615d442f41a98a2a0e4a0acc5150f5503b607682a3084103b623d82350352056422d40999756316460381e70132028e2f180a30c4603b20acc5b10b6616d441a846b0fde03143c8815f02da16c4430858b0b0e179c0dd85050ada05641e28c2e88f706a415d851505fa202a238c5150f3d116e1498cb118ba040c1b48bc6835306a42f385b508b6145428d8a2f0ab215b222dc5b50a2a1434515442185fa0bca200c099012e32321bcc0a301d90d4e11c81a2869f0af43cf430582be12e2168c45b105509860208260846b174c11a85b10b660d4c1b2836b06be0b441ed873285a316cc64c8bc3194200d42c442618b66162211ac1bb08b216cc28a882c837716c425941a98b6216d43ed417d8fb60634430415d8b6216cc41a41598b62219a0abc37102f9054613a820105a102de2d982ab016e055c07b414b81ce078a0a2c0110bfd00de01b807a824f08d400d411d86fe198208cc14b028a05346c1410b8296051466d41098b661aea017c02f00ed03ae439845d019b00fc0e840cb95160f8c35440bb8b9206ec224801a8153083435a81a8810f06f40f940699a3a359c0908d6a80cf019c49785131275019e28e8519171d015600a80dc800705440018413008f12f41dc84b8805b05fc106402785aa02ea001c08f0112015403083d50006009c20084a105ee021c016815110e6057431f863d09060984065804700d20284033840d015212ec07b8cd9095e045a054c4b10e52338c66c838b08fa3382033c4bd097211ec24a8cd8805b100425082f7011e000c043802702a2022403083d510e601540ae863f09be120c0278047019a0af43c88463097a390c23d83b701f6049a001c151011221cc02a8003097a118c054815109760f0c03083d5003e00b40a28147094e02cc2568d60805b0bdc033802c815302240a8800309760f0c667834f19a5000e0a8806107aa16cc001847b081a12c408c40678a3e1e42001c873076e022403083d500aa03ac00183b9178a35e41da811d1ae9000e17b808f00aa1284044887301d605140ac863d04c203fc438806107aa0d5c00184b1092a1082001cb9f19ae0ed4668830508e20de4084810b000602a404f80668843335466584210f05125643984b1040e0fcc07b411d88e21e12075c3b700c20f546668d6306aa359c2588d6909b63574211878280ab054408e8121024a015425483b701d6125423d8d6706aa358a24ac0eb00aa)) (q (ReplayFast.packedGroup 6 0xb3c0d3440184f616d41658401033a1ae210fc27d08460b4410f44bd888e12f42fb43f38b460fcc1f880628987098c0fc43af89860eba2b4c4c50355159e2438820847300e403bc23900ed159658488d711ea26f2193c06d064d13162c784c48ac30f1c2b9455f84d2156e0fc8bb303ed1556270819d032a088a286c5a304fe01ba270ce27034e035410f4223843e088c0d543958efe1f820b4ce2703560cc40b4422584fa089215ac77707290086286851510b6139c01082b4813302642708cfd06b634122a9c79705621e522a8c21f0577108c0d542b58576145415a42bb8576154c1f285508aa70aec04e851f80160bd215dc2bb0aa209a42ac83db0ae50aee2a8822d82c619f20a3c2e90459008628a8459013a174401081470aa5008604e851f147e0aec01089d082ff25940fc4147828e00862da819907d600840bf8e268aa70ac463b451f813a147c47f42b5813a1fa415a8730835302740d44551813a11ee23d84708a9715641a084fc838705c40e140af815e037a01cc039007a050a29fc263091d14de6ad8d9d0242369a22cc41707760bea226c5df00890b7e417844d10790afe22c82bf05be0bac4b144e58032004c0d2409d813a1454286885a83370fb42224181830206da0a5c3ef02950276273819b013a14dc27283bb082d14de273819b013a0bec272c5370b96186c0d9833108ea13942ac84f68a7309e430d84750a6514de28a834f869e1f4a29ac031039d14ce155827901ee02ac0d5442381b6108a15fc2e508b1066e04e819b057e11c2297c59f09d61112296c541152903ae075852c819b0334103419b8a3e066a296c32d0c3d02962cf8435074902762738087014a1d02043c269010e17f404e40a5814a0bc2273c5150a36217a211c0d300350296086819d0cf216d414085df0b9606f415580a500c6139418783a4845b0f8c0628423080d06fe1ee8247037e08b454744038d6a09ec7138195033a0fac2da85df016214b427384030992034c293452d81621d0a294c3f709cd149e13d8e27033a38a435a8525815a037a1e8c3d111e9148e2ee860089c7155435744278a82109a182c3ed060912ae22e861e860b21cc22e84aa82a7057c373830482a3054c032815081df03bc2714517808237e2271c5b309c5136e0e784db07e60fc40cf819700350e3e01d86ee871700ac0da438987162dbc1c4838f198d143e02981f48a0702240fa43e78b3e0f9a112c42d0449011626c831b008911862da831a84c315142fc42098332098c0d3862903f107f62d18080823b047416a8460823b14f41bf83c7036d009e349811d0b3e0dfc130802703f905ce32f868704120ff2054c1730151088e06a822289ff02ac07b438b8716331227dc53d0d31136e26d822489df036426d866289d3036433185a3040d138e18d800a89bf150434c44dd81b2073a26dc5a3039d076e06c81da848f01c412342c581b20b1226bc5ad183113562a18698898f131c28785191711131e4978505126913162d085970b3a168c54284fa83d70ba40f544c38abe15946eb406780ce14545e6851f1259102e03281de83d7102c062842280bf07ac332405980b2017c69344418b9a1104549859b0b46049a25cc5ab0b5a2cb2258c32311e5049e0bc812687fb0ff41fd801a828f051c53e88ff057e28fa0a3c147125e0acc5694147856e0ad4484410b8216339c0a38cd8895f12c41ef42d38332069a05cc2d3017112b64df89cb0a0227121d7cded0ac2374a1d5c3af0df20eaa249c7c50ffd066e28a89088327064c0cd801a811b02343fd448387720fb47054449906a1e4406287da884f0f742ba44238d4e0a5a0bfc5970b3a168c0bf43e18b661802024c48300910d4e2858352818f16cc063414f8b16053a163c545084d00a6163802886cf176c249435984ce11ba199c5c908910c4e2a1833281d70fb407540c98a860c4a061c27b0185029600780a4814f1774064404d814e0132068c2b101a10d361418616846f14545f941af807a38fa0d1c59517b9007e00f81a306aa0d341a38d00803f007c0d7836106b234120d7cdd906ce33f200fc01f1bb5053e2c985a10b320f82077c5431c9d0126024800a809f16b433f40498a8a2472021c3e310e9007e11b8de48013023400f804f0c121a0c31880590086053c5d484230d12002407781af009108c617580651c0208c2218c413086112ae3a584b689531104055806e894f09d416d8296894b0444339417b82f60aaa0f8c1c903e1125623185d8890714f448e445588aa0c8456d447d85661f1a23dc517056e1fa222dc5690bd1116622c888305b2220222cc2e305ba22aa214c5ad0d9d0e2e680838b19fd0fa61f48429121d10c601f8a75065d10b6008801501bd10a618e87068807035406784e4880300fc16543e986421c1a125c78b105e03143ea41d5808607541258688816302c45be439f84f20e7c25541098a86042208bc0ad022d0f86187834286f3142c1bc40ed83b203b21bcc51312550d4e282850f1259020e5e780830a2a14345c34083979e020c5c743518b0e16446ff4331802a003c0d242458a7e082c12243278a86066c263431b8bb61b6a17dc54304ce15d2168c327039d06ce0d9861a848f1514123423783460d74683415197aa19ea091c27505d206340a88201155e048c14b413b821e0b5c11b813a859b) (ReplayFast.packedGroup 6 0x25c02c417f81b607442ca859f017a08a20a6c04108260c42018c00902fe00c40a68451046d053600480311c4e09f430d817f0b42165c0e0822880d311442344031801201a4018817f092a08da050c3bd013101a6018819f032e00240bf80a901420ef42a88309011a01a42a283df013102a60b18652814302842d3406988d2397403440a1801205fc018823b0e4a2e2c034808d8bb208da034c5f908d100c622c8031033e065c004817f00d202342f28545092e0cb46fc8289060e397c05080a909fa0eec1e384b68153104c2b440a1806201a4046819f0a8a0cb418383df152e025e71b8468812b0f341e98822811b065c00485b50bd20bfc2ce839b0356189c192842280d300c40cf8197001205fc17f816300d237e40e840698012118c03340598322019a018c00902fe099c71b8066804b0944227401f853a074a004c5b500d2176c004801f1c4e00c40d3401f8bfa00260348461012a0cc40fc833100d206740ca819900120ca419783090a7a005c267814d03fd00260348331012e06740cc80590012009400f4059877a0d0c1e2814f002e06d406f80a8804b0cc40ca809502aa119a004c095076e061417f84b502320cc40c28069012a0bfc02d83b5096a0ee40ce819900f6025c1db835103960bdc14585d1151238e45d982f50b2a1ad422b80df022e028402c8009058619b419a86830c1a0094046824d072a0a9466f834719b902361b08355011a353a012c02519ea0d1c679402586c2023469e40098aea0024161866d066a1a0c30680251a0617146834025804a02346a94097812a0cc40fc833100d206740ca8199012e1324194832f0612186400b814d841a037c35a4097812e0cc40cc819d1c6e01342338095003e0ef42c381f7003e13c41b483af17a5025e0348e37009a119c02d85f0804b0d2c0128d9b1bd2053404b41858b4e0256198806904c6025430d8225041e389c08685a1041a03fc0c281d7839207d20c2ce3708ce0466026827081ff0ef407f4095866209a404a808305fa0cc4034809508ce098c134835105ee011c08c846703d213240268259032a06742ed85b50516144454b83bd03da0ca412981d70d6a02bc06f8595015a078c1e181850a6d075e1b4820d03ae0d6c68541ed8992176c0f68619075a13b420086fc82330f7c1dd83b503d90256198819d00d238dc0d085d90eaa165c02d81ab0652037c00b8343012a12d404c4095866238dc0ce81a10b2e06ac06f8017068601a402d832901320cc43aa81a10b2e06ac0ce80df015a01a41348e3700b6005c1a18329094217642e881e904b20d440e582f7051612bc2e0836306ae025408c8d9882ab2a2471b852682430eec1da838a82170edc1dd84fc81ff0f140da408f8a4202641de83c5058606d4337866d090a0cd437880ff0d0618fc30685bb0b1e0e24126810b011e0ce40aa812119d10cc6198846100d10cc6033833108a114463c787890a221e42198c06700d206842cb81ab007a037c1b3833081db176c2da863880d301a4076815b8c52069a076c06902b6030403480ec86d3377c1b48d0284ef1464010886081db089430d81c108a203b401087a680d317f403485eb0bde09dc2f38a9684ef17ac2f785d9009a056c13b85410be30ca405c42778bd617bc2ec82768bdf056c23381a11c6e2a242cb855f02d117ae22c815a8bcf39540b14277809a09da05cc3b704e101a62f382ff0356096405c85970342119c026806900421e422f3c15b0cfa0a64329816886bb15ac2f483b517150a6e27e83c3097507c6713827d03e1075e0eb82a505363632129c25319ed0b0601e85fa84a7371c1ae8dca83af075c12982c1066a18340468d4306ba35222bac57519ed002667d8d891ba237546a681d70011178e1a18098871b0e34197415b8042056a018c5970b4200c405745e1860e2a5a2ebc0170026037a2bacdc706963722299c5e907ae151a0adc15b09650d4607c827909710cae13c85cb0a65056e0ad85751c6e2a242ec81a10b2e389c0d5803d0eaa037c00b80ad0686175c1a8832b0131175e25a82ff0bab08cc17a45d3896a0bfa293c1c903ed056e54482090a4e0bd204ac2c3090a0cd431f860d011a02541ab8d2e812b02540ad45c599ca0d1c5d48d0e8b83170431f810b058619b4341858f049a023c0ad45c1890a0b0a01fc03f0082069a2ddc08d0b730da41b18d50849b32f4660824d197d169e0b182fe8b1f336c675824d19cd162e2a3858780e60eb22c1c5fd00a6036c0d3457f882611ce1928472889f216422788428af30f7c2bbc3f303a2081c19280d3043e018a2bacbf70cca069a265c1631195070e30d82790b8e070c29942bb8b42132c15d452f8a26218227dc50b10b513361008994898f0f3458844b99c4e06ac01e8e0e87bb13ac155420f841e069a1a8c1a10b2e0d440b4412b87ba04ac63e4473843e06aa22fc473035501be235806e87d7165c1cfc46b0a19087e2d1821e81df177c07742df8b2614ba11bc237098d016e2ed84fa80b3016c02c41d58b5212e204bc09703a90a262da839e82db09e40b6413b851204ea169c2df10cd083e01f860a81f3117c1ff80f882ff0b4c06d83eb04c61334107817e899b0664483417f833205fc470425b8b6a096c45842bb899a0aea2b8c2790b9606f415585b501e6128c16744738b4611cc10f456d8846)))) (q (q (ReplayFast.packedGroup 6 0xb042c980c1077a0f0c19d86710aa2045c0ba40c1818203b422d83c881db0f1c24e81170dfe08ca060c3bf018210f2067c861019314643d3403f807e0972060c07b013101d62d385b500e902e62e682ab02e209bc22040b59cee0ffc07a40a18c8205bc082409b8bc20cba047c08f012f11ac01040958c2a0622047c3ed09b902360788349013501ee209840e80eb18541ef402180420dac1af83651a0101ae13884791735016e3d287a70a121e8201dc21d0a52006a00cc5fd02b5000e00180190bfa069a001c019000603540294019803200b672280258d6a0bd200cc02d1512000c012802d0076016c232801f0532123c2198019026e175200cc00300320094016803b00b61194219815f027e1c1449b8e3705ea01ac27d885e80b715fc162403b800600ec02d848f02be069c11c83d480b700b4544800301aa033c01680250076118c194848f02be00642da804100ee04fc042823b0a8e00ac0d085950c6a03fc13680b507020c5a020c10d05e900ee001802508ca00e622186c105e900b601280030b6a11a40af848f08ce03641628443028600fc73c85e90afe1bba012c5d9005a00ec020800300720144197830702a60094082809680a30364239403b805a00fc00184e9009a041401c832f060e025a01cc02d00060ca40a280d909d2145c103402d8006076c02680210006076c02680b880430da41ad83631a1500660168003004200e401f8e3700a21194194832f07ca123c33a801906122e2c0e181c88073000c23384690afe03640af813d07ca16d424b80390872395c26c403981b20f5401d815f028a16d418d86630d7216740648e4f051e016a010c02d0006008471c85910b2e19d40d580d9065100860168003007203642748021040d00e6016804d0652041426f402d800600b401c82c507860edc7388464807300b42da8003007238dc162846507ca123c0e181c706ba026201cc00308ce11a406c84ef039e057c1ea84db0b3600e414783e10d32016e25d86ef0ac100b622c802d00b601d41db807b04d2097a03dc47509ca0cac1a14075800611642da831b02a6147a02dc0030bb20b1408c402d80061764162804d020a1a642a085b5063609c41db8369018209dc1f440218b360fc402083e1065900260da8546800700242c185b500060c6c0108003001201d4016803f00b623bc713810d034e09f412e820d0826048454b405b80420024016819500f607dc01f831900ea016c0018551060e0c9404682f50d6a104c54b83cb096616a428d85150ac9023600b85db0b6a09e4154820480ff00fc184855080f7008402d8009005a07a40ca803f0aa20c1c041804b021606ac2098a96805b008403a8003001201ec30d8e27034e07d42d1827d01b6154401681c880f700840018009033a065403d807f0a4e07dc72280d304f2176c2da83f30056095203fc02100f607dc0ca819d000601d400483f30aa200b61c084c90bb616d418b824f09e60f1413d802d036901ee0108195033a000c004807b0702154203dc02103d206540ce807500b6000c2ed80090b6a01ec1f98551099e0c5c03f80ff011a083203fc4cf067a0c5a03dce4501a60bb437e80f704f20aac0d1859301fe0c5c2a840758332130a02dc0210396000c004828b0ba2114424a81a1151210cc0288209033a06542c980f902aa15445ed830100f60bdc0b183df011d00c604a8857079e206a010c0030b6a0c6c010845100cd008600185b50636000c018802100b610e2028c1a10bb2165c20981aa8063019c0018009092a068421983df0b2e164c0d580db06ce2f2407f8098804303b4001c003003f043430d82f48007002400f803100060144010819d04d20fcc039802903ee01a613481950b6a0bd413d83db0392085c2b940218062000c004801f00420534020843900e601d2010c0511cbe002401081d10b2a167c71c8229046d0086001801f006201442da8e5f004201a42728e5f0042028472f80211716116c04c834305fa0a6a028c0030012007c01885b51c8a06cc13c805900a21044209807508720cb4134830d0052169415481f680eb150409540518062002402881d10b2a0fcc29c40518006007c028867d04d212d4034c573078a0262028c01f000600c42da847509ca0cac1a1809900430d742e940038062002400f8021008201a40c2857700ea151c34c8051000600a417e807e830b1254033417f837a0caa04bc69907462a5a034c413035616742bf80688043002401081d107e607442ca8e3900cd0086004801f08c60084259405984b2183a00fc0090b6a007c71381a70b3a09f406d8551012e01642098307152e18542d340978012007c713827d034e036c01885510b3a016419280698a8e1a6202cc01f00b2002471385a303a10166034801f80b208b400f408d8b9e112a00fc0590012025c2348025020a0f8401884390012025c2348031003e05fc046409780b238dc04b8a890abd025e02c80310012025c71c85910b2e139433a81ab01b60cb436a409780b200c400485b5034216442cb81ab082617a427280971c6e178a04bc56b0b4d016602c80830bb200c400485b508d2025c0ce8195034216542c885970b2606ac2a885e90a8e104c0c280a10b1506161db8399062d025e01884ca80b3002404b8059033a06542bc81850bc215420c2c009012e01641f981d080b3) (q (ReplayFast.packedGroup 6 0x14659984cd150d013e2ca8593062d00fe1728892807700ec01f8b2c808f2e3c5ce8b888083141437a8b92807f0c741908b0a80770c7c1908ae880670bac17188b6805f139c259402988ca2a3423540258a2614144324021878a0ef40c0401980060bca00bc383005d004e03e804e800f0c8c59a40038032000c2da80070026186c0d9801702be123c01085e5010a01dc1eb81888043123c13c861b0b6a17a404a823b005215540bc84cf093614cc73840178006004c0038443002e2a240124017802606cc13c80030b9a001c22185b5002e0b2c0198020802f004c0d982790006173400384430b6a0b2c722861b00760b0405e859f0556084421a8e43002d00ee00981b304f2000c2e68007088616d4165855500670c3c544801788d601aa009ce79000e000c009848f0b6a17a400b802904760102014c5b5091e02541364017800e004c00186f70aaa005c1fb80f509360cec738844507ae0ed42c98329050d004e0018007002616740d580d9151a009623580a08027004c26a8003151a004c1048066804313840cb819f0445004e00380130356035406c8003151a11ac01083b9076e0302010c09b0041004e13f85970b46001c0018013151a01bc01f83b7011d004e13e827b04fe001c00180d9058a01fc02881410c42046a003c00300261b2400380250cf200ca012c007004a167471381ab0026000c364807b00b200a40528066800f00942ce8e270006004c3648007033200ce22c8066800f004c012859d1c4e06ac02c80030b22001c1de8033004a0ef42ce8e27035600f400180130d9200ec04b838d011900ee1de85990b220f0427a8082806739dc01940258026000c0128e45036600ec17f805b008e16d430085cd04f201a40b684b907f209bc0dd406988ba12ac18580ea80b7173413c85b5126e19e402d816d09720fe40dd810b02f5016e12d84aa808f009430d80030b9a09e4009804705561b2423a81bd0105011e001861b0b9a09e42da80f309720fb42558e17040900ee17e80250026000c02385cd04f206cc722861b0b6a02bc25c82ab0e4a126c16f40258b6a009426c80130b6a0094300801f00b6000c21c84ab0075016e0098073004a000c02d8195033a01d40d580b100d101d6001801300e6016c01285a300d301a45c8407385fa0094133801304d2000c023803b82d209ec17a40258026000c364801f00ea00940098073016a007c0018299007a00ec2da81a502d205dc1f6845d060a120c2d28437152d00ee01e82ff016a000c0ca80b10a4e172401d4073804a007c0098003053201cc17e804702d101ce00980030d920bd4201808280b7389c2cb85a3034e0bfc0f88e77007700ec0dd404788ba011a009c0130b22068402d8013000601cc054807b8b3a389c0d580590052025c2ce8e27035601642ee85910bca176c2cd84e500f611d45c583b5070a10940a683b280e7019c02d80130b3a06ac713803d0cf201cc01480a58b3207a45c583bd074a020a04bc59d0356389c01e819900e609a401440758332019a02dce790025001e080802917b6001a009c003151a004c22c805b002619e403340138006016c13c81b31c8a186c00985b501e201d413483e108d6383c05c407580ea020a03dc27902d101d602d82790366186c00185b5020a02f40d28c95014a0d3202dc05b09be004a02dc07500b601ec05d83b7012e03e40334097818e00f42c48096807716d40fc803d0532065401d84eb03ed01ee03a805b076e03b403d81aa81db004c02d8075076e0ef40638259007a16241d640c78006389c2d1859701ed02ee03a8341000501ee01f809680eb016c009800300ea031c02d80030176016c03a801301da099c03d829902d103b60018269018f02ec2a080c1078e0c5205dc3eb035501ee00183eb1c4d01d6041800300b601ec0d58e27007a10b403a407b800617241cf40758b9202c423584a880b7004c001805b00ea01ec05d81ab007e2e8205dc00309be036c069833b0036065c265407b8006389c19d821e80eb016c009800307da16d42bb857f085e2e8c069807501da06bc14c830e80eb0cfc05d405b8026117c00984df00f6031c03a81c501a6000c1f6811901ea016c2bf83b91c15016e02d825904da0ed41d8405b825e016a08cca970afe026203ac00307da069c71388ef01b6165c2d0827d0a1a006c2bf8074818f000c26282bb018d01ee00980030aee15fc5d180d300f60b3c04c83b901ea0ed40cd8593050d01ee2bb857f00060fb471385a1043e01d61bd83168027004c54480030026173413c81b31c8a186c2da807500f60f0c23580af0972384a085c2790b6a02bc25c83dc80f709e42e685b5061e0fb406981ae80eb004c722807507be01ea082c61b0ae2000a009c003151a004a07bc46b078639dc21f4013802601d4041407b813201ec54b40ed9c4e07d413e81c8802703dc03a83df0006004c19f80ed01770aec063827f04fa15b2009c07507be004c1948098802703dc2d380030576031c13f827d0ada004c0828bdb0175041600182bb018e1724286807507be069c209809881f3069c0ca852681ef019c03ac075151a000a03ac0030b4e09a413380750c363914078c27902d217342da83ed0581030673b846b087901d6060807501db0ca404b40c180ea169c001826704d216d41f682f5003e09ec35a803d1cee) (ReplayFast.packedGroup 6 0x5a035c143027e02b40714069801e158a01fc03f0271016e1918bd703060bec20b835906260f2c2a481fb00c2238c347839680b316bc174829e80a3014428e83530a322e1a028c35306f224ca025c235068500ae0be87c080272a2c009869c80430d3c430401b8fce0c7401040158f822094070844900f2102c3c8400f813a2a24430800f15120274064400f800e0274007802b1512016420a875b0036150c132804b0bbe00542f48e4f037e01a41948c8705f2204a00ac09d000e003c0158059151210543ad801b00960054435828104ca0c9c42c805100d6016c0364051800e2a2400d804b05021d6c1328415064e172c0de8c9700a207cc0b384ff0276237a036c4c10a9e221438486d111c607ec16b88e701fa04440ac8157109d016e243848b02e6213a00ac2810a861a54105801504350166544800705da1164039402b813a2a24094401b85b20b6c4f44015899e043c015819300da0912007c00f002a0274544808700350056544802e801f2a2404e801b001e01d40de854a801f027400d809d00ea026c4358015106a210c007805b109e001c24883e30b56381c0ac852d0a92016202dc1bd0ab2172c27b841f0166080a02cc5bd01610056007801500b2027400d405990e60fb42e685b3037a016c19980591ca206ba00ac2f1013a006c04e80070502177c2d985cb037a325c00a80b709fe167c0e7851310da089c22980588097124c541400f813a003c00dc50510cd003e0de800f0a9601d2007c00f013a001c2d580911c9214c43508dfb1916216422a8834801f11a41f385cb002a06f4037800f03a2016c46f801b060e012a03ac09d0251016e14280ab00b5003e00780cd0b46237a039c07312a20b744eb407385ce0b6c4b44069864201a2035cad905c228da034cab105c2281a031cdf1098e2e0a02dc1bd192901460de83330a1e0734028819280b3140c0fa85350a1d01460798c94802b005414181b911bd013e2188142809b0ea434840478b2219aa013c37f0522167c0134045807a17cc06e4041828a114a01fc0070ac500e604e847b013a14540038392806f14ec27140338e2e1c642a9402d8b5a12c2013c11d004d00863bb8c42803f007c17482e70ef5007e3d482eb0ef9006642783711049005e09c81350741001e00c8017000e09e42da8003037a325472884a301e6018a00bc00702fe0062003c03f0106025400340139bf62e72003c03f002e001c086819d032a09ec20285550bbe16d400c8013024e133c04b80828027022c003827b080a043400b86b5017e06540c186c10bbe000c2da801f0186002c252886100260f6c25e8044803f005c00386c1021a022c13d84050d6a02fc0c185df0006016c009853b0d31004e0ea80a10026024c43682d305c6095c11581fb05ae140407e8b67020e2d3a009c01305c612b2009c01316622cb42808b34800f00645448007003219e400b861b042a06540c18e45017e110c13c808b000616d402c803b0652007c010808f08d605bc03a8dcc80430164023401f8652013401d84671b9a014403985f50081001e00f808b000616d418d80190cf2391430d80bf03062a2402c8006803f00e400bc017021a09ec202802d1c52067435a8525002e043413d840500321ad405f8c710116000c00f8a890066029200fc02d002e043413d8405003e38a408980190d6a0b3c0ce819507fa022c2da84571512177c046841300fe0084027402d88c200dc00c8017021a06740c1827b080a1ad404580031512149416b81fb005900de2da831b002e04340ca819d0d6a00dc041401f803e00fe5448018806f034c6fc802b0af60062016c1d500660284256886d04ae08aa00fc5b5002e09ec0868195080a1ad4042831b0105005e00c8a89003219e400f8017005a00dc05f808b00060afc05280e70739005e0458003003219e415f8017009a119c194803b005a02fc2eb83431bb610a458e83371661005e00f808b005a034c06d8017029600861b68076802f006400b861a803f008400c801f0b9a0682010c08b004200ec01f8003003219e421d806a807f008401680bf0032000c33c82bf08c2022c00c843b000d008600f82490032007c0018679057e09e404585b51c8a02fc01b80690149007e00c8a890006022c010801f003219e40c182bf008e00fc18f8505161901ae15f8047807e16ac053400783aa180c384804701520524280800680430064544801f015e006433c80830a76008400c8679032a0ca413c84b908ce01ac29d82ab0b26083410d40af8bb602bc29d8e4e816312442c240af805a036c00c80d30056176c13c85b5003e06546fc85a50032171c0414007800e2c42054c2a1053e106c1bb83750b0212fc2048b3080e701cc5c640a582ca0292053ce1b0081029640987c1104a1e440a8885881432b7c569850115b1026e2e581bd0229025e061800b07b6126c25d407f92ce01fa04ac5410006394434c40698b9a3944034408f814e134c268405b80b6155200bc19507fa005c167408b813a006201fcb8d16162e240458b66806700cc01f897a811b0ef41e18670810b045c339403f806600fa03fc4990ce101f60a780fe80f708bc435406f840e165427c405980de016203bc86b184e219a03ac42900a101ce5488201137d01be16e82e3150501ae02f806a80b704441fd838303c501664b482d912f5))) (q (q (ReplayFast.packedGroup 6 0xba422485af000200560c18054800300543e08037000200644358033010a00343c882e908920db4004883500a2204c2d7803b003a006c030831310da180c21487090bee003c1fa87ef0ace077200ec051102600241e582fb00c5006e4128033010a00343c882e900410056019800d04320052006c033010a00dc004800d001600fc13a8064801b2184094886100a2204c000836d001220d442c8037006602142a18267003a1b2c3668419083611fc01681fb11ce11bc12188250032060c030832307221aec00d8397007e0f2c00684a6805b218400e86cb08361b0c1b9830300a2204c000836d106a002442c803710d600cc04288e30a9200b441280190722210c46987a3059a00fa016c3d904d50076028881304ce00041b68835006e21ac02d882500e2091c15e83b08003017c02888130a5e21b400e81fb001220d442c803710d600cc04288610e22190c16d86d30dae00f4298841d00b620943a78001109d0076028881300be20d4004885900660214033818306b221b4430818b0f4e098c00e823f104a018c0308323005a06c417482db052a210c3c8803d11a6015a033c0511026017c41a803710d600cc04288610982033c131806905d20b6c3c8803d11ce019c41285430646090c030890080d300dc4358835006602142d782c9030e11fc412802711ce1122033c86100a2204c17687ef10da00dc43584c100122164019808500f616fc0f780a3120a213c17484870cbe1e4202fc033005600cc042805f007e09d401b806590d61f042d7809e80bf00dc3e08033010a0b9c00485af0016112402a4057904a00dc4278019056a0e9a02ac667004d005e2df8016806f00bc007803710ce141443040378fde01444098033010a00dc0684051810600ce0018032809f0ea4027404d81de0bd2021c3a307bd006e088801a80830ab4009403f8fee00fc28287f8807f38dc01ec7ff001e1f7415882b7010a001c01ac03d1c6e00d201ec7a10a0a1e7a01ac4710f4d00ce007803e804f0a5c00782730fdd006600c886a804316bc47940018a82008401980010bba1a640f0400187b215040008021004e0eaa019c54106fe155c0db402782222ff2010c37d0a8217742f4858d05aa078a000c5410bba17a4000811f0a820f1c2b74001800207742c685228003009c1638000803707f416b4017801e1fba009c013001e1fbc28a87e88027003c0094009801e00e400487ef002706842e187eb0a0a1fa2004c009002600e43c881a10b861e2c28287888027004c00b81a10b86006c40f85051039006e00b81a10b22098400b81a10b22176422384950d92006c0428273004219d43df88331082051c0c6885e8043005c00d8009003e021424a81a10b6e176422385c30d9200cc010882f0496135a019c5131075008601085051059008606283e300a2101a00dc0170342165c24a8009001e000c21982ef021a1ad471480ad0079005e00b80030072005c00988250042015c01740138036004c00b8459005d004e00d8387002606842e184590b22002400784d50066099402a8b90802706842ec84470b861254364807500260096012885e80270094416885b063a004a00dc03900361f040d085c30f7614143dc401b870e00e4004804d00f2006c00b804310da017c430826900ca0e1c18f804100a617f401a8d348083001c0fc8041198a0d5c2dc83b71a9d017e00380390055010e00d855d005d006e0048387009a01e40038065092a06842e180e103be092c02187cb055a0a4c401850b0035010e0048007092a038403281df0bb2111c36482eb018a010c3e6401b834216dc2ca85d9088e170c24a86c9009a001c03283870012003c00d8827105e20cc19b855f00f203ec0258d1f1a6e0a9402f8d3e8037019c3e687d5063a006c19b836d0196121c0ee81ac80cf09cc18e81ea809b0bac01c8069009a1e9c033849508361e6c2d682a0809b060c157806b0d92176424a81a1009a111c21580430f9501ae01c801700061f6a034c065070e01a401c80090b5a01ac3d384950f3501ae00781e500d601e45ec81d903ce2f6c0818bae80d72f846388c4e80d30bac01c82310542106c0f280678f4e1b2424a879d0fce1e6a02bc269084d014634e8dfb0a9a17b2026c073000e1f32019c00f00d90086007803301d21f6a004c00f00420ed41dd83b907ae0f6c1db805702a639e4028853f02d60dbc17a810f05aa019c0d0804d0b1a167c004891c809b0f5c22284671c9e01340e780d70242151a033c05700420f5c028853f02d6003c1dd82f505aa0f6c1da85930012011a028c02107b6019c01083db1c6e014202bc00f05e50086035800f05ea008400bc01700d100862ef8e331ce2000c22383c30936119c2d98e4f0042015c29f804d0132259431483d4809b057c209840d07aa04f40268c4880af057c2478e331196015c11e809908260f52010c48f04d21134010406b801e16c42ec849505e60bd448e8e7102be000c1e1807712ca01aa03bc00300ee0262043c2ad1019021604287d31c6e14143ea40858e461f6a041c2f700d101b615c806c807b038406f803d021901fe02381a080e7003c3f1879d00e60acc001880480ef10c419483a907a901d641d883d0a02210200bc007002d01ce3ce82af0f9901566fb854318590046008805480df11b424f406d8f8611f43ca4017801e) (ReplayFast.packedGroup 5 0xd40058e3701ca104c18c8495088e19f40188011002e008419b884110720f4440b4021804e219442988dd103d005e6bb8d55024a368a008c78b0f061e3c02e87868017002c17f8015001600340d085951c6e00040018495006a09a4008896500a6012c081862905a2008c03783df006200840198da51ab211dc6e14011802a06842ca81cf002a003454480051c6e00040018011008a075a005c2fd002a000424a85a6800b0054000849502c60a9a000c0151512125400b8015092a00d4544803b00020bd40d08047000a16540e780d705fe1bbc09f802f00de18d40298e37001a0084153802d00fa002a000c015007200140d08595039e125401a8629000201bc01080311bc20d8c686403b802a00140d08595039e38dc54486290abe003201cc015151212540268015151212541ef8017802e0bd2016c3df00620882002c015092a00d401c85f9005a01bc0448021000900e600a85d91512104c0018e37011200ec01c815c807700542ec800d1512104c0018b91007310840a1804f071d009e429848d10790086248848b10710006013813300420efc00040378a8221e201ac249002900ce6bc8d73068a35ea009c5130f71001e00a8e37002a00cc00982a3001a001c044855f006a006c40540358a0a021c3ea40338066010c03f4033892a0052000c1e3000100be0888000805b1774000402b9c6e0052013c3ef0001008e35f800080432f14000401d8fd20ab44054017802e012200dc04101090006007801d0e2a006c000401d8032006c50f8515142d006e71b88490a0a211a00cc0070019005e2da85b10352000200ac0390001003601a800d0006004c15b800100260acc4058e370a0e2032006c085055e004a000c033010a000400683ef002a0ba416d8791007a1d1c1df8080802b005401b886b00f6005c1b680a310c1005e01b8015006602142d7807b000200343388487002e1612006c00910b20054436800d104a00dc435852b109d005600688250002002442c803710d600cc04285af002a213c244801905d20b6c3c880ef00790066703857d17f1005601b886b10c213040008033010a16bc1f781090f8200ac173818f02c238bc1468026801b2184019808500020144409802f026200fc16d82750a8200dc43585af09820034704809102c204b43e0818304ce091a006c03710d600cc042800100a2204c0178131007e0b6c2d7879100b20b24011847f0902048c22c87c08003017c0198085001a1e4417484490b5e0054000854500a2204c0198085001a1e441748449006e21ac2d78861059211fc013818b0f4e098c12081fb0426152420b807a800300cc042800d0f22)) (q (ReplayFast.packedGroup 2 0x2032001c001001e0072000c0150002176400480288003000c000800b000a1be2001c003000b001400640038016001c00680030026003c00587bf01120042009c0130007003c0018037002a38dc012851309f5000e00180150016022471b82fd0ab5004600a8e370abd000e00a85d9000602142d78001003e) (ReplayFast.packedGroup 0 0xc80850056000c282801b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26815 : (runProg 6 (evenMask 217) (s26815,get4 s26815 0) p26815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4827 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R Z5376 u114 114),Z1032,Z1032⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u7 Z305 7),Z4923,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5504,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2344 u110 110),Z6476,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3642⟩,⟨⟨Z609,Z5107,Z609,Z609⟩,⟨Z1659,Z5734,Z1659,Z1659⟩,⟨(R u52 Z2667 52),Z6858,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3878⟩,⟨⟨(R u65 Z856 65),Z5261,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z1909 103),Z5848,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u57 Z2945 57),Z7184,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4855 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5397 u114 114),Z1082,Z1082⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,Z3390⟩,⟨⟨Z387,Z4950,Z387,Z387⟩,⟨(R (R Z1340 u92 92) u94 94),Z5604,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,Z6634,Z2454,Z2454⟩,Z3710⟩,⟨⟨Z654,Z5168,Z654,Z654⟩,⟨(R u36 Z1726 36),Z5764,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2719,Z6919,Z2719,Z2719⟩,Z4083⟩,⟨⟨Z911,Z5282,Z911,Z911⟩,⟨Z1960,Z5960,Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z7428,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4873 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z5439,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,Z6330,Z2239,Z2239⟩,Z3472⟩,⟨⟨Z450,(R Z5015 u114 114),Z450,Z450⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5627,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u57 Z2512 57),Z6718,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5197,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u103 Z1808 103),(R Z5796 u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u126 Z2812 126),Z6965,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4243⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5303,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6008,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3034 57),Z7557,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4892 u12 12) u76 76) u114 114),Z247,Z247⟩,⟨Z1207,Z5474,Z1207,Z1207⟩,⟨Z2274,Z6392,Z2274,Z2274⟩,Z3545⟩,⟨⟨(R Z489 u76 76),Z5051,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u62 Z1513 62),Z5708,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u52 Z2620 52),Z6758,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3826⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5220,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z1833 36),(R Z5823 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2885 52),Z7048,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4567 u114 114)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z5345,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z2083,Z6057,Z2083,Z2083⟩,⟨(R u62 Z3190 62),Z7809,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4831 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z5382,Z1054,Z1054⟩,⟨(R Z2161 u46 46),Z6180,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3351⟩,⟨⟨(R u7 Z314 7),Z4928,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5551,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z6508,Z2402,Z2402⟩,Z3666⟩,⟨⟨Z621,(R Z5121 u114 114),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5740 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2671 52),Z6869,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3882⟩,⟨⟨Z877,Z5266,Z877,Z877⟩,⟨Z1925,(R Z5855 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z7244,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4860 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1097,Z5401,Z1097,Z1097⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,Z3424⟩,⟨⟨(R u1 Z404 1),Z4964,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u95 Z1385 95),(R Z5611 u114 114),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6656,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R Z674 u46 46),Z5176,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5774 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6928,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4121⟩,⟨⟨(R Z915 u114 114),Z5287,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1969,Z5972,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7493,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4878 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5457,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,Z6348,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R Z461 u12 12),Z5025,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1464,Z5633,Z1464,Z1464⟩,⟨(R u121 Z2544 121),Z6726,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),Z5201,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5802 u114 114),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2825,Z6977,Z2825,Z2825⟩,Z4303⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5308,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 Z2024 103),Z6016,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z3058 121),Z7614,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z4898 u12 12) u76 76),Z269,Z269⟩,⟨Z1226,Z5479,Z1226,Z1226⟩,⟨(R (R Z2293 u76 76) u100 100),Z6420,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3568⟩,⟨⟨(R Z514 u12 12),Z5064,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1519 62),Z5715,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2652,Z6773,Z2652,Z2652⟩,Z3835⟩,⟨⟨Z811,Z5233,Z811,Z811⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5828,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2908,Z7065,Z2908,Z2908⟩,Z4635⟩,⟨⟨Z997,Z5350,Z997,Z997⟩,⟨(R u57 Z2093 57),Z6084,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7827,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4835 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5387,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2171,Z6208,Z2171,Z2171⟩,Z3372⟩,⟨⟨(R u7 Z337 7),Z4933,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1300 28),(R Z5575 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2413 63),Z6518,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3674⟩,⟨⟨Z635,Z5148,Z635,Z635⟩,⟨(R u65 Z1701 65),Z5750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2677 52),Z6888,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z885,Z5273,Z885,Z885⟩,⟨(R (R Z1945 u46 46) u54 54),Z5863,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7308,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4864 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u54 54),(R Z5406 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2224,Z6294,Z2224,Z2224⟩,Z3446⟩,⟨⟨(R u65 Z422 65),Z4981,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),Z5615,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2485,Z6674,Z2485,Z2485⟩,Z3737⟩,⟨⟨(R Z678 u46 46),Z5183,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1763 u114 114),Z5781,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2766,Z6942,Z2766,Z2766⟩,Z4203⟩,⟨⟨Z938,Z5293,Z938,Z938⟩,⟨(R Z1975 u110 110),Z5978,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7509,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z4883 u12 12) u76 76) u114 114),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1145 7),Z5464,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,Z3519⟩,⟨⟨Z473,Z5038,Z473,Z473⟩,⟨(R Z1472 u61 61),(R Z5639 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨Z758,Z5206,Z758,Z758⟩,⟨(R u36 Z1825 36),Z5807,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2840 63),Z7011,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4399 u114 114)⟩,⟨⟨Z973,(R Z5321 u114 114),Z973,Z973⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨Z3071,Z7714,Z3071,Z3071⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z4905,Z293,Z293⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,Z3583⟩,⟨⟨Z519,Z5069,Z519,Z519⟩,⟨(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),Z5723,(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127)⟩,⟨Z2658,Z6807,Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5833,Z1879,Z1879⟩,⟨(R Z2928 u128 128),Z7112,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4683 u114 114)⟩,⟨⟨(R Z1017 u92 92),Z5366,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2117 121),Z6108,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4815 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4851 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨Z2186,Z6232,Z2186,Z2186⟩,Z3382⟩,⟨⟨(R u7 Z341 7),Z4942,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z5598,Z1322,Z1322⟩,⟨(R u103 Z2429 103),Z6610,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3689⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5153,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1712,Z5757,Z1712,Z1712⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6895,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z901,Z5278,Z901,Z901⟩,⟨Z1953,Z5890,Z1953,Z1953⟩,⟨(R u121 Z2958 121),Z7370,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4869 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨Z2233,Z6308,Z2233,Z2233⟩,Z3458⟩,⟨⟨(R u65 Z430 65),Z5005,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1405 28),Z5621,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6708,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3752⟩,⟨⟨Z689,Z5188,Z689,Z689⟩,⟨(R Z1791 u39 39),(R Z5790 u114 114),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2771,Z6955,Z2771,Z2771⟩,Z4227⟩,⟨⟨Z945,(R Z5298 u114 114),Z945,Z945⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5986,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7545,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4887 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,Z5468,Z1198,Z1198⟩,⟨(R u36 Z2256 36),Z6382,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3530⟩,⟨⟨Z485,(R Z5045 u114 114),Z485,Z485⟩,⟨(R u62 Z1504 62),Z5645,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2585 u54 54),Z6748,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3809⟩,⟨⟨Z782,Z5215,Z782,Z782⟩,⟨(R u36 Z1829 36),Z5814,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u103 Z2857 103),Z7028,(R u103 Z2857 103),(R u103 Z2857 103)⟩,(R Z4531 u114 114)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z5341,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u103 Z2059 103),Z6045,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7798,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4914,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R Z5494 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6452,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5080,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1617 28),Z5728,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2662 u116 116),Z6823,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3874⟩,⟨⟨(R u65 Z849 65),Z5243,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u39 39),(R Z5841 u114 114),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2936 57),Z7155,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5371,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2125 121),Z6128,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3320,(R (R Z4821 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4828 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5377,Z1038,Z1038⟩,⟨Z2145,Z6174,Z2145,Z2145⟩,Z3331⟩,⟨⟨(R u7 Z308 7),Z4924,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),Z5519,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u110 110),Z6484,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3647⟩,⟨⟨Z615,Z5110,Z615,Z615⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2668 52),Z6859,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3879⟩,⟨⟨Z864,(R Z5262 u114 114),Z864,Z864⟩,⟨Z1914,Z5850,Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4856 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,Z5398,Z1084,Z1084⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,Z3413⟩,⟨⟨(R u1 Z389 1),Z4956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨Z2461,Z6636,Z2461,Z2461⟩,Z3712⟩,⟨⟨Z657,Z5169,Z657,Z657⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,(R Z4099 u114 114)⟩,⟨⟨(R Z912 u114 114),Z5283,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1962,Z5964,Z1962,Z1962⟩,⟨(R u121 Z2963 121),Z7469,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4874 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z5454,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,Z3488⟩,⟨⟨Z457,Z5016,Z457,Z457⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5628,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2515 57),Z6719,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3775⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5198,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5798,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u126 Z2813 126),Z6974,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4271⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5304,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6010,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z3046 121),Z7558,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,(R (R Z4894 u12 12) u76 76),Z265,Z265⟩,⟨Z1219,(R Z5475 u114 114),Z1219,Z1219⟩,⟨Z2280,Z6400,Z2280,Z2280⟩,Z3546⟩,⟨⟨(R Z490 u76 76),Z5052,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u62 Z1515 62),Z5709,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u52 Z2622 52),Z6759,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3829⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5222,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5824 u114 114),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2888,Z7061,Z2888,Z2888⟩,Z4575⟩,⟨⟨(R u28 Z987 28),(R Z5346 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7811,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,Z5383,Z1058,Z1058⟩,⟨(R Z2162 u46 46),Z6188,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3353⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4929,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1288,Z5552,Z1288,Z1288⟩,⟨(R u63 Z2404 63),Z6512,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3670⟩,⟨⟨Z623,Z5138,Z623,Z623⟩,⟨(R u65 Z1694 65),(R Z5741 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6874,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3883⟩,⟨⟨Z879,Z5268,Z879,Z879⟩,⟨Z1928,(R Z5857 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z7268,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4861 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u54 54),(R Z5403 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2221,Z6276,Z2221,Z2221⟩,Z3425⟩,⟨⟨(R u65 Z415 65),Z4966,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),Z5612,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6661,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z675 u46 46),(R Z5178 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1760 u100 100),(R Z5775 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6931,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4123⟩,⟨⟨(R Z916 u114 114),Z5288,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1971 u110 110),Z5974,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7504,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4879 u12 12) u76 76),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5458 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2244 36),Z6352,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503⟩,⟨⟨(R Z462 u12 12),Z5031,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5634,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R Z5202 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1822 36),(R Z5803 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2827 63),Z6979,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4307⟩,⟨⟨Z970,Z5310,Z970,Z970⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z7623,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z4899 u12 12) u76 76),Z270,Z270⟩,⟨(R (R Z1229 u72 72) u87 87),Z5481,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6424,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3570⟩,⟨⟨(R Z515 u12 12),Z5065,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1520 62),Z5717,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2655,Z6780,Z2655,Z2655⟩,Z3837⟩,⟨⟨(R u1 Z814 1),Z5236,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5829,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2920,Z7078,Z2920,Z2920⟩,(R Z4651 u114 114)⟩,⟨⟨Z999,Z5363,Z999,Z999⟩,⟨(R u57 Z2095 57),Z6092,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7831,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4808 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4836 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5388,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u7 Z338 7),Z4935,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1302 28),Z5577,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2417 63),Z6522,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3675⟩,⟨⟨Z644,Z5149,Z644,Z644⟩,⟨(R u65 Z1703 65),Z5753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6889,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z891,Z5274,Z891,Z891⟩,⟨(R (R Z1948 u46 46) u54 54),Z5864,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7316,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4865 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5408,Z1103,Z1103⟩,⟨Z2225,Z6296,Z2225,Z2225⟩,Z3449⟩,⟨⟨(R u65 Z424 65),(R Z4985 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1399 28),Z5617,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2487,Z6680,Z2487,Z2487⟩,Z3738⟩,⟨⟨Z679,Z5184,Z679,Z679⟩,⟨(R (R Z1764 u100 100) u114 114),Z5784,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2767,Z6947,Z2767,Z2767⟩,Z4211⟩,⟨⟨Z940,Z5294,Z940,Z940⟩,⟨(R Z1976 u110 110),Z5980,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7539,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z4884 u12 12) u76 76),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2250 36),Z6370,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3524⟩,⟨⟨Z476,(R Z5042 u114 114),Z476,Z476⟩,⟨(R u95 Z1485 95),(R Z5641 u114 114),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2556 u114 114),Z6743,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3805⟩,⟨⟨Z774,Z5212,Z774,Z774⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5808,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R Z2848 u39 39),Z7012,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4407⟩,⟨⟨(R u28 Z975 28),Z5324,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2047 36),Z6040,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7723,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4907,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z5488 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6436,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3585⟩,⟨⟨Z535,Z5070,Z535,Z535⟩,⟨(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),Z5725,(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127)⟩,⟨Z2659,Z6810,Z2659,Z2659⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u39 39),Z5835,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7149,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4687 u114 114)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5367 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u121 Z2119 121),Z6112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3317,(R (R Z4818 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4852 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,Z5393,Z1077,Z1077⟩,⟨(R Z2187 u110 110),Z6236,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R Z4946 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5599,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u103 Z2432 103),Z6620,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3696⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5157,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1720,Z5758,Z1720,Z1720⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6896,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z902,(R Z5279 u114 114),Z902,Z902⟩,⟨Z1954,Z5950,Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z7379,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,Z5415,Z1115,Z1115⟩,⟨Z2236,Z6322,Z2236,Z2236⟩,Z3469⟩,⟨⟨(R u65 Z431 65),Z5007,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1407 28),Z5623,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6713,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R Z699 u94 94),Z5190,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u103 Z1802 103),Z5792,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u126 Z2800 126),Z6956,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4231 u114 114)⟩,⟨⟨Z947,(R Z5299 u114 114),Z947,Z947⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5988,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7549,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5469,Z1203,Z1203⟩,⟨(R u36 Z2259 36),Z6384,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3531⟩,⟨⟨Z486,Z5047,Z486,Z486⟩,⟨(R u62 Z1507 62),Z5647,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R Z783 u12 12),(R Z5216 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5817 u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7031,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4539⟩,⟨⟨(R u28 Z981 28),Z5342,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 Z2064 103),Z6048,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7799,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4918,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1268 121),(R Z5495 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,Z6468,Z2334,Z2334⟩,Z3596⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5082 u114 114),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1623 28),Z5730,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2663 u116 116),Z6835,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3875⟩,⟨⟨(R u65 Z851 65),Z5245,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1898 103),Z5843,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u57 Z2939 57),Z7164,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1023,Z5373,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322,(R (R Z4822 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4829 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,Z5378,Z1044,Z1044⟩,⟨(R Z2157 u46 46),Z6176,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3335⟩,⟨⟨(R u7 Z309 7),Z4926,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z5535,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u110 110),Z6492,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3663⟩,⟨⟨Z618,Z5111,Z618,Z618⟩,⟨(R u1 Z1672 1),(R Z5738 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6864,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3880⟩,⟨⟨Z873,Z5263,Z873,Z873⟩,⟨(R Z1922 u69 69),(R Z5853 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7207,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4857 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5399,Z1088,Z1088⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z4960 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),Z5608,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2463,Z6644,Z2463,Z2463⟩,Z3713⟩,⟨⟨Z663,Z5170,Z663,Z663⟩,⟨Z1743,Z5770,Z1743,Z1743⟩,⟨Z2738,Z6925,Z2738,Z2738⟩,Z4105⟩,⟨⟨(R Z913 u114 114),Z5285,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1963,Z5968,Z1963,Z1963⟩,⟨(R u121 Z2964 121),Z7480,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4876 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z5455,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,Z3498⟩,⟨⟨Z459,Z5017,Z459,Z459⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨(R u57 Z2516 57),Z6723,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3776⟩,⟨⟨(R u7 Z707 7),Z5199,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1819 36),Z5799,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2818 126),Z6975,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4291 u114 114)⟩,⟨⟨(R Z967 u67 67),Z5305,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6012,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 Z3047 121),Z7565,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4895 u12 12) u76 76),Z267,Z267⟩,⟨Z1221,Z5476,Z1221,Z1221⟩,⟨(R (R Z2290 u76 76) u100 100),Z6404,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3550⟩,⟨⟨Z491,Z5057,Z491,Z491⟩,⟨(R u62 Z1516 62),Z5712,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u52 Z2623 52),Z6760,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3830⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5226,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5825 u114 114),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2897 52),Z7063,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4607⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z5347,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z7823,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4833 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5384 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2164,Z6190,Z2164,Z2164⟩,Z3355⟩,⟨⟨(R u7 Z335 7),(R Z4931 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1291 28),Z5555,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2407 63),Z6514,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3671⟩,⟨⟨Z624,Z5140,Z624,Z624⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6875,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3884⟩,⟨⟨Z882,(R Z5271 u114 114),Z882,Z882⟩,⟨Z1931,(R Z5858 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z7283,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1100 u54 54),(R Z5404 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2222,Z6284,Z2222,Z2222⟩,Z3427⟩,⟨⟨(R u65 Z418 65),Z4971,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1395 28),Z5613,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6664,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R Z676 u46 46),(R Z5180 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5777 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6934,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4195⟩,⟨⟨Z926,Z5289,Z926,Z926⟩,⟨(R Z1972 u110 110),Z5976,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7506,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4880 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1139 7),Z5460,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6356,Z2245,Z2245⟩,Z3505⟩,⟨⟨(R Z466 u12 12),Z5032,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5636,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u7 Z720 7),Z5203,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1823 36),(R Z5804 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2830 63),Z6988,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4371⟩,⟨⟨Z971,Z5317,Z971,Z971⟩,⟨(R u36 Z2041 36),Z6028,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3060 121),Z7663,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z4901 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5482 u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,Z3581⟩,⟨⟨(R Z517 u12 12),Z5066,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1580 95),Z5718,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2656,Z6793,Z2656,Z2656⟩,Z3840⟩,⟨⟨(R u1 Z817 1),Z5237,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R (R Z2925 u116 116) u128 128),Z7087,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4659⟩,⟨⟨Z1002,Z5364,Z1002,Z1002⟩,⟨(R u121 Z2112 121),Z6100,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7845,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4849 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u69 69),Z5390,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2183 u110 110),Z6216,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3375⟩,⟨⟨(R u7 Z339 7),Z4939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1305,Z5578,Z1305,Z1305⟩,⟨(R Z2423 u39 39),Z6524,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3677⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5151 u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z5754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6893,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,(R (R (R Z4027 u12 12) u76 76) u114 114)⟩,⟨⟨Z892,Z5275,Z892,Z892⟩,⟨(R (R Z1949 u46 46) u54 54),Z5866,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7335,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4866 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5409,Z1105,Z1105⟩,⟨Z2230,Z6300,Z2230,Z2230⟩,Z3455⟩,⟨⟨(R u65 Z427 65),Z4987,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1401 28),Z5618,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2498,Z6688,Z2498,Z2498⟩,Z3739⟩,⟨⟨Z680,Z5185,Z680,Z680⟩,⟨Z1765,Z5786,Z1765,Z1765⟩,⟨Z2769,Z6951,Z2769,Z2769⟩,Z4215⟩,⟨⟨Z942,Z5295,Z942,Z942⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5982,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7541,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4885 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨(R u36 Z2253 36),Z6376,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3527⟩,⟨⟨Z483,(R Z5043 u114 114),Z483,Z483⟩,⟨(R u95 Z1487 95),Z5643,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u52 Z2563 52),Z6744,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3806⟩,⟨⟨(R Z779 u12 12),Z5213,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1827 36),Z5809,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2852,Z7017,Z2852,Z2852⟩,(R Z4447 u114 114)⟩,⟨⟨Z976,Z5325,Z976,Z976⟩,⟨(R Z2054 u39 39),Z6041,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7727,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4910,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),Z5490,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6440,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3586⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5071,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R Z5726 u114 114),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127)⟩,⟨(R Z2660 u116 116),Z6811,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5241 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u39 39),(R Z5838 u114 114),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7152,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4709⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5368,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2121 121),Z6120,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318,(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4853 u12 12) u76 76) u114 114),Z35,Z35⟩,⟨Z1079,Z5394,Z1079,Z1079⟩,⟨(R Z2188 u110 110),Z6238,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),Z4947,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5600,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u103 Z2438 103),Z6628,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3707⟩,⟨⟨Z652,Z5165,Z652,Z652⟩,⟨(R u36 Z1723 36),Z5759,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6897,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z904,Z5280,Z904,Z904⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R u121 Z2960 121),Z7392,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4871 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5435,Z1118,Z1118⟩,⟨Z2237,Z6324,Z2237,Z2237⟩,Z3470⟩,⟨⟨Z436,Z5008,Z436,Z436⟩,⟨(R u28 Z1409 28),Z5625,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6714,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3759⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5194,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u103 Z1803 103),Z5793,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u126 Z2806 126),Z6963,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4233⟩,⟨⟨Z952,(R Z5300 u114 114),Z952,Z952⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6000,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7553,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,Z5471,Z1205,Z1205⟩,⟨Z2269,Z6386,Z2269,Z2269⟩,Z3533⟩,⟨⟨(R Z487 u76 76),Z5048,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u62 Z1509 62),Z5648,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u52 Z2617 52),Z6756,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3821⟩,⟨⟨(R Z784 u12 12),Z5217,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1831 36),Z5819,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2878,Z7037,Z2878,Z2878⟩,Z4543⟩,⟨⟨Z982,Z5343,Z982,Z982⟩,⟨Z2070,Z6052,Z2070,Z2070⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7800,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4921,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R Z5497 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6472,Z2336,Z2336⟩,Z3613⟩,⟨⟨Z599,Z5083,Z599,Z599⟩,⟨(R u95 Z1640 95),(R Z5732 u114 114),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2664 u116 116),Z6856,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3876⟩,⟨⟨(R u65 Z853 65),Z5259,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 Z1899 103),Z5844,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u57 Z2940 57),Z7171,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z1025,Z5374,Z1025,Z1025⟩,⟨(R u121 Z2128 121),Z6152,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3324,(R (R Z4823 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4830 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1046,Z5380,Z1046,Z1046⟩,⟨(R Z2159 u46 46),Z6178,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3341⟩,⟨⟨(R u7 Z311 7),Z4927,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,Z3665⟩,⟨⟨Z620,Z5112,Z620,Z620⟩,⟨(R u65 Z1689 65),(R Z5739 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2670 52),Z6865,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3881⟩,⟨⟨Z875,Z5264,Z875,Z875⟩,⟨Z1924,(R Z5854 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z7211,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z5400,Z1093,Z1093⟩,⟨Z2216,Z6268,Z2216,Z2216⟩,Z3422⟩,⟨⟨(R u1 Z398 1),Z4962,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1384 95),Z5609,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2472,Z6652,Z2472,Z2472⟩,Z3715⟩,⟨⟨Z666,Z5173,Z666,Z666⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6926,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4107⟩,⟨⟨(R Z914 u114 114),(R Z5286 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1966,Z5970,Z1966,Z1966⟩,⟨Z2965,Z7483,Z2965,Z2965⟩,(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5456,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,Z3500⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨Z1455,(R Z5632 u114 114),Z1455,Z1455⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1820 36),Z5800,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2821 u114 114),Z6976,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4299⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5307,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6014,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z3048 121),Z7608,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R Z4896 u12 12) u76 76),Z268,Z268⟩,⟨Z1223,Z5477,Z1223,Z1223⟩,⟨(R (R Z2292 u76 76) u100 100),Z6408,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3566⟩,⟨⟨(R Z492 u76 76),Z5059,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 Z1518 62),Z5713,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2632,Z6764,Z2632,Z2632⟩,Z3833⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5230,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z1836 36),(R Z5826 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7064,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4633⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z5348,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u57 Z2091 57),Z6080,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),Z7824,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4834 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u87 87),Z5386,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2166,Z6192,Z2166,Z2166⟩,Z3357⟩,⟨⟨(R u7 Z336 7),Z4932,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1299 28),Z5559,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2411 63),Z6516,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3672⟩,⟨⟨Z631,(R Z5142 u114 114),Z631,Z631⟩,⟨(R u65 Z1700 65),Z5748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6878,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z3885⟩,⟨⟨Z884,Z5272,Z884,Z884⟩,⟨Z1937,(R Z5860 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z7303,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4863 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u54 54),(R Z5405 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2223,Z6292,Z2223,Z2223⟩,Z3443⟩,⟨⟨(R u65 Z421 65),Z4980,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1396 28),Z5614,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6672,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R Z677 u46 46),(R Z5181 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5779,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2755,Z6939,Z2755,Z2755⟩,Z4199⟩,⟨⟨Z935,Z5290,Z935,Z935⟩,⟨(R Z1974 u110 110),Z5977,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7507,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4881 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2247 36),Z6357,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3517⟩,⟨⟨Z472,Z5037,Z472,Z472⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5638 u114 114),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u121 Z2550 121),Z6741,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),Z5204,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5805 u114 114),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u63 Z2836 63),Z7009,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4383⟩,⟨⟨(R u28 Z972 28),Z5318,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z2042 36),Z6032,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3069 u127 127),Z7675,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z4904,Z291,Z291⟩,⟨(R (R Z1232 u72 72) u87 87),Z5484,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2306,Z6430,Z2306,Z2306⟩,Z3582⟩,⟨⟨(R Z518 u12 12),Z5068,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),(R Z5719 u114 114),(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,⟨Z2657,Z6803,Z2657,Z2657⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5238,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z5832,Z1876,Z1876⟩,⟨(R (R Z2926 u116 116) u128 128),Z7088,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4679 u114 114)⟩,⟨⟨Z1008,Z5365,Z1008,Z1008⟩,⟨(R u121 Z2115 121),Z6104,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7847,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4811 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4850 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5391 u114 114),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2185 u110 110),Z6224,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3378⟩,⟨⟨(R u7 Z340 7),Z4941,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1313,Z5581,Z1313,Z1313⟩,⟨Z2428,Z6532,Z2428,Z2428⟩,Z3679⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5152,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1706,(R Z5755 u114 114),Z1706,Z1706⟩,⟨(R u52 Z2681 52),Z6894,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z895,Z5277,Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),Z5869,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7337,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4868 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5410,Z1108,Z1108⟩,⟨Z2232,Z6304,Z2232,Z2232⟩,Z3456⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R Z5619 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6700,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3750⟩,⟨⟨Z683,Z5187,Z683,Z683⟩,⟨(R u36 Z1773 36),Z5789,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2770,Z6952,Z2770,Z2770⟩,Z4223⟩,⟨⟨Z943,Z5296,Z943,Z943⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5984,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z3018,Z7543,Z3018,Z3018⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z4886 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1197,(R Z5467 u114 114),Z1197,Z1197⟩,⟨Z2254,Z6380,Z2254,Z2254⟩,Z3528⟩,⟨⟨Z484,(R Z5044 u114 114),Z484,Z484⟩,⟨(R Z1498 u94 94),Z5644,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u52 Z2576 52),Z6745,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3808⟩,⟨⟨(R Z780 u12 12),Z5214,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5812,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u103 Z2854 103),Z7026,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4455⟩,⟨⟨(R u28 Z978 28),Z5338,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 Z2058 103),Z6044,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7729,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4913,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6448,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5078,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1606,Z5727,Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3873⟩,⟨⟨(R u65 Z847 65),Z5242,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u39 39),(R Z5839 u114 114),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z2933 57),Z7153,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4711⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5369,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),Z6124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4854 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,Z5395,Z1081,Z1081⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,Z3388⟩,⟨⟨(R u7 Z344 7),Z4948,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u94 94),(R Z5602 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6632,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3708⟩,⟨⟨Z653,Z5167,Z653,Z653⟩,⟨(R u36 Z1724 36),Z5761,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6910,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,Z4055⟩,⟨⟨Z907,Z5281,Z907,Z907⟩,⟨Z1957,Z5957,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7399,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4762 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4872 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z5437 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,Z3471⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨(R u28 Z1412 28),(R Z5626 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5195,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1805,Z5794,Z1805,Z1805⟩,⟨(R u126 Z2807 126),Z6964,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4239⟩,⟨⟨Z958,(R Z5301 u114 114),Z958,Z958⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6004,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7554,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,Z5473,Z1206,Z1206⟩,⟨Z2271,Z6390,Z2271,Z2271⟩,Z3534⟩,⟨⟨(R Z488 u76 76),Z5049,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1510 62),Z5650,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u52 Z2619 52),Z6757,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3823⟩,⟨⟨Z800,Z5218,Z800,Z800⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5820,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2884 52),Z7046,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4563⟩,⟨⟨(R u28 Z984 28),Z5344,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6056,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7808,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4922,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5500,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z6474,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3620⟩,⟨⟨Z606,(R Z5096 u114 114),Z606,Z606⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5733,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2665,Z6857,Z2665,Z2665⟩,Z3877⟩,⟨⟨(R u65 Z854 65),Z5260,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z5845,Z1905,Z1905⟩,⟨(R u57 Z2941 57),Z7181,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1027,Z5375,Z1027,Z1027⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,Z3325,(R (R Z4824 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26815 ok26815)
