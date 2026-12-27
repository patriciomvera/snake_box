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
private def s18270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633941016587685855284) (lf 90117) (lf 90117)) (node (lf 93091568025196665124454420) (lf 1130500274633703462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6912794663) (lf 123155772080156)) (node (node (lf 3288604689) (lf 1053942375477182518) (lf 3288604689) (lf 3288604689)) (node (lf 8338874188302428700867) (lf 891787499318853640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792661942320) (lf 136352327729216)) (node (node (lf 12013854883) (lf 1117009263874310228) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 936839987327189018) (lf 114912724082885) (lf 114912724082885)) (lf 25636552814) (lf 7822284264148849655836)) (node (node (lf 102266125508770) (lf 137998104739852) (lf 102266125508770) (lf 102266125508770)) (lf 103367511432038939215151174) (lf 3195211) (lf 7527082324569524437036))) (node (node (node (lf 4630585349) (lf 8043744285419708792884) (lf 4630585349) (lf 4630585349)) (node (lf 4362510377) (lf 1130517867491098672) (lf 4362510377) (lf 4362510377)) (lf 6913040425) (lf 136350717116456)) (node (node (lf 99516339626117) (lf 8043699256020504772672) (lf 99516339626117) (lf 99516339626117)) (node (lf 14362927298) (lf 7674512144379207122956) (lf 14362927298) (lf 14362927298)) (lf 2007267) (lf 119861129461846)) (node (node (lf 810742502000967812) (lf 9150639020528540401750) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214727) (lf 7969876238833885413418) (lf 5302214727) (lf 5302214727)) (lf 3195149) (lf 981870487385358364)) (node (node (lf 130304007577765) (lf 1130493676355878932) (lf 130304007577765) (lf 130304007577765)) (lf 6510288981) (lf 3473755) (lf 7527136367765052981292))) (node (node (node (lf 319495) (lf 9150593965840568942644) (lf 319495) (lf 319495)) (node (lf 4094124085) (lf 134704670687320) (lf 4094124085) (lf 4094124085)) (lf 1630363545429098538) (lf 116560312827956)) (node (node (lf 10404224881745549475850) (lf 9150566950839874437184) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 663621) (lf 7674593209172499939340) (lf 663621) (lf 663621)) (lf 958565) (lf 136354475212896)) (node (node (lf 3288670247) (lf 1117015860944076896) (lf 3288670247) (lf 3288670247)) (lf 16107962577) (lf 3277083) (lf 7895981175048344272936)) (node (node (lf 62126769446957) (lf 138002668584982) (lf 62126769446957) (lf 62126769446957)) (lf 1558295504352788506) (lf 3285391) (lf 8265105209906579554348))) (node (node (node (lf 95118293049477) (lf 8633995060882726027318) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477601) (lf 74768938352648) (lf 4362477601) (lf 4362477601)) (lf 1957999) (lf 128655075131446)) (node (node (lf 10537304204) (lf 9150593979034708475980) (lf 10537304204) (lf 10537304204)) (node (lf 129206375243971) (lf 81370168950804) (lf 129206375243971) (lf 129206375243971)) (lf 16577781975) (lf 9150359765465805717532)) (node (node (lf 97318121808009) (lf 137997836271624) (lf 97318121808009) (lf 97318121808009)) (lf 46734814781461) (lf 3457325) (lf 8633941009990616088616)) (node (node (lf 3959840787) (lf 138000520839200) (lf 3959840787) (lf 3959840787)) (lf 1843416) (lf 3539325) (lf 8855491092258906521644)))) (node (node (node (node (lf 548883) (lf 8043699249423435006004) (lf 548883) (lf 548883)) (node (lf 1098977826827436180) (lf 137999850127398) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135805726941383) (lf 136349911810076)) (node (node (lf 1812111379) (lf 9150449853951027707962) (lf 1812111379) (lf 1812111379)) (node (lf 6778691653) (lf 936823495592640520) (lf 6778691653) (lf 6778691653)) (lf 132507124990160) (lf 13691027532)) (node (node (lf 1351717) (lf 9150666041026793046100) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 936856480001851424) (lf 130306155323589) (lf 130306155323589)) (lf 3195139) (lf 8633941003393546321948)) (node (node (lf 128655344099490) (lf 1130493675819008012) (lf 128655344099490) (lf 128655344099490)) (lf 118761685926086) (lf 3490125) (lf 8264952087519248678956))) (node (node (node (lf 9463472261) (lf 8855401024664405458996) (lf 9463472261) (lf 9463472261)) (node (lf 1405158271735988264) (lf 1130517868833275972) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 843817) (lf 112161729380396)) (node (node (lf 810733704834072708) (lf 8265096213702441074752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 126458200121538) (lf 882782497342144524) (lf 126458200121538) (lf 126458200121538)) (lf 2023651) (lf 128657222615126)) (node (node (lf 88859811120682653817520134) (lf 1035947767908565082) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 891820484667686980) (lf 7449731143) (lf 7449731143)) (lf 3260687) (lf 1008892085149630492)) (node (node (lf 1062946280693907620) (lf 1130514567077117972) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709622509781) (lf 3490145) (lf 8265006130714777223212))) (node (node (node (lf 11275411588) (lf 1116991671688265780) (lf 11275411588) (lf 11275411588)) (node (lf 4362575917) (lf 630578716099051528) (lf 4362575917) (lf 4362575917)) (lf 129207851638955) (lf 12080414772)) (node (node (lf 18143888236565) (lf 1035933474257403968) (lf 18143888236565) (lf 18143888236565)) (node (lf 565257) (lf 7674728317161321299980) (lf 565257) (lf 565257)) (lf 2007253) (lf 16643981412)) (node (node (lf 2751782921) (lf 1117019159478976612) (lf 2751782921) (lf 2751782921)) (lf 6107619411) (lf 3244321) (lf 8633850937998068514856)) (node (node (lf 91882494649641645356941328) (lf 137999715434522) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 6510338139) (lf 3424627) (lf 981879283478380588))) (node (node (node (lf 112161729912964) (lf 8043744286519220420662) (lf 112161729912964) (lf 112161729912964)) (node (lf 5033746499) (lf 7969741112153366380552) (lf 5033746499) (lf 5033746499)) (lf 7449960551) (lf 126456320278586)) (node (node (lf 10625756967207516209168) (lf 9150639015030982262860) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128656552321218) (lf 7674737328758622568468) (lf 128656552321218) (lf 128656552321218)) (lf 991321) (lf 8264952078723155656732)) (node (node (lf 96768366002312) (lf 747672312786239496) (lf 96768366002312) (lf 96768366002312)) (lf 12544308434414017740820) (lf 3424565) (lf 918826689671823400)) (node (node (lf 12148170899) (lf 16845094944) (lf 12148170899) (lf 12148170899)) (lf 7181492323) (lf 3441023) (lf 819754094939258932)))) (node (node (node (node (lf 1597573) (lf 9150503893848021368884) (lf 1597573) (lf 1597573)) (node (lf 16577388711) (lf 1130512369530224682) (lf 16577388711) (lf 16577388711)) (lf 1108016365720846534) (lf 105564391079976)) (node (node (lf 14161191059) (lf 1116994970223149114) (lf 14161191059) (lf 14161191059)) (node (lf 116561924366530) (lf 666609712812425228) (lf 116561924366530) (lf 116561924366530)) (lf 974947) (lf 117661971955796)) (node (node (lf 99517145063587) (lf 8634085150467459645526) (lf 99517145063587) (lf 99517145063587)) (node (lf 1062963875027697860) (lf 114355518177312) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3416479) (lf 8043735265026314502172)) (node (node (lf 24741897609229) (lf 1130500272888872972) (lf 24741897609229) (lf 24741897609229)) (lf 135254360342726) (lf 3424597) (lf 8855247897879028072492))) (node (node (node (lf 10000375941) (lf 8486484157588052852788) (lf 10000375941) (lf 10000375941)) (node (lf 32439015923739) (lf 1130517868967493702) (lf 32439015923739) (lf 32439015923739)) (lf 8120999977) (lf 126455380754476)) (node (node (lf 7822230220957683957892) (lf 9150539929242110165056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4765294601) (lf 972854491231764492) (lf 4765294601) (lf 4765294601)) (lf 2056403) (lf 14630551642)) (node (node (lf 127005875314855) (lf 8634112174264247173210) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965261) (lf 1071964470836445252) (lf 7583965261) (lf 7583965261)) (lf 3162391) (lf 1053928081826021404)) (node (node (lf 3288719403) (lf 16844587030) (lf 3288719403) (lf 3288719403)) (lf 1117015867454570708) (lf 3457381) (lf 9150449846254446313516))) (node (node (node (lf 1376393) (lf 9150639001836842729524) (lf 1376393) (lf 1376393)) (node (lf 4094009373) (lf 7231754255613330292744) (lf 4094009373) (lf 4094009373)) (lf 9224444022773874507946) (lf 102266795671606)) (node (node (lf 33537051025429) (lf 9150620994035402981440) (lf 33537051025429) (lf 33537051025429)) (node (lf 729097) (lf 81365605466132) (lf 729097) (lf 729097)) (lf 974951) (lf 131957099724906)) (node (node (lf 335909) (lf 9150639029324633423974) (lf 335909) (lf 335909)) (lf 14295916691) (lf 3227943) (lf 8633886966795087544360)) (node (node (lf 132504104607913) (lf 138001997414426) (lf 132504104607913) (lf 132504104607913)) (lf 53332690018385) (lf 3187075) (lf 8486511174787770613804))) (node (node (node (lf 385041) (lf 8265123229802647207990) (lf 385041) (lf 385041)) (node (lf 13624713411) (lf 7453367386077380771848) (lf 13624713411) (lf 13624713411)) (lf 132507192090855) (lf 116561118134336)) (node (node (lf 2617548835) (lf 8265123246295321624660) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 936856480001851414) (lf 1679437) (lf 1679437)) (lf 2056427) (lf 9150395794262824747036)) (node (node (lf 58827026571307) (lf 1130514566271811592) (lf 58827026571307) (lf 58827026571307)) (lf 119311307415701) (lf 3277113) (lf 8634085125178692206632)) (node (node (lf 12550824099) (lf 792723702222815268) (lf 12550824099) (lf 12550824099)) (lf 15772442819) (lf 92369446043676) (lf 9150422829054728552500)))) (node (node (node (node (lf 106663500726404) (lf 8486457135990288580660) (lf 106663500726404) (lf 106663500726404)) (node (lf 8120623157) (lf 1103489672657010736) (lf 8120623157) (lf 8120623157)) (lf 1108016365720617126) (lf 119858042454056)) (node (node (lf 10182981059645553156100) (lf 8855491099955487916090) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 116561924366468) (lf 6493920523659648335884) (lf 116561924366468) (lf 116561924366468)) (lf 679987) (lf 126458065109076)) (node (node (lf 99517145063557) (lf 1053959967663226966) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062963875027648652) (lf 1071946878650400804) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227913) (lf 9150539909450900865052)) (node (node (lf 97318390292645) (lf 1130534357749841932) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882133) (lf 3359063) (lf 9150404810258172526636))) (node (node (node (lf 13221666949) (lf 1008905279289163828) (lf 13221666949) (lf 13221666949)) (node (lf 11584825526706189451290) (lf 138002266046538) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 991273) (lf 100067638165556)) (node (node (lf 1252047979033059334) (lf 8634040102376557953088) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 729159) (lf 7231862344203410636812) (lf 729159) (lf 729159)) (lf 1728691) (lf 15033204832)) (node (node (lf 126456052375714) (lf 9150639022727563657306) (lf 126456052375714) (lf 126456052375714)) (node (lf 132506252353741) (lf 972891875030270032) (lf 132506252353741) (lf 132506252353741)) (lf 3293463) (lf 8855491083462813499420)) (node (node (lf 7449468971) (lf 138000520839190) (lf 7449468971) (lf 7449468971)) (lf 136354476007636) (lf 3391851) (lf 7896161321232462676012))) (node (node (node (lf 614411) (lf 8633941017687197483062) (lf 614411) (lf 614411)) (node (lf 1532087) (lf 666607513789169672) (lf 1532087) (lf 1532087)) (lf 16175177933) (lf 119858981978166)) (node (node (lf 10537304204) (lf 9150539935839179931724) (lf 10537304204) (lf 10537304204)) (node (lf 99739700883462732043010058) (lf 882786895388737556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 6862963500321660567580)) (node (node (lf 335881) (lf 16845283354) (lf 335881) (lf 335881)) (lf 14698569923) (lf 3195179) (lf 7896071247040891846696)) (node (node (lf 1466419) (lf 138004682096666) (lf 1466419) (lf 1466419)) (lf 1585320401457315920) (lf 3416479) (lf 1053936877919043628))) (node (node (node (lf 3288473613) (lf 1008906378800791606) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 8781532959386884407304) (lf 14161600707) (lf 14161600707)) (lf 16040935654) (lf 12885721152)) (node (node (lf 11476967587) (lf 1008922871475208276) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 118753161642010) (lf 44535388872717) (lf 44535388872717)) (lf 2056429) (lf 8633895967397272535068)) (node (node (lf 90068884478223274941366282) (lf 1130534357481406472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1098995421161226388) (lf 3350935) (lf 1116985074618499112)) (node (node (lf 3557187605) (lf 1130514568150859812) (lf 3557187605) (lf 3557187605)) (lf 6778560549) (lf 105563585773596) (lf 8043645206227906461748))))) (node (node (node (node (node (lf 155653) (lf 8855301945472603127860) (lf 155653) (lf 155653)) (node (lf 99517816152213) (lf 1130512369261789222) (lf 99517816152213) (lf 99517816152213)) (lf 61029808136231) (lf 10469802012)) (node (node (lf 5436088337) (lf 8855491097756464660534) (lf 5436088337) (lf 5436088337)) (node (lf 1613893) (lf 8781541966586139164680) (lf 1613893) (lf 1613893)) (lf 132507192107185) (lf 116561923440716)) (node (node (lf 15235080355) (lf 9150621005030519259220) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 118753564753946) (lf 130306155323595) (lf 130306155323595)) (lf 25636552798) (lf 8043645193033766928412)) (node (node (lf 128654404575394) (lf 76973665943564) (lf 128654404575394) (lf 128654404575394)) (lf 119311441748167) (lf 3260747) (lf 7822230229749414133804))) (node (node (node (lf 1409392645) (lf 8265105214304626065460) (lf 1409392645) (lf 1409392645)) (node (lf 8120705077) (lf 138000521216048) (lf 8120705077) (lf 8120705077)) (lf 8121098343) (lf 98967589650476)) (node (node (lf 117108525670533) (lf 918839883811356736) (lf 117108525670533) (lf 117108525670533)) (node (lf 15436669122) (lf 7969660049559096819724) (lf 15436669122) (lf 15436669122)) (lf 2007251) (lf 123159664394326)) (node (node (lf 810742502202318980) (lf 8634085152666482901082) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6375989323) (lf 1071953475720167472) (lf 6375989323) (lf 6375989323)) (lf 3162383) (lf 8634058096983858167836)) (node (node (lf 130304007577741) (lf 1130494775867523092) (lf 130304007577741) (lf 130304007577741)) (lf 66526963769429) (lf 3490139) (lf 7822284272944942678060))) (node (node (node (lf 581639) (lf 1035926877187637300) (lf 581639) (lf 581639)) (node (lf 4094124077) (lf 134706147213406) (lf 4094124077) (lf 4094124077)) (lf 1630363545428901930) (lf 117659824472116)) (node (node (lf 10404368996933625331722) (lf 1008911876358930496) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5436383241) (lf 7231889365801174908940) (lf 5436383241) (lf 5436383241)) (lf 958549) (lf 15435874404)) (node (node (lf 26940786663433) (lf 9150639026026098540640) (lf 26940786663433) (lf 26940786663433)) (lf 1728595) (lf 3522845) (lf 8043555127638289121320)) (node (node (lf 91880723694654925561987088) (lf 16845094934) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 137453652033738) (lf 3457393) (lf 8634040091381441675308))) (node (node (node (lf 112711552966797) (lf 8265096208204882935862) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581232) (lf 74768938385416) (lf 1581232) (lf 1581232)) (lf 62129856929895) (lf 131953610063926)) (node (node (lf 53330676293661) (lf 1053954470105088076) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314784459) (lf 7969876226739257507860) (lf 129207314784459) (lf 129207314784459)) (lf 16577781943) (lf 6715425576528734748700)) (node (node (lf 792726454291169416) (lf 137997836304392) (lf 792726454291169416) (lf 792726454291169416)) (lf 48933972254741) (lf 3522861) (lf 8855301938875533361192)) (node (node (lf 12282405043) (lf 138001997414432) (lf 12282405043) (lf 12282405043)) (lf 1843408) (lf 3359103) (lf 9150638997438796218412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265060178308352278580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152566636692) (lf 1130534359494672422) (lf 134152566636692) (lf 134152566636692)) (lf 135805726941351) (lf 98967321215016)) (node (node (lf 1812127763) (lf 9150539925943575281722) (lf 1812127763) (lf 1812127763)) (node (lf 55531042086981) (lf 972852292611670024) (lf 55531042086981) (lf 55531042086981)) (lf 132507124990128) (lf 126457528238156)) (node (node (lf 55528894308389) (lf 8265123247394833252438) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724033677) (lf 972885277557686304) (lf 114912724033677) (lf 114912724033677)) (lf 3219847) (lf 8855301932278463594524)) (node (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (lf 135254427492562) (lf 3342673) (lf 810742497637990444))) (node (node (node (lf 10000343173) (lf 9150548929844295155764) (lf 10000343173) (lf 10000343173)) (node (lf 1405189058732671016) (lf 1103500669115629636) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 8121098341) (lf 116559775957036)) (node (node (lf 954848892909928580) (lf 954868680830386240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5436399685) (lf 891789696731103244) (lf 5436399685) (lf 5436399685)) (lf 2023635) (lf 131955757547606)) (node (node (lf 88859811120685952352403462) (lf 1053962166686482522) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7969930296323065118788) (lf 7449862223) (lf 7449862223)) (lf 3293455) (lf 8634085118581622439964)) (node (node (lf 1062946280693907596) (lf 137998642167828) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136903762043093) (lf 3514795) (lf 864785693166534700))) (node (node (node (lf 1122436) (lf 8855473082258443518004) (lf 1122436) (lf 1122436)) (node (lf 4362575901) (lf 630578716367486984) (lf 4362575901) (lf 4362575901)) (lf 9224444023324234498250) (lf 126455917625396)) (node (node (lf 18143888236557) (lf 1053947873035321408) (lf 18143888236557) (lf 18143888236557)) (node (lf 729169) (lf 7674737324360576057356) (lf 729169) (lf 729169)) (lf 2007221) (lf 128658296356966)) (node (node (lf 3288670245) (lf 1080992560946430052) (lf 3288670245) (lf 3288670245)) (lf 14430150867) (lf 3326241) (lf 7822230227550390878248)) (node (node (lf 106114751766697) (lf 137999849668634) (lf 106114751766697) (lf 106114751766697)) (lf 6510338135) (lf 3506547) (lf 8486484153190006341676))) (node (node (node (lf 112161730035853) (lf 8265105215404137693238) (lf 112161730035853) (lf 112161730035853)) (node (lf 5570650179) (lf 7231889363602151653384) (lf 5570650179) (lf 5570650179)) (lf 61030076833871) (lf 128655343566906)) (node (node (lf 1297089473536073744) (lf 9150666036628746534988) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 128657491853515) (lf 891794096388620308) (lf 128657491853515) (lf 128657491853515)) (lf 16712122612) (lf 810733701544968220)) (node (node (lf 96768365985928) (lf 1130494775062216712) (lf 96768365985928) (lf 96768365985928)) (lf 12544308436063486509076) (lf 3522869) (lf 954855486690852904)) (node (node (lf 12550856883) (lf 138004682096672) (lf 12550856883) (lf 12550856883)) (lf 15772475619) (lf 3473791) (lf 8633895980591412068404)))) (node (node (node (node (lf 1335443) (lf 8043735278220454035508) (lf 1335443) (lf 1335443)) (node (lf 135252212596902) (lf 1130514568553513002) (lf 135252212596902) (lf 135252212596902)) (lf 1108016365720846502) (lf 112161460944936)) (node (node (lf 1220629) (lf 8634112156672061128762) (lf 1220629) (lf 1220629)) (node (lf 954875284410613892) (lf 6051198665889813790732) (lf 954875284410613892) (lf 954875284410613892)) (lf 974931) (lf 119860995244116)) (node (node (lf 99517413499043) (lf 8855446079352376918102) (lf 99517413499043) (lf 99517413499043)) (node (lf 936861435992506508) (lf 118753564753952) (lf 936861435992506508) (lf 936861435992506508)) (lf 3482023) (lf 8265096193911231774748)) (node (node (lf 11068316686594672508964) (lf 1130512367516958732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1777753) (lf 3473749) (lf 9150395803058917769260))) (node (node (node (lf 11074117765) (lf 8634058110177997701172) (lf 11074117765) (lf 11074117765)) (node (lf 1414163272303001642) (lf 138001997611078) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 827433) (lf 128654404042796)) (node (node (lf 954862087519248516) (lf 8043744292016778559552) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5973352519) (lf 891789696731185164) (lf 5973352519) (lf 5973352519)) (lf 2056371) (lf 126458467762266)) (node (node (lf 100066833784994) (lf 8855473103149164445786) (lf 100066833784994) (lf 100066833784994)) (node (lf 62128917192781) (lf 7969930297422576746566) (lf 62128917192781) (lf 62128917192781)) (lf 3211543) (lf 1080949679992897564)) (node (node (lf 3288719399) (lf 137999715434518) (lf 3288719399) (lf 3288719399)) (lf 123159866687700) (lf 3506533) (lf 8265060173910305767468))) (node (node (node (lf 106507) (lf 9150666023434607001652) (lf 106507) (lf 106507)) (node (lf 12953542839) (lf 7453115184498247565320) (lf 12953542839) (lf 12953542839)) (lf 16175177963) (lf 105565330604086)) (node (node (lf 18143888187405) (lf 8855491103254022799424) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 891794094777647124) (lf 1663051) (lf 1663051)) (lf 974935) (lf 136355146301546)) (node (node (lf 2751766537) (lf 9150666050922397696102) (lf 2751766537) (lf 2751766537)) (lf 14698602707) (lf 3260711) (lf 8043600163634562908200)) (node (node (lf 105564995944616) (lf 138002265882650) (lf 105564995944616) (lf 105564995944616)) (lf 53332690018337) (lf 3219847) (lf 8634085127377715462188))) (node (node (node (lf 9961593105863934033926) (lf 981884781036519478) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 14161584323) (lf 7674728314962298044424) (lf 14161584323) (lf 14161584323)) (lf 131957436268774) (lf 117660629778496)) (node (node (lf 2885984291) (lf 981901273710936148) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 972885277557686294) (lf 44535388921925) (lf 44535388921925)) (lf 2056411) (lf 7084369465202851627036)) (node (node (lf 58827831877675) (lf 1130517864806744072) (lf 58827831877675) (lf 58827831877675)) (lf 1098997070630109380) (lf 3309881) (lf 9150593959243499175976)) (node (node (lf 12550824083) (lf 1130500274499485732) (lf 12550824083) (lf 12550824083)) (lf 15772442787) (lf 94568469331996) (lf 7527136372163099492404)))) (node (node (node (node (lf 1089541) (lf 8634031088580233429044) (lf 1089541) (lf 1089541)) (node (lf 4362526761) (lf 1130511270421233712) (lf 4362526761) (lf 4362526761)) (lf 7584145509) (lf 11275108392)) (node (node (lf 99516339626131) (lf 9150666026733141884986) (lf 99516339626131) (lf 99516339626131)) (node (lf 6912925767) (lf 7231790286609372577804) (lf 6912925767) (lf 6912925767)) (lf 13651122103079349665842) (lf 128657088397396)) (node (node (lf 99517413499013) (lf 1080981565830103126) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 7453367402570055188518) (lf 5436465227) (lf 5436465227)) (lf 3260681) (lf 8634040082585348653084)) (node (node (lf 97318390292621) (lf 137998641610772) (lf 97318390292621) (lf 97318390292621)) (lf 6510288983) (lf 3359067) (lf 7084387488397454164012))) (node (node (node (lf 13221798021) (lf 8486511179185817124916) (lf 13221798021) (lf 13221798021)) (node (lf 12550824107) (lf 1130534361910591562) (lf 12550824107) (lf 12550824107)) (lf 1925227) (lf 102266661453876)) (node (node (lf 10256777044238822162438) (lf 8265123235300205346880) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5973270537) (lf 7305649320498383061004) (lf 5973270537) (lf 5973270537)) (lf 9224480056518695862450) (lf 126458870415456)) (node (node (lf 1384489) (lf 1035951066443448416) (lf 1384489) (lf 1384489)) (node (lf 131956429430988) (lf 1071971067906211920) (lf 131956429430988) (lf 131956429430988)) (lf 3162395) (lf 9150638988642703196188)) (node (node (lf 7449468967) (lf 138001863180310) (lf 7449468967) (lf 7449468967)) (lf 52232909905995) (lf 3441003) (lf 954857685714108460))) (node (node (node (lf 1155085) (lf 7896125297933001785398) (lf 1155085) (lf 1155085)) (node (lf 12886425782) (lf 7453151213295266594824) (lf 12886425782) (lf 12886425782)) (lf 16175177901) (lf 123157516910646)) (node (node (lf 1286292) (lf 8265105227498765598796) (lf 1286292) (lf 1286292)) (node (lf 99740291233317385855918090) (lf 891794094777696276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712130791) (lf 7084324429206577840156)) (node (node (lf 97318121824421) (lf 1130480481410842632) (lf 97318121824421) (lf 97318121824421)) (lf 14698569875) (lf 3260715) (lf 8043645199630836695080)) (node (node (lf 3691421747) (lf 137999715434528) (lf 3691421747) (lf 3691421747)) (lf 1585320401457315872) (lf 3441021) (lf 1116987273641754668))) (node (node (node (lf 2214731785) (lf 8634085132875273601078) (lf 2214731785) (lf 2214731785)) (node (lf 15235342531) (lf 7453376393276635529224) (lf 15235342531) (lf 15235342531)) (lf 1974385) (lf 126456722931776)) (node (node (lf 12013838499) (lf 9150593983432754987092) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 6308495386) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16779215084) (lf 8855256896282189807644)) (node (node (lf 90068884532267570048622602) (lf 1103463281961631756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1098997070629994644) (lf 3547567) (lf 9150620980841263448104)) (node (node (lf 4094074901) (lf 137999715909668) (lf 4094074901) (lf 4094074901)) (lf 13134604253569890156580) (lf 112160655638556) (lf 8265006135112823734324))))) (node (node (node (node (node (lf 286725) (lf 9150449850652492824628) (lf 286725) (lf 286725)) (node (lf 134152566751396) (lf 1130514568285077542) (lf 134152566751396) (lf 134152566751396)) (lf 131407143526599) (lf 126454307012636)) (node (node (lf 5436219409) (lf 9150639002936354357302) (lf 5436219409) (lf 5436219409)) (node (lf 5704884293) (lf 7674755336560062316552) (lf 5704884293) (lf 5704884293)) (lf 132507191877809) (lf 117661435084876)) (node (node (lf 12013887651) (lf 8855491114249139077204) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 882796790993436704) (lf 114912724082829) (lf 114912724082829)) (lf 25636487262) (lf 8265006121918684200988)) (node (node (lf 128655344107691) (lf 137998104789004) (lf 128655344107691) (lf 128655344107691)) (lf 135804250415303) (lf 3375437) (lf 7896017206044386557996))) (node (node (node (lf 2483134469) (lf 963869283015376948) (lf 2483134469) (lf 2483134469)) (node (lf 8120606761) (lf 1130534360165761072) (lf 8120606761) (lf 8120606761)) (lf 925799) (lf 100067101294636)) (node (node (lf 117110136348821) (lf 8633995066380284166208) (lf 117110136348821) (lf 117110136348821)) (node (lf 126458200121538) (lf 666609716973174796) (lf 126458200121538) (lf 126458200121538)) (lf 2007219) (lf 14362116182)) (node (node (lf 88858040197222780681601030) (lf 8855446081551400173658) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 7674737355146901635140) (lf 7449731147) (lf 7449731147)) (lf 3211535) (lf 8855419025868775440412)) (node (node (lf 130303739076749) (lf 1130496974890811412) (lf 130303739076749) (lf 130303739076749)) (lf 8120901717) (lf 3318163) (lf 7896071249239915102252))) (node (node (node (lf 1122313) (lf 1053941275965554740) (lf 1122313) (lf 1122313)) (node (lf 4094124061) (lf 138004682096734) (lf 4094124061) (lf 4094124061)) (lf 1630361895557480490) (lf 119858847760436)) (node (node (lf 10404369013426366930954) (lf 8634085138372831739968) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 729157) (lf 7674611223571009454092) (lf 729157) (lf 729157)) (lf 958517) (lf 15704342628)) (node (node (lf 2751782921) (lf 9150666047623862812768) (lf 2751782921) (lf 2751782921)) (lf 5839167571) (lf 3178785) (lf 8264916056523206393896)) (node (node (lf 91882494582086001678942224) (lf 138004682096662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16779010258) (lf 3482023) (lf 9150548925446248644652))) (node (node (node (lf 94568470126724) (lf 8634031089679745056822) (lf 94568470126724) (lf 94568470126724)) (node (lf 1597507) (lf 747672307484590088) (lf 1597507) (lf 1597507)) (lf 7584211051) (lf 136351656640566)) (node (node (lf 1297071879269613584) (lf 1117004865827799116) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 129207314768067) (lf 882786897133862932) (lf 129207314768067) (lf 129207314768067)) (lf 16577650871) (lf 7084360458003596869660)) (node (node (lf 96768366002340) (lf 137997836353544) (lf 96768366002340) (lf 96768366002340)) (lf 12544308436063486623812) (lf 3178801) (lf 7822338313941447966760)) (node (node (lf 12550840499) (lf 138002265882656) (lf 12550840499) (lf 12550840499)) (lf 6913040483) (lf 3383707) (lf 9150666019036560490540)))) (node (node (node (node (lf 1204357) (lf 918833286741590068) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1130500274902138922) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 100066832859176)) (node (node (lf 3422773267) (lf 9150548933142830039098) (lf 3422773267) (lf 3422773267)) (node (lf 117111747289283) (lf 666609712141336588) (lf 117111747289283) (lf 117111747289283)) (lf 132506990543024) (lf 131955086458956)) (node (node (lf 55528894341157) (lf 981902373222563926) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 107758448312352) (lf 130306155323533) (lf 130306155323533)) (lf 3252619) (lf 9150449837458353291292)) (node (node (lf 26941055131685) (lf 1130496974353940492) (lf 26941055131685) (lf 26941055131685)) (lf 1108004270019068102) (lf 3375445) (lf 8486313016404165951532))) (node (node (node (lf 11074084997) (lf 8265123228703135580212) (lf 11074084997) (lf 11074084997)) (node (lf 1405189058732654632) (lf 1130534361507938372) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 925797) (lf 119858310889516)) (node (node (lf 954862087519248530) (lf 8486457142587358347328) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5973270597) (lf 909804095509020684) (lf 5973270597) (lf 5973270597)) (lf 2023603) (lf 136353804124246)) (node (node (lf 100616656707747) (lf 1080983764853358682) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 936856480941473860) (lf 1712209) (lf 1712209)) (lf 3195157) (lf 8855446047466539712540)) (node (node (lf 1062944631225090188) (lf 1130534358286712852) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136904298930391) (lf 3391845) (lf 8486367059599694495788))) (node (node (node (lf 11275411588) (lf 9150620987438333214772) (lf 11275411588) (lf 11275411588)) (node (lf 4094074925) (lf 630578716770140168) (lf 4094074925) (lf 4094074925)) (lf 9224444023324234498218) (lf 128654940913716)) (node (node (lf 33537319477275) (lf 1116998268758032448) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973352457) (lf 936825694615896076) (lf 5973352457) (lf 5973352457)) (lf 2023543) (lf 131956831289446)) (node (node (lf 26940786647049) (lf 1117021358502264932) (lf 26940786647049) (lf 26940786647049)) (lf 14698586323) (lf 3178789) (lf 8043591156435308150824)) (node (node (lf 132503030833321) (lf 138000118136858) (lf 132503030833321) (lf 132503030833321)) (lf 6376087639) (lf 3252619) (lf 8634058105779951190060))) (node (node (node (lf 918828892453707908) (lf 8634040096878999814198) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6644392003) (lf 7305676339897124077576) (lf 6644392003) (lf 6644392003)) (lf 7449960527) (lf 136351925076026)) (node (node (lf 10625756967207516209168) (lf 8265105231896812109908) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1053962173263995074) (lf 936830092662407188) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 136905708437720) (lf 8633886960198017777692)) (node (node (lf 1400875) (lf 1130496974085505032) (lf 1400875) (lf 1400875)) (lf 119311307530389) (lf 3178809) (lf 8265123222106065813544)) (node (node (lf 12282388643) (lf 1130494776941264932) (lf 12282388643) (lf 12282388643)) (lf 15504007363) (lf 3506559) (lf 8855256909476329340980)))) (node (node (node (node (lf 1597587) (lf 8265096207105371308084) (lf 1597587) (lf 1597587)) (node (lf 4362526773) (lf 138000118562858) (lf 4362526773) (lf 4362526773)) (lf 1071983720075411622) (lf 116559507521576)) (node (node (lf 46732801187861) (lf 8855473085556978401338) (lf 46732801187861) (lf 46732801187861)) (node (lf 112163408068740) (lf 6124985642184786214924) (lf 112163408068740) (lf 112163408068740)) (lf 974899) (lf 123159530176596)) (node (node (lf 99517413531813) (lf 9150593984532266614870) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062963875027697804) (lf 130849266450464) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3383707) (lf 954848889621086236)) (node (node (lf 11068316684945203691532) (lf 1130514566540247052) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332287348821) (lf 3490133) (lf 8264961094718503436332))) (node (node (node (lf 13221601413) (lf 8855419039062914973748) (lf 13221601413) (lf 13221601413)) (node (lf 1414163272303001626) (lf 1130534361642156102) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 991345) (lf 131952938975276)) (node (node (lf 1252030384766599174) (lf 8265105220901695832128) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 663623) (lf 972854491231813644) (lf 663623) (lf 663623)) (lf 1859795) (lf 131956025983066)) (node (node (lf 126455112851618) (lf 9150621008329054142554) (lf 126455112851618) (lf 126455112851618)) (node (lf 7584096337) (lf 936857580453101638) (lf 7584096337) (lf 7584096337)) (lf 3227927) (lf 1116978477548732444)) (node (node (lf 7449485359) (lf 137999849668630) (lf 7449485359) (lf 7449485359)) (lf 136354006221012) (lf 3539301) (lf 918828888695078956))) (node (node (node (lf 221195) (lf 7822284278442500816950) (lf 221195) (lf 221195)) (node (lf 1581243) (lf 7674476113383164837896) (lf 1581243) (lf 1581243)) (lf 15906726093) (lf 112162400469046)) (node (node (lf 33537319477269) (lf 9150639008433912496192) (lf 33537319477269) (lf 33537319477269)) (node (lf 58829979623499) (lf 972858889278275604) (lf 58829979623499) (lf 58829979623499)) (lf 974903) (lf 136355548954736)) (node (node (lf 3288670217) (lf 9150666053121420951658) (lf 3288670217) (lf 3288670217)) (lf 14430134467) (lf 3309863) (lf 8264979106917989695528)) (node (node (lf 131953275011240) (lf 138002668584986) (lf 131953275011240) (lf 131953275011240)) (lf 53332689952801) (lf 3375485) (lf 8855446056262632734764))) (node (node (node (lf 1140957193) (lf 8634058111277509328950) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 7969876220142187741192) (lf 15235326147) (lf 15235326147)) (lf 131957436268774) (lf 119859653066816)) (node (node (lf 2886000675) (lf 8634058127770183745620) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 936859778536783894) (lf 44535388921869) (lf 44535388921869)) (lf 2056379) (lf 7527091322972686172188)) (node (node (lf 58827831894059) (lf 1130522262853320712) (lf 58827831894059) (lf 58827831894059)) (lf 1098997070630109332) (lf 3359035) (lf 1035920280117870632)) (node (node (lf 1482805) (lf 1130511269615927332) (lf 1482805) (lf 1482805)) (lf 1053968771877191842) (lf 98966515908636) (lf 7822284277342989189172)))) (node (node (node (node (lf 872488965) (lf 8855392017465150701620) (lf 872488965) (lf 872488965)) (node (lf 8120705079) (lf 1130512369932877872) (lf 8120705079) (lf 8120705079)) (lf 8121016421) (lf 126455112319016)) (node (node (lf 117108525670547) (lf 7822338327135587500096) (lf 117108525670547) (lf 117108525670547)) (node (lf 98531217821735768159698950) (lf 7305577262904345001996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023669) (lf 131955623329876)) (node (node (lf 810742502202319010) (lf 1117010363385938006) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436465223) (lf 7969876236634862157862) (lf 5436465223) (lf 5436465223)) (lf 3293449) (lf 9150548916650155622428)) (node (node (lf 95119232770189) (lf 134700106776596) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769431) (lf 3391835) (lf 7822257251347178405932))) (node (node (node (lf 73735) (lf 8634085131775761973300) (lf 73735) (lf 73735)) (node (lf 137451504287914) (lf 138002668699728) (lf 137451504287914) (lf 137451504287914)) (lf 61030076604459) (lf 105565196386356)) (node (node (lf 50029725442067) (lf 981890278594658368) (lf 50029725442067) (lf 50029725442067)) (node (lf 581641) (lf 7231871351402665394188) (lf 581641) (lf 581641)) (lf 2007157) (lf 128657893703776)) (node (node (lf 2751782949) (lf 1053965465221365856) (lf 2751782949) (lf 2751782949)) (lf 15034097868) (lf 3195163) (lf 9150666010240467468316)) (node (node (lf 1450033) (lf 138001997414422) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3457387) (lf 9150539918246993887276))) (node (node (node (lf 42334217805837) (lf 8043699250522946633782) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 666607517949919240) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 12214632502)) (node (node (lf 1286284) (lf 963882477154910284) (lf 1286284) (lf 1286284)) (node (lf 99740291233317385788735498) (lf 936830091722489876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775) (lf 7895981168451274506268)) (node (node (lf 92919941079177) (lf 666607519493423112) (lf 92919941079177) (lf 92919941079177)) (lf 8043744303020015894674) (lf 3375405) (lf 8265006128515753967656)) (node (node (lf 3959857203) (lf 137999849668640) (lf 3959857203) (lf 3959857203)) (lf 1585320401054597152) (lf 3473789) (lf 8634112148975479734316))) (node (node (node (lf 3288473609) (lf 9150593966940080570422) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 7674737322161552801800) (lf 14161633475) (lf 14161633475)) (lf 7584210993) (lf 128655746220096)) (node (node (lf 15235063971) (lf 1053958868151599188) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 882796790993436698) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986864223) (lf 7084387479601361141788)) (node (node (lf 102815948431523) (lf 1130484879725854732) (lf 102815948431523) (lf 102815948431523)) (lf 1761367) (lf 3211591) (lf 8855491090059883266088)) (node (node (lf 3557072917) (lf 1130534359360454692) (lf 3557072917) (lf 3557072917)) (lf 1892455) (lf 117658213859356) (lf 864790091213045812))))) (node (node (node (node (node (lf 286739) (lf 7822338320538517733428) (lf 286739) (lf 286739)) (node (lf 134152566751380) (lf 1130517866820010022) (lf 134152566751380) (lf 134152566751380)) (lf 127008828350631) (lf 131951865233436)) (node (node (lf 1543675923) (lf 7822284280641524072506) (lf 1543675923) (lf 1543675923)) (node (lf 6778626117) (lf 7969930263337716285448) (lf 6778626117) (lf 6778626117)) (lf 132507057660081) (lf 123158993305676)) (node (node (lf 15235113123) (lf 9150639019429028773972) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 936839987327189024) (lf 112713566560397) (lf 112713566560397)) (lf 3187075) (lf 864776897073512476)) (node (node (lf 1053944578930204834) (lf 738667312554737676) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1108004270019068102) (lf 3457357) (lf 8043591158634331406380))) (node (node (node (lf 4630814725) (lf 8634040095779488186420) (lf 4630814725) (lf 4630814725)) (node (lf 8120705065) (lf 1130512371275055172) (lf 8120705065) (lf 8120705065)) (lf 991335) (lf 105564659515436)) (node (node (lf 117110136283269) (lf 8043735284817523802176) (lf 117110136283269) (lf 117110136283269)) (node (lf 15436792007) (lf 8781316788803793485836) (lf 15436792007) (lf 15436792007)) (lf 2056439) (lf 126458199326806)) (node (node (lf 88859811084653856798556166) (lf 9150593986731289870426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 7969885260326791331908) (lf 6375989319) (lf 6375989319)) (lf 3244303) (lf 9150566931048665137180)) (node (node (lf 792728653582860428) (lf 1103489670777962516) (lf 792728653582860428) (lf 792728653582860428)) (lf 8120967257) (lf 3408225) (lf 8043645201829859950636))) (node (node (node (lf 9740061023700435124228) (lf 1080962874132430900) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362575925) (lf 5460866824533992112136) (lf 4362575925) (lf 4362575925)) (lf 131407411765419) (lf 123157382692916)) (node (node (lf 1286173) (lf 9150593972437638709312) (lf 1286173) (lf 1286173)) (node (lf 5973254153) (lf 7305793435686459179020) (lf 5973254153) (lf 5973254153)) (lf 2040053) (lf 16107044964)) (node (node (lf 335911) (lf 1080990361923141732) (lf 335911) (lf 335911)) (lf 6107603027) (lf 3211553) (lf 8486276985408123666472)) (node (node (lf 91882494649641645491159056) (lf 16844587034) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 53332690034775) (lf 3359091) (lf 8265123224305089069100))) (node (node (node (lf 112160656171140) (lf 9150539923744552026166) (lf 112160656171140) (lf 112160656171140)) (node (lf 5033730115) (lf 6125057697579801018376) (lf 5033730115) (lf 5033730115)) (lf 7584211047) (lf 12483067962)) (node (node (lf 1297089471455658000) (lf 9150621000632472748108) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 119860459299010) (lf 7453376399873705295892) (lf 119860459299010) (lf 119860459299010)) (lf 2039929) (lf 7822230220953321111580)) (node (node (lf 92919873962120) (lf 1130493675550572552) (lf 92919873962120) (lf 92919873962120)) (lf 12544308436063486623764) (lf 3309873) (lf 8043699242826365239336)) (node (node (lf 12148170915) (lf 138002668584992) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 3408255) (lf 8043600170231632674868)))) (node (node (node (node (lf 1335429) (lf 8633995059783214399540) (lf 1335429) (lf 1335429)) (node (lf 3691307031) (lf 1130511270018580522) (lf 3691307031) (lf 3691307031)) (lf 135805189808295) (lf 102265856147496)) (node (node (lf 12013707411) (lf 8634058113476532584506) (lf 12013707411) (lf 12013707411)) (node (lf 117111747289221) (lf 666609712409772044) (lf 117111747289221) (lf 117111747289221)) (lf 958547) (lf 136353133035596)) (node (node (lf 88253503491431971867082756) (lf 9150566962934502342742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 936857579513495584) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 9150503880653881835548)) (node (node (lf 26941055131661) (lf 792710508083281932) (lf 26941055131661) (lf 26941055131661)) (lf 135254427492550) (lf 3391829) (lf 8633886968994110799916))) (node (node (node (lf 13221568645) (lf 981883681524891700) (lf 13221568645) (lf 13221568645)) (node (lf 33539064422427) (lf 1130514570432561222) (lf 33539064422427) (lf 33539064422427)) (lf 991333) (lf 11543543852)) (node (node (lf 954862087049461892) (lf 8634031095177303195712) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581701) (lf 936825693675896844) (lf 581701) (lf 581701)) (lf 2056419) (lf 123159932829786)) (node (node (lf 127004935774371) (lf 1117012562409193562) (lf 127004935774371) (lf 127004935774371)) (node (lf 6510223437) (lf 972885277960503364) (lf 6510223437) (lf 6510223437)) (lf 3227925) (lf 9150593952646429409308)) (node (node (lf 1062946280693858444) (lf 16844537878) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136904298930389) (lf 3424613) (lf 8633941012189639344172))) (node (node (node (lf 11275411588) (lf 8855491096656953032756) (lf 11275411588) (lf 11275411588)) (node (lf 4094074909) (lf 6124949611188743929864) (lf 4094074909) (lf 4094074909)) (lf 9224435015574619766954) (lf 136351522422836)) (node (node (lf 15944730714125) (lf 8855473088855513284672) (lf 15944730714125) (lf 15944730714125)) (node (lf 663561) (lf 972854491634925580) (lf 663561) (lf 663561)) (lf 991351) (lf 136354877866086)) (node (node (lf 2751766537) (lf 1117024657037197412) (lf 2751766537) (lf 2751766537)) (lf 14295916739) (lf 3211559) (lf 8264952085320225423400)) (node (node (lf 132504104607917) (lf 138000520839194) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3449251) (lf 9150566939844758159404))) (node (node (node (lf 139271) (lf 9150548930943806783542) (lf 139271) (lf 139271)) (node (lf 13356277955) (lf 7305793433487435923464) (lf 13356277955) (lf 13356277955)) (lf 7449960495) (lf 112163071557696)) (node (node (lf 1335331) (lf 9150548947436481200212) (lf 1335331) (lf 1335331)) (node (lf 128657491845314) (lf 909834881834975254) (lf 128657491845314) (lf 128657491845314)) (lf 16712106200) (lf 8855247889082935050268)) (node (node (lf 32438747504683) (lf 1130500272620437512) (lf 32438747504683) (lf 32438747504683)) (lf 117112149942421) (lf 3227961) (lf 9150566937645734903848)) (node (node (lf 12282388627) (lf 1130496975964553252) (lf 12282388627) (lf 12282388627)) (lf 15504007331) (lf 864785690750451719) (lf 9150404814656219037748)))) (node (node (node (node (lf 1597603) (lf 954862083760619572) (lf 1597603) (lf 1597603)) (node (lf 3691421737) (lf 1130534359763107882) (lf 3691421737) (lf 3691421737)) (lf 1108012517094375590) (lf 117659019165736)) (node (node (lf 10182981046450943836164) (lf 9150620990736868098106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 116561454579844) (lf 6272559594774731063308) (lf 116561454579844) (lf 116561454579844)) (lf 811091) (lf 14227898452)) (node (node (lf 95119098552453) (lf 1035945568885309526) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062962225558880396) (lf 936838888755429412) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178761) (lf 8855392004271011168284)) (node (node (lf 11068316686594672459788) (lf 137998105296908) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973401685) (lf 3539285) (lf 8633895976193365557292))) (node (node (node (lf 11074183301) (lf 9150566944242804670516) (lf 11074183301) (lf 11074183301)) (node (lf 1414163272302936090) (lf 111058526912586) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 925737) (lf 136350985551916)) (node (node (lf 1252047976952643590) (lf 963875880085143616) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5436399625) (lf 76972122439692) (lf 5436399625) (lf 5436399625)) (lf 1859763) (lf 136354072559706)) (node (node (lf 126456052383911) (lf 8855491117547673960538) (lf 126456052383911) (lf 126456052383911)) (node (lf 101553901350691461298487312) (lf 972886377472131142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277079) (lf 8634112140179386712092)) (node (node (lf 3154468903) (lf 138000118136854) (lf 3154468903) (lf 3154468903)) (lf 136354476007638) (lf 3359083) (lf 8633995055385167888428))) (node (node (node (lf 352267) (lf 864791190724673590) (lf 352267) (lf 352267)) (node (lf 1581239) (lf 666607513386516488) (lf 1581239) (lf 1581239)) (lf 15906726061) (lf 117659958689846)) (node (node (lf 10478020867438799912972) (lf 9150666030031676768320) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 58829979639883) (lf 81370168901652) (lf 58829979639883) (lf 58829979639883)) (lf 7986798679) (lf 8043537106642709839900)) (node (node (lf 401449) (lf 16845283350) (lf 401449) (lf 401449)) (lf 14430134419) (lf 3162411) (lf 7822284270745919422504)) (node (node (lf 131954281685164) (lf 16845094938) (lf 131954281685164) (lf 131954281685164)) (lf 53332287299617) (lf 3391869) (lf 9150593961442522431532))) (node (node (node (lf 2214731789) (lf 9150566945342316298294) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 882780300064096264) (lf 13624729795) (lf 13624729795)) (lf 16108085482) (lf 123158187999296)) (node (node (lf 11208532131) (lf 9150566961834990714964) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 972891874627551254) (lf 42336231399437) (lf 42336231399437)) (lf 25502318652) (lf 819740900799725596)) (node (node (lf 90067113590792198824411146) (lf 137997836861448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9002984002601856041108) (lf 3522875) (lf 1080956277062664232)) (node (node (lf 4094074931) (lf 1130512369127571492) (lf 4094074931) (lf 4094074931)) (lf 6778806341) (lf 100066027552796) (lf 7896071253637961613364)))) (node (node (node (node (lf 2483101701) (lf 9150539922645040398388) (lf 2483101701) (lf 2483101701)) (node (lf 8120623145) (lf 1130514568956166192) (lf 8120623145) (lf 8120623145)) (lf 843877) (lf 128654135607336)) (node (node (lf 117110136283283) (lf 7896125303430559924288) (lf 117110136283283) (lf 117110136283283)) (node (lf 127008023044291) (lf 7453151215494289850380) (lf 127008023044291) (lf 127008023044291)) (lf 2056437) (lf 136353669906516)) (node (node (lf 774711505958748292) (lf 9150621006130030886998) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6376005711) (lf 7969930279830390702118) (lf 6376005711) (lf 6376005711)) (lf 3178765) (lf 8265123215508996046876)) (node (node (lf 97318390243469) (lf 137998641659924) (lf 97318390243469) (lf 97318390243469)) (lf 8120901719) (lf 3440987) (lf 9150422824656682041388))) (node (node (node (lf 188423) (lf 8855446060660679245876) (lf 188423) (lf 188423)) (node (lf 4362575931) (lf 1130534362313244752) (lf 4362575931) (lf 4362575931)) (lf 1630363545429098570) (lf 112162266251316)) (node (node (lf 50031738724379) (lf 8634058116775067467840) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973352517) (lf 7305658327697637818380) (lf 5973352517) (lf 5973352517)) (lf 991349) (lf 131956428636256)) (node (node (lf 22542605918217) (lf 1080987063388242016) (lf 22542605918217) (lf 22542605918217)) (lf 16107839692) (lf 3244315) (lf 7084324435803647606824)) (node (node (lf 35737416622121) (lf 138002265882646) (lf 35737416622121) (lf 35737416622121)) (lf 1558297154224275530) (lf 3506539) (lf 8043744281021662281772))) (node (node (node (lf 80999653353768227677749252) (lf 8265060179407863906358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575921) (lf 74768535699464) (lf 4362575921) (lf 4362575921)) (lf 1080994218401956012) (lf 126456051843126)) (node (node (lf 10537304204) (lf 8265123241897275113548) (lf 10537304204) (lf 10537304204)) (node (lf 120410282221763) (lf 972858889278324756) (lf 120410282221763) (lf 120410282221763)) (lf 16712130743) (lf 8043555121041219354652)) (node (node (lf 97318121824393) (lf 1103463281693196296) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 3391789) (lf 864783494143279144)) (node (node (lf 3959873587) (lf 138000118136864) (lf 3959873587) (lf 3959873587)) (lf 15101264080) (lf 3506557) (lf 9150620983040286703660))) (node (node (node (lf 5435957257) (lf 1035927976699265078) (lf 5435957257) (lf 5435957257)) (node (lf 15235375299) (lf 7969885227341442498568) (lf 15235375299) (lf 15235375299)) (lf 7583965233) (lf 131954281152576)) (node (node (lf 11476983971) (lf 1080980466318475348) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920055308) (lf 909818389160312858) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 210014640652382) (lf 8043618171436002656284)) (node (node (lf 129205167038635) (lf 137998104707084) (lf 129205167038635) (lf 129205167038635)) (lf 52232641372183) (lf 3162443) (lf 9150666016837537234984)) (node (node (lf 33538661720085) (lf 1130496976098770982) (lf 33538661720085) (lf 33538661720085)) (lf 7449927719) (lf 119857237147676) (lf 8486367063997741006900))))))
set_option maxRecDepth 524288 in
private def p18270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1434293807300f601344b7446d8a1e159a0bac05500ae27320b8c5d10a6101be27c80270352002c0b88057037211b4037813b176605d2236c9f3136627244ed89fb01020cac13380c70192019401889a080df002c01381710372015c27c81a909e613c403789e1139e26e4511832b010a25bc014806900ca031c133808314420c141858a1f143610f41de83f91255099e01f8bb0810b00fc00f807b008e01cc5ca851680df002c013817101e613e40d4818d00de13d4131825b041a099a037c4f309e201bc0408085040a279c5d189e484cf06e402b84f309e2099c4e389b113d2022c01f832b040a01cc4f2852716ce14344f1853506fe02ea133c1b900ae099c2b285070a46155c0bc82610bde11b403942678372039a0b8c4f5141a27344db8a1513be06d402a808b007e0cac04080730a4e143429a826302e2096a102c1b900ae13cc2788325087a1f340bc85590a1614940398081138e0ef44f441758296053c4b7412393ea259c15889f6821f13c43a484690e8d0306131825a804f13d42788024801713e427a84f10182048c09e800b0352009607f8188801704f409180c109ea13cc27884b3094e127c10289990016096c0e58133148a276400b82ef14760ef43a9874d043213ac3b7400b933204f44f5812313fa08344e2803f173202d429885070a2e002c0af8979003e01ec023400b8182062c012812313fa066c50b80f3133208344e2803f173202d429885070a9a043c299850b0a12015c0ba8a3f004e002c00f804d12f1002e27984f1001609941768a3b04ce0a54516410f803600c408781fd1359009e079805706160c145168a3b004e099c0054175841a271401f89eb173202d429a850d0a4e266406080250336285c02b84f509e20cb40418a4507c628d41ea80730ee205d43aa4b99811627624ccc123174d04f609189fd141604f45058999144a2e6406080250336285c0db8057008229144e28a3500e6149c2868551041e2e6a5ccc0c1004a266451289eb09ea01ec4bc80291716096c0e5804c9333048c4fe8a0b01e203040c589d900aa2e4c4cc808113d52e4e51a8a44933306cc02084f500e62e64293825d0a1a096c2a8820d0249048e01280c1031613d40ce819f142e289402b81b1148a27144f58a35007e020403985270a1a15440918a0b02822e645cd86dd84ba070e106825a82470094060819d142e015c0cf8a250362291451a89c5007e27ac04080730a4e143429a85230a0e15944ec808b031603dc09181c30b0704ec0998171841a02d2091c9eb004a03040cf812281cf09840e14025933203042a089eb00ee014c27c8025142e06b40b88a45138a2764065808b007e28d45d78073036e282c0ad8133041a02d429885330a0e142c2a2853d01ce0f240614171933203044f589d90196009450b84f9035a03dc50581b70082005c03b805309e613c41778a45138a28ec51a808b077a05c229dc5d30a7900964cc80c10a8227ac03b8053031613d427984f1033206244fe8017004a2764065805f0a3e141c29d82ef148a271451d808b077a030a2a0c4f909ea13c40d581af05b303e40c44171818601cc29e85d30a49030636e8ba5142e015c4f58a45138a276451a8b930116030403b807b010626644bc8a3f005201a41788305061628ec51683bd04ce030c16c85410b82160a060c08b007e015c27a84f309e22ebc039816f02e20304447853b0792141c2a280e6975f022c01f8bae976700a40264bb1811601cc5d7c5230a4a149c283850b0a1a151429e853501ce030c1e380b6975b17042a94bab816a011c5d4c5310ba2145a296c5470ba614b25d3c15113f91b7627986dd0c592e9627a84f103092e8e18282ea974300fc05a46dd89e613c425884a7148a27644f583cd07920ef45c98a3b16ce0bac1c886dd0f82037418283e2973f179c2dcc5d90b712e762aa80730a1e14aa091c2611449047608e800f02452e6e07a81249733070c5cbc0730aca2e562e885229727031c06480cb135a26645c8c03100c928d627984f1064e0c8c51a8b6714752e3e07b81328b87129c24f84ea8a27144c2e14b8d805e01325c5c4b31713129c10944ed89e211e2081c4c9075613b2080c101020612ea5c3c4c909f52e1626785029703132c5c045158a2a2e0e2ea84f68baf175c1ec4b8183c6081a5bfc3db0baf169c288c5110bae13da07dc0fb00312dee263834b07562dea5bec4d50a052dee05283748ad30f642c785d90b4d03f627b80fd0ad12de6196848896ef131c27645c98b92126a2c8c5cf0b212dd626384db09d5166e2f2859a8b33126c2cf85cf0b910e061c0858d0bca16625b9c5cf0ad12dc6009801507e92dbe25784a109f52db62618397068a0d925b5c00d002a0a4a5b4c23d01f2060a5b3c27705dd2d96265820496c72d8c54382b514fd2d8e16582b914f908f627a823c96c3170429b4b5f83ca08125aec4f70b5e03f62e785da81f703ec07e84ba96b712a425a838a866f0c6c19b44ef898e13ba1c7c16100990e261c784ab07112d664b883bd12ed2d561388b5496af09bc1514b5586020b9a5a9c4b1094613ea5a8c2d5077e2d3e27b859b169b17942ea45ad8bb216b25a5c193169313dc2b085c50bb92d1e25884a3168b117427d4b438bca178a5a0c34f06a2006259fc0ff02712cf61e38349077d2386198833511c1) (ReplayFast.packedGroup 6 0x6cc0034179807a02d429b85c10aa614c42e8851700f613c40bc8149000e011c0dd8005003e0c1c2adc12908d70ff423c431d8196017a183ca170c3e27f20bcc03d016a14dc2e0855b00aa01ec07a81b7000e04ec0e9818b08d605e2091c03d024602d429885370ba2170428b855305b30524183407989e20b6407a81b700e604ac03c83fd08f22892022c25d01ba266c091805501ba00f409180b50a62174428b85370b82154c183813f028604ec29a85cd0a7e022c063804501860ef4511858f13f50c1e03d803d09e2001c02381b3036e06ec002801f05b204a433583fd08f2285a091c07b0246001c0d981b7139e19ac4e641238276050c09f8306808b00f427984f1008a170429b80b50172274c5b389d106fe275a022c07b0a36048c02243078b3a273a091c5530a52037403d803d09e613c427a802102462d9c1758747060e018c5138a29030a0c7450781b700e5048e00f800513f2048c09d81431341048e03d803d09e2001c09481bb07fa11e409e404581ba00f402280470276050c09f812313f226862c78a1e824713cc2788b6705d60c1c091858f0a1d266e06e80c7007a13cc27889cb00aa022c05a85350b9a14fc061899b140a2d9c3a389a11405266e1de8a08864b13c41908325146629144b1c40d08f1256627984f113591f861648a268fbb011427984f113f22d9c177827102451d8e27984f116ce0bbc4de8271056226ea3a4c4f108f2103415e89bc824b13c427a8b9b024a1d8c4ef4007807a14742d28555024a001c0028baa8a3b00f428e85390e911d861958a348e8719ac4bf474189e613c41918327137e2d9c4de446b836e03d402b84f10a52154c039812b07fa11ac23c8b9285b313c427a89f305b2283230fc0f90c3d19ae27884f50336061230fc4f109ea06640c341e1895e129c27881e0816b022c05a45d5807a01ec07280b50acf17bc2a440c18ace266c060813b0aae258c0ac80c08b3b27242c7c19f03a515d60cf87608acf024c2b380c1093e129c2788575044a13ac369457589e219322b3c49f0966081a211c48508ed0ca62ec859c846f14ac039416f8bb2163a060c0c109e2187a060c16f0182273a0b7c16f09e213d4194823704b50ca60b7849f094e13c419481cb03a22e943f089cd0ace04c427587dd08461f8a2b3c4f1139606dc2a783fd08ce11d409e43298966129c10989d7135e271c0ad815f147e009c4e48963001627340ba832b0372021211bc1cb0c65078623b841282df05bc27884f50cd505be0b785750bca175412181e0846b134c1e5850283c3256427b416f848608d411b81e103be05bc19489630a2a26040c8818f139205844e745158052012a194c03d00ae26bc4eb89c700f602d429885370ba2170428b852900e60c9c191831f0652274a185c30b00d1055611a81418a2a15d2087c1bd095e129c0608567001601bc0a0810e8297273421e89d2828306f42b3806f018205040a5815513da25ac027c02d009d1cfe5ac89628acf03040de84f3094e13c4258847904c6143c20683910e7e159c0ab8743079a1d0239fc1570e7d03060de84f501822e545c54b97836206cc4ff4b95837a2d362998263147f13d412d813109d9288615e8a10935b0c9c1918a20933f267c4d6897d019226024d6c0d30196266a4cfc99f138e033c4c24329865226b2509c4f309e2284c5b38a10821f104c08745198b9a146251dc055139528b650d803f09ea02d405b820d04b6097407583cb141128865028b671405286e04589ca93eb09c418c49db841e19824d6c4f309e22d9c1758993060a28c2290c5d30a4107165cb81c493430adc5034999893613dc5a685c692cf178c28148cf897e224e5c285e389ee2d342f145db8bb613da3b0c03300c9153e02b804101ea1d840bc854f0ba615623bec4f509e21194449476381de06223b0c0f5024d1d1e27984f11745142e045850b0aa514ce037850f89ea12cc253821301810ca600e8046840b12bc253841280f313cc27883250652287c5b38a1c80df01bc2a08ba50016081403c898c8a1b00fc28745098116273203cca0d00f2014c0da89df136e285428489cc840b002c037854109ea015c0dc853304c6096c10680dd0e8e063c3b0832b00f2063c10289b1135e0984286476193d2275c2b3850d81961b6a102c03f0372015c03985270a1a14d405a82050116275a102c03f09e613c405a80b9000e022c1bf82050ea727445b389d28e8f26144bf89971302020401f832b0e8d141e01f807d02aa01cc29185270a0e143428b85350e93011c00180b48a67002c037853313211d1e045850e8aaf00ac02445338372015c4f080771372288c4e785098656032c133406f80de009c00584f909ea098c12d820d0a120574098848b0aae26c429989b88aaf155c195826302ea00fc3a389e1139e28344b7808b037201ec287474782ea06d43a3853384c211f42994747807e271c4b2808b00fa143e28780728bdf173429a453389e214ca2abc26309e2288c2b3847d0a67234c23488ce8a1314cc01380f7006604d42ab85088acf09844f4455784c613e427984f1095e129c245841116ce155c13089df13ca11f421e877c8aaf13c43b084650ec5153629a85cd0a4d14ce01380330276055c284450f8a52142e5b080b48a1305d44f089cf141a26e451181b9007e022c19580b50a6a)) (q (ReplayFast.packedGroup 6 0x50c0bc4009817a001c0138175007a13d40e98009001606e44ef89b70a1201bc061853f0a7a17342e985350a8e02d2037c007004e00240e982bd001606e44ef806f142604fc05e8175007a031c0e180cb131a15d401889ef00ce007c0a782f1008e145c2e8857f08de0b6a004c1d3000e01bc15e813f017a009c0ba803d09e613c403985250ba614f42c0800b01e6030c004808b137a26dc5b3812681e7001c0138175007a01cc29285d30b0202f403784f309e203cc0bd8b6702ee00240458127824e26fa0bbc4f109e605ec5b3806f01e6001c0138175007a01cc29385cd0a6a14942e98581017a05dc4d889e5024e02dc1be822e82ef13c42798b67018e001c0138175007a01cc29385cd0a6a14942e985810a46174428b80bd00de032c0bb81bf06fa08bc09389950aea07144fc422f84ca0a820bdc0c7057a01bc003802702ea278c4de80cb132615d40e289f681e7031c003802702ea277c4db80cb131a15d40e289ee81cb270c1de89be817b0af40378007004e05d401e84f501ca04fc0e9800b037201cc29185270ba217342a28535017a03cc4e180b513d103ce05e8007004e0af407281d3001606e4037813f02ea13cc27883bd01e62d9c4f28267137d03ce15e8007004e05d44f18267137902f6003802702ea01bc15e813f007a03940e9800b037201cc29285d30ab213cc27880c7017e02f40bd8a32817b02fc0638007004e05d403782bd027e00f407281d3001606e403985270b9a14d429285d30ab213cc27883bd017a2d9c4f280c9019626a44ca857501e62e4205ec0bd137a0f340df413f89e613c4117876114660c9409f422f89e211dc0a1848514660c7c518417b93d22d9c06480cb147226ac4cb843d1722062c0bd41d3857a01bc00384f108ee050c24282cf1461039650983bd142902d607286dd016907160a7808482ef00f44bf857503a626ca079c18b000e009c0ba817702f603cc4fe843d0fb9070e4ef80c9134906fe01e80b682f3001c013814b8182052c4ec4127887a0b72037c007024e01bc0a182bd1439050e2788962824f050c00384f108f2103409382bd13c5050e0378006827f2d9c51c4127824e001c278847700dd049e003806f024e001c0138175007a13e42788479081a123409f818b028606c40c78157132e05e43a385171472174419281858a4601ca0bcc03d0592011c15e8a2700360c2c4c94143800e13c423c840d004e288209fc007024e009c50a84f9000e1234013810f03561d1c093847b0362001c2788479081a009c0ba803d02ae28cc51c83210389049e00384f309f213c4093832b06460c9c51a8479081a12345178b550fc1049e003806f0962001c2788479081a129c1c88157004e13d45a6826304b6083409381b1136e28441bf82610eb1049e003802702ea141c3a440bb82ea273407a812480f313cc2788323064e1d4a022c07d00fe278424289e6800f001c01e84f109ea26bc4da89c300aa01143a08079136e062400b80f9136604fc05d89c50376049c092807d00ea1d0c4dc412787fa100c15189bc8177001c4d789c309e613c427a8079136e062400b82ef137e0ef44da80f9136604fc0c28741008a015401e847908ee0ff405d8125036626e424281cd136227041f183d50ed904965ce812680f3001c4e18741136a01144d78055007a13c40db8079138a11e423b83fd0292049c2aa85a50a5601cc05dc07d00fe26e424289c080f3001c4da81b713861d044d7805512ae00f427984f109ea1d8c4df83bd087a223c27e822f046226c403d80730a4a174c2c082dd04d609b44cc404589e213d407780f5031226da003c00713d2011427889c7028a01e405d81b3036e06ec4f089df13d62e940e784768177271c10780ba80f3022c0228007007a13cc27c84f109ea096c106807913ca0ef405d81b3036e06ec4f089df13d62e943358477130a12140e689e7062a0bd43b340bb807a142c092407989e613c427a8b6705de278c00b837f031202ec4ef8537036e2eb45cd404593ba001e01e84f309e213d403d8045000e272c51d8a0912b2143c03c820d04b6050c5058179039606fc4ff81890cd6187c00b898b01ba27b417780cb029e28141de86d6837f28ec0dc80730a46149c2e885cd0a8a14d4516417992b213c427a818513fe06e413380c70192032c4d18b911315050e50484f109ea11dc0e7848503a2061450383e302b227fc1ea87450eaa05cc3b840798a1e01140038a0912b2286c51d89cb00f600f427880b50baa14c429b80cb0ba217044c585450a5219ac075807313fe0f540dc8a070846282a003c20f00f6050c0bc814300f600f402a808b016a17542988537019617442e085170a52154c091800700f1048e01e813f003e011a003c07b05b2262430f8145131a06dc003404589ea09740e1825d00f600f402281231396015405a85310a6e17442e0851f0a2e14a41838073037e27b40e9c01f029e011a0dfc07b007a06fc023801b003a262c2ba8065140206745cb41bf9396015412e807b027606fc500857503a6262c0c5801d06390c1e4ac8a08824701ec0a1812302f3273c0bc89c90c3e27340db8149000d05e603d803d09e204fc07880070a3a06ec2d289d90aaa156a091c143024601ec01e8055016a14c429b85d10b82145c294855302f2264403c801d027e011a0a1c07b0286) (ReplayFast.packedGroup 6 0x2c2a2e0c4d10a0106660cc80f9030114a61a585288b7b0f9c06145b7859a0b0c57945b1810e022c5474045807e01122d7c3ed09c612ea2d5c00f009112461bb85ed0b420c94232843f092213fa0d1c1a300d116a65a184fe8b4b0d142d24379872a0f2c11a83db06f217b22d2c395046a0d9c2c885e881670d4c10340ad8166003405645a3864a159a2cec45309f5165613b82a28533070c2558b7685230a4400882988b1f0dd416b458b89ba2dda2c4c16f06c9161e1a681768b0b13cc27d458383ca08222c0c06301c115fe0f2814e8afb118427f444397060c6c221457b83a2122a2bcc26d0aef0c9422245738696082a2b8c31b0ab915be26584fa82ff05fc11e456b87260f7a2b3c46508850b8e17181e08ac70c6c2c245618b4e0f622afc3470ab7167c2acc59106cd15560e8826286f70dec16c4551822a077a2a7c0a302ed153618d8b828a870e8c1b3853f8126038229ec34d03c114de24e84fa8a6b02941044531839e098a297c0a5029514ae1f384448a530294105452788ae13ea1e0c3470781149617589f505dd148e1f581608a3f117418b43f386a6078208ec11d023e079c0a7407387e601ca28ec405081212ea13dc27b04f212ea287c34b0385142e2cf83be83bf078c5b2415583be0552284c0fd0401141e22a820489f3121c27d44f7815602cc0478b6489d7116427d423384e60a5a0a0c141046511d613782a0817b11d405e44af841e0992149c26f0525127e00b82948937131c27d44858026048223ac55305b608a213ac26f052d09ce13a8273097506960d284fa88df011c5d4826488d7178c27f43fb805a012a092c4e90455002e008800a80830104092429d8056012a023c03d008d030e26083fa80bf0154061405380a6017a021c0430539031602a80c48253010409440b7807e02da05cc03f0171114619982fa84031314100436b89860daa1b4c4c306d10d9e261836685bb016416e436589860d92227c5cf0b9111362e785ae889717642af44238b9a15ba201c5cd0a5d06162e88184878b15ec2bb43c38af615aa1c7c57b0ac50dee2bd854286f316ac2d443778b56168a1bac5ab0b290dce2d58588864b17142de431f8b8a161a18ec5c50b61099e2f28266863717942db430b8af2162a183c5a50ae50b6e2e0857085b3178427b42d78bbe13da136c5dd09ed09ae2e5849a84cf171c24d40bd808202f2132c08b174108c626e81028413132c104422f89e21132105c4c906e9081e27983c4840b13c422741e189e60f0a0e9c4c906f507162648376838713241b9417789920de20bac4f108a10586278844a829f132c103414b8996082a0a1c4c709d500261698008827b136c5bb40f589962d7a077c2770541001e003897681cb001c4ba40c1800e25c205dc00712dd02d6003896c8107001c4b24079800e256a039c3f10031013622a84fa805317142b0402788ba06a2005c0170241002627884f51716096c013866b174a03740e78477001608140148009018100a65c584f509e2096c0138ba5039e11dc102800b03a613d45c5825b004e2e940a7800f0396001c026873e804f13d45c5825b09e612bc25384f1004e00a4039807903a211dc49b84130462002a03cc4f309e221d45d9800712c2083c4b54073804e03045c584f101ca0ef44ed8a088053009c06084f51716096c27984f101ba00a40a18073045e1c8a039c4f101ca0ef4504816102e900a6003873f0385009e27a8b8b04b613c401380730052020c03c814b08ee07440264083971613d412d84af094e13c40e28027176601ca03cc0ef00b213c416b83bd13d2282450a8177036e03d405a8479147a0ff4041407381de13c403989cb138e275c4e6814b130206dc03c847900ee051c05d407381ba2e2c27a825b095e129c2788073027a07160e8847703c104f65c580dd00e613d4013825b09e613c40e2843d027a11dc0e7822f0dfe05cc36f422f8aae267a0e2c1c513bd05864f480cb132d049e1e587be80e713e416a80e5077a27a45048177132e083c05a80cb062a1bd2013c00712c225ac1078072801313cc2788127004e13c405f80090e71009e27884f5004d050e27984af094e13c409d81d102c2050c209800b045e0ef4093c1270463119c498422f941228544cb89fb036e06441ff854e83c3104c00581d388ca049a0e2c4f313fe263406581470dad070e0038965018213cc27880dd12b6032c3914073800e25ac4b681b7087a01cc4bc417782ee28520a7c4f109ea06220a1c4f1028504ae016838e81df00fc02089b480e70164020800709e213d405a8973029e0c6c03985270b9a15440e1812b01de03d40c4896c838713c4235417b81ee047a05dc3fd017505e6017804a82ef10f45224175841e1be2041c147010604920a7c00712ca020c4b9414383c211d209fc03d00e600f429185270ba2173428b85350b06011a093c4f309e224dc234893281e7159c07540bd836e2e6a05ac4f1084501fe2be806f8ba61602022c0730a9a02da013c02708ce2262013c4f50efa2252004c4f108ca119c3be80bf0e6d001e278800900fa01d403f8007139e26044ea8747084605e2003c00900fe01d403d8007004e127c27984a709e2277c4c289e70e8e279402289eb087a27a41de84eb127210bc4954045801201ec278804508ed002600384f309e20af400489d116ce))) (q (q (ReplayFast.packedGroup 6 0x9f412a84f516ce05b41698319093613e425e84a5093a012412c80cd033a0f5c12387eb0e82269c164895e833b0ec44df40cd93261b9c3a8407f89460f4c0ce852505de004427a849b002a02c4138825502da0b4c03f84c5019a0f5c12387eb137a0b4c0b684c5048e1fac1778015002202c41ee871511e6038c1e48ab715f6033c57043dd85a605b426282470fd60bbc1388b6704b20f7437b873487bb038c04a8adb055e2b621ebc16d04b2168446a40cd904a26ec12c80cd042a2192066c3d501c602541118ae1079224e203fc52509ea126c12a83d705a605b412a893f05de149400a801101620334395893f05de09c413f827d09ea2d9c0b682d304760964373807f09750f5e40d88330dda200441e884510a20d1c07183a3091a0cb41ee85a7051216221e9c2d309462d9c12a82ef04fa09fc1388015002202c427a849b035e0c141f1816d0476096438384c507a6166412387eb137a0f5c4d94599898a16640ed8857133e1bca1e9c3d3137626c442486f90e751c1e0b6893f0e0e033439184bb0e5624fc03fc99502da092c03f80e30fd61384417847910860f242348b148e0f206c41986ed133a200441e83630dcb0f240718b7e8b3313144da85990e021c6a2ccc4c50b421c0c3868707068e133c1f385990cd51686262824f0fd6266a066c7f90dca1ff43fd85a107921fac06680d115c10f5e1eb8849812a038c56d8ad905562b72395c9b70dd11c8e0b686e68e3722bc3f588aa8763209425d839107621c6c3958395132229041e48722904b1c2446288cb115e22fc04a83c905122b92373c93f093a0e441d8807f0dd21bac37383a1051228aa03fc24b0fd620bc41c8849104a038c03f474f844e1d3a2d0c5a10fe9149619c85248b431fe43fe83c10aef0f9c2bb85a0936f26e441c498d80c6037245bc8b7120124463f589c108851c6e38d891107422632251c2070946161248ec7eb0a9a253a47fc7eb0a9a23fa48dc7eb0a9a246a46ac70d04321bca45bc2231155221646a8215110916964db891d0b4a1c1c37bc21d0ded169604a85a5044622da48ec73512da24724e1c9c3115e241c10e8864938726ec4e189c50e121be610e86f8938b02542d282231171270e39d896d124127062328846904f08d44134379864a17ac28040d58ff61b943fb85a501aa0de23f4c21d0fd126fe4d888ae927f12fc261881e8b471fac13685a3127d26d64da8705849e091c38249bd844625024ddc943044623124dcc3e7049615e24dac9b5136f250411188c2936b13143f54879843221e2395c72b127a244404a8289072e2b8a4d9c223120126c61118906935f11344d449ad848e1faa4d5c24f048e1c224d4c2890b79269610f863893470864112860c8e03268c12782470e01268e373824b0fe9268626087ea933f093c3f5499d8dda092c400499b919a265e10c8856932b1bc4371c21d0dc5264e3fe842f1009264604a80e31339263604a80e315bd262e10c8864873b1a7c1ce869093130f9c22285bb089a0a2406148598c9e18f410e86388fd70f9c2bc43d784461cd21eac2230e750f4e46a821910b10f462b386ee86c70e4c1e983d107ae0f541b18ae087a7262459683d316111d464288751043e1faa2a6c54d0acd26261b18aed07a62b723f0c3a30c9d039e04080e6811302243f042b5857a0ad23b6c2bd0ed912462328490930b0ba413e820693030fa4222497f840e12e411e4979821a06524bbc4b7082d25d625c821292e7056c5c7463b844618ea4b8c28b0b79172612782510f25032606485c915f125be2168425086a25223b2cb63057a1d924b6c0950b4925ae21b84350ef12596481828b11cd258e1a6820684e712ec139896187de00624adc0ff0305256603d804682c311541f882e102c1255e07b8138926700d4032493185562a2244cc34706c9032606980c9156122561bf80b6911f0b241678b248fc3008c06780968fbb0ee41db8763869605da15ac2b50ec51df623385c08ee312b41c842b985720b14537476d85920b44593476b88b613ea3b3c00901810bde54282f714a91d9616782d116651d8e1578a72883312d4254838c882b106425484148ec3133c27f475988ba018c18c47558eaa296452380cb14ad1d563aa8a4d019e298a3aac0d30192292a3a9c4d312cd1d2626e814288930d141b2444789be050a11bc447089210420d9c1b3008104060808132807f00fc11b474786aa1d1613f84ba8e8709b4192843e8e83192430180950d2d1896312805d0bed1cfe27a84fa8e6f139425d44918792124424b8493087e2e7c27f4491879212443354361892e0d8406146df84a21b7a37fc0dd01b600c403446f586e616ca36fc05d0dbb09b418f82fe8daf13941c3466b87920efa30fc45d00c606aa2f2c115034d17862f08aaf05e62aa22f0c2f505ee2bc22ebc3330bad0eb619783d882ab0eb42c540bf817e05522efc1d1091917761d485728b2f0f0c2cb45d9803a011a2eac3250881050612181408ba704ac13145d1889e17a22e7c3470b9b15642ed45cb8b1e0d922e4c0cf1569171e07b815b02690f6e3b582870ec90f1e23485110bce17020a0c17302810416082810709750c8625d8107047901fe59e839d078e0ca42d383da80870c84134804300fe0b72022c08b0089171657f82f715f90f561ea83d107ae2c321eacb2f07aa) (ReplayFast.packedGroup 6 0xa241b583a109120ce43eb456b867215aa380c845085e1c023aec6f70ea11d6e19c83de8ea311a442646f585fa1bd406146e980ba1ba23a2c21510c11ce6019806c8e570e4c09e4509895a050a0c8c28b09860b5c2ed87eb06e6113417e819112e10d8e04a824f09860d8c16983d30e721422374c4c305161caa284c4f511c623a428484c703d6137c174827d0e890f4e26187b70fb21f8c14582d706ea0dac1b4839306860d141e987c28daf238c28482530dd10e6604a824f09861edc3ec828b05ae08641ba879706d60da41c9839906861b5c3e1473980ba1ce23a5c26d064a1d0a274c201093213a41b3474387d211a421f473d80ba0bf239cc2d706e60a1417e4735889a25c2284c7b710c204340ed85088b93126c2e447338f1e0944261878f108a203c145805d0e570b5c1b982fc8b6b16cc2da83c306ea1cac1004731844a1d72396c1a9035600cc033472b89320da2394c46116f11c961ba836a8e47138c1c3c3b9070d0fd613f83f48e0b26fc40d470384a6262a380c49b10a1170623485c08dd3088c45246e592760e5448b46e38796179c26985028b1f163c1b545af868a17322d2c28b0891159e27a81eb0b5d0d8e13b82e8834b08843b9419d842a21da058c0b101ab0ce41f140b189ea126c03f8725034a2d9c177827d04b202c438080d5098a26fc0ce872b11e223e447d886311da0f9c26781db069226620cec771047903564098815103e0f2446740b180fe1c94177825904fa13d424d81a516ce0b4c26180b101aa0d8c0ce823d03b212b41c887290ace0d1c2d283e71332133c26a887c8acf088c493419d89ea126c1b182590ace08f4256839109860b5c5c1837716860ec411a819d043a21a22b3c363047a12b41c884c305ae2e0c1bb8b43076208d44594363848e1c0c38240d580fe096439282ef04fa13d424d81a516ce08f42568391138502c639282ef002a0044058827104fa13d424d807f034a2d9c1698259047a12942568723072203543fd86e9108220b4411824b0e5903561b180d50ace07dc12586e28acf130c16b86e506ee0ec42b3472d879a233a395c4c50e56088c47b88ef07921d4a395c8a711620f24449472991761c7445a4703849e1c340fd87028de30f244b346e58de21b9441b40d589861fe43fb83c909a603544b341a589ea073c0d481ab034a129411e472389ea1c8a392c07f12fd1c8e18284f903551c861f387428e3f10e421387748e3b134c1e689668e3726ac4ce4717879624322a7c28f0a9d1c5619485608e171be44a14709844e1d2a37dc223044a1d6a377c4bd0ff51b9e11184bd1189168e11189968b4314ac11188bc8b130d5400c454d86d60d940fe836080ff128c2a6807e8b0313d424d86d287a30f441b3454d80c615322bbc7e90ff9159e10e87e68abf0ce42444559826210522a6c2ef01be150e00a8011015d0f5641983d5103512f61a383b10b3e16442a143d590a220f42ad83d18126160203fc4a300fe0f421e9c4dd070d0f460c4801705dd07ee1a383a3076207ec2cf40d1844619f203fc6f700fe128c5b382d308ee03421e0c24f048e1c320fbc6f104962012068c16d03ee13d45a384fb097a127425080d107820f441e988ff049e1c64215871487a7127425e83d507a615341d28721068e1cac2b343d3849e02541e985790ab2176a1eac49d097a247412787270e6a0d1c2b384650b76290c2c883cd0e3a0e1c1c983670b4226221e8c16d07a20f5447f824f0e2d0f560b6855f07aa1ccc39284cf07ce0d1c22285bb089e076c12986fa8abf093c04a87eb07a624b41a383670b260c944c08411128d0f4e1c98399070e246a1e8c73d049e24721e0c69b168e0f041e88723049e025438583470bb616441b3839307c10f4649c873b068e093c04a85db170616442cd8367077e0e4c1e6838712410f064aa82230432234c129888281a31c2448880d1103a0f4c40f40d1968e157c06886f107820f42068cb4701a20f4e2b383c188ca133c1bc40d1906e0d1c2b385bb0b7e16441bb83c1077e03441e6836707a620aa2afc8350dde211c1a383e7088a16ec2df859106ee0f041df80d1079a0d9c41483d387260e1a0fbc577098a1b9c2c484c507a6168c127872f0e521cb438f8567099e0f9c1a385bb03ee113a1e9c3d30abe1c6c24887208e5716ec0fdc59103f60d9a390c42b0e411c6e24887268abf13141278095123a15e42ed83a30ab3125c2ac43d38abe0f4c399455f898a093c04a891d0fd60e8c2af892c8dcf1b9c4828907085623f2373c6bd0dce1c6c39d872388561cc238dc4c5049e025437c83a30b9e1c2e215892a8df31c4449c46e7926e1b9c4aa855b87620d1c1d1855a8aef1c2437c86470aee1c2c2158491105d1c2e24888368aef20d4423857707611c2642888450856213a1eac4c50e6626b4385437b87aa1c2206bc37b01ad1c4e1d0855f8abe0ec2388cb4f07611c1e268846709fd1be6409881d092220522c4c8ff049e162438943d3898a0f9c3f58445049e16fc1e987248def131c39f46f389b61042373c739012a24122d0c4c50e8207fc3f54599828613bc26e83b28b131c44248871687bb1194234884a87af08843bc43d386ee0ec61a3866a86af0d5c25d419d8e4e25b4487419b844624e2066c03b052d01fe251807f05de09c413f819b0a4a073400a80110162)) (q (ReplayFast.packedGroup 6 0x9343d8419d833a2302221c7ff04921e3220ec78904921fea208c18304790fde11182190ca501fe03f83df8992116439f43d792c601fa1eac5db018f2dcc2268201018e030a1e9c2870b790f4627084ba877f0e6411183a3885e19e21ccc42f0c91031e141809302ed01fe2e4845909ea126c063807f1036241c38180c700fe1c121bdc459093501fe03f85c908b21bda0d6c4c709ea07ac26f84ba834b204c40a81a5103101fe12a807e834b0f240cd407f818e19c40d6882506f6162c0d2824707320bac22c84c5018e0b4c136807f063a15c43de43998446069203fc45900fd0dee06381a5104a0b4c0d683e706f6229c45888a90792066c45683a308c20e621d1c43f173e1d821ccc0c7104a2d9c10c822510aa15643ab437b898a2d9c1698247044623dc47d83c903360b5c5c1890306ee2d0c59e866b16fa23bc1a1872310cd0d8e0e681ae835b031c45b81a5904a06b40638815104a204c1e4881f099e1fd449f85c9034a1e0c1b0c24912cd0696063845b06c60734384419b8e862e7c13540d1868e0d1448740c7904a031c22c82ea819b26640ed885e818f1bdc06681a5104a031c169836101a20dec0cd894286f70dec217893c86f7133c1d883c907460ddc19485ed0b4e13fc39483d886c3130c3e68833125624e4491824d021a133c1d184e905ae09b41ba831d03f215341b083f7133107ee14485ca8337130c0fd87e3049a1be2063c82505d60d8c0e7882505a60694063837b07aa018c0cd86e70b01066e0cd88be81a320cc42880d110790dee1bd86ec834b1bdc0d241ad8b160f8a0d2c1a5019b03542e440b184e2033203fc07f01621d640318271019a06b2182c7fb0f1220ec124874a84d711a426884fe84cf0d1c2e541a5818e130c4128b6705a606941cc830507a20f4c1f383d7068e09ac1d883bf0e8209341298721170621f427e81db04cd09ae1f3837705ae0934129879903b6135413543d789861f3c126872108c211a45b789350e7e127420843d38fb609342da43d185a610bc1e881fb04a621e21e8c21904a621ca182c2d3060a20dc42083b107920ddc12985ed16fa1fba182c2eb085e133c16986eb105e20e41d883c9097a0ddc18285ed0afa12221ccc1a5098620945b382d307320f441e983d70f62231c126871087af10bc1eb41fb898607ea1ebc4c303f6230a1e9c3470986091c11185b507ce1c844d08b8302da166c1df84fd109d0f461e888c1085e22f21e8cb6705a6091c26182230b6a1c841e8846108d224d410a8415026221da1ccc39907a6201406887fa87a7130c1e987931082092438843d3868e130c26780d110721e241f382490af226640b688488733130c41788370ff21e1c1248721083a10c410e846110621d342ac87e6834b20940d281cf05d60d8e058807f0c3d0696063882506c60bac1cc83d30e5e231c03f861f039a06921e9c82505a602c403f80630c3e06b40e6810907ae0f441d889af0b3d0f4646082210edd0e661cc80b100fe187c0e682230e610e6641282d3016201fc031861f097a073437d41fb83f61c421b1c82505a60bac0588363106e21041a383b10b3e16443f083d086c7209416980b100fe018c30f81cd06c612f43a786ee86c71fe4113874c81a30ec41e483770bda2e12063c4a107be209406880c709860b4c2d08095049e0e64273825306c614941e98443021a176c5c18b730b3608040ed887b076221d2221c2d30ad50f4e49e892b05a61c4a1ccc5a1049e025406384c316ce0b4c221852507320d8c36b825304320f4c44044438986110c38584e98986156c08685db16e616442744443888625322d0c0c709860b4c419878f0e6609442928b83107a166c1d8458b86720baa068c0c707be1c6c41284a109ea1c0424d80d08ad71f3438987d281a3025426182d301a21f8c4a6893907a60d1c2ed86f911d216444a1856b06cd156e3e6855b0fa5128641280c701620baa221c92b0ab624f21efc2550886031c2e480b10942093c04a84c3104a13d4169858b06720f7c1c9849b0b421c842ed8461089a16442b887708b43130c2e7892e8b17093c04a84c305a6162c39085db08c211a42c885a116ce0b4c3b882ef04fe1bcc3e887130f95162e2618b6705a616d4177827f0bb62e0c2c8831b0e861d74230843f092e0d9c1c9858b027a1b923aec6f312521c4c49d47418f9e0ec43eb45b589862504388892e8b43043414485b488871284169842f0b42118412784c30b461d0422145a1904a12842e4842f05a6122419c85a30b421d060b681eb04791686261824f17060c6c2738095018e26d42ad85a08b93209417543d787ae2332292c2ef0022019429244a1818e20945b384f510c20bac05887410b92130c169872108c21cfc3ae849d09421042430c42f0e81213e4cc884983b208f23a0c0c7104a0bac058874104a21e2a3a0c82505d6130c16985db170616442cd80c7105e0d1c1d8883906720f7c1c9874106cd20d61bf8aa48dd305b429543d3849e1ba21ccc24f012a0e641e94825894611644c245b5812a16d42de47258e4a16ca2e0c743064a17ac2e04571821a15c240ec3cb12cd1fae0f587e989c6084a2e5c4c30b951f0e12689668f6f210411a882a8f2f130c136831d13511dd612389668ae30f9c2de828306321224246805b08c206f421f8571032d1dce10c86608ee3) (q (ReplayFast.packedGroup 6 0x7941eb8689020e130c093865b11f9049e24784c709ea0b540cd866b146e0ddc176827d04fe17b425d81ad16fa136c43f41078df2027405181030d620d8434441038146168433c40a3813a1be426080a3020e049c0d2816f0a22179c0f885a9079213742b48103088e12820f8c1f1101e111c3a241f18c5213041e4826d063a14442d384dd046207c408685bd16ee0e4c16083d883e313040fd856082df1b9c12382490b6a0f2416a816f03360eac09e878c834b02740518107024e13040d281f10b5219f20f8c23109fa22720d2c09d0146041c37c81270c4e06941e4880105aa05bc0cd83ab027a110a0d2c7a1049a1fca093c4c1024e07c41e481a50b5214442f38b7d05f6111c43642fb89821c8a0d2c247034909ce08683d283e3049c26086e70a22179c1e48b7d0e46111c42d41278792049c0f887a50f5e0b540cd8b3d0f5a0ca409e85a707260eb20f8c4c103e216a428886e3117107c612681a58b6a1b9416a81f11679049e1e484c10f42227c1bc87f2820f1be431686f9013a028c0838127106608542238874824f1be404e80a3024e041c139823109820924136831d0d2625c408681a484e7202410a844710b9049e05184c1013a1be40838273024e1efc3c384d30ee909ce26082490a22179c11a86a0820f13043fc88a1117e1e9c126810d04da0c7418f897105f5028e260809d03ca028c083827316f60f242a7856705aa16a40cd82490c6218ac09e83930649159e2b4869a8a9f18a4341824903f70d1c1d081fa84e713041e4827306c2092431982d503362dd431843618a2216a42f382350d5109ce1e486850c52134c1b041078e92028c26086f907ba041c2238658820f13543888966814719f4051809d03ca19bc083867101b7029406d410787420c92051c6f90ce9027627a837b0b161b1c2e4858b0df21ac404e8845098a1cc42a7409d8df2162c2e48107013a18bc358846509ba09241b781030d2d027626e84c7119622f43fe83c908ca1314398851106de179c45584ff0e0e0d2c1d585790ae6027405188571192159c13945c98b16041c37c8b7b0cf21ac434b86c508ca0dbc2d0c2490c5d0dbe261836e8b1713d41bd842d0da21be427a837b020e10b435a87050cfe162c31a835f0792130412485110ad60dbc2f3843d16fa1c240ec81eb032a1fb22c5c4f506f618d41e484c109ba13d41bd84c70492144413685e7063a09ac34e834b075615e42b9809d01460a0c14685bd04e60434425454f879214442f3870716fa041c2a7870903d619822a7c4dd098e0d2c1d585790ae60274051828d04e61b2a1b7c3c90a22179c282436d80b60a0c169871a83e30ddc2f68234824f0f240934195821a0652083c1f10df2041c0f2836c83e3041c2568b7706de041c25c81e503d607c427a837b0766153c09081d7009605ac11043dd87920f2c350437989a61f0a1b7c6f9020e079426084f506f61cbc0eb834108ee0de41ee836f0f210f762e4824907ba178c2d043dd88ca0704591437990060dbe19a85ce820f041c5b486f901ea0db632484c50e620f5c399435d86f21cd2083c411047a041c27a837b06ba06b406e84c70642136c0eb895b16d21be427d8b6502ca0c3c1b682218b160854110860c86db11cc26085c90e5e0f74395435d8df2036c208801700260d741b6836f05311cd61f384408e671d4c3524731848e09343d5472f904e16d42f1472b96620fe458c432189ea0c8420846f9840e12e4208800f16d20d6c1a680f50df11ca65b480f50e111c8e269881c8e370cb418945d584da0f9c2ea47098e12104238bc8bd04921f2217dc32f050e0bec2de82d3021a1e8c29e87a68e2b0b5417d4627849a189a389c3ab02791ba645187031195164e39a85da89fb164c40083a1051213f413345938e0619ba192c2d5051622642c983250dd208f2373c2470dcd02be06d80dd006202ba388c2490c59194e10f86528e170d5425d470583ca0c165b480f4834b069441e8815105a107414282d50986099c3958304834b19140b7c2f102de206c16a8561065e0694247872b0e0905be1d0816e8ad30a1419783a10ad222622e5c2850b95128647a84a110c91c2600780130df11bb6124880489ff119426a84fe8dd70a145b64561900e1e0c37587f486cb086432c416f868e0a14197836511320b540b786ed0ac11c161e487150cd51c0e1a382d507420d96142832f06ca0bec380c31f0b251bee24e880504921e4a37cc0af01b51bde36083a10d3d1bce1fb88588ddf08d45be886e873b1bbc1d0839c8ddf1bcc1d286ee8de723b41cf88fa882b0a8420a46ef872e2452376c3c910651bae12485a88dcf1e0412487f28dcb1e1412487f68daf079432dc0a5029d173e2328b3b0b930f2c1e488208b6b1e3c12488008b530b542b545a1846a20a22cfc39f0d45166e0f881f30031162e32982170c210fde2c5825d07ee0854332458b87ee1a0225ec2470979160610c865a8afb0b54248457986960eac0e145718542105a2b5cb830b360f24335849312cd14fe23284d30a01065626285db04da2dcc0148201032a016c29f427389ea00640f882728ab72e0c2688467079616a22acc435085e252a292cb2d166a0ac454444fd848e09343d744e988b61cfa25ec24d0f510f56126810d07a90f5e1e4871680ff0f5c03f82ea89430f245be449d848e) (ReplayFast.packedGroup 6 0xc9c52d8269077a0b7402f80c5000602340a080528a0b0ef42ff450388ea016c0708ad315ae2b441bf85fc803b032c06984fd0bba11d4281801d15aa0aec569401d8a0613f42ee84750196034c12e83cf075e2b4c56b8ad106fe007403b80eb0d5a152428c85ef008e087c05c450389fa05e406580d314ad13fe082818089fb0dc41f0414d829a011a04bc1d90d91021e04380d30046025c07540f381e62e8226cc1b1038d115e22b849a81ff03fc09944d583fa034c2fa44d183c600dc0a744cf88b606a2090c03b024112f62848b6489430fb414f8416893b02945c044958212077a194c3290c6d123e2788455093512062568b6488a30fac209444f898217521cac39508a21c04224436b812a0daa1e0c45b039e122a09ac40d026907de1e081f6845f114c117404580aa0112174c33908e20ba2225c03916d602aa222c11516c9110e08a80f487af1db41eb8a7488832cdc15e8a8a875b0e3c1d6441589c604c42b84195899e06521a3c34706d10d5e272870a86a7050449043258ca618420c9c173032502ee16a85c0812f14b404b40b5817602d403c422f88e208ba0c7c4e106ad061e1a98736821f0c9420a40b5974a043c0c780b481f303e40c3443f839e06ba20ec17707ef12e40a743dd867201a21ecc37f00890f5e1578a7e86370c6c22043d584de0e5a1e9c1dd02810eee1d3859e875b13941ab43ab830208121cfc09b00310e5e0f381e900310e3e0f681ef00310de6031831486df19141e6864286db0f7435783cd0d450d863408665043618821a4c21d044e1832021c3bd0085023e047809109750d0e1cf83a50d210ca61d2839f0f710c96270841284ab1a7c1cb86ac815f095405743218cca0c7e10b862085f713e413140af885e02bc1f0807e83b310b436a419589a6134448f40af84b202bc03f83af03b20652176c4ad16ed09fe13782a483e705a41fd816483b31b5c057419b885a107c4a94191824e2d92057c72903ca07cc057416f885a2552066c4650da902762f3816f047901fe12a809d00fe064412c807f013a0c14066419183d60794066c5a30aed02760cd807f813a03340c8807f03d61dca03fc0cd00fe1b4a0c8c09d019a079432640cd885e0332083c4c107a9033603f863700fe130404e81d903ca0f9c08384b907aa193a04ec27f019a064404e82530b0109fe06681910446027433b40cd813a033213ec4e109760fb44b0427387de04bc20b4191885e027403f8191108107ee01d8295033b005c08f41918cb6041a0b7c16d0b721cd204ec42f032201fc083827302de13241a583c9013a130411e832102da1334270850312ce179c12685b90fc61f7c2348734813b13241a583c910a208f4190816d09c21d4404e419587ee193a0b7c19504a609cc083807f03220f24260823d02da1bbc2f385e90b7214440ce824d0fc61e643e283e7069205ba0cec8510fde0f9c222819d05aa214c1ef8810832b09cc03f819103f612741e4823d02da130428885e70e3a140c3e28495032907ee2608793105607ec391427380fe041c4b186b68323196c2178106824f044408c8018820f01fc364807f024e1f5c3828841021a09344a18797020d049e12a812682df076c26a844e824f01fc31b827300fe041c382816f03b207ac0c88127098207ec1a383e7133215ac1b784d5087a06543f7416f80fe1c141398259047a05b426081fb05b20e3c09383c901ba05bc02d89790fdd09ce39482358972081a0fdc49d0dd907c61e486b6833b119427f8b9f0881066e03f86c8832322144284127833a20da083c07f0d3d040e2608592819b1b0403fc0cd00fe1ae2066c0cd00fe1af2066c7490df20f9c260807f0336094c0818705024e041c06687c110d6208c46d810d09aa076c16a85db133206441a180c711d903361f384c109a60d241e68b51019a202a083c1070f820934411410784a60f9c26083cd0c8e0d2412687b30f2a0b54083850a824f0f9c41687c7121621c40f88126820701fc37c819b04a613d41bd8705020607ec1f384c117062d0c38e886b1046244c26a81db08ca13fc4cc83bb0e4107ee1f3882d0f8e242c4388127821a134c0ed84c10bb62664093834511e1040e1f384c103e207ec12687c10f2a040c3ea41fb907e2dd420d883a83e320b412687c6834b09342ed419b8df201fc38281f1034a1304136831d03361c743e0882304e6236a0cdc82d0f8e04340cd85bc834b01fc38286f909ea0dec0f884c103f6069438e86a283e312f420e41a5905a1f1c49281a5097a04340e0846503e107ee45d88b50ff6134c1e684bd12cd07c61f385e70bd616b422585b90a2616f40cb843f06da1202081c4d306920f3408141a5921614fc492419b850e237a0b7c5110bce2df2093c1db0982041c1a180c6820f076c26c844e8207076c081407f84aa01fa081c5d109fd028e1ca85a4813b1cd45cf850480ff1be404e80a300fe040c358810707921a240938845098a14442f38b7d088e2202093c3c905aa16a40cd84c3098a210c3898816820f040c3588b7b0d12041c2618696820f16a436241038e621c5c08182490f161ed43ec8b7b0e061eea081c7fd16f61ba4455407f8df2027405181030d62041c1eb812702de131442282d50afa28dc03f884682df14442d485e7046a2462093c8dd101a134c2628966820f1be404e80a30d62))))) (q (q (q (ReplayFast.packedGroup 6 0xdac04a81b682bb0574027426189ca0e3420c84b10972053212cc4c10986240212ac28b0db905361ab814c84730d6c1ac801881e317840788aad05f22bd211bc115029508ae2bf8b8104b508963ed87e508361f7a108c4ad096e104a0e4c31512660c420e3c63b0cd906fe217875e837b01d42ec41bb8d3e182404a864e83730ce424641b78b2e0802016c4ad094a12cc25c802c836b132427541b389920eb205ac541016906c62788456835f073c267419789c212820c9c45b087d063622983aa830f13cc0c3418b868609520c4c219063d0616217871e830709bc13c817681f700dc07d4047808e0ac415d82b3055a29ca023c04703060b1c15f8a7c83072c941668a6e808f011c593416588b62e1a0afc4c30b99054e1a285ca808f011c599415182a2254c234895482a3119423389508293094402e8b49032d03ce1b880f2827f0bb45b2413587420a242a6412f843618f2094c431043e1972092c48309f5048e09186db047e1b62091c24904861bf2082c4c30b1d03fe53982f514e103c62f08aee81cf039c078876881e700e42a182968027003c00980aa81e30a141ed40ed807208ca073c28907b5035e3028699012a192a067c0910b1102e622d80ec816f051c0a8408b92de02142178427128d02164b7819b129d020600b818080fb116c1d2400d8026003408f407188b6045c1b1405986960d3c20a405789e2167202ac45b039e1232029c28f02ed014626881de809311740d7404785620b0c53f40459306035a021c1dd049e0434112817312f2033c1004041850604242de403f8396098a01ec45d06f1008623183e90325007e22a852280372d1419f4005842212ea001c407081e12ea000c003148e0004550804b005e140a001c001059e2a82000c001152a051c00f8003153200145238001152a04ac54980f1151a083c00d8128803f000454a855316c200fa00dc50507fa10041518a9c800700040028a4707f6000c0de81648007000c002c00500f62a42002c49f00422a7c02c8001152a052400f897d12f600f455382d11546010c1648123008e2a6c549801b000a11d41378b5709c20e0c1fe8405097601040d9859b036e2a640cc8a968087000454a851702e200fe54684af151d0086010813e805b04140c4402181de0c0419e85dd0521007e01f8aa7154a0c9c1918a9d153e09dc164859515360c0419e82e9067d000600f817100862a74000802d004204e400b82a280872a342d888951549007e01680010092145c2a28565003e291c0af815d15222a645498261010203ac1e78043167e2a5c0d8818d01cd010e024800102be2a6454882610102011455383fd025e10342058a9d00a2072426c818b152e060c11b8a8d151e2a9421d8a9f06fe010a028c47b08fe13f2022c1b502a5007e0008049008a2a640ad8a93003e25645484045805a000403e8053057a2a4c54e8957004310345538021151900b60008131005a291c16482bd15362d5c54e402d800204c4106804902be2a3412b8a9115320984016837d017214e4183822b084e19ea016ca99151e2a441308081011609940798539079e0c1c115812509ce0edc551400380a2291a000c051151a2a44523804900f60004553802d01ee2a4c00f80470a2e05c415485b1016d0006523807b009200fc02b80550002000c00f850d152606d40dc8a99008a2a5a02ac04900f6015c2378a8e8093012409d805080930564523402d826a2a742848049171a00b41af861a807f0cac552402182762a445478aa500aa00fc5238071004202140c2403f8656057c54c81b508fa0204130803f08da071a010caa506562a3c02a85b1148e01ec03883d900422a7202bc20d026603fc09b80f7152e2a4c02b81b9010a142c523418581ee2a4a0a9c47d038d01c65238071037206d454b8a99151a16c455280451526007c0a980470a2e05c40df889506fa2a7423a813f85922a6a022c97304b20662010c055008a04fc1be802108ea2a6a01ec03d03760ffc0208185000a08e2042ca91010a2a92285c12f0b550aa6154840d0a150aa61be80170552142e41a8a9c8a130af452345058022012a281c2c1153513f61a08aa0893f0af454e43a588b21bfa158c2b114ea0adc59542b185560ac454342698dee0e941344451806e02aa21bc13712ae05aa1c5c4e50715100e20682a684471a3c31f82230cdd0fe64b28948810b0cac04243d184e20a5a1dec47108a105460a8815914cd0eb61a583d0819307440b540878192021a18dc4c10e41064e0c98173063615721d3c2bd111d0e06256897686bf2a4c1fc8a9a85bb04c40e6816484e710bc30d4269874e1a5211cc517008d08be327810d0d9108960ee81730471064e121819280db003c24f4031806201b20a6c3ad003103b6264858481d300e40e140c588920d141c0409987d608ba046c5f90c1208742fb408989c209cc2508018810f2a8c56a80cb15bd01be0378779085a1dfa037c4370866253a029c01f0299008e00980a8803b13f403b8179003a014c1af83cf04ba021c01180ed0a92100c0448a5e80470d7c1e7825d00ee014c011805b01c2007407685490a32100c0238099044a182402fc3af07c1014e1f185dd08ea016c070801d0a06014c4b18aeb16aa1414573405384ba01dc00e83cf02f2177428180e90a8e1484037853b057a25744b18a5d16aa) (ReplayFast.packedGroup 6 0xdc408e4025801a009403b802d097a0612016c00d00ee2d940f3802d03be00940998210822712f41db4077801a044c03b802500be061208dc0ef0569044e03b811b02260034012853102c603bc1d28271027a04ec22e833b0569058e0b1826282770edc2e1813a82c7003401280770342171c3b3813b027b13bc0c2413b89360eda087cb75076d03b619783350d1903ae1d7806e80ef01dc13140cb827a01ba03bc00d004a073c5ba806e809f0eec1cd402b87ee0712006c4cb009e13c4006807716ca00ac0a540778ba6003200fc291052e09c422a801507e208140c080ab0afd0036131800d003e077c1048163029613dc00882a100ee02f609c816680ef2dd41da818b07ad007e00681d100ee022c006804f00ee0ed40e581d104ba0f841a083b502b60fac0c585750222046426581f50eca03bc00f829100f602f40f2857f019602ac00a810e817b0b3c0c080bd05822a1a00fc3eb09e2007c2838313081203b40cc4077801a16640a184ad029e04640558b75002a0a941e784e702b615d409d825d03ea03ac03b400d801a0c8c027400d80de003425e40cb81960a9a0b7ca7712622a02006c06f009e050c256814f006e02ac0d8800c810f13c42658526809f05bc2aa804f010e05bc064808704510b3e59582cf14e90abe21981290d9108a610481df026612f405b81bd82521882016c1af005a2d92043c1bd04c6053c2ba84ad02860ed40c58087025218220dec16f0aaa080c29883a682e30ce424384fb09e60bac3b340cb81de0a84204876704f502f605e820f0b6e2bda03dca69163a0b0c58f407586260abc19b807500f615242a58519061606f40b8821f01961cec38c870f0e4e0a1416a8b1a817b051405e822905b6146c0de8ac305862b1219bcb0505862c1a0b8caff1602171419b416f82e205bc0b88b750da20ffc3654423854a0ad20cec19d052d05c60948170805712b425b802b011d107613787648833005400880aa842311dc108417182e2025a023c2a1008d05c626581710286129c2568b6509f6098c0d081d4855f2b041618abc845b04e40b4417196ea04ec12e84cb03ea16641e78143007e11cc25384ad0e0a2d940a7811907f603e40558065002a0a5c15282b509f6117c181817101d708b421182db0a92146c0de807b057a2aca03dc07b01d505c620c82af02e101de214854900ed10665358a79087a29c20b8ca7b150610f45364077845a15b40b88419083a01dc0754429884608b201cc0390076052a213c2cf05922b2220eca49149e12bc525441994c229942578a62882f117c0328312882b0fec02580a70295104e1b883db851a0f6a1cdc6c107361ab2206c33b07db0d440e1820b051a027c1548190809f155c027814a874312dc1f683a0881710b43644407884a1b0a202c1730f79100619788ea87ff106c362416382c6052a0eac1d504c50f6e154814e874712b41bfc3b9077d0bd61bf80aa855312e41ed416589ea05920c2c1850551096627882f4847712fc12c402d847600b211bcba509fd058e01c84f6804b08dc05384430396058c01283a287fb0d5c2b943ef87de1e8c121888687df092411f879c82c704540258162874704541d185e487430fbc1d042f383ca15fc04f82f287d30c0414682b284670d5c093814a81db0794265823301da04642c143db83ce0d5c029839686a312e41a8834f032109160e5816a833f0e7c034c19f00d102fe12280be80e312e42568101042101860308070851f129414743d983a20eb60b5895702d10c061d6811902220c021dfc4b907190eb65b2814b01420e5a180c3970602053a1d5c6250ca90e9e5b2814f001a1142104c1e704110bf638082fc843b198c10e867e85e7132417942b5874e0ad453782c114f90ea630682190c150e961cb83a186ae053a1adc0ad000102c612780b082530d6c21783a10aaa04a21d1c51502d50e860df82738cba08741d14129837e04a4139408f811e02aa1cfc033006e03821c5c34b07520e2a1c1cacf1606032c589437f96e2023a113c4f5058d048e0918227048a09443cd436b802e004408f41bf837e10bc21386c2837f095c0df4357814e0d5a113c24b024506fe1b581bf044e09ca1bec4590abd0de61808b8081d303a410541bf887206fa1b5c35b0aaa0efc1b1c13109c60d7e0f1821286b710bc21a86c686af027c00c435583d606de2718131042502c61a28095036e0d9a01ec339009200f4058875884fb0d5413e434396820c1a199c3330dbd0cae27984ea864f11c42bd41b988b206e217cc3a90a1d0b361d483e081ab14c406a86fe81c705cc1ae404581c60174022416582ca0b3217bc03b16810b3626482cc85e70d2c13e42bb82ee0aec1a8834f0236044c00c4035806a068a07fc0ff05ee0bcc17c8a5280b312d402c431f863e0f8c18680dc8413004c10443238996015a18fc33f07c50c5622e849a840f132402b417d92fe081c0be8238860f0a340e1430181420e7a07fc0ff14a10bd622a856e85770aec10442ed814a0aec29a42e9814a14d425c820a859b015c03f42c788b215ba15fc0a502ed0aee25c817683a702940e9404980c60122159c0a508390ac626185ae855b116c2b742a9855210a4219894885531de420f877a851f12dc25684b30972040420b4265849e09920b7c55902de2532037c06f085e25ac21c877684cb)) (q (ReplayFast.packedGroup 6 0x15540e7807904060e9a044c3a3029d01e600283a316c9004e0458005003602240a78b65006e004c03c4089800a13841bf407989c2033c1c3401b8022001416380790112023c2ca80fb0036053c0738762803700140478595058e132c05382a3051a0dac00d80ee81f7052c5b280a701ce0d04077c31108ba115420b408f853e0e8415481b2811301e400880050696132c1f68413070a1f7404f808901fe03ec101827a81130a7c044407980220b1c1a0876508260ad2008c011088e001400884e500a22e040ef84cb00f203bc1dc8b5b011d03be0f184e5099609ec1a5809f01f501e60088b8101de0cec03c4011800a1d2400880ef011501e615a80790ec903fe5b2816703ce04e2008c10f01de0cec0028011053e03fc044c3a1036607a40f38232802303bc19d801105220ad2008c10f04c600141d081b303d2079c1198011022625cc0444113800a0e840d984e1077e03bc19d814b06e20ad205bcb65016e079c099410f81de01ba080c2a3072103be0778749000903fe14880c881df098c0e880ee81ef1d5407f85fa81df04a4076c6c901d710cc31040e780720f52001c4e5042603dc13080cf04f6000c15140e589e213cc5b384a709620e4206dc52904d20392065c41d052d01ee03d80c9877200b2043c4f907c501ee1a582be80f30dc4225403b8eca0a4c016c01d05a20b141658a72804b0f5c3b682b8801b13c41f5818f04fa0062002c005001a174c0a54005801a0014050804a801b0014006802d004a00ec03c83b30286129c18f849a80f3104c159403b800a00ec131814b033e038201dc00501420094131803b00d2037201dc26316ca12cc24d81a301b90096012802d89de00b403d803b000a01e4041829704de0f8402780e50225020e05283da80f700b401c800505d2062c0728079052e09bc0894079805a0014148806d014a0ba417b820a805b0f8400281d3031600740068340803b0b3c16082c9150d003600e800d004a00e45ba802d05220a5c131837b002e09c43b382570271009600280db0769003600e8005001a2ddc25384ad06f6053c0528290801b00740028025014a0ba4006820a804b00740c5829101ca0b1a00ec01d004a01e45ba82a680f300141da80a503060a82012c01d0996015c002802516ea0acc1d9855504c6095c09b81710569009600283b5076e029417680e105760e7c1ee83e2803b095c012800509de0acc0c580e50ade11641f0801d0aaa0b3c5c780e7028e01ea012c00509de0acc0c580e50ade11641f0801d059e032415780e6803b116419e400d89620d3c01d81b50529001600684150996007402b800d000a00e40128b6502960f541cb8371051a0cfc3b2402584c6009403c800d000a056c0888039074a09bc146808b07020cfc0a783710ec900160128083003a003400281df16ca052c0b384b903ce029c1d280cb02710016012801d001a0464088808701d608b40b48b81013e078c27884cb06a201cc00240eb804a021c0b4811102320074041800d06a20e94065c0eb01de032a075c3eb09e2132c1408003081e100c0f284ff02e9021e012811102320074006808701de0e94065c2e1067e0ad2043c0250aea01e400e800d010e0d4419f81c307c60eda043c455062d020e08a824480f3009400e800d097a017c0a18b75091e00b408c8111067612ac25483a502360a9c140407180560db459c402b81da1afc1988686804b00742658057004a12f40374025803a132c02b801d0056009412c81fa805b050c27784ad06e2053a015c06f003a003402f848f067606c403c4025810e00760068025003a2d940a584b303ce029c2b783a500560a3422f80c9003a077c0a5800d16ca00ac1b8813f014e079c1d2826f051e0612015c01d005a059c131802d005600745b284b3004a077c26580830196049403882a70569032e015801d001a2d9425c80eb0385020e0b881d4805b003400e8b65097212cc2b7814b014e12b40ef8025005a020c13181d1023d020e2658100805b0034015801d16ca12e40e183af0966132c13184f9012d007600e8555004a0074006802b010600b43ad81fa81070074015802504ae132c5c7806700f30dac15082b480cf05c4131401d804a0034015810f0076032c08e83ed00ce117c2b78079003a020a08ec05f00dd044e2b783090ec9032e1b8814f0966104c065410f801a043c0e18351038612ac5bb806e821f003401583af012f04a404b40778d5a0f3435b402b801a132c0158b65029612cc0f380a7074a043c03b837104de0bec3b2410f801a00ac5b281e70296029c01283a5096601dc14680cb88be15ba03bc02b00ee00345b284b9038501de089802b81961554065800d021e0edc02780e5036a00940fd800d021e0edc012802b00ee04f2087c0cb16ea043c22383d8821f032c012800d021e2ddc25384ad06d60dec0a780a7052a0a62087c0cb004a00342658143094e12b40a7837109f60dac0878b750845043e24382628197032c04584ef0196009400684cb076e043c08c8111028612ac25384ad0952053c1d284fb08be0dc408e811f8236105a08ec2a706060a02087c00d076e00941a080cb005a050c256814f014e047c00b84228197003408780cb02320444206811d083a0e9208ec00d021e032c1a881c28197043c0654077814e070c25584b5069e05ec2b8402d8076) (ReplayFast.packedGroup 6 0x240420d8908801300142238009000a154400e81df01f204440848b81012612740f180810006132c01c8011011a01d403340118522062c01c83b5164201c40088725009d002601280810006132c02b80050aa22e040ef80930212111c03a8008804b007424e8004803b009407a81e5088a2da4191803b000a009407a810903ca11140408003088e08f40b6801c8077132c02b802501ea044408c857f0076022a028c447000900ee04f8b4100e606b4002401d8476007405782250daa07045a54025800a111c01280b30102000c0028551024600ec0c583b5052200e4044809308320a94593810511de0a6c481403b804a0204044809f014e014429e82d300750146002805103bd00c61af8004804b00c4002802509ca050a018c081006200e403d8003000a154424a806880f700c40448093000a000c2a881230646020400284950011011603980c0806300941188005004a000c2a8812301022e04049803107160112012c005088e000c0408025010600142a881090246019c03d8287083e239a034c12300cf01ec26080b4801308ec28885e700d202dc1fc841b0011009600284470112020c05d80050aa2022c03380050aa2044414881e308320ed4012821309520b9c0c640bb89e202ec2298b86818313c410984bb025a2d0205fc3cd08d502ee04480a7000a027c03984f103c6132c0418111168212ec00284df0115002600488ea816f0b5c1368375063a030c24b83e506d2240a008c011129902d65ae804e808b1a0431b868f0c12011436040af91ae02ae466841b11a102962718131077902660f180f502221042048c459067215bc2768488811f029c1a1835680df0194037408d830e0fd41f9408997020012043c15b0915006e039801b003101de03b830080a3044411c8051024d020e0ef8004810306fc002407b929a23944a480bb125d01361a5830707f9007600e87b1003a013200ac015039101e606686d280eb01ec03a406f86720c641e881c880cf1654151801700dd00ee36985c10d9d005613882ee802322440b987da800b132c002805700ce13a4382400d920e0fbc1e38902800b019c006800503ca11140018010801b00345ba806703ca111400a8129015e1b2200ac00d00ce0c042bf80f502321b5c5ba8079002a05841da829d0075005603380f503ca003418086d709ea2dd403c80030996005413c851c802b01dc0c583b507f60054220407b848609244444079801a132c03384f503ca03d42bf83010232026c13e402582ba009203bc35900a101d63cf823f0f6101c648384051115006e040801a80df0fc40c6403b867e00ea026c24b0dc100e601c804d120101a64a7877d1291013e20f85bd12a10136142828911c900e6143828911b100ce44683530f89007612882490e190056027807708560872008c1d70759003603381e5088a132c00680570e09003603381e5088a00341f184cb067e1c14278804c801b0044006870500cd00360068011888a0794033400d8072011c2778039008e00cc08c8011003a053c055809105c600540018269001a2e441b68383011900360238119003a0444265800c808f0ecc3a483b8803b07941cb80810039004601c85990021007e216841f0d9900460198119022200e400f8003002201a41dc833d07f6011a034c015015608aa008c033023200e41dc80110222132c0348397001b0034151838880d300541f880ab029e15fc256818d04ee0efa008c0330072046419d83b9000a0042027c2730d9100e61038033022204641d283f1168213c400184cb0072019c0f284bb000a2d04028834103ae013c26d83ac809f013c1db830700e1019e001825a80a30b940f04039800600cc0888119074a0fc45a084f10996096c0f282f3097613740454033800603d412d402d81a2057a00ec4b7072e006e170850680130a2c484400587f60012001c0090ba6000a009c27b071900260018005853a052a001c257000a098c00184b316ca25cc07287668007000c0048263099613ec043831e8013001400180090966053c05287490772036a004c009055a00143a48009007e01ba004c00904c50046065802c8013000c0028011002600240e8801b029e02840ce8749099613e403d401b802200240e8800304060dac1cb803301b10026008801300060014004814f0142006c0ce83410e9201ea00dc003029e028404d800509960c0413e8749011500260088013095a0022009c003014a0acc01c808300d2037a008c003002201f42b7401180062d94256852f001300140a184ad097209a41dc83870682039c00e400384ae002412b82630022073c265800309d6074400981fb06d625cc00282cd00d611ec0aa83cf04ba0e9c25c84ad03ca080c11b80b302020b9c04c806701ee109c1d58075028a083c0788612802700140018011059a07440aa80f5016608ec05b860d0c1e186405f85f08023000c0028155012d000e12b8003001312cc5b282630aea001427984a709e212c40048b670721002606080b512e60022001c0050e92000c2988013000615440374003800a004c0f180511702077c00884cb003606d41dc80028037022c00981e300a2077c1b1817b0fd1004e00982c70021004e009801b00f2053c073808880f3004c00d8079006e09d4044c341019101e61a08b6501ce0322009c26300360014044801b0026))) (q (q (ReplayFast.packedGroup 6 0xbc4005814309b614c4253803300120ab402781cd004607ca005c14309de0e4c26d805f02aa015c0058015803e1b1a005c01f0d2e1b0c1428024800304a400086370286136c318841f0c5d0006178812900660174028800500d60004006806d002a1b5403786c903a2017417882870016012c1fd802f1571002e002816b005a002c17c8a51057a0a84563406f800a04a401d4015800211ec04b400180660bc4028806b000a017402f814309b602b400080d700de190410a81fd0ce2109400a406f8066001402f80ad00ba0004277839302aa094404a81530c8500560a184cd095613bc1c984db00be0554028800500ba0bc40198009002a1a4434c869d05360f6403582a715562aec107815d157d005603786430c960a1400a829b05a603140f0836e80df076c142826480a30944094807100a21884037805f06ea185426182d680a3042410b807302aa13bc02f814300a20e4c24081530c8101ce094800d0006193a038c05d05e201c40948033098601cc310805f0c2901ce004815700e601ac4c3814702b225cc095896880e7263c39c89f080e30944094814905ae0dd40ab806f8c42055402f86170dd61852036c1bb06b501860e881b880ab16345a184670a01014602a80050c85013e0048050806700cc0068143094e131c27d8061063d00ce01983e28037002400d83210c9d00ce01980d503aa263419f4033807e15541f180dd0dfe0c340198143012d0036006804e80d3085433d406780ce19245ba841f0c95019e1cc864e80cb0974027405184420142030c07d09350166019814280ab002432b861700aa086c001867280af1a94353841b0d550036002800c80ab185c10b864280472cfc22d872c801f003c01140518c7204bc305400d80120032027c0090de500860108360808b0a2c4b8810900aa0f040d78193065a11840b6805b0e6a158c17f403d898a093c136403b845e18da012c449004a163200cc52502de0adc1618b28802b1bac1428014801306fc22386c90012111c0df80ea801300140df80090076111c02b81f70df6006422d81cd008a13d402884fb170e00f402782911432097c3404051837e0014004803b00ae111c0fb86fb0032011402c86d303d60184360806900a201940334069800a111c00c83550089019e234809d04d501961e4817d0d6d01660f5817e80af111c00282530a62019201dc1bf088e076200cc23f04822012004c257088e06fc01d86d30032002434f805700da02cc35b80050512130413382d707260b2c1b9875b0e2a088a01dc1bf00da029401d4057837e00ec0df806d014a1b4c004869f0d5a006402c86b7000a0f341a284c116a2088c1be846109a602fa004c019071600240df8355007500260df80690d5a1b3c26b84c100ae1b4c2348009017e1ada004c0050da601bc2348045099213cc004806680af132402b819a80df134c26086d508ca0c6c23582d3079a14f435b4069837e1ab426080590e3a1ada033c76b0c6d016609884e3046a084a022c1c7111100660df80190077107c36740198262006403687eb037e0014052803b0da61304336864f07a618da01dc2dd022e011200cc019037e001426085db170611342c88b430f6e1b0409a869e80330edc02c84e3007604c403381c300d2084c00c826f070101b60df81d880d307bc0db406792ea03a2032c0650f26090c3f84065849a09043cf404f8512013a028c8d1048e2132027c8b1048e207a026c8e108022512022c131032e0e3c3f4403b83da04b4109403781e60382019c4a70a6d00c601b8485015100b6036812080430014379401d88a60c9a00dc9a3134a0ea200bc4c304a90056380873c8027004c127824d0be5004e31182510be9004635b82d50d1d00361b08349064900260b9844e800b00241b18004801301440088009044e0032008c081010900362658015002e003400281e31702077c27280a10222022c0088379019e0ee402580db002500460488008801b005c00480150102000c00285511702077c04980a1013608ec08481110036004400e839d0602003411c82df03c1003603a802d0019007622c81df03c615bc00e8b8880230544008889b0fca253c4aa819501c5004605581510042004420d8951032a0d72012cb430ef900460108011044a106c0b98950804322444a487db129a0704010401780120fa400ac08b002a009400b8083000a078c0a7811909ca002422c800309960bd40188a3f010d009600a808b000600142a880810012005c044809301060464019839d004900ce22c806e804b048c11d800d02be0ac424c8032802f022c00484cb09e213aa00ac08b002a022400b800503be029c012815b02221394004845903c61544265804d06ae104c032831708f214cc3a34025800a13941af40178112029c04f8015000a13940f184cb00890056045800909960cac04480830232044400b80050aa2022c0048459004a0ce40328015063100961db808e802f00142a8800903c6022404f80a70036005c0c8401d82b606e2008c8971122106c44d400980a2007400480f5023204440f28445060213d42658005002205341f88098802300240f2844501ea0444208801d00121b5c07a808103ca11142bf8093021213d400180770022114c2b74011847602bc00883290daa09240e08b4b02da08f2008c01104920892008c02d1206) (ReplayFast.packedGroup 5 0x44347800d00021b0400e86d3003e019c26280170d6e07c400d824f048218240b2802280372d4424986f0802f007436986c907ce003400f8067098a0d3405c8637007609340d2810716e607e400d40118d92007c033800d006e1a0404b83df004a09040ee8459003a1b4c26283e700222d4c2ed8107018e18dc08481cf0091004600e86d3003e019c00680370d02025c1ef802504821314304803d05b200a41e183c5008614c431b400d80aa007c03380170c12093c0dd84c50022003422e80370d02007c03380170c12093c0dd801d0da6131436482d90786006c0858621039606a40b6844f08c20f0403c40118212013a006c01d001a004400f8067002e182412781bb05a6000434f8039020a0fcc1ce4017803e019c00e8001002e01fc01281dd00ad005e36481d90d92005c2d98375001a0b4c34f80010d8200744c6868f0022028c1f986ac802f00dc34081cf001a0b4c34f801d0da6011434780630092010428f400d80aa00dc340840b0daa005c0b680010d3e1b0400e86d30d9214ac2dd85bf089a0ddc022868f0762003435b4017806e1a0402a869f00021b0400f806700ba04240d786d50d92042c31081cb004e069c347804d00b60a2c00b839503fe1ab4059805080bb00dc34080550d3e0074369801f00ce1b241f380ed0396018412782410c12008c30f805d0d1e116c14581ab00b61bd2030c01d0da61a7c00f8067098a0b6408183c30d1e006c30f81ba80bb1b5400e86d300021b04248897f0d6d015600f803b003e019c02a802503ba007402bc6d30c6e13140a04055803a18dc00f8067049a0004262807f0376013a028c68f003a1adc00882fd068d013e07e801a803b025c004801d0d9e107c364401d8cca00dc340801f00ce00740c4403780ca007e001801e80670c3c01b402f86120cea016c215001500963338025083e19a2012cb75004719b400486510432087c0338005004300845ba81bc8043187420f861a803f0024010401b840200240ed866480230044369400d88b2128a005c00b00121994217865c801700240054001801204a400086650017050c26d865f083e1972000c033000204a4304814309b6181420f860280030004005814309b60034345841f0d1100360058143094e0c540058143094e13bc1c9805f02aa003403381db00360dec31a869d0d5602c408686c68037002c00680330026019c02f8143099a13bc1c984db02aa007c00d869901ae0ac200fc42d0d49006e00d841f0d2d006e04a834500aa0d9a006c00b028612b40048003091e0c1412d400b801a000c094800d00021a3c00d8061012d0006000800b001a14c404b400b8002)) (q (ReplayFast.packedGroup 4 0x64010829b0d561a8c1998684804300dc36686bb0bae1a2a00ccae91596034c587400f8c0a17f4303855b0c01003613180170022050c2558b75000e000c02f802903a2003428a804b054e04ac14e805300460cec015802f004e2c4456684d5162d003600b8143095605dc00b8011088e00fc5ba80070006003c01880bc800f005c0198143095605dc14e800716ea017c01482a7004200bc00c4007802e001c02f800d06f60cf2006c01700be0d02003c0170066017c01484b1001a05dc14e80068067005c02f80290066126c0068179000f00bc0034033802e13bc223837100062dd40bc8035006610da01ac01709de00441b8800303e600ce0708033006900de35d83cb0d4d00be1e683c90d4500b622c85de805308c400b402795d62b941558aec801710b43174005802e2dd400b802700160834008800502f20f64014801d0cf100a620f80690c95009e013802f00b1009e02f8016801b13cc006402596ea005a011c587001900864b1800c803f197410a8678803b00b4033400d8012007c1b2801d0019007e00d801d106e10bc417401d96ea1acc20f86b080370014008401782520032008c0210022000c005821f001a002c10d867916ea108433d401180ce085c005400d801a258c00086c1002e1b54008868f003a1b4c2be86b6802f) (q (ReplayFast.packedGroup 2 0x4004801e8003005c00184ef0002011a001c003000e003400289328007000c002c03f0021000e00680050022000c0058009001a18d40bc800e8017002c001c003005a005c5ba8015085a101a007c01716ea0f62001c01709de000c03384c5000e004c014800d16ea09fc1b8828300be0e4c2aa802b001e) (ReplayFast.packedGroup 0 0x36019c0128003083e0074000867a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18270 : (runProg 6 (evenMask 217) (s18270,get4 s18270 0) p18270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h94 h95 h100 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5348,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1313,Z6408,Z1313,Z1313⟩,(R u52 Z2623 52),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z5495 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1706,(R Z6866 u111 111),Z1706,Z1706⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5777 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z7327 u77 77),Z1951,Z1951⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4981⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6040 u77 77),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2210,Z3663,Z5197⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1405 28),Z6516,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u52 Z2670 52),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z483,Z5600,Z483,Z483⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6896,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u121 Z2951 121),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R Z915 u114 114),Z5812,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1990 7),Z7663,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373,(R Z5030 u114 114)⟩,⟨⟨Z1115,Z6116,Z1115,Z1115⟩,(R u36 Z2253 36),Z3738,Z5236⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5401,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1507 62),(R Z6690 u111 111),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R Z620 u15 15),Z5630,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6966,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),(R Z5841 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3446,Z5064⟩,⟨⟨Z1197,(R Z6216 u75 75),Z1197,Z1197⟩,(R (R Z2320 u46 46) u61 61),Z3823,Z5278⟩⟩,⟨⟨⟨Z290,Z5460,Z290,Z290⟩,⟨(R u28 Z1623 28),(R (R Z6749 u75 75) u80 80),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2825,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5736,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1903,(R (R Z7079 u80 80) u111 111),Z1903,Z1903⟩,(R u121 Z3058 121),Z4935⟩,⟨⟨Z1008,(R Z5964 u75 75),Z1008,Z1008⟩,Z2145,Z3531,Z5123⟩,⟨⟨(R u57 Z1254 57),(R Z6308 u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),Z3879,Z5307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5365,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1339 u94 94),(R Z6440 u111 111),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2656,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z5519,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u36 Z1726 36),(R Z6875 u111 111),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2925 u116 116) u128 128),(R (R (R Z4853 u12 12) u76 76) u114 114)⟩,⟨⟨Z864,Z5786,Z864,Z864⟩,⟨Z1962,(R Z7463 u80 80),Z1962,Z1962⟩,Z3319,Z4987⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6048,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R (R Z2237 u75 75) u111 111),Z3677,Z5201⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5387,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6612,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R u52 (R u36 Z2676 36) 52),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5610,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6909 u75 75),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2955 121),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z941,(R Z5823 u114 114),Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z7800 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386,(R Z5036 u114 114)⟩,⟨⟨(R Z1124 u94 94),Z6148,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2269,Z3762,Z5240⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z5406 u114 114),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u62 Z1515 62),(R Z6714 u75 75),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2764,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨Z653,(R Z5638 u114 114),Z653,Z653⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7011,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4892 u12 12) u76 76) u114 114)⟩,⟨⟨(R u52 Z980 52),(R Z5855 u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,(R u57 Z2095 57),Z3471,Z5069⟩,⟨⟨Z1208,(R Z6240 u77 77),Z1208,Z1208⟩,(R u63 Z2404 63),Z3837,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5473,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u1 Z1672 1),Z6814,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2836 63),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R Z782 u15 15),Z5748,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7153,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u52 (R u28 Z3091 28) 52),Z4945⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5977,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R Z2161 u46 46),Z3566,(R Z5142 u114 114)⟩,⟨⟨(R u121 Z1271 121),(R (R Z6340 u80 80) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2518 57),Z3883,(R Z5321 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 Z1385 95),Z6468,(R u95 Z1385 95),(R u95 Z1385 95)⟩,(R Z2660 u116 116),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z5575 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6886 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2939 57),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z892,Z5798,Z892,Z892⟩,⟨(R Z1971 u110 110),(R (R Z7480 u80 80) u111 111),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3331,Z5013⟩,⟨⟨Z1082,Z6060,Z1082,Z1082⟩,(R (R Z2241 u75 75) u111 111),Z3710,Z5205⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5392,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1464,Z6636,Z1464,Z1464⟩,(R u52 Z2681 52),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z491,Z5615,Z491,Z491⟩,⟨(R u36 Z1822 36),(R Z6928 u77 77),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2959 121),(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨Z952,Z5828,Z952,Z952⟩,⟨(R u36 Z2042 36),(R Z7816 u111 111),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3422,(R Z5043 u114 114)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6176 u75 75) u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2289 u100 100),Z3780,Z5245⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z5413,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u62 Z1520 62),Z6723,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2771,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z658,Z5645,Z658,Z658⟩,⟨(R u52 (R u36 Z1838 36) 52),(R (R Z7037 u75 75) u77 77),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4898 u12 12) u76 76)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z5864,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R u121 Z2119 121),Z3501,Z5084⟩,⟨⟨Z1226,(R Z6268 u77 77),Z1226,Z1226⟩,Z2459,Z3866,Z5293⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5481,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1692 65),Z6857,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2852,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5761,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z7267 u75 75),Z1924,Z1924⟩,(R u126 (R u121 Z3155 121) 126),Z4950⟩,⟨⟨Z1027,Z6008,Z1027,Z1027⟩,Z2177,Z3585,Z5174⟩,⟨⟨(R u121 Z1279 121),Z6357,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2550 121),(R (R Z4733 u12 12) u76 76),Z5338⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5377,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z1398 28),Z6502,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2664 u116 116),(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R Z466 u12 12),Z5581,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6890,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2947 57),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5803 u114 114),Z904,Z904⟩,⟨(R Z1976 u110 110),(R Z7565 u111 111),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3353,Z5019⟩,⟨⟨Z1103,Z6100,Z1103,Z1103⟩,Z2245,Z3716,Z5220⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5397 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1472 u61 61),(R Z6664 u111 111),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5621,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6951,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u121 Z2963 121),(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5833,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2070,(R Z7843 u111 111),Z2070,Z2070⟩,Z3428,Z5051⟩,⟨⟨(R u7 Z1145 7),(R Z6192 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2294 u76 76) u100 100),Z3803,Z5268⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5439,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u79 Z1591 79) 95),(R Z6733 u80 80),(R u95 (R u79 Z1591 79) 95),(R u95 (R u79 Z1591 79) 95)⟩,(R u126 Z2812 126),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),Z5715,(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨Z1893,(R Z7074 u80 80),Z1893,Z1893⟩,(R u57 Z3034 57),Z4923⟩,⟨⟨(R u52 (R u28 Z990 28) 52),(R Z5890 u77 77),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R u121 Z2126 121),Z3519,Z5118⟩,⟨⟨Z1235,(R Z6292 u77 77),Z1235,Z1235⟩,(R (R Z2475 u46 46) u64 64),Z3875,(R Z5299 u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5488 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1700 65),Z6862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5768 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R (R Z7303 u77 77) u80 80),Z1937,Z1937⟩,(R u126 Z3197 126),Z4962⟩,⟨⟨Z1046,Z6028,Z1046,Z1046⟩,(R Z2187 u110 110),Z3613,(R Z5181 u114 114)⟩,⟨⟨(R u28 Z1291 28),Z6380,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u52 Z2576 52),(R (R Z4738 u12 12) u76 76),Z5344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5349,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1322,Z6424,Z1322,Z1322⟩,Z2632,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z343 7),Z5503,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1712,Z6868,Z1712,Z1712⟩,Z2908,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5781,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,(R (R Z7392 u77 77) u111 111),Z1953,Z1953⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4983⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6041 u80 80),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2217,Z3666,Z5198⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5383,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1407 28),(R Z6524 u111 111),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u52 Z2671 52),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z484,(R Z5602 u114 114),Z484,Z484⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6897,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2952 121),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),Z5819,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1992 7),(R Z7731 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382,Z5032⟩,⟨⟨Z1118,Z6120,Z1118,Z1118⟩,Z2254,Z3739,Z5237⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5403 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1509 62),(R Z6706 u111 111),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R Z621 u15 15),(R Z5632 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u36 Z1831 36),Z6974,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4889 u12 12) u76 76) u114 114)⟩,⟨⟨Z976,Z5848,Z976,Z976⟩,Z2083,Z3458,Z5065⟩,⟨⟨Z1203,(R (R Z6224 u75 75) u111 111),Z1203,Z1203⟩,(R (R Z2342 u110 110) u111 111),Z3829,Z5281⟩⟩,⟨⟨⟨Z293,Z5466,Z293,Z293⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z6764 u77 77) u80 80),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2826,(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z774,(R Z5739 u114 114),Z774,Z774⟩,⟨Z1905,Z7148,Z1905,Z1905⟩,(R u121 Z3059 121),Z4937⟩,⟨⟨(R Z1017 u92 92),(R Z5968 u77 77),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2151,Z3534,Z5124⟩,⟨⟨(R u121 Z1265 121),(R Z6324 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),Z3880,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6448,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2657,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z5549,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1729,(R Z6878 u111 111),Z1729,Z1729⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z879,Z5789,Z879,Z879⟩,⟨Z1963,(R Z7464 u80 80),Z1963,Z1963⟩,Z3320,Z4988⟩,⟨⟨Z1076,Z6052,Z1076,Z1076⟩,(R (R Z2238 u75 75) u111 111),Z3696,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5388,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6614,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R u52 Z2677 52),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5611 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u36 Z1819 36),(R Z6910 u75 75),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2956 121),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5824 u114 114),Z943,Z943⟩,⟨(R u7 Z1997 7),Z7808,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3388,Z5038⟩,⟨⟨(R Z1126 u94 94),(R Z6160 u111 111),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2271,Z3763,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5409,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u62 Z1516 62),(R Z6715 u77 77),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2766,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z654,(R Z5639 u114 114),Z654,Z654⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7017,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),(R Z5857 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u121 Z2112 121),Z3475,Z5078⟩,⟨⟨Z1219,(R Z6244 u77 77),Z1219,Z1219⟩,(R u63 Z2407 63),Z3840,Z5287⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5474,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u1 Z1677 1),Z6821,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2837,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5750,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7155 u111 111),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z4946 u114 114)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5980,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R Z2162 u46 46),Z3570,(R Z5151 u114 114)⟩,⟨⟨(R u121 Z1274 121),(R Z6348 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2544 121),Z3884,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1391 u75 75) u92 92),Z6472,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R Z2661 u116 116),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z440,Z5577,Z440,Z440⟩,⟨(R Z1760 u100 100),Z6887,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2940 57),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z895,Z5799,Z895,Z895⟩,⟨(R Z1972 u110 110),(R (R Z7483 u80 80) u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3335,Z5014⟩,⟨⟨(R Z1098 u54 54),Z6076,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2242,Z3712,Z5206⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5393,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z6644 u111 111),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u52 (R u36 Z2682 36) 52),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5617,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u36 Z1823 36),(R Z6939 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z2960 121),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5829,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2044,Z7823,Z2044,Z2044⟩,Z3424,(R Z5044 u114 114)⟩,⟨⟨(R u7 Z1135 7),(R Z6180 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2290 u76 76) u100 100),Z3782,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5415,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 Z1580 95),Z6725,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R u126 Z2800 126),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z663,Z5647,Z663,Z663⟩,⟨Z1871,(R Z7061 u77 77),Z1871,Z1871⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R u52 Z986 52),Z5866,(R u52 Z986 52),(R u52 Z986 52)⟩,(R u121 Z2121 121),Z3503,Z5094⟩,⟨⟨(R (R Z1229 u72 72) u87 87),(R Z6272 u77 77),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,Z2461,Z3868,Z5294⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5482 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u65 Z1694 65),Z6858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5762 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z7268 u75 75),Z1925,Z1925⟩,(R u126 (R u121 Z3156 121) 126),Z4953⟩,⟨⟨Z1032,Z6012,Z1032,Z1032⟩,(R Z2183 u110 110),Z3586,Z5176⟩,⟨⟨(R u121 Z1280 121),Z6360,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2551 121),(R (R Z4734 u12 12) u76 76),Z5341⟩⟩⟩,⟨⟨⟨⟨Z35,Z5378,Z35,Z35⟩,⟨(R u28 Z1399 28),Z6504,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u52 Z2667 52),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨Z472,Z5584,Z472,Z472⟩,⟨(R u36 Z1773 36),Z6893,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5804 u114 114),Z907,Z907⟩,⟨(R u7 Z1981 7),Z7606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3355,Z5025⟩,⟨⟨Z1105,(R Z6108 u77 77),Z1105,Z1105⟩,(R u36 Z2247 36),Z3733,Z5222⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5398,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 Z1484 95),Z6672,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2719,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R Z519 u15 15),Z5625,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u36 Z1827 36),Z6952,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2964 121),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z970,(R Z5838 u114 114),Z970,Z970⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7847 u111 111),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3441,Z5052⟩,⟨⟨(R u7 Z1148 7),(R Z6204 u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2306,Z3805,(R Z5271 u114 114)⟩⟩,⟨⟨⟨Z247,Z5455,Z247,Z247⟩,⟨(R (R u95 (R Z1601 u87 87) 95) u127 127),Z6742,(R (R u95 (R Z1601 u87 87) 95) u127 127),(R (R u95 (R Z1601 u87 87) 95) u127 127)⟩,(R u126 Z2813 126),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),Z5718,(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1895,(R Z7075 u80 80),Z1895,Z1895⟩,(R u121 Z3046 121),Z4924⟩,⟨⟨Z997,Z5956,Z997,Z997⟩,(R u121 Z2128 121),Z3522,Z5119⟩,⟨⟨(R u57 Z1239 57),(R Z6296 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2477 u46 46) u64 64),Z3876,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5490,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1701 65),Z6863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2878,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5772,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z7304 u77 77) u80 80) u111 111),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z4963⟩,⟨⟨Z1047,Z6030,Z1047,Z1047⟩,(R Z2188 u110 110),Z3620,Z5185⟩,⟨⟨(R u28 Z1300 28),(R Z6392 u111 111),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R Z2585 u54 54),(R (R Z4740 u12 12) u76 76),Z5345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5350,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6428,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2651,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),Z5504,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u36 Z1723 36),Z6869,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2914,(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5783,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z7415 u80 80),Z1954,Z1954⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4984⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6044 u80 80),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2223,Z3671,Z5199⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5384 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1409 28),Z6532,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u52 (R u36 Z2672 36) 52),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z485,Z5604,Z485,Z485⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6898 u111 111),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2953 121),(R (R (R Z4870 u12 12) u76 76) u114 114)⟩,⟨⟨Z938,Z5820,Z938,Z938⟩,⟨(R u7 Z1993 7),Z7798,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384,Z5033⟩,⟨⟨Z1121,Z6124,Z1121,Z1121⟩,(R u36 Z2256 36),Z3756,Z5238⟩⟩,⟨⟨⟨Z141,(R Z5404 u114 114),Z141,Z141⟩,⟨(R u62 Z1510 62),(R Z6708 u111 111),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z623 u15 15),Z5634,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6977,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4890 u12 12) u76 76) u114 114)⟩,⟨⟨(R u28 Z978 28),Z5850,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u57 Z2086 57),Z3469,Z5066⟩,⟨⟨Z1205,(R Z6232 u75 75),Z1205,Z1205⟩,(R (R (R Z2344 u77 77) u110 110) u111 111),Z3830,Z5283⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5469,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1659,(R Z6780 u80 80),Z1659,Z1659⟩,(R u63 Z2827 63),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5741 u114 114),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1914,(R Z7149 u111 111),Z1914,Z1914⟩,(R u121 Z3060 121),Z4939⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5972 u80 80),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R Z2157 u46 46),Z3545,Z5138⟩,⟨⟨(R u121 Z1268 121),(R Z6328 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2509 57),Z3881,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5367 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z6452,Z1341,Z1341⟩,Z2658,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R u1 Z404 1),Z5557,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1743,(R Z6884 u75 75),Z1743,Z1743⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5790 u114 114),Z882,Z882⟩,⟨Z1966,(R (R Z7465 u80 80) u111 111),Z1966,Z1966⟩,Z3322,Z4989⟩,⟨⟨Z1077,Z6056,Z1077,Z1077⟩,(R Z2239 u75 75),Z3707,Z5203⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6628,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R u52 (R u36 Z2678 36) 52),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5612,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u36 Z1820 36),(R Z6911 u75 75),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u121 Z2957 121),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z945,(R Z5825 u114 114),Z945,Z945⟩,⟨Z2030,(R Z7809 u111 111),Z2030,Z2030⟩,Z3413,Z5039⟩,⟨⟨(R Z1127 u94 94),Z6168,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2274,Z3776,Z5242⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5410,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u62 Z1518 62),(R Z6716 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2767,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z655,(R Z5641 u114 114),Z655,Z655⟩,⟨(R u36 Z1836 36),(R Z7028 u111 111),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3018,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨Z982,(R Z5858 u114 114),Z982,Z982⟩,(R u121 Z2115 121),Z3488,Z5080⟩,⟨⟨Z1221,(R Z6248 u77 77),Z1221,Z1221⟩,(R u63 Z2413 63),Z3854,Z5288⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5477,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u1 Z1678 1),Z6822,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u63 Z2839 63),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),Z5754,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1922 u69 69),(R Z7164 u111 111),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z3120 u92 92) u128 128),Z4948⟩,⟨⟨Z1023,Z5984,Z1023,Z1023⟩,Z2166,Z3581,Z5165⟩,⟨⟨(R u121 Z1276 121),Z6352,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2547 121),Z3885,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1395 28),(R Z6484 u111 111),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2662 u116 116),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨Z459,Z5578,Z459,Z459⟩,⟨(R (R Z1761 u100 100) u114 114),Z6888,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2941 57),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z901,Z5800,Z901,Z901⟩,⟨(R Z1974 u110 110),(R (R Z7487 u80 80) u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3341,(R Z5015 u114 114)⟩,⟨⟨(R Z1101 u54 54),Z6080,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2243,Z3713,Z5215⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6652,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u52 (R u36 Z2683 36) 52),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5618,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6942 u80 80),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u121 Z2961 121),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5830,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u36 Z2047 36),(R Z7824 u111 111),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3425,(R Z5045 u114 114)⟩,⟨⟨(R u7 Z1139 7),(R Z6184 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2292 u76 76) u100 100),Z3783,(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5433,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u79 Z1582 79) 95),Z6726,(R u95 (R u79 Z1582 79) 95),(R u95 (R u79 Z1582 79) 95)⟩,(R u126 Z2806 126),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z664,Z5648,Z664,Z664⟩,⟨Z1879,(R Z7064 u77 77),Z1879,Z1879⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5869,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2123 121),Z3505,Z5108⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R Z6276 u77 77),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,Z2463,Z3873,Z5295⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5484,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),Z6859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2873 u87 87) u127 127),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5764,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z7278 u75 75),Z1928,Z1928⟩,(R u126 (R u121 Z3157 121) 126),Z4955⟩,⟨⟨Z1038,Z6016,Z1038,Z1038⟩,(R Z2185 u110 110),Z3589,(R Z5178 u114 114)⟩,⟨⟨Z1288,Z6372,Z1288,Z1288⟩,(R Z2556 u114 114),(R (R Z4735 u12 12) u76 76),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5379,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1401 28),Z6508,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u52 Z2668 52),(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z473,Z5598,Z473,Z473⟩,⟨Z1791,Z6894,Z1791,Z1791⟩,(R u121 Z2949 121),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),(R Z5805 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1984 7),Z7608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3357,Z5027⟩,⟨⟨Z1108,(R Z6110 u80 80),Z1108,Z1108⟩,Z2248,Z3735,Z5225⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5399,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6680 u111 111),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,Z2735,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z606,(R Z5626 u114 114),Z606,Z606⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6963,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2965,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R Z5839 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3443,Z5054⟩,⟨⟨Z1182,(R Z6208 u75 75),Z1182,Z1182⟩,Z2310,Z3806,Z5275⟩⟩,⟨⟨⟨Z267,Z5456,Z267,Z267⟩,⟨Z1606,(R Z6745 u111 111),Z1606,Z1606⟩,(R u126 Z2818 126),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R Z5719 u114 114),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1897,(R Z7077 u80 80),Z1897,Z1897⟩,(R u121 Z3047 121),Z4928⟩,⟨⟨Z999,Z5957,Z999,Z999⟩,Z2131,Z3527,Z5120⟩,⟨⟨(R u57 Z1242 57),(R Z6300 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2480 u46 46) u64 64),Z3877,Z5303⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5492,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),Z6864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2885 52),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5775 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7324 u77 77),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u63 Z3228 63),Z4966⟩,⟨⟨Z1054,Z6032,Z1054,Z1054⟩,Z2189,Z3644,Z5187⟩,⟨⟨(R u28 Z1302 28),Z6400,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2613,(R (R Z4742 u12 12) u76 76),(R Z5346 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5363,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6432,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2655,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z5511,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u36 Z1724 36),Z6874,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2920,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5784,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z7418 u80 80),Z1957,Z1957⟩,Z3318,(R Z4985 u114 114)⟩,⟨⟨(R Z1074 u69 69),Z6045,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2236 u111 111),Z3675,Z5200⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5386,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1412 28),Z6604,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u52 (R u36 Z2674 36) 52),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z486,Z5609,Z486,Z486⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6900,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u121 Z2954 121),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z940,Z5821,Z940,Z940⟩,⟨(R u7 Z1995 7),Z7799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3385,Z5034⟩,⟨⟨(R Z1123 u94 94),Z6138,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u36 Z2259 36),Z3759,Z5239⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5405 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u62 Z1513 62),Z6713,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2761,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z652,Z5636,Z652,Z652⟩,⟨(R u36 Z1833 36),Z7009,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4891 u12 12) u76 76) u114 114)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R Z5854 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R u57 Z2089 57),Z3470,Z5068⟩,⟨⟨Z1207,(R (R Z6236 u77 77) u80 80),Z1207,Z1207⟩,Z2402,Z3833,Z5285⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5471,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z1666 1),Z6793,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2830 63),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5745,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7152,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3071,Z4942⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5976,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R Z2159 u46 46),Z3550,Z5140⟩,⟨⟨(R u121 Z1270 121),(R Z6332 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),Z3882,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5369,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1349 28),Z6464,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2659,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z5562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1756,(R Z6885 u77 77),Z1756,Z1756⟩,(R u57 Z2936 57),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z885,Z5794,Z885,Z885⟩,⟨Z1969,(R Z7469 u80 80),Z1969,Z1969⟩,Z3326,Z5010⟩,⟨⟨Z1079,Z6057,Z1079,Z1079⟩,(R (R Z2240 u75 75) u111 111),Z3708,Z5204⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5391 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1455,Z6632,Z1455,Z1455⟩,(R u52 (R u36 Z2680 36) 52),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z490 u76 76),Z5613,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6912 u75 75),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u121 Z2958 121),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z947,(R Z5826 u114 114),Z947,Z947⟩,⟨(R u36 Z2041 36),(R Z7812 u111 111),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3415,Z5040⟩,⟨⟨(R Z1128 u94 94),(R (R Z6172 u75 75) u77 77),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2280,Z3778,Z5243⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5412,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u62 Z1519 62),Z6718,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2770,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z657,Z5644,Z657,Z657⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7031 u111 111),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),(R Z5860 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2117 121),Z3500,Z5081⟩,⟨⟨Z1223,(R Z6252 u77 77),Z1223,Z1223⟩,Z2454,Z3861,Z5290⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5479,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u65 Z1689 65),Z6856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2840 63),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z811,Z5759,Z811,Z811⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7266 u75 75),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z4949⟩,⟨⟨Z1025,Z5988,Z1025,Z1025⟩,Z2171,Z3583,Z5170⟩,⟨⟨(R u121 Z1277 121),Z6356,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2548 121),Z4201,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5376 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1396 28),Z6492,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2663 u116 116),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),Z5579,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6889,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2945 57),(R (R (R Z4862 u12 12) u76 76) u114 114)⟩,⟨⟨Z902,(R Z5802 u114 114),Z902,Z902⟩,⟨(R Z1975 u110 110),(R Z7558 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3351,Z5018⟩,⟨⟨(R Z1102 u54 54),(R Z6092 u111 111),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u36 Z2244 36),Z3715,Z5218⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5395,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6661 u111 111),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u52 (R u36 Z2685 36) 52),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5619 u114 114),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u36 Z1825 36),(R (R Z6943 u80 80) u111 111),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2962 121),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5832,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2054,(R Z7827 u111 111),Z2054,Z2054⟩,Z3427,Z5047⟩,⟨⟨(R u7 Z1141 7),(R Z6188 u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2293 u76 76) u100 100),Z3801,Z5264⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5437 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u79 Z1585 79) 95),(R Z6732 u77 77),(R u95 (R u79 Z1585 79) 95),(R u95 (R u79 Z1585 79) 95)⟩,(R u126 Z2807 126),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z678 u46 46),Z5650,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1885,(R (R Z7065 u77 77) u111 111),Z1885,Z1885⟩,(R u57 Z3032 57),Z4913⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R Z5886 u75 75),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R u121 Z2125 121),Z3517,Z5117⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z6284 u77 77) u111 111),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2472,Z3874,Z5296⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5486,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1698 65),(R Z6860 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5766,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z7283 u75 75),Z1931,Z1931⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z4960 u114 114)⟩,⟨⟨Z1044,(R Z6020 u111 111),Z1044,Z1044⟩,Z2186,Z3596,(R Z5180 u114 114)⟩,⟨⟨(R u28 Z1289 28),Z6376,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u52 Z2563 52),(R (R Z4736 u12 12) u76 76),Z5343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1403 28),Z6512,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u52 (R u36 Z2669 36) 52),(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z476,Z5599,Z476,Z476⟩,⟨Z1805,Z6895,Z1805,Z1805⟩,(R u121 Z2950 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z5809,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1986 7),Z7623,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372,Z5029⟩,⟨⟨Z1114,(R Z6112 u80 80),Z1114,Z1114⟩,(R u36 Z2250 36),Z3737,Z5233⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5400,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1504 62),Z6688,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z609,Z5628,Z609,Z609⟩,⟨(R u36 Z1829 36),Z6964,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5840 u114 114),Z973,Z973⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3445,Z5060⟩,⟨⟨Z1187,(R Z6212 u75 75),Z1187,Z1187⟩,(R (R Z2316 u46 46) u61 61),Z3808,Z5277⟩⟩,⟨⟨⟨Z268,Z5457,Z268,Z268⟩,⟨(R u28 Z1617 28),(R (R Z6748 u75 75) u77 77),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R Z2821 u114 114),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5725,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1902,(R Z7078 u80 80),Z1902,Z1902⟩,(R u121 Z3048 121),Z4929⟩,⟨⟨Z1002,Z5958,Z1002,Z1002⟩,Z2136,Z3528,(R Z5121 u114 114)⟩,⟨⟨(R u57 Z1248 57),(R Z6304 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3878,Z5305⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5494 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1704 65),Z6865,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2897 52),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5776 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7326 u77 77),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4971⟩,⟨⟨Z1058,(R Z6036 u75 75),Z1058,Z1058⟩,Z2207,Z3661,Z5190⟩,⟨⟨Z1305,Z6404,Z1305,Z1305⟩,(R u52 Z2620 52),(R (R Z4743 u12 12) u76 76),Z5347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18270 ok18270)
