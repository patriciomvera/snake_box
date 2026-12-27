import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s16094 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864791190053584950) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030833297) (lf 1044942872669454404) (lf 132503030833297) (lf 132503030833297)) (lf 1826911) (lf 3391851)) (node (node (lf 1695879) (lf 9150639008433912496192) (lf 1695879) (lf 1695879)) (lf 4362575917) (lf 66528037642343) (lf 136348502523994)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 7046995977) (lf 132507124957360) (lf 7896161319033439420456)) (node (node (lf 128104447385737) (lf 693631310173995020) (lf 128104447385737) (lf 128104447385737)) (lf 12544308434414017740820) (lf 3244303) (lf 9150666019036560490540))) (node (node (node (lf 2483101701) (lf 8634031089679745056822) (lf 2483101701) (lf 2483101701)) (lf 1466515) (lf 123709890961569) (lf 3424633)) (node (node (lf 12013723795) (lf 9150639015030982262860) (lf 12013723795) (lf 12013723795)) (lf 12953567408) (lf 136905372803241) (lf 6346436651858344083484)) (node (node (lf 1351717) (lf 882780298318872584) (lf 1351717) (lf 1351717)) (lf 1053955576127045770) (lf 2023651) (lf 7822230229749414133804)) (node (node (lf 26941055131685) (lf 82468740972564) (lf 26941055131685) (lf 26941055131685)) (lf 122610110881943) (lf 3178801) (lf 864790090541957172))) (node (node (node (lf 756683911430455428) (lf 12214632502) (lf 756683911430455428) (lf 756683911430455428)) (lf 1107986125593821334) (lf 13134604255219358924836) (lf 810740300963545128)) (node (node (lf 188425) (lf 1053959967663145046) (lf 188425) (lf 188425)) (lf 6778691653) (lf 1062978719843958954) (lf 7084369465202851627036)) (node (node (lf 56628540153895) (lf 7969714090555602108424) (lf 56628540153895) (lf 56628540153895)) (lf 5436465223) (lf 8121147479) (lf 7527136367765052981292)) (node (node (lf 3288719403) (lf 8560145016600784257046) (lf 3288719403) (lf 3288719403)) (lf 6510288983) (lf 3457357) (lf 954862083089530932))) (node (node (node (lf 112711552966797) (lf 8634031095177303195712) (lf 112711552966797) (lf 112711552966797)) (lf 434217) (lf 131407143526599) (lf 12080734260)) (node (node (lf 88521223397517) (lf 16107044954) (lf 88521223397517) (lf 88521223397517)) (lf 1035945575395639430) (lf 1080995317913796814) (lf 774711500924616744)) (node (node (lf 57727649128487) (lf 8560081958509419560968) (lf 57727649128487) (lf 57727649128487)) (lf 7584096337) (lf 1121531563521933528) (lf 9150539918246993887276)) (node (node (lf 16040452267) (lf 6494001601647080685604) (lf 16040452267) (lf 16040452267)) (lf 136904298930389) (lf 3473755) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 9150449851752004452406) (lf 1335429) (lf 1335429)) (node (lf 7084346957107568115856) (lf 8560289168072744091736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 123710025162959) (lf 3309935)) (node (node (lf 5435957257) (lf 136352327729216) (lf 5435957257) (lf 5435957257)) (lf 4094009373) (lf 66528037642341) (lf 131950455947364)) (node (node (lf 123158188531856) (lf 136355146301546) (lf 123158188531856) (lf 123158188531856)) (lf 12101532535097922191368) (lf 974947) (lf 963862685274521640)) (node (node (lf 1044928033423917192) (lf 765688905285664780) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1098999269854716114) (lf 3244315) (lf 7527091336166825705524))) (node (node (node (lf 13221601413) (lf 963870381855916086) (lf 13221601413) (lf 13221601413)) (lf 93091568025196665124454420) (lf 6913040483) (lf 3219847)) (node (node (lf 3557007381) (lf 117661971955796) (lf 3557007381) (lf 3557007381)) (lf 5033746499) (lf 1117024664621465768) (lf 8855211860285916020764)) (node (node (lf 55528894341157) (lf 999873890375335944) (lf 55528894341157) (lf 55528894341157)) (lf 44535388872717) (lf 1859763) (lf 8855247897879028072492)) (node (node (lf 33538393350181) (lf 909834881834975252) (lf 33538393350181) (lf 33538393350181)) (lf 122609976533143) (lf 3424565) (lf 8855301945472603127860))) (node (node (node (lf 221195) (lf 128655075131446) (lf 221195) (lf 221195)) (lf 3691421737) (lf 57731273252903) (lf 11275427880)) (node (node (lf 729109) (lf 123159664394326) (lf 729109) (lf 729109)) (lf 116561924366530) (lf 15906726061) (lf 8486322014807327686684)) (node (node (lf 88859811120685952352403462) (lf 738665111048454152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449731147) (lf 16712130791) (lf 8633941012189639344172)) (node (node (lf 3154468903) (lf 7969876227838769135638) (lf 3154468903) (lf 3154468903)) (lf 6510288981) (lf 3391829) (lf 9150539922645040398388))) (node (node (node (lf 7527046286980976582794) (lf 963875879414054976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8120705065) (lf 135805726941351) (lf 100064618643510)) (node (node (lf 120957017759884) (lf 128657893703776) (lf 120957017759884) (lf 120957017759884)) (lf 5973270597) (lf 1076488969238724782) (lf 9150395800859894513704)) (node (node (lf 3288670245) (lf 7969876220142187741192) (lf 3288670245) (lf 3288670245)) (lf 6107619411) (lf 1007677) (lf 117659287601196)) (node (node (lf 1450033) (lf 891802891542118436) (lf 1450033) (lf 1450033)) (lf 136354476007638) (lf 3342687) (lf 12080414772)))) (node (node (node (node (lf 1597575) (lf 918834386253217846) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 14967029966) (lf 3457393)) (node (node (lf 9731940489) (lf 117661435084876) (lf 9731940489) (lf 9731940489)) (lf 12819292335) (lf 66527500738601) (lf 1053968765970890854)) (node (node (lf 2886000675) (lf 134705744510996) (lf 2886000675) (lf 2886000675)) (lf 99739700883462732043010058) (lf 811091) (lf 1116985074618499112)) (node (node (lf 10994466657705893576714) (lf 891789696731086860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 48934106488855) (lf 3211559) (lf 819754094939258932))) (node (node (node (lf 1122439) (lf 1053942375477100598) (lf 1122439) (lf 1122439)) (lf 4228309031) (lf 15504007363) (lf 3441021)) (node (node (lf 5838921751) (lf 9150593983432754987092) (lf 5838921751) (lf 5838921751)) (lf 14161600707) (lf 13355992209000575549514) (lf 7527082315773431414812)) (node (node (lf 95119098552453) (lf 6124994647185017716744) (lf 95119098552453) (lf 95119098552453)) (lf 130305886822541) (lf 958565) (lf 7527091331768779194412)) (node (node (lf 130304007577771) (lf 108857020432404) (lf 130304007577771) (lf 130304007577771)) (lf 9076770979996205891734) (lf 3408193) (lf 7896125296833490157620))) (node (node (node (lf 1269899) (lf 7896125303430559924288) (lf 1269899) (lf 1269899)) (lf 532535) (lf 131407277777123) (lf 819754097288069172)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 116561924366468) (lf 1080994218401956012) (lf 112160655638556)) (node (node (lf 8486285992611741450374) (lf 6494001586253917896712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966972619) (lf 16577781943) (lf 918828888023990316)) (node (node (lf 7449468967) (lf 8191246163922941165590) (lf 7449468967) (lf 7449468967)) (lf 8120901717) (lf 3539285) (lf 8634040095779488186420))) (node (node (node (lf 647215) (lf 1053947873035239488) (lf 647215) (lf 647215)) (lf 12819259547) (lf 8781695141208057757862) (lf 1116992772206690358)) (node (node (lf 6375612447) (lf 1117019159478976612) (lf 6375612447) (lf 6375612447)) (lf 7047094343) (lf 62129856716849) (lf 819747497869492264)) (node (node (lf 7046832169) (lf 8191246156226359771144) (lf 7046832169) (lf 7046832169)) (lf 14430134419) (lf 16376496348) (lf 1116987273641672748)) (node (node (lf 91882494582086001678942224) (lf 8560081975002093977638) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12765696389844703002650) (lf 3514795) (lf 9150639001836842729524)))) (node (node (node (node (lf 1335443) (lf 9150503894947532996662) (lf 1335443) (lf 1335443)) (lf 1499315) (lf 1585320401457315872) (lf 3506547)) (node (node (lf 11879456905) (lf 13690945612) (lf 11879456905) (lf 11879456905)) (lf 4362575921) (lf 8121032745) (lf 1117024658043895920)) (node (node (lf 12013854883) (lf 630578715964833800) (lf 12013854883) (lf 12013854883)) (lf 129206375243971) (lf 2023669) (lf 136350717116456)) (node (node (lf 11745452195) (lf 999876089398591500) (lf 11745452195) (lf 11745452195)) (lf 122610110882003) (lf 3195179) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 135802505322647) (lf 55531981545509) (lf 3383707)) (node (node (lf 117659959222406) (lf 9150639019429028773972) (lf 117659959222406) (lf 117659959222406)) (lf 8338874188302428700867) (lf 131407411962027) (lf 810733701544968220)) (node (node (lf 810740302977712260) (lf 7969669054559328321544) (lf 810740302977712260) (lf 810740302977712260)) (lf 8707854107422429315212) (lf 2007253) (lf 8486322023603420708908)) (node (node (lf 1062946280693907620) (lf 1044953867785797652) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348821) (lf 3408201) (lf 8855355988668131672116))) (node (node (node (lf 42334217805837) (lf 112163071557696) (lf 42334217805837) (lf 42334217805837)) (lf 991287) (lf 131407277777095) (lf 98965107015732)) (node (node (lf 1286173) (lf 1080990361923141722) (lf 1286173) (lf 1286173)) (lf 127008023044291) (lf 13503516619794991923246) (lf 10469720092)) (node (node (lf 26940786663461) (lf 7969741112153366380552) (lf 26940786663461) (lf 26940786663461)) (lf 16040845519) (lf 13872496543863466164312) (lf 7896161321232462676012)) (node (node (lf 12819243183) (lf 8191327228716233981974) (lf 12819243183) (lf 12819243183)) (lf 991321) (lf 3490135) (lf 1053941275965472820))) (node (node (node (lf 1433745) (lf 1053947873035321408) (lf 1433745) (lf 1433745)) (lf 12752076954) (lf 1908841) (lf 1117004866834595916)) (node (node (lf 6509830173) (lf 16107044964) (lf 6509830173) (lf 6509830173)) (lf 5973352517) (lf 132507057856689) (lf 864783494143279144)) (node (node (lf 97318121824393) (lf 999873890375827464) (lf 97318121824393) (lf 97318121824393)) (lf 48933972254741) (lf 3482023) (lf 11543543852)) (node (node (lf 132504104607919) (lf 891820483728162884) (lf 132504104607919) (lf 132504104607919)) (lf 15101304989) (lf 3457381) (lf 136351522422836))))) (node (node (node (node (node (lf 1106053) (lf 864791190724673590) (lf 1106053) (lf 1106053)) (node (lf 106114751733905) (lf 972886377069412422) (lf 106114751733905) (lf 106114751733905)) (lf 53332690034775) (lf 3441003)) (node (node (lf 1695919) (lf 128655746220096) (lf 1695919) (lf 1695919)) (lf 4362575901) (lf 7584161895) (lf 1106010)) (node (node (lf 123708011454609) (lf 136354877866086) (lf 123708011454609) (lf 123708011454609)) (lf 5973352457) (lf 132506990739632) (lf 954855486019764264)) (node (node (lf 128104984289417) (lf 720652908340871180) (lf 128104984289417) (lf 128104984289417)) (lf 12544308436063486509076) (lf 3260687) (lf 131952938975276))) (node (node (node (lf 9463472261) (lf 8855392018564662329398) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 123709958095064) (lf 3449251)) (node (node (lf 14161207443) (lf 128656551526476) (lf 14161207443) (lf 14161207443)) (lf 12953567392) (lf 136355549880550) (lf 6641584557038233780252)) (node (node (lf 29140078370853) (lf 891787497707831304) (lf 29140078370853) (lf 29140078370853)) (lf 44535388921925) (lf 2023635) (lf 7896017206044386557996)) (node (node (lf 33538393350187) (lf 972859988789870612) (lf 33538393350187) (lf 33538393350187)) (lf 119311441649815) (lf 3211569) (lf 864790091213045812))) (node (node (node (lf 92368171745412) (lf 126456051843126) (lf 92368171745412) (lf 92368171745412)) (lf 1107989974220062870) (lf 1892455) (lf 819747500218302504)) (node (node (lf 729111) (lf 1080981565830021206) (lf 729111) (lf 729111)) (lf 55531042086981) (lf 1071985919098699946) (lf 7822239228152575868956)) (node (node (lf 88858040197222780681601030) (lf 6125057697579801018376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449747535) (lf 8121147447) (lf 7822284272944942678060)) (node (node (lf 3288719399) (lf 7305793441184017317910) (lf 3288719399) (lf 3288719399)) (lf 6510288983) (lf 3490125) (lf 954862083760619572))) (node (node (node (lf 6346382602072256233604) (lf 8855392024062220468288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8120606761) (lf 131407143526567) (lf 918834388602028086)) (node (node (lf 120957017759898) (lf 16643981402) (lf 120957017759898) (lf 120957017759898)) (lf 1035945575865442438) (lf 1080995317913796782) (lf 94569274638376)) (node (node (lf 2751782921) (lf 8560145008904202862600) (lf 2751782921) (lf 2751782921)) (lf 101553901350691461298487312) (lf 136905574121688) (lf 116559775957036)) (node (node (lf 12819226791) (lf 747687703466000420) (lf 12819226791) (lf 12819226791)) (lf 1117015867454570708) (lf 3490139) (lf 1035926877187637300)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 8855234388183685070992) (lf 15034212566) (lf 3375473)) (node (node (lf 3288604689) (lf 9150539935839179931724) (lf 3288604689) (lf 3288604689)) (lf 1564735) (lf 7584161893) (lf 136348502524004)) (node (node (lf 1335331) (lf 136355548954736) (lf 1335331) (lf 1335331)) (lf 12101532535098593280008) (lf 974931) (lf 1053934678895706152)) (node (node (lf 1044931881915957384) (lf 792710503452540940) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1098997070630109380) (lf 3277083) (lf 7822239241346715402292))) (node (node (node (lf 13221798021) (lf 8855401025763917086774) (lf 13221798021) (lf 13221798021)) (lf 134152566751396) (lf 7181475939) (lf 3375485)) (node (node (lf 5704491029) (lf 1053958868151517268) (lf 5704491029) (lf 5704491029)) (lf 13356277955) (lf 136355549880488) (lf 94568469331996)) (node (node (lf 95119098552483) (lf 1044909887320129544) (lf 95119098552483) (lf 95119098552483)) (lf 1495239061920104516) (lf 1728691) (lf 9150395803058917769260)) (node (node (lf 11068316686594672508964) (lf 107757508788244) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 135804653068439) (lf 3473717) (lf 9150449850652492824628))) (node (node (node (lf 352267) (lf 9150666024534118629430) (lf 352267) (lf 352267)) (lf 450613) (lf 61029808136231) (lf 810742499986800684)) (node (node (lf 270345) (lf 14362116182) (lf 270345) (lf 270345)) (lf 954875284410613892) (lf 16175177933) (lf 9150404801462079504412)) (node (node (lf 127005338443943) (lf 7969732104954111623176) (lf 127005338443943) (lf 127005338443943)) (lf 7449731143) (lf 16712130775) (lf 8855301941074556616748)) (node (node (lf 4228243499) (lf 8560172038198548529174) (lf 4228243499) (lf 4228243499)) (lf 6510288981) (lf 3424597) (lf 116560312827956))) (node (node (node (lf 385035) (lf 8634040102376557953088) (lf 385035) (lf 385035)) (lf 991297) (lf 131407143297191) (lf 1035927978913873974)) (node (node (lf 2214846491) (lf 9150666047623862812768) (lf 2214846491) (lf 2214846491)) (lf 7047012421) (lf 1974385) (lf 98967321215016)) (node (node (lf 2751766537) (lf 8560172030501967134728) (lf 2751766537) (lf 2751766537)) (lf 14430150867) (lf 958525) (lf 94564711612460)) (node (node (lf 35737416605737) (lf 7969885242734605287460) (lf 35737416605737) (lf 35737416605737)) (lf 136354476007636) (lf 3408225) (lf 9150620987438333214772)))) (node (node (node (node (lf 1204363) (lf 8486421108292781178934) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 1843297) (lf 3482023)) (node (node (lf 10805715085) (lf 1053954470105006156) (lf 10805715085) (lf 10805715085)) (lf 105565935550638) (lf 7047258153) (lf 1080990363466727526)) (node (node (lf 11208532131) (lf 127551604064276) (lf 11208532131) (lf 11208532131)) (lf 99740291233317385788735498) (lf 811059) (lf 11275108392)) (node (node (lf 90068884478223274941366282) (lf 909804095509004300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232641372183) (lf 3227943) (lf 8486322028001467220020))) (node (node (node (lf 1237127) (lf 1080963973643976758) (lf 1237127) (lf 1237127)) (lf 4228309015) (lf 15504007331) (lf 3473789)) (node (node (lf 100065692762246) (lf 123159530176596) (lf 100065692762246) (lf 100065692762246)) (lf 15235342531) (lf 13355992209000575549482) (lf 7822230220953321111580)) (node (node (lf 99517145063557) (lf 7231799291609604079624) (lf 99517145063557) (lf 99517145063557)) (lf 1062970472097464516) (lf 958549) (lf 7822239236948668891180)) (node (node (lf 130304007577765) (lf 972886377069330452) (lf 130304007577765) (lf 130304007577765)) (lf 9076798002144061472918) (lf 3522881) (lf 918833286070501428))) (node (node (node (lf 1400971) (lf 918839883140268096) (lf 1400971) (lf 1400971)) (lf 8120705079) (lf 128108608643271) (lf 864790093561856052)) (node (node (lf 10404368998033136959498) (lf 1117015860944044122) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1630279) (lf 1957999) (lf 954848889621086236)) (node (node (lf 8486322024707362447494) (lf 7305658325498614562824) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 16040714443) (lf 16577650871) (lf 918828888695078956)) (node (node (lf 7449600047) (lf 972859988790345750) (lf 7449600047) (lf 7449600047)) (lf 8120967257) (lf 3359063) (lf 8855401024664405458996))) (node (node (node (lf 81605370723245044590002182) (lf 1116998268757950528) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819194011) (lf 9076843046387410583718) (lf 1116992772475125814)) (node (node (lf 4228112411) (lf 15435874404) (lf 4228112411) (lf 4228112411)) (lf 5436399625) (lf 1657386792662138960) (lf 8633895973994342301736)) (node (node (lf 7046766601) (lf 8560181037701221892104) (lf 7046766601) (lf 7046766601)) (lf 963886882651390098) (lf 3227907) (lf 11543461932)) (node (node (lf 91882494649641645491159056) (lf 7305793449980110340134) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 12765696388194831515674) (lf 3375461) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 112162400469046) (lf 1597587) (lf 1597587)) (lf 12282388643) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 11879587985) (lf 9150593979034708475980) (lf 11879587985) (lf 11879587985)) (lf 4362477601) (lf 136905372803303) (lf 1117024658312331376)) (node (node (lf 15235080355) (lf 7231754255613330292744) (lf 15235080355) (lf 15235080355)) (lf 927853687049044106) (lf 2007267) (lf 6715425585324827770924)) (node (node (lf 15771984035) (lf 1044912086343385100) (lf 15771984035) (lf 15771984035)) (lf 119311441748119) (lf 3375405) (lf 7527136372163099492404))) (node (node (node (lf 335881) (lf 1035927976699265078) (lf 335881) (lf 335881)) (lf 855784546461073558) (lf 13134604255219359170628) (lf 810733703893778460)) (node (node (lf 188437) (lf 128657088397396) (lf 188437) (lf 188437)) (lf 1613893) (lf 131407411765419) (lf 8855247889082935050268)) (node (node (lf 810742502000967812) (lf 8191029983444245594120) (lf 810742502000967812) (lf 810742502000967812)) (lf 1062970472097415308) (lf 2007221) (lf 8633895976193365557292)) (node (node (lf 1062944631225090188) (lf 7969714098252183502870) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401685) (lf 3490121) (lf 9150503893848021368884))) (node (node (node (lf 112710479126669) (lf 7896161332227578953792) (lf 112710479126669) (lf 112710479126669)) (lf 4362510377) (lf 131407277777063) (lf 1116991672695062580)) (node (node (lf 33537319477275) (lf 15435874394) (lf 33537319477275) (lf 33537319477275)) (lf 127008023109831) (lf 132507192058063) (lf 128653330300956)) (node (node (lf 2751782949) (lf 8560036922513145774088) (lf 2751782949) (lf 2751782949)) (lf 6510223437) (lf 136905775456473) (lf 954857685043019820)) (node (node (lf 16040468655) (lf 882790194729222170) (lf 16040468655) (lf 16040468655)) (lf 123709622509781) (lf 3359067) (lf 1080962874132348980))) (node (node (node (lf 1695889) (lf 1116998268758032448) (lf 1695889) (lf 1695889)) (lf 11946770586) (lf 62129454243941) (lf 1117009264881107028)) (node (node (lf 6510092321) (lf 16643981412) (lf 6510092321) (lf 6510092321)) (lf 7047094341) (lf 132507124990184) (lf 105564391079976)) (node (node (lf 128104984289447) (lf 1044909887320621064) (lf 128104984289447) (lf 128104984289447)) (lf 12544308436063486623812) (lf 3514795) (lf 9150620983040286703660)) (node (node (lf 106114751766697) (lf 7969885260326791331908) (lf 106114751766697) (lf 106114751766697)) (lf 14832804045) (lf 3506533) (lf 7527136373262611120182))))) (node (node (node (node (node (lf 1138821) (lf 8633941017687197483062) (lf 1138821) (lf 1138821)) (node (lf 132504104607913) (lf 1044943972181082182) (lf 132504104607913) (lf 132504104607913)) (lf 53332690034719) (lf 3457387)) (node (node (lf 927837190414745734) (lf 9150666030031676768320) (lf 927837190414745734) (lf 927837190414745734)) (lf 4094074925) (lf 8121032807) (lf 15033491552)) (node (node (lf 123156108116112) (lf 9150666053121420951658) (lf 123156108116112) (lf 123156108116112)) (lf 7047094281) (lf 974965) (lf 8634031081983163662376)) (node (node (lf 792726454291169416) (lf 738667307118788620) (lf 792726454291169416) (lf 792726454291169416)) (lf 119311307530437) (lf 3293455) (lf 136350985551916))) (node (node (node (lf 11074084997) (lf 9150539923744552026166) (lf 11074084997) (lf 11074084997)) (lf 4094074917) (lf 123709958095008) (lf 3506553)) (node (node (lf 14161240211) (lf 136353133035596) (lf 14161240211) (lf 14161240211)) (lf 12953452704) (lf 131957033582760) (lf 6715371533333206204444)) (node (node (lf 55528357437477) (lf 74772159561736) (lf 55528357437477) (lf 55528357437477)) (lf 44535388921869) (lf 2023603) (lf 810742496966901804)) (node (node (lf 33538124898341) (lf 1044939574134423572) (lf 33538124898341) (lf 33538124898341)) (lf 135804250415255) (lf 3244337) (lf 8486367063997741006900))) (node (node (node (lf 92368641532038) (lf 8855491097756464660534) (lf 92368641532038) (lf 92368641532038)) (lf 9076653868811560468630) (lf 61029942616135) (lf 92368037249064)) (node (node (lf 270357) (lf 14362034262) (lf 270357) (lf 270357)) (lf 117111747289283) (lf 16175177963) (lf 7896026204447548293148)) (node (node (lf 88859811084653856798556166) (lf 6493992579054663139336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5302214727) (lf 7986798679) (lf 7896071249239915102252)) (node (node (lf 4228259887) (lf 7453367393773962166294) (lf 4228259887) (lf 4228259887)) (lf 729175) (lf 3342673) (lf 8634031088580233429044))) (node (node (node (lf 7526974222789667537028) (lf 9150539929242110165056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 991285) (lf 127008828350631) (lf 963870384875814966)) (node (node (lf 990879889489084556) (lf 15033204832) (lf 990879889489084556) (lf 990879889489084556)) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 6715425583125804515368)) (node (node (lf 7046766631) (lf 7305793433487435923464) (lf 7046766631) (lf 7046766631)) (lf 5839167571) (lf 1007723) (lf 963864884297777196)) (node (node (lf 16040452263) (lf 8191102056431446442020) (lf 16040452263) (lf 16040452263)) (lf 123159866687700) (lf 3539291) (lf 1080962874132430900)))) (node (node (node (node (lf 1204359) (lf 7896125297933001785398) (lf 1204359) (lf 1204359)) (lf 8855301943827497320592) (lf 15034212558) (lf 3408241)) (node (node (lf 5436088337) (lf 116561923440716) (lf 5436088337) (lf 5436088337)) (lf 12953575607) (lf 62129454227497) (lf 136348770959460)) (node (node (lf 2617548835) (lf 134699569807372) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 1007715) (lf 1116985074618417192)) (node (node (lf 1044931881915941000) (lf 855760899175251980) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1098999269653364932) (lf 3326235) (lf 7896026217641687826484))) (node (node (node (lf 319495) (lf 9150548930943806783542) (lf 319495) (lf 319495)) (lf 16376045746) (lf 7181492323) (lf 3391869)) (node (node (lf 5704687637) (lf 1117009263874228308) (lf 5704687637) (lf 5704687637)) (lf 13624713411) (lf 1925227) (lf 6715425576528734748700)) (node (node (lf 99517145063587) (lf 5903633718300100444168) (lf 99517145063587) (lf 99517145063587)) (lf 1495237412451287052) (lf 1108019663920054450) (lf 98967589650476)) (node (node (lf 11068316686594672459788) (lf 972885277557686292) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804116066455) (lf 3522869) (lf 105565196386356))) (node (node (node (lf 614411) (lf 131953610063926) (lf 614411) (lf 614411)) (lf 8120623157) (lf 108203214782563847118798918) (lf 94567060504620)) (node (node (lf 729121) (lf 128657222615126) (lf 729121) (lf 729121)) (lf 112163408068740) (lf 16175177901) (lf 100066027552796)) (node (node (lf 127005875314855) (lf 8560027915313891016712) (lf 127005875314855) (lf 127005875314855)) (lf 7449862223) (lf 16712130743) (lf 9150449846254446313516)) (node (node (lf 7449468971) (lf 891795194960723990) (lf 7449468971) (lf 7449468971)) (lf 8120901717) (lf 3473749) (lf 963869282344288308))) (node (node (node (lf 385031) (lf 117660629778496) (lf 385031) (lf 385031)) (lf 991273) (lf 135805189808295) (lf 1053942377423388726)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (lf 4765294601) (lf 62129856913489) (lf 7084369471799921393704)) (node (node (lf 7046766629) (lf 891787498379329544) (lf 7046766629) (lf 7046766629)) (lf 14295916691) (lf 208915397509180) (lf 1053936877918961708)) (node (node (lf 62126769446957) (lf 972867685371740196) (lf 62126769446957) (lf 62126769446957)) (lf 52232909840411) (lf 3440993) (lf 126455917625396)))) (node (node (node (node (lf 1335435) (lf 8633995060882726027318) (lf 1335435) (lf 1335435)) (lf 12282405043) (lf 53332689952801) (lf 3359091)) (node (node (lf 11879456909) (lf 1080976068271882316) (lf 11879456909) (lf 11879456909)) (lf 1581121) (lf 8121098345) (lf 1117019160485757030)) (node (node (lf 11476967587) (lf 87969185267744) (lf 11476967587) (lf 11476967587)) (lf 113813212455107) (lf 679987) (lf 9150638995239772962856)) (node (node (lf 10994736874783047434250) (lf 76971182817292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 103367511432038939215151126) (lf 3309863) (lf 8633895980591412068404))) (node (node (node (lf 1368199) (lf 1116992771199811638) (lf 1368199) (lf 1368199)) (lf 3691307031) (lf 15772442819) (lf 3506557)) (node (node (lf 117657878806662) (lf 14227898452) (lf 117657878806662) (lf 117657878806662)) (lf 14161633475) (lf 13355992207350703931434) (lf 7896017197248293535772)) (node (node (lf 810742502202319010) (lf 7305586267904576503816) (lf 810742502202319010) (lf 810742502202319010)) (lf 990904631520952460) (lf 958517) (lf 7896026213243641315372)) (node (node (lf 130304007577741) (lf 1044943972181000212) (lf 130304007577741) (lf 130304007577741)) (lf 9076798001593970114710) (lf 3547567) (lf 918833286741590068))) (node (node (node (lf 1663115) (lf 918839883811356736) (lf 1663115) (lf 1663115)) (lf 450601) (lf 128108608643239) (lf 954862086109429812)) (node (node (lf 10537361555) (lf 15033172058) (lf 10537361555) (lf 10537361555)) (lf 6912925767) (lf 62129856929895) (lf 9150539909450900865052)) (node (node (lf 8486322024707295297670) (lf 7453232278088559411208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972615) (lf 2039929) (lf 9150503889449974857772)) (node (node (lf 11879702699) (lf 999881586957221910) (lf 11879702699) (lf 11879702699)) (lf 794713) (lf 3408215) (lf 9150548929844295155764))) (node (node (node (lf 1187979) (lf 12885639232) (lf 1187979) (lf 1187979)) (lf 12752142506) (lf 9076870068535266164902) (lf 12214919222)) (node (node (lf 6375596059) (lf 15704342628) (lf 6375596059) (lf 6375596059)) (lf 5973270537) (lf 1657386792662138928) (lf 9150404808059149271080)) (node (node (lf 97318121824421) (lf 8781541966586139164680) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 3318163) (lf 123156845821996)) (node (node (lf 132503030849709) (lf 8191246172719034187814) (lf 132503030849709) (lf 132503030849709)) (lf 15101305045) (lf 3391845) (lf 9150666023434607001652)))) (node (node (node (node (lf 1597603) (lf 7896161326730020814902) (lf 1597603) (lf 1597603)) (lf 12282388627) (lf 1585320401054597152) (lf 3375481)) (node (node (lf 1204243) (lf 13691027532) (lf 1204243) (lf 1204243)) (lf 11806208975238779502624) (lf 132506789404841) (lf 16644104312)) (node (node (lf 12013887651) (lf 675614712372822024) (lf 12013887651) (lf 12013887651)) (lf 1053955576194228362) (lf 2007251) (lf 7084360466799689891884)) (node (node (lf 8633859947400709554314) (lf 1071933684510261260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610110881991) (lf 3457325) (lf 7822284277342989189172))) (node (node (node (lf 756683911430455428) (lf 1080963973644058678) (lf 756683911430455428) (lf 756683911430455428)) (lf 1107989974220161190) (lf 13134604255219359170596) (lf 954848891969896476)) (node (node (lf 2214780937) (lf 131955623329876) (lf 2214780937) (lf 2214780937)) (lf 5704884293) (lf 129207851638955) (lf 9150395794262824747036)) (node (node (lf 810742502202318980) (lf 8559964864919107715080) (lf 810742502202318980) (lf 810742502202318980)) (lf 1695823) (lf 2023543) (lf 9150404810258172526636)) (node (node (lf 1062946280693858444) (lf 8191093041535610290198) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426882133) (lf 3195211) (lf 112162266251316))) (node (node (node (lf 95118293049477) (lf 954868680159297600) (lf 95118293049477) (lf 95118293049477)) (lf 532533) (lf 135805324288199) (lf 1116991672963498036)) (node (node (lf 18143888187405) (lf 1117021358502264922) (lf 18143888187405) (lf 18143888187405)) (lf 963883583311200390) (lf 131407411994831) (lf 6641602578033813061672)) (node (node (lf 3288670247) (lf 8781397851398063046664) (lf 3288670247) (lf 3288670247)) (lf 7583965261) (lf 136905708437736) (lf 954857685714108460)) (node (node (lf 11745452199) (lf 7453367399271520305184) (lf 11745452199) (lf 11745452199)) (lf 136903762043093) (lf 3391835) (lf 1116991671688183860))) (node (node (node (lf 1433739) (lf 12885721152) (lf 1433739) (lf 1433739)) (lf 104465551409306) (lf 66527500755045) (lf 1117010364392734806)) (node (node (lf 106113677893777) (lf 128658296356966) (lf 106113677893777) (lf 106113677893777)) (lf 5436383241) (lf 1085498367919587504) (lf 918826689000734760)) (node (node (lf 128104447402121) (lf 8191327221019652587528) (lf 128104447402121) (lf 128104447402121)) (lf 12544308436063486623764) (lf 3162383) (lf 9150638997438796218412)) (node (node (lf 132503030833321) (lf 8560181070686570725444) (lf 132503030833321) (lf 132503030833321)) (lf 14832803997) (lf 3359079) (lf 7822284278442500816950))))) (node (node (node (node (node (lf 1204357) (lf 8855301946572114755638) (lf 1204357) (lf 1204357)) (node (lf 132504104607889) (lf 8191327255104513048646) (lf 132504104607889) (lf 132504104607889)) (lf 105784551419033653416149022) (lf 3285391)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 4094074909) (lf 7047274537) (lf 126452897726564)) (node (node (lf 123158188531868) (lf 131957099724906) (lf 123158188531868) (lf 123158188531868)) (lf 12101532535098593296452) (lf 1007735) (lf 116559507521576)) (node (node (lf 1044931881915957412) (lf 747674506507747340) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 9003002018649834406084) (lf 3195163) (lf 7084369478396991160372))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 3557072917) (lf 123709823844512) (lf 3187075)) (node (node (lf 945853788618670227) (lf 963886874530332756) (lf 945853788618670227) (lf 945853788618670227)) (lf 5033730115) (lf 136355080093864) (lf 7822194192156302082076)) (node (node (lf 55528894308389) (lf 972852292208459784) (lf 55528894308389) (lf 55528894308389)) (lf 42336231399437) (lf 1859795) (lf 8633886968994110799916)) (node (node (lf 24741897609229) (lf 891820483057057812) (lf 24741897609229) (lf 24741897609229)) (lf 122609976631495) (lf 3309873) (lf 8633941016587685855284))) (node (node (node (lf 92368641532036) (lf 9150639002936354357302) (lf 92368641532036) (lf 92368641532036)) (lf 4362526773) (lf 61029942616103) (lf 1116985075625295912)) (node (node (lf 172041) (lf 9150593984532266614870) (lf 172041) (lf 172041)) (lf 117111747289221) (lf 15906726093) (lf 819740900799725596)) (node (node (lf 88859811120685952419553286) (lf 7305649318299359805448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6375989323) (lf 7986667575) (lf 864785692495446060)) (node (node (lf 7449485359) (lf 882787995705966614) (lf 7449485359) (lf 7449485359)) (lf 8120901719) (lf 3375445) (lf 8855392017465150701620))) (node (node (node (lf 7527046280383705464964) (lf 116561118134336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 532521) (lf 135805726941383) (lf 1008906381149601846)) (node (node (lf 120956816408716) (lf 9150639026026098540640) (lf 120956816408716) (lf 120956816408716)) (lf 5436399685) (lf 1080995317645164718) (lf 810740297943646248)) (node (node (lf 57727112241161) (lf 882780299124572168) (lf 57727112241161) (lf 57727112241161)) (lf 6107603027) (lf 1007707) (lf 9150548925446248644652)) (node (node (lf 16040583343) (lf 8560036937906308562980) (lf 16040583343) (lf 16040583343)) (lf 136354006221012) (lf 3318163) (lf 1116991671688265780)))) (node (node (node (node (lf 1335431) (lf 918834385582129206) (lf 1335431) (lf 1335431)) (lf 8855301943827497287824) (lf 123160269340878) (lf 3441009)) (node (node (lf 5436219409) (lf 963882476483821644) (lf 5436219409) (lf 5436219409)) (lf 12953575599) (lf 8121032805) (lf 1138788)) (node (node (lf 2885984291) (lf 134703328296980) (lf 2885984291) (lf 2885984291)) (lf 58829979623499) (lf 1007699) (lf 11275026472)) (node (node (lf 1400875) (lf 882782497342128140) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 3490077) (lf 819754094268170292))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 1499191) (lf 15772475619) (lf 3416479)) (node (node (lf 46732801187861) (lf 14227816532) (lf 46732801187861) (lf 46732801187861)) (lf 13624729795) (lf 61030076604459) (lf 7084360458003596869660)) (node (node (lf 99517413531813) (lf 6051207670890045292552) (lf 99517413531813) (lf 99517413531813)) (lf 1495239061920055308) (lf 991349) (lf 7084369473998944649260)) (node (node (lf 97318390292645) (lf 1044942872669356052) (lf 97318390292645) (lf 97318390292645)) (lf 8191327264458147414166) (lf 3350935) (lf 7822338320538517733428))) (node (node (node (lf 1155211) (lf 136351656640566) (lf 1155211) (lf 1155211)) (lf 4362526761) (lf 108203214755541699262988326) (lf 1116987274648551468)) (node (node (lf 729097) (lf 131955757547606) (lf 729097) (lf 729097)) (lf 116561454579844) (lf 15906480301) (lf 105563585773596)) (node (node (lf 6715398561535624495238) (lf 6272640657369000624136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13893198023) (lf 16577781975) (lf 105564659515436)) (node (node (lf 4228243495) (lf 7969885235038023893014) (lf 4228243495) (lf 4228243495)) (lf 729173) (lf 3490133) (lf 963869283015376948))) (node (node (node (lf 385055) (lf 105559827890240) (lf 385055) (lf 385055)) (lf 12819259563) (lf 9076870068535266394310) (lf 1080963975187660854)) (node (node (lf 4228128799) (lf 1080990361923141732) (lf 4228128799) (lf 4228128799)) (lf 5973352519) (lf 62129856913457) (lf 8264961092519480180776)) (node (node (lf 3288670217) (lf 7969885227341442498568) (lf 3288670217) (lf 3288670217)) (lf 14430134467) (lf 2007277) (lf 1080958476085837868)) (node (node (lf 91880723694654925561987088) (lf 792724799251415078) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12765696389844703002698) (lf 3490145) (lf 8855491096656953032756)))) (node (node (node (node (lf 1597579) (lf 8855355989767643299894) (lf 1597579) (lf 1597579)) (lf 1482931) (lf 1585320401457315920) (lf 3424627)) (node (node (lf 10805715081) (lf 1117004865827717196) (lf 10805715081) (lf 10805715081)) (lf 4362592305) (lf 7584161833) (lf 1117019160754192486)) (node (node (lf 11476983971) (lf 1103489671851704356) (lf 11476983971) (lf 11476983971)) (lf 129206509478091) (lf 111830139851395718072385586) (lf 128654135607336)) (node (node (lf 15772000427) (lf 972854491231715340) (lf 15772000427) (lf 15772000427)) (lf 103367511405016791359471638) (lf 3326247) (lf 9150404814656219037748))) (node (node (node (lf 1630343) (lf 12214550582) (lf 1630343) (lf 1630343)) (lf 105015642742935) (lf 15772442787) (lf 3539325)) (node (node (lf 963870385950048390) (lf 126458065109076) (lf 963870385950048390) (lf 963870385950048390)) (lf 15235375299) (lf 131407411962059) (lf 810733700873879580)) (node (node (lf 774711505958748292) (lf 675614716265152520) (lf 774711505958748292) (lf 774711505958748292)) (lf 1062970472097464460) (lf 2040053) (lf 819749696892747820)) (node (node (lf 792728653582860428) (lf 111056043720724) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777753) (lf 3211591) (lf 8633995059783214399540))) (node (node (node (lf 1155085) (lf 9150503900445091135552) (lf 1155085) (lf 1155085)) (lf 8120623145) (lf 135805726957799) (lf 963869285364187188)) (node (node (lf 85772310036618) (lf 819290) (lf 85772310036618) (lf 85772310036618)) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 116558702215196)) (node (node (lf 1384489) (lf 747672310303211528) (lf 1384489) (lf 1384489)) (lf 16040714439) (lf 8121032793) (lf 112161729380396)) (node (node (lf 11879702695) (lf 1044917583902015510) (lf 11879702695) (lf 11879702695)) (lf 8120967257) (lf 3424599) (lf 117659824472116))) (node (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 12752142490) (lf 9076870067985174806694) (lf 12886007872)) (node (node (lf 1318945) (lf 1117024657037197412) (lf 1318945) (lf 1318945)) (lf 7047012361) (lf 1657386792259289136) (lf 100066832859176)) (node (node (lf 128104447402149) (lf 972852292208951304) (lf 128104447402149) (lf 128104447402149)) (lf 46734814781461) (lf 3416479) (lf 1053936877919043628)) (node (node (lf 106114751783081) (lf 1044926379995037734) (lf 106114751783081) (lf 106114751783081)) (lf 15101305037) (lf 3424613) (lf 131953475846196)))) (node (node (node (node (lf 7158066364012550996100) (lf 954863182601158710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466531) (lf 123710025179297) (lf 3408249)) (node (node (lf 10403111059) (lf 9150621000632472748108) (lf 10403111059) (lf 10403111059)) (lf 106115691323553) (lf 136904835915945) (lf 16644137080)) (node (node (lf 15235113123) (lf 720650709317615624) (lf 15235113123) (lf 15235113123)) (lf 1053954476615417994) (lf 2007219) (lf 7527082324569524437036)) (node (node (lf 1417261) (lf 720658405899026452) (lf 1417261) (lf 1417261)) (lf 135804653084887) (lf 3522861) (lf 7896071253637961613364))) (node (node (node (lf 79174032212100) (lf 1116992771199893558) (lf 79174032212100) (lf 79174032212100)) (lf 1107989974220161174) (lf 13134604253569890156580) (lf 1116978478555529244)) (node (node (lf 270359) (lf 136353669906516) (lf 270359) (lf 270359)) (lf 6778626117) (lf 1071986469458690218) (lf 98966515908636)) (node (node (lf 1368103) (lf 8781325793804024987656) (lf 1368103) (lf 1368103)) (lf 5436465227) (lf 8121147495) (lf 100067101294636)) (node (node (lf 1433647) (lf 8560036930209727168534) (lf 1433647) (lf 1433647)) (lf 5973401685) (lf 3342667) (lf 7896161325630509187124))) (node (node (node (lf 112710479093893) (lf 954868680830386240) (lf 112710479093893) (lf 112710479093893)) (lf 8120705077) (lf 128108608413863) (lf 12080701492)) (node (node (lf 10478020867438799962132) (lf 15704342618) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1035941177349128326) (lf 131407411994799) (lf 6715389554328785485864)) (node (node (lf 26940786663433) (lf 792708306576998408) (lf 26940786663433) (lf 26940786663433)) (lf 62128917192781) (lf 136905708437720) (lf 8634031084182186917932)) (node (node (lf 12819226795) (lf 882793493264105504) (lf 12819226795) (lf 12819226795)) (lf 136904298930391) (lf 3440987) (lf 12080332852))) (node (node (node (lf 1695883) (lf 126456722931776) (lf 1695883) (lf 1695883)) (lf 4362575925) (lf 7047274597) (lf 14362402902)) (node (node (lf 123705863938193) (lf 9150666050922397696102) (lf 123705863938193) (lf 123705863938193)) (lf 5973254153) (lf 132507124990128) (lf 112161460944936)) (node (node (lf 128104984289445) (lf 675616911396077580) (lf 128104984289445) (lf 128104984289445)) (lf 102762974708232082422267924) (lf 3211535) (lf 128654404042796)) (node (node (lf 132504104607917) (lf 972885277557784644) (lf 132504104607917) (lf 132504104607917)) (lf 14832738461) (lf 3359083) (lf 7896071254737473241142))))))
set_option maxRecDepth 524288 in
private def p16094 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x296a55dc4c50ae10abe15782de9573148c52a46038b6a180a168c12104550b26164800b05a12ade0f683610abf122c27bc6150abe13da55ac5cf0c312ace2a58a549563085c13d4aaf812217d421d851106f52ab610b822c9557154c1da44fd840a13f225ac6150bfe12d2554c36b0711166e2fe859a954f14ec2b84aa5832e09ea551c10105452a862f58416953f172c1be4a9d840a0a92100c12f150907d60fa8200953703fc04243c7878e156254cc1ff05492a5e0cb84be952b065c13a4a93842e09d2548c4b50ab217243014a8f83f60a82546c42b09692a2e1b383f295130c7419082ad145129e61fc80e88673133c19c40478132011a233c43714f1118623084670a59299e1fd8a6685670ff42b842b185660ac42964a8786ae0b7a542c21504552a0e0028a2a8c4b08c43124a818066021253fc3fb0ae129f610c827a9487110c16f4a3d8166001c5154a0d86b2189a31cc3fb071118de1d482dc8c6b007416646338a6e15c2313c1e709cd188e2d9856c83e307040f881928c370064050822d027517662ec85168c2f170c30c4025804a28aa121c0b50aa608f211dc23b0a4a090a09ec02d0279051e01681468c2700dc51e4599805e166216bc34705ad18261ff8a42896b159425a44b38aca12ca258c56509610fbe2b383ee887f14c421f4143805a050a0c9c04b0325034e02480d2829300b40a44145805a0512188c04d062118161af832a845314d4114437f8a660dfa1c1c53307050e06299838086fb14cc1be419580960652189c04d06250fce2b383f287e3159c1f8437b8a660dea2fbc281141911062988440887714c421d443d8a6210f22f8c6230c2d175e31185d68b6b188c2fb40018c3600022bec6270af916ce2da85b28b5b16d42d6459f8b6a167a2f7c5f10bdd178e2f885e28bb317c42ec45cf8be2173a2e1c5f10b8516ee2f885ba8b1f17c42c745ff8c2618122e0c6130b8117e630985f88ae718e42b945fd8c7217fa2f4c6390bf916be2d785e88b8b16bc2e245e78bce18222b6c6370ad9186631a856c8c2b18cc2b645178c32145a2b9c6150a2d00062b980008c4b00b431246218ace188252cc3fd14b1046e2a5811a9497014c525431b80aa0c6a033c04f00cd053e01a814e863f015418f4155806a05520a8c03502a1054e01a8152833b014c0ce43898a720e2216fc03705bd02e601980b8808b00c40224065809e0192031c04f00c501a60278068816f00cc05b40b5806602d21c5c53907150e1e29c8386871b14e41c6422d8a7608b22aec5370ab9158629b8560942b014450a40d780a2035a170c03705c10b8e01b82e285bb00dc16e4a3b8a7628ea53dc0271459284e01a8a1294f310d400f4a77898e15c22cec6130b3902ce01980b294eb00945164a73801a006c16f441f883e0412172c03705c916fe2d785be94e3006c00382ce8b071c943b8825f0e8d01ce2c18072808f009c0c18046807f0214002803e8c53107c1d845b78b0e16da0a3c14700e518960e486248b7b18a42de4a4580a60754042431d80aa0c722d3c09b01090806100808486430154190457d8afa01ca09ec13d0289051e2d381468c5f00cc1d080b48c430da420183f08323012c0c8457b8af6173a2eec62f0bb9172631186208b0b161403940918c5e1722011c023012228aa303c02514891666088844b0291164e30d859283e3166430381f08c2318440f84a1f8a2e15b450f861494d3145c53485f294df28d421e46318c6215b2536c6290b31169e2d3859294d704041524393805a0e4a2c0c58100e50e4e088814485af0aa41c982d68083009402046078c52168a2d3c61b0b0115d62ba85a68b17181c2c5403d806200f22c3c6290b0d15fe03985870c5215fa534c6390c2928ce02a8a328b2b15d42ca46018c5e180209ec59500e615d42c24135826a002409e46258222050a0f7c1ef0c2301cc2d086270af915e601a81e30226053a021c0310085157e2bc8610823714e41ee855e8233046408d852c8af715ec3124a678a7215c2532c5590a5e15dc30f462d8a7618b2315c62b0ad9295e52e84168c5b0854116441b8ada106c52b862c94c7153452a4a6181f6297e20c8a5d8bd615de2bb862d0ad9296e07d841894b314dc1b583dd0711295e31785ea94ab14dc2af46178c2e145a2e5c6230b95294e29b849b0a921572528c5c70bb718e42ed45d38202109a2d4c5c70c72174a103c6230b5107e610381f90109293e2a383c301620e52526c51b1449292e0ee819c8bdb188431185ec949314cc1dd836506f5291e13b827b00a604540ef819c874f0ea41d380a6948b00c40c0804294870fdc0824a4180aa0d3c1578320845714ec1154a3f80f6041251ec2df08a7114c22e852c9477085c1154a3980fe020400f4a378a62110451ac56d0bee188c3184a3386a20c82518c4fb0a06076c1ac808486c70cfc1b14a2f812e0412516c097145700c401f4a2987ee0cea513c4cf0ae1158e29b8562876712ac25285490abd0106018818100810ebe1d98523075d28961ff85709447159c18783ef144315b42ed8a1f8c7218aa50ec61f0beb18bc2fa4a1b8ace06ac2b6859d0c2618ca28ec51d099e28661fb8570942f159c18783f2942b029406b4a13822e07740aa4a118ace100c1b483ee941f0f041ad8a0a941b07b40d545598a5e1562505c2d5060d) (q (ReplayFast.packedGroup 6 0x268c59b4b958a6618c42da848f16152186410824710c12c061968b01087d2e4e12987a2967f093441345c38b6a2ccc21e42b7858614cc30c8631167e170c2da832d034e2caa15ac2b5056d2e46250855c971f094c38d4b8d85121cb25c5c5b516552e2610c828d04ed2e1e2a88b3696ff1f245bf886481cb039411443838b9e0e0a5c2c857048e20625c1c24d0ff51e263cd82530f112e0614682a096ff091c4124b7d8aca10ac5374b7b84b21e622f6c5ed0ab12de61fd82c707192dde1b0841c9543040453c45dd8bba2a825bac00b02712006126880096e709744444b7186ca17c25b7c24b106906f60fd81bc96db17f43054b6b84a61e3a5b4c26b0f452d9e126883096cb173c2fd4b63813e035a5b0c24d100d0e062e7838096bf0edc5314b5d820a0a925adc25b048e1bda1f2c55d0ac6152c1f24b59803e0884545c3710a5929461b38a8b14a20dea5abc2c1155e187a5aac02b059d2d4e12f88608c4709fc311829c96a30b542264b4f858229225a6c3b714a9201612f880496972204123884690d7097c43542838d7e0a0c3d644b58aca12d2301c60308792d262da82c115ad1b3e143827f0d9d2d1e30f8558968b122c5854b4383fe0a825a0c24d10412cfe2b2842b096920161268804967b150c3cc4b3b84a61e62586c5650fe52b2e0478aca8233132408c42eb85ee0baa069c0f501a5169e29c8b0c8b3307642d341cd839a166216bc02f05ad0a9e19f82a6967311ec5614ad183ca2b42031c45500c50ec61ee83b0960f04045834b37843208f2571c0ad15c52cd624f8af6966711e42ae4b31857e10ea597c52908e52cb62958240829304440a44b2b85862b5a54dc3f507112476064891c91e3122c241849511e12a1e17989fc949709ec0d78a46886704340e78142862310cc00f42a7854e0c8c188445988b22a1a4f9ca9b081202d24d1c1171495149e0e78231028d083e04b804484130824266820e8a370fe44f944e382260552270c4e10106138a08cc1970371018e290851b0a4e05ec08c81d702a100a60148062924f249c06089a29653009c5154b1581322c5250fc27f0426287a369c44b0da52c9e1ff80e8964700cc59182ed05e6271a592c36706f5275608689d494bb297420e49fd93fa0bf41808a0493fb27e418289fc8597004400183f505952c8e019803112660b9c49b42eb85e20baa58ec52b0a4a0ed24fac11102790e4e0e4839285970fdc16549f3899a15c24eac159162518762b9861c85d70bac4b349d18a76289223ac4f9095511c623a852108e125e609484408ccf27443334971885210ea49dc2f305fa25f44f943af92f200dc0198031075e25f449180c712760b9c05d8934927700cc01880bb1265248e01b892305e60bf44d34923806e00c449182e7124124a6019803116390ebe1d7897901020f742078971006600c4179893b017624a24e8c3610cdd270e17989c292fb004400182ce92e300dc019803112e203044e843af875e25e401b803113aa25f41798a06875f25e44ea8a55006600dc1d7854d13ea0c0c1c849f58cca0bbc4fa4b218a9a08521d8c54b006e00cc1b583b0872300dc019803112fa24ec1c8897093ab0204559840e925b030c496497993aa25e258ec99f163a031458fc0bf12392c76019899f0062247e49680bb123d267e06580c70182267a4eac081081925e6018803313aa03044bc49f5806e00d401989d1046a27d2326c54d0ab9192e001800f099e04ea322c6450c96048c093864c963707fc09b4b199632092c12a86409633190c1308650842b00d4019821504812c5e01a8b1702de05ac4f04b17806a00c44a8816912850ee605683b8962b060c0224b13838604f2588c3a3016928e608686d383a2051235cc0270085196651c82de81a70fb4069436f86de0ade15b852c829307240a4465595362c1a31ec63d015202b4369463d8d7202ac3e1463b8caa18ec056863c8cab02ac05486548c8b2c4432281230cb12c4609481250c812c3e29f8558961b0dac2a9852c96170b04584c42b08752c1e1fc8424960b0afc247843a96070f2424582c1155d185e14486169603170c2fd461780b20cbe30a85c1065d181630b860495ff135421684b095fb032c067841c8c1f16d43074afb80fe01f402a80530a4215242d54af981562b8a32ec24b0cb92bde2a4855c95eb0f7c5594af3858610ea578c2c30a2f145c577c5cf06f52bb61878a108b57130426184c509cd03962fc85aa809f013c02880e495530fd45544aeb80aa013c19b4ae9885610f2072c3f902020392573c3cb15cb0d9c1be4ae386ca0efc1be445188a214b2570c6150bf210ea56fc5ff096515ee2bd837c953f2a7c3184ab5956a0dea56ec52f0ab2187c2fa85770a1a10f256dc1dd022e054208fc02900cd047608e811f0a592b66296811f04f510662ee85eb083105de089817702a127c61ab82e292c32b644b0816313e12b660b8815d02de256a554c3db15512b5e215843e95ab064c042805104f50c961928323131d2b4e049899493930c0c17e89c895a311ac0aa419380a6077c042410f8382043c0d08192959f020c03d8acd82a2002401e4acb89e207ca1cec39d15930d5417142af869e0aba563c1b5012a019a562c28d043209d2561c42908790ee61b283b906f92b062f485f2957f0fd42b84abd87ea0e1a52dc5dd0bd6) (ReplayFast.packedGroup 6 0xc3c5f7860517520aec433886987fa2fb2301c53110b221b443a88830f5a0fbe1b4840317de288a14ec5310212180c1f78a59042e14c43d58869053a1d5c3bf83cb0ec521a614e877287df04243d58a6110d21d5c3bf83ef0ed121a610b84eb0f560a0443488ce94c323143b98899050203ec1e1835f14b9180e10b860314b2216443a888310ce0f2e1e585fe8c072164436887511060fbe1af8369061e100c1e183ee8213042455685e190fa09743f4410987fe2f4c08485e10a621eac3c18887120e0a0430a85f9155a1fdc0948ad705762fb416088bc8b670a0419ac531035316cc30a41a3885613d40d181a90c0612ca0d6c30d03da0a04298856d0b3e06b402b86150bf22b5c15d833491c329843ef45e18bc214c43d588e1151a1cb45f78c22951b178429887ab05022ada470c1090bc21eac4708a590ec62c0c52c8763079603ec2f58b7691c314c414ec2810aee15b42d8859f0539179612e87de8bc3220c3a78531155a297c3d645b38bf22d12084c10901a20ffc5e987ab11c221f447c87791196235c14086210bc217942f1859d0b66186429a829d0fd128861428a2094c314c446f8a5f89162e9252dc0fb0786297a470c1090a6203443d58a5b11c229845f7825d184d296e3b487730e9e0f0c310840314b5238629883ff17a6302c61388cf8c2a15dc315859d0b62176c467829d81f607b414e8a931519233e4708621119d2a3654685f6984f21d44368a2194421882605c28110ea21b444383c306c2302a084c3ff021129863eb83c30a6230146018a610f591bb612e86ec896710ac2594ad995b22f3a51ac565146a2c2241ec24b107930961608b2498470d8455a4c2185822eba073c2c101cd307e2498bba983b025c0744bdb8582122c1b38bba95bf18542158ade90df1e74128878a872b2f6c1ca476b90de0a043b5481f850a04a42e1863081cf207c0734beb857e2b5c09487468e8330745f588d30e820f2443cc2c1050a2eba42ac85511a621e25c5cb8b0c6130763d383cb05821d245d74c1b8bf616ec1854c1785022172546c121147529460928c168bff0c3c1618b2514a2173406885ff151a09ea5dec36707922ef2196c32d0f81304e1618c12980f09fc6034bdd86d22f721b9cbcf04f600641b94bdd88062f743104c198bb617ca1b9c01d06e6047260bc2c3164a2d9422048298aca14cc1618b2b0bf617e42e7861506f60d9441440678012019a5fcc7d70f3230145274beb91a61e6a5d3c565174d2a4e145818f152517765ed8a1087df17741f7486981a2291c51d482990d20a043b2432b8f960f24195481f8bbe172c5924709905209243844703903e09243814be786d2100c527485d86b62ad2196cbeb10b9069e0d3832c8c1717a43054845849a2112573c0ad15cd045608a8bf886570d9c195830f0fe5234e1b3830f07920cae15e835b06f60cac2e085cc81cf0d9c1f84093913622c44698a1711cd019e07180e70126019a59bcac513462e2406a828d166e08ec2a980b48f5715945f3474d8e9a1eac140872a982b1f643938bae91670f5c45948b191a60d9c4584c1386ca166a608c21f04e9303e0288015179d303614680b50475302e31084030bb9302612c878e980f1c7c140879a980b1f7c20187d698071eb4140872c8e4f1c9c14087a698031ca414087a897ff09dc13c8053043d2ff6028805304f11d9e06a8bce84431dc43108766843f087c110801e8ddb092c13086ec90130974132824b1011042607180e7012604225fdc5670aca23725fcc1d503392fde126867497e3092c33845d78bae2fc25fac24b109d175e2b3862b0bb618c42eb840314220da4310830f01a22e24527881a97e711e457b4bf18ace18ac2ed84031422297c18780fb10b12fbe13f82850e9d2ad61ea8ab497db0dac1ee838685bb0d5c16e4beb848e207a5b4c21916d12fa614580f705392e5e1468ac50aa62e5a5f3c56711bd2f9647a82c311452f8e0948285146d2ebe2b38bae97c308642a68b6897bf0a341514bdd8bbe175c5274bdb8bae177a5ecc0d117112f5e2a18848977f2efc4384bd5833a2b123a4c27f050a1d225e9c4cb0c652f26142812917912f46142878496d32e5c13a474d84fe0a143a6433b84ca2da2163c3fb00be0b1c19d4bcf84f609dc0ef819c96772cec3d64bcd943a1562370c1290dc12f2e10c85a6979318c45e2c5b5178a10fa40cc24b10312f1e2a7852c978b0aec1c64b5396a61f1245ac535116a2e943b14bc38a6e08642a6852c967f2cfc3e54bc186d21d625dfc24710612ef61608bbb96162bbe57785fa88df11bc23b849d029d2ee61268840976f0b042cd4bb58586166a5d9c3c905820dea48bc2c1122d2ec613587ac975f0d9c2cd4aaf85862aba5c3c28d029a2e1a5a4c28502522d243184bad849a1cfa1bec5cb015a0df25d2c28517492eae1428129091e2df25d4c28517452e9e1408618974b04a45be4ba38aca0ada546c18f15192e864ea898687070e0c2fd46e3824e1b8a5cfc219158a0a342a689a304792e762a6823c8e5f09343974b9b851a2b8e10282a0956b03ec52e459b8a662ad227dc53315c61862258cac5051a2e5a0f4c42b15ae10f415d8479067613ec281805709a607a4258859b03591456114851514aa15741db847906fa2d9421e4ae38b9e2b8a5ccc1f905492e462a68b90972f))) (q (q (ReplayFast.packedGroup 6 0x3ec11687b304422e2406885670a6223443fc8a210f0908863bb80fb045a145440080d10faa03442ed836904411f563cb8bdd0fa92006523827b081623443fc8785109e268c2018129016e279411a89bc8f6703ec116877996e61fe23bbc0fb11c509164d182448eeb21cc1408770825b04b4099801e8ed72eb439647698dd6093437b476784be1f7a3aec26b10cd1d4e5f78c028e2f097c3e5409381f623ec07d80930f0908a6056822881271c5c04980fb0a622fec3fc8b49121111de3fc8889048e213a1e5c2db08ed024e10b853b0e2e03ec1e588e7116228ec0908a4701a21d4c47585d71136024c60c8b2a8ea703ec2b588e68ea3085c28a874087971c5c07d890911c60d9c10b853b079622942eb856b12151d06562828d13462da42a98c0c8e2f03ec45f46e385022e52370c281184118ae2fe825f16d517f640087a0896704a4160843e85a30b442f841a59606187a0d1c531034615dc3158b7d0c1a17f427a81a10965068e0d1860d0bea180457481a509651886390825f0e8507a6199830d03d1176e125882c84432fec298822108561df451088dc8443176c14282210dc21cf22edc6310c32176c2f1862110691b862ed85de8c3b151c50f46058a8e145a301c129050a2e0c40285f18a6215945c545dd8c3a15622ecc559143a2ba22ebc4cb14490e562a380b10729167e094859e872b0e541f845c386f615ce5b28ad6882f2bbc59540fb81f6239420b80fb11d1105e07d8417155a1dd42a5842b0aca14c440f87e0856f159415b456d86ce15ae24582c1079e2eea20bc0fb0ad62e7c5568565085614c446a87750fc2105c14286308ad703ec55684188a2b00643b3441990ee09743f04417907223242ee87e0840f15cc2f98ae88213176c31840fb821203ec5568b9f0fd2092c42041ab8496208a084c7ab01f606ac5568109173e105c103824b1091081e08d842b0a62152c31882070832170c094856c883310ac3b988af025202b428a44178fe610643ef41ab821203ec5cf81ab155a1eac46588d70fd221041b484030a6a15dc2b543b9824e1b820d5c1ab0a62042407d8b9f0f560ee41fe841707de15dc31885d50be2180c1fe8531085617641e185d68be3237c21585f0882f1eac2988577082e175446f8603919a2f9c4244417885614c42bb86310baa17ac2f885d906d2100c1e18a4f082e0d8442645d98bb21da22f8c7730bb304a42e1852317890ee63d58531173e18c42e583b90a6218c42e5842b0bb22b9c2f843b9919a0ee445d45f19152209c2eec3690bb7084c2a385f08bb3231441b88af0426151c5b841ab8a62042407d8b9f155a2c343eb87df06d215dc2ea8bf882132ab408481aa853b16ec2fd410981f604245cf8603053915b62a5855d023611e45de8762853b2ab40f5829d0833152c08d855d0f9611e45de410982122ab40d5c779050a1fa2084c0fb173e10645568109035515ae2ea8a4e835707ac215856d0ad615a40d582850ed21cfc1b482130a8e176452741ab8fae1ef41b4830f0bba2fe2084caad03d6106455680fb0ada0ffc5e981ab173e04242ed8603850a092c39f45db8fae1e641b48a4f0baa17d42458ae88213176c112872d034a2cd408445db8b3e0a1409286ea8b3f1b8c396456d88063014142876888332ab414e43ef87fe2f4a1eec7d9050a1db2195c7db050a1dba14ec773050a1f7a0f5c7f3050a1dfa0d5c7f7050a1e0a084c72d0fda11ec26a81a316da12ca07dc7ab021206ac07d81eb10fa2ab444e87e90a6a21720f5c76b03d60a043a9877714b2234c3ae41eb94b2215442f40fb821206ac43e88d7113a23d4465830f080603ec20c41ab8c0a14c43d58109053a2ab40d581eb0ea218542fc83ef06561fcc3bf8907048e212415f8b9112f2124c38b432b82120a745568605035614c40f587510f5618542fc83ef06560f74469876286571814084829d155a06ac29881eb0ea21eac30a85f907de0f743d9832a87df1ef4451875702522b5c1ee82c1111907ae084829d155a18140d588830f5a2fbc1ee874110cd06ae30183ef0a621eac3a8862b0bb606ac3bf8aed0ed106ae29887ab0c2a17e431585db0ada167c42987f3120e23340948621048e03444248219172209ec38b818f03d606aa429c30f14221f5c3d9c1290e9d1d4613f8c0287df0fbc30146fd96662e921f7c5310f560fba302caad053a14c408487ab0c0a1bf43a8872504fe21723a8c7ab02120a7455686050ea21bf21eec54b0a620ff41ee8bed0ac20aec42947518a621eac60b46fd91261d443d988950a622e941238493101e2e4437e46058a621812429c47914691d3e15f8ad68c0b1e8442988710e8e0a1430a85f917d50ade18782b688330f0c20c8a1087df22443ab840307dd157e2fc82d116550fbe1408a5a853b04243d5829d0e9e233c1f785310f56157c3ab877f0e5a0c3c5f7860505760b0c43487628abf14c43d581ed050223842af88a291c314c41408a5f0a621eac3de830f0c0a2e8c15d88690f950fbe29888e10eae1dfc3b483ef0e59238629881ed050215b4315859f0bb6238451187f3119a04a43108a1b048e03440c78a7d1091288e29882810c56176c1878a1104ba1f5a470c7bd112204a431085f7048e03440c78a7d1035157e1af855e919f0a7447087728e9f180c29887ab10b21d3c43a88830f5a) (ReplayFast.packedGroup 6 0x2efa103c217040d05de1b38176840f2c343e8836502ed069e43087c480bf024c02f80e58202084c13882a280bf147c2eb8219042e084402f80e50442069c1228206834f149429886fc81cb069c0728772848b09fc610422186ce0b0427d8c01175d039616080ad01c9069e21585650a621f343ed878f06ca151c5348b4480bf147c2eb8219042e017a073c42b0aca14c407385310dfa1f2a02fc05f0e861c841238732821313545a8405f865a21bc12e805e81cf1ecc30e872080bf159442d88630ffa0da4245810880b7016c110805f034e039c3be88dd06ce0b4412d82450a761fc2168cbfb0eb1039e0d3805b0442017c07385ff0eaa0b041148121025208ac3dd40e780b6088402f8093034e1a041688101181e0fe458380e708122a9c5cc84d0863b04a42f842d185a217fc3aa86e110ad0b463ba8771112e17c409482d10fb9069e02d822100be024c28a8761111622e4456830f07f2069c0808b07084e1024317831d05920afc4ee80bf1389069e456830f08561594298886505020afc30a84b50bf217040d38ad68443016c02f8220848b024c080851507f22c1c213839f0c5e09143bb42218656088445f80e78126040428a83f9160e109c200839f0c5e038c12280d101ce2dbc3ee4245958a0a34122425b84b62372195c221117e14ec471825b86ce024c08083f9160e109c2008399073e2b6406885ca844322fc110877d11021b8446e4221917e088426589d111c61d3461042298ae62c92110c8bf04421dc45ed878084432fec1108281103e238a110c87317b62212103c74717b61d2a0bbc2c1182a1d242cd405f95ea024a02dc05b00be05dc48488e30bfe22920bbc05b117e017e04983f90c66134402f8101173e2a743d5822d00ce07a40bb85ff0eae21e43de41e983d21c143e28249104107a60f487010f7e092440e41e986d21d8c3e588270e0e124c084c547040d019e03381090e1620c412487d88213042438487cc82130b041b2837b177617342fc8ad70772124c37340678e061f0202fc05f00ce042445d817797ca1dfc0f587f3164a04a42e685d10bf216b421f8513045104263d58893118222ac1ee8c1280cf017c04983f90c66134428a80b502ee220c128884880bf024c1fc863309a2019c0d1805f021217fc4288c071841042642d87bf048e20745c8825b0e01017e1b4805f01a204242ff88590f7a091c40d8b910dfe0b0460f41a38346229c3b2888f0f9a04a441441a391321dcc45787df05860d94094841680cf024c1fc863309a2145405a817700ce068c45485ff1121068e02f80d106d204242ff885904a2206a0bbc54d17c20a442ae822b0482126c0bb41098ec622342468a170bbe16d43a740679132231445782c306ca0dec2af85cc80bf024c1fc8067179d016e607809307f204240d1810103d2132c21284110102020c1a8835906aa0ccc19b8093099613fc10283f9020210942eb8519149a017c02d8a31059e129c00e8bd508dd07a648488d1117e242c1b284fa8347068c48441ad8252132c298859b0c2a0aec2fc81e883471e1446888bf06ca068c26589d10ff204a416085c283471e14444828117f614c404983f9121607b44718ba70aee178c2d8822101a20fcc0d68121025208ac3fc4109812604241b98b9f042603440d188bb119a21241b3839508022c1a0d1c09302120dcc1fc8bd30345084e049810107f2038a103c42b0a6204a410982068347159c0d183670e1e152427d856a8347024c45e81a30916152445a832b0f950dce08483731176220c370877e8ad720b4480437381260fe45e9810906e615ac2d9470f85822ccc5dd45b3910e1b843c1456b97b60dca27dc2c109162eea1b9c09307f22f4c45e856706e615240d1c763034622da1b9c0930a6e0fe41b980d10ace14c43b1886711522e9c1b485e307e606b4246c121025208ac3e5410981260fe45e985b30f5604242a488df115e123446188d906ca20b2246c48d0ee504263d58b9f0126042446088ab06560f7427d87d88657040411582a3054a1574147817f04162c1c03d8410821304243ad87650ede0d942b54109885614c4457848d1066230c1b2822d065604243ed448d834614c446d8b350e1e12345d2822d0fbd16ce04983f917a622bc3d588750b6623043b683650fa916ce3b982810b66230c1b28bb68b970fc42ef85cb184920b6160847f17751d6645c888111420a045da461d8e661d0c30e8758903f0d9c5db47d585820a042cd47b386ce2f02110c27717d2038a0d1c47b09aa068a07dc3fd0711024e049822101f6086410b8744844308843ea8b970f651f5628a82210faa1ece04980fb04b221023a2cbb90fd1088607d809304d621f202bc05701d103ee04980fb11f5024e3a282650e8a024c110821901f61dde12588468e8b024c11082170fe5194e5a087c481cb04a414280e515ad024e32980930442086410b8b7a8ca70994049443184d6194a049c7450126088429580fb0f0a0ff421847458442085c07d87f8886310ac2b28531179108863a2822101f623b2188c43106211d161328221045a1f822abc5310aad08863bb82208e83097c3a242218f6614543a08220900309b43754221845a1e6412c82208fab2b144d18c0c8f6708841168bb08aaf155c5d2477784ca088611680fb04421ecc5cb884f0bb7092c3fc42218eee)) (q (ReplayFast.packedGroup 6 0x16e21e1c4cb14fd0ef61258664845308a41d7439184520e441d783e8872308a41d783bd04520204207868500660e441e180c113b10ef632b82650cf90ee61328430873f0bb4500439997e2196a10ac55304290e5601a80330a521484120437d8af615621bdc55104290dce2648a9685071b3c1414367838e2b2a0ccc54b06cd0186030819886d308c4219436787be158219cc541078d04be0978a3a866b040454e432d88ee202459d432b88d214b218ec55108e503f607e82a4862b007c06a8bfe85a30144029827a8557015415542b784aa09843cb42ad924e031c05d893885570ab400f428184ca200212dc52b0459091e0f384e88487090c11d4245814614b2115c5531515086e10d822a847b0e6c296422b843a007a114c6850d06100c33f421184220f3445942218a5608f2109c22104261de2110c88904ca1eb2109c25f1761084645f83c911d9081e1ae8a0a83db097437540e781ce05c64b0817302e205944a841eb87f218ca0d4c21d047906661ff833881cf1bac5ad86fa81c72fdc32f40e181260fe402b83b70ba6015c1db809307f2038c10c8c0f0a2a039c26585d7084e108c28c81eb01c209ec5e789a30332003c4f9824081cf015c1ec809301ce2aa402b80e303520f1446841a996be015a073c05701c6081c2a981a901ce1d7c1e883b714aa1df2073c05707b2015c1db80e30352081c2a980e714aa2412073c09300ae0edc07187ab040e154c0d4862d01ce084410c853107f207b410987f1025218542ce85f7031e09d4145862301ee109a109cb4d00ad08461db8a55110106a602b81a907a21d720d4c0e3040e154c02b83b70f5614c43168211042608843a681a90f0108862a98b4c842729543b042118422015c071862d0856081c2a987ab0a622d343a686150bf2084c25987f484271eac19a421180ae038c1038553076e295445f420780ae038c3168211040e24245a983bd10d61fca108c05701c618b410882130c420ef43a087228427084c1de85570fad084e38b88668423015c071821116be1e12108c0e3040e18b429887f9174a122c485420780ae0edc53180e283d70cdc54483151465038e07183d900ad038e556847700ae0edc071812d0125038e0498af500ae0f3c1e288a880af024c071810117be015c0d6caad034709945bd405781c6015c0d681a283d3271c4e18932835b024c0808bdf012606b41f08bf48347038c0d6809300ae2ab40d141ad8126069e1fc85d283470f843fc40e38346038c5568bb083470994071caad01c61de20bbc3f90ae1038e049805701c604b655c8a9a81cf1d2439340e580f20a4a071c09300ae0f84556877881a30aac1704067831600940c3405b88fe23fa02bc05b166e034403380570ca6039416081eb175d034602d80d100ce024c08080570a761d4454e85d701c6039c12c873b102a1bcc2488a5081cf20c412b870a81c71d440498101153a208412b870481a3016c59b806700ae2ab407180d10ca5038e42287ee81a32f5c2448b570ab1019e02b80e70422147c10b821900ce038c3b585d7025a0344142824d056e206a068c36708561594298879901a21ef2096cc09050a04a412685f1101d038e10b8219167d019e0738219042e015c59f876b0a62019c5d580e281cf016c02b822d166e2cfc0d1806681c70d9c27d87f680cf20dc12687de80b7015c02d82170432038c073842b0aca016c10c82170a3e084402b80670bae04b412f8565085604b42988789058605dc392871b06ce150c28b417785020adc315412d825a180c397412d8a621e843c3879b06ce03462a18af080cf039c02d8219042e015c068825f00ce2e3a068c0e700b6086410b821100ae034429885fd06ce04b45d2848916c104b621585650a621ea43c384890a86177202dc05700b609ac441405b80b6015c0738177025a069c3a98c20834f15542c1417782ee039c370817700ae016c073812d0ecd05de02b80e702ee1d1c0d1c3670582123c5dd417780ae016c073812d10ea17fc0bb82650f3505de1b3809307f215943a981ad0f5904b6135853b0bae21d42ff885881cf219c135805681c7038c129825f0f2903965b387d881c720143d340d18e5e1c72033c5650dc5016e02b805b0eb9017e096822a80b709ac443888317b621d202bc09300b6147c10b821900be019c2eb80d10202015c3fc80e3108e092454e871481c7040407182c1045204a43c240e3906a092454e870c80af024c08083f90ec222e444587c9025210ac456830f057e015c58040d18a3e175c10c82170e9a2dfc0688b4b01ca038c3c240e58ee20c7444b40d18e9a0342071c12904520b0c5c2406780b6017c03340d18f761fc439582b70fb9019e10b88bf00ce03443be887911b9034603388e306ce0b0427d822902521e02033c7f10fea2f6c3ee405f81262bd402f809307f218cc2688219042e03940738101153a038c06880670f5607a4583836708020fc41be85de81cf017c04983f90c66134407282190a4a157425086ec81cb017c04983f90c66134410c821704222c340728101153a019c0f487f306ce10ac07340e5842e017c58680e50f6e1f443e287271825039602f8217161a0864108842b01ca068c1b380e78a621ef43eb879905861812072c05f0a4a086410b80e70345017e0498af50126039402f8219042e069c10387ab02ee) (ReplayFast.packedGroup 6 0x8605180bc8003261c0e8899d06a6264c1ab899105520d644cc800d132a07244c481c31316073c4c6807100da01ac04e801b000e004c10f827313020fb406985890b1a16fc18984ad1496261408680010042010e0218918833f0d4c25b8320811b060c0bc8470811302240468192807f00fc48c41939306005c48c4143838e13bc0f9410f860a265201ec03d123102fe1ab82e4813700fc4bf408f81362a02020c2f3132100fe00b80bf1305005e53d898f011e01044c88017007e2632020c0970082261c0be81c1001600f2020c0970082267422c804d801628aa020c097008226141078157009a26341b485930b4a060c4c5829706ce265201fc59d130e00fc1074017821e261c00b85ab1329043e04b8143021e00f20c8c56b1329050e0a1810f82fa043c4cd41438012078c0a8810f1336117c22d89910ae62672087c99514f60bec4c7404d809a005a047c99505f6266a029c08f132900fe04b8041130a055c1b4859114da060c4c581cf021a15cc4ce803f131207840298097006226542d58084807f025c02089850342064200bc0970062005c4c88573133a079c01f40178062025c0c98989008226141078183131607240868157027e0cfc0a1859114da043c2568017033e2672026c04d130e05f422f8ace809b0d3c1aa833d0062025c00b899d009a160c4c5404d83a2025c0208985021a04fc0168993009a26644ca815d011e13c453d898f064a0cfc0a185910b2e164c2de85c50b020a9c2028362802f079c22c8357002e021219fc22f012e261c11a8a3d12fd0bde515891885bf0bdc4cd40bd817a25fa122c0a10489070622f8acf05bd026601880990109060611b8117817e25fa076c02f067e013404682e705de010c4c789971332011c4c5811701da16042be8593030103b607680eb12fe26041d0843083030cfc0268607130a07044c8856b0302260a0e0c39d0886117c5d041818c0e261419f804d0b42060435c85568303045c0ab817d0302261c4ce829b06d227540f9898d088613ac5064043809a0bc44cd82e7131e011c4c581170ad6260c0468341005e03c42c2857d0b2a010c03d8b28822f06fc0e081c3038e26244c3899d022e05f423440438ad6260c078804d05ce263c178899b008e262c013808d06821684021860702ae05f40c08985130e2674086829b06d2070c58981f3131a110c27586268b5701ec1738b29131d16762b9899d012e079422d817d1599160e0c1820e8af72c544c54573962a262c4ca82f113360604107456b85e60b9c48c8a7b131d06060c0855f85e624622abc2e7131d012e02589f482b3056428fc985132a0bc44cd82f30c0e24620cfc4af1482264a09ec4ef088e0584085804b0092262413989808217070c016813d0b0a184408581110bce067c4c484d704e612b41378bce89db03044bf42af81ee03b4075897f13022c9c5b14181838e13c40ab808f02fa06044c38985089628e41738593131e169453d81f30536260a0f8c0b90742265c1778994828b04440a2899102ba1b4a0a2c11103a201044c281590342051422182af132612bc4ca84f103e1115e2768994876b18a41da445188ae114228bc51712d20bcc4ff451785ce0bb44bb4445888a099412e8856888b1e6c13587ba83e3023c0f84153888a054a28ac515128203044dd4515819e24b2222c4e303190d7e1d6852c86530ffc1994327864a26aa191c323136e0c9c4ca432386520c8c4c942d18a32147c1204173804e00f20b6c16d13ce05cc4a1416d82d605b44ad4279815a02ac35f41fd8a5212e413d40c5933e031448f413b85e60b9c4b5405586d62f1a00ac35f08390016347848f0d3e015400b8013000a00545f9865880fb133c51240558ae601f402a84450a2a00e423c8279027607f434682d1098705340c5413b80fa01542228039000a005423c84c3029a04ec0c444c38a2a1a5c28a855e84f314542ab407d8a2a1582028c07d00a6014403f829304f1112623c82f713f9111602a81730c91015603a8054881f1494597407580ea2a0a168c47f0d2d015602a856b05a2103c34b42d180aa11e423f864d0d1901fe10c82d080ab15ac28b84790b3a0154224855d0d2d015603e807f00a6014402a84e90b56160a02ac07d002a055402a895500a2014c2bd895d088a1a4426185ab8a5209ea2cec52505a1160e03f807d00aa014c2d5457b929e12bc4ae45578aae1a322b9c05300a22ac216bc2d70b6e034a28bc5170ad72fcc028805304f6086410b85618cba19ca2abc48b0d35145e28b85570abf11fc346455788f2157403f807d002a2bec2a684e902aa25d422389528a2f1a5c28ac47900a601442ae852504f5144e5e68b088233065c08c81bb012a019227fca1d167113ee0cb8ac489a310a457044b58daa02b435e44b3815a1faa1f8c3fb07e10ace29c82b2894f252417a89e88937002431a410989060422248c3f901ad12361fe838c8443148c1104477829a061a239c4a10ac5048e239879102461cda239c127024a1c6a065c0bf0196033449c446f8a722afa234c45b02a110fe003843e818b031407b899f163d10fe00d82cc83df012c0e081a103dd10ce08b81dd029d10c604f80b4884f13340dc4417805604ea207c4790c990fce2988add0a12141c53743f1898e18ca1efc14d04750f760fd8118879b14c456f43c78122)))) (q (q (ReplayFast.packedGroup 6 0xea41d5899101da264c1a882af063609c41b74013802615ea010c0010169004e00b8013132200664c18001016a0e8c06689968027005c4c180ed13260004173898f0062009c1558341005e0224486829b05de265c30386b9016a26140ab83a5073607bc08e89888003004c48c80171306000408b401389da0006000809d0036243404f80a1014626040248013004200644ce81db03ca262c4c38053005a00f401f899100da2664037899301a60d1c2bf403f802600644ce81db131607944c3815d03ce26340f089890c4a004c00c899d03ca261c016809f130207844c4811103b6262c029802101060124000801b0b22164c5368581032a0d1425680bc807b004c00c899d03ca261c0f0898903b6262c02981e7131a020c04f898101460284486844308c211444c8899b02c2023200cc0130032262c0ec81d503ae26344c48987007a164401f84430462052201fc03d0b22004c00c898b03ae261c0ec898d03aa262401f89910462073201fc013010629ca01ec0130032262c0ea898903ae261c08880830002006c5368195095a12bc05e4019813e004c00c898703c60774050827c8033004c03c80070032055c0af803c803300840098083013e26040248001003600644cc834d007e26445218053009626240ef8527131900fe029844b13aa147a00cc041005a014c0108013013e260402480a30142000400d85850b2a00644c68021013e260402480130106006c31b89910896149a00cc053010601e40ef813d1312266c08881450da6246400c89908043004c041809f1302028c050801b01ea03ac4cc8983002e246400c899105ea265c1d084108033243408783a91336114c1724013813e260400d803f00e6264400980f50c6e2662009c013001a00fc042802113062b4c038899d011e262c27883430116021c021898d0032261c04f898100920264085402180e226740208020813301cc4c8803f0036290a010c09f130203ac01f80731322006c5218019130e00b404f898100920004009800d007e021404385850bce01cc4c88021132601c44ce808b0146028400d890d0096262419084ad097a135c2968457075a266c22e82e480e700844c98071133a004c006803f010a021c00c8987005a027c4c080490002006c225834b014e260c07585850bce0c8425684d8804301c44ce83490026003401f8085010e00644c3802d013e260402480a100020274052899100420e9c0398998804301c44ce83490026003401f8085010e00644c3809f1302000404e809900410296038899d0032261c22580a480e3027c05180a1121a02fc03881fd0a5901c601f810d09ce13ac04f80a10086263405f80f31326022c009800d010a021c4c08001013a08e4149829503f2262c0f985a30b0e034c0388998821b243404f80a1014602fc079899308861184052899081e712ec13d40bf807e010c4c680a30142006c4868247088611844c880a5017b0c844c940a58116004c006803f010a021c00c8987013e2604000809d068a02644cc80a501d6260c053c56b15a502960248147045e07c204cc02d009201ce07a80730b16034a045c013007e00644c380a30142006c486808b1336026430989908133004c01f8019130e05644c5809902c6246201fc03f013e260405280f501d626644c1835503222642052c007014e0d3c4c8899500f60292053c09f13020124000833d0032261c01680730b1601ec04e80071326034c4cc835513222654052c2f305ed02360798001003604440258393068a16444c98a6d064212b40ca408b82c2059c4c58099123101c61d5841080df02fc0cf835e80db0ea405f4043813e0a2c050827680830d0c4ca401980da006201fc0891329006605180a1003224340aa803f13221194236852c807f028c050801902aa053c04f8981000224340358041007e2462020c99d069600bc16981570092005c046817d1306262c4cd80eb0536022c2c28575028500fe48680b90a9e14b422a82de8003006448681bf0002010c4ce804102aa00fc4bf80a1014601aa020c043133a01044c8800100de116c4cd82f1132901be00081bf0032054405e898b038a01ba021c1c71316134c0208001037e00640218155029e02340bd80a68087074c4c68043000100fe060803e80830004038806f043a0104000801b121a074c0e5899d131211ac25c822b017d01c600081bf003205540a78ad108be26744cd81c7131605e40524041800206fc00c8041133a071c4c58071029e02f60bd8179014f266c052c10f123101c60008041133a074c037c98d008708dc4bf81810182064a020c04106ae0d641a98995132226644c982f3008501b610e809f046e09da020c013037e0034000801b000e243410f804109d201ae231832a8083006c00081bf013a028c052837112fe0c844c0899309d2110c235899105ae00862088998800306fc00d8007001a004c00c898703a2073c0e181c9133a26344c58989132a00042cc80991306246410f806b033a07d42728021121a1184020406b930e07244c481cf131a09cc00d8013001a001c10f800103a2267400c890d097201ac4cc841106e22d641d580a680d7261c0e4898903a2267425d8993095a073c4c682731302070c4c58013000200342cc8983132a01c4037809d003610541f680d30b1a16fc2d78313080e0aa41c782dd1321) (q (ReplayFast.packedGroup 6 0x36e01980310031010612c83390cc900b612c8642801f003401a80310082003c0168647030a2ab41fa8539006a00cc1cc810502220e32016caa900620fd429c80350066036c0168259030a04141c6811104ca1942082c01100060b343258570805b0f6401a80310c5a2a9c0c5818508f2048401640db827209643168642819f00dc0198031164607a40e289cc805b09640b38669005a176415f866d098e198a007c041001a00d401880db024a0dac09b8139030a24a403b80110006003c082848d082e033c166413984ca190209bc1390022000c09b82cc8273067c03b81bb16b904de316803300620fec021825903a6199a092c03300620fa400c40db80821a14019803100860d841ad8699028219e2038c401037d0106020803300620fac00c4041806e00c4038897d008101c60cf8a6b00e2020631d897d00c901c60cf8037006608b4152852b0a4a0ed41f34065806e00c449189b113560bb4492400d833e01dc136800d0d0a019404082a500e20d6c304867881030194006868504da00dc01a812506b619e41fd808102c624ea040c00d0d0a09b4032812506b619e41fd867b079200d4018808107d62562040c00d0d0a09b4032812506b619e41fd867b079200cc018815b01b6252c49783e3046a020433840db833e036c0ff81570006003c09b4125833e036c0ff8157006a00c4001800f024a255c0ad8137129104960ab80350006003c0b58163026e278a06dc00d0d0a09b40ab80350d320d8424b80db02c612ac4fb40db84da1a6424b800d0d0a0d840ab8031095625ea038c15d006a00c44f7816312bd01960ab8035006201940b88193030212aa032c157006a00c4001800f00ca2a9c23a81b300e101961368157006a00c432d81cf049201c43388475039900360cf826d02ae00d4019803100ca003409c81c904c208ec32d829f032a05c2006c26d00ca1a6424b81250c7e00dc018800d09220fd416583f70d0219ec33c80410ace14cc1ae82bd0842057427b89df01b6276a032c26d024a18fc0cf8077006e00c400181c707ea0b2c1fb86810cf619e403281d10c9e2a64210804083a30af4299856700620a2402c8617175e0c0c48d41c7833e09b40ab801100061a2c0c081c7032611d40ff846f154e15c433d82cf03a2245a092c19f04da055c0088003001e0fe408082a502722a64327868b026e071c092847508de15c433d82cf122d04e60ab80350062000c00784ab00e2076c09c4081810210340df41c984aa07220c0c003001e073c0c0813683b7067c001800f154e0a940d9c1b3026d075e01b80331639074e2658aa6839b07342b841d182ae19120e7c003001e04e20e6c03500660b420e5c29f0079072613686708327064c0b18b1682bb00d4018816f02b9071e0cf80350062000c0078171163601c20e2c2fd1269034e160842901a5070e24086868383122423d8694837f00dc01a803302222aaa0ddc25b0919067e556819f03760ee432d41bb84ba19da0cfc19f0cea094433b41a187c20ec41c8419f806a00cc0888395178505760ae8956832b2c841bd84a8832700c458b815b032305744a24181899a2a9a0bec035006608cc11889be82f713542794179885211ec21d416d8d520a1c39441678a82150c332413b827625ec1cf8a0482772a1c09d897282cb30143f0416182c220fc3788269100505860b08711049e21ea0b0c25704a61be20afc02106a60dca093c6eb024a049c396415984ca1cb20a8c73d04961caa0a7c2c307062bca014c33700520cca0a4c3bb14920f1c183414788fe10a4598401f8436007c21b85a6821f123c087413184f21b5c05487ca825704ac098801e828b12d405580a90f91050e21f838c828314e41e1407d810e01f2029c21d00a504ee178813a80ab14e402a40eb87ea03aa037c3f700dd04f60ff8426823b088c2cf4117800e186a088c52316590106020851705ea0bbc17489668083010408882ff05f225b2088c9f906062592020c04113f5043e297863114ca16d42848b04821b17d42978b050a1a15da085c29d141d01f603e809281fb124c2a382d50852050422740f5840603f2079c35b01dd03c629f847d14c903be59882bf183503b62998a9e81d70f841c440d381862d3a067c4cf0565032e2d4839681872d9421d40bf8a92295205ec2890c61029e214847f089901060208a02814b0274509827481470d8450540a19206242c26a8908813f0fec1c3403f84320a3401f8b88813b078c0aa409b87c2158a043c4c7144901c6043807081330f042018a56811f127c326408d8c62143421d408b84961f5a044c4c509920832043c16502d901ce478805b091e1214477405b91e2016c47b407182da058c0ad894c80df1464513405b91e2016a016c02d091e2f32036c4c9032e06ea031c4cb1431014e1468b89013e08fa025c4cd03fe140a024c50b0a0e2a7a021c0431342031c49b40438176030449240418a2e0bf44b7403f8a6e15343268a63173a08fc1508063047a10c201ec0cb0a2900be0fd82a4805b123c22040218992065c2604019855a030c067891c802f079c042401389c2139c1a984c08003265400080171321000600989190606265c27680011621005e4ca855f0027265400b8983022e005c009899b00320bc44c840138136265401080171306243400980f101de03ac4cc898d1302) (ReplayFast.packedGroup 6 0x2e3435f4005805a001455683d704ca1f82003c3d30fc10016087800708f20014244817b0179001e1328007021e2ab401687f70fc21ef435f82890e5a07ec15082a5051a03dc59e85ed0029001e0878109050e0a1436886ab000e2e6c09e86db0d9a063c36c842b0a860c3c5484109821e2ab43de86bf05121cb40038b9b0fe62cf4084410f891e0994087411982520fca087caad0f7a043608785070ab2043430f40bd955a057a046c11d07e500b60d68a85050206b40e78265005a06b40088a850a5e023408c83390b9202f2046c1ad150a00b400887e90f7a1f5c0468338805b06b454281d7035a2a1455481d303b604bc0e381c9005a07120edc1ad150a2aa4008826507b204c402487ca83a706b454281d30501071613281c483af09943f441d3973606b20e8c205093a11da0e7c28d151d057e1ee812e82331c8c14486b4817b02f435f408d857e023206bc26d0ed1034e24580d280431ef40a387ec80172c244b888fc800f0464003800b004214a406b8aa4804300840af831a839b08641468b69039614842d341cb84320a3456289a30221045e587811683930f440e3c1c7050e0a1435341c78e420a2435941c58d620a24143871e817b15a405e82870e590526245814883870fdc53b41b385aa06ca088c11104ed07062638a66837f159c47141bd852609d20ddc083052506ce214844d158210f20d7c567115d04962b388368093049402441a18a6229ba0bdc20502f5067e47688e3080623420cac361102d064e2638aeb00310606164801682df05bc49e417d86460c9c4d44055885e01520bdc4c50a0505c64e989c9127105060a082cc82df275c17e89ca82c30f640b0416d899206f2009c013097d058e4a589ed05e627aa08ac1af022904ee0b7816b02c6278200bc0170275059e53d82a482c30f541e288c681df0d74077415d8bd2171a0abc2c107062c2a0a4c5330c2a17e4160843b0a22166a09cc35d0271050e23d8429029d04e615e82d5029101260248a64811b187c2e485f5011904de0228023183904ce1b0817a80630ffc018408d8a62023204cc567013101262828048825715941e641198992046202fcbfd00bd003e2a2800e82130afc2894041808209d2081c0b706da2a6a06dc0f9083901e60a9818a80d701ac14382850d4101ae35182890db90196102818d0316138c0f182a0800b121424780050022096441d400580ca04ac002401788920bac4b282fb12d90016002848f028500160028017066a04da00bc093000b04e40028479002e04dc1028a9d020601e401a84db0a01005e0028479026e081454e8ae3147e036c00b8097031a062c10b810900d504be0b6813305121aea095c48f025600442aa812f02c20572097c01102ae200c12f812f0f210586097816082bb09345c94157802212643784143802209640a1407980f2052c033414384d6200a09cc011091e1d1209bc26d04b2004424786f08267088c142816c825b07ec535412b88f2012a06fc28901bd0446218823a802300442478110822f09943f64111890a23ca008c0110c5a123c0824109948e024c50a41058e26098c3f4406b8a0201ac2b7850281c7003411f401180ca041400880e2820b11e41028477098629d454e40e3891e0cea032c48f092a23e2008ca3b0266080429d8219000a11e42a8814d0482045c008806505620c72070c10304060a9206dc2050a01033e265850281770fd41ed8422810f137426f8034810b28540a180d68103080c0fb8034803f030405d892a8007000c00f4077800604aa038c0030ca901960018310802f000c00b405f8006304202bc003062901060018a44807b000c56a40378006166201ac003010900ce1fc851b1576015a018ca27010e0382016c489058600b4284850b15de10ea016caaf168d006600184668023000c02f400d848a02d2001c0191476000c06d800d0a9a006401a80310ab6062458c4003801a29544948003005a00341f0819f0022040431d82cf00c900b60168019147500b6006801100060e441d882cf00650066006803d00322bd433f4019805a00341d784010032075c116402d807a00b4020800d076200da020c3bd0cad00b60068a6316420684020802d010101060068b21075e01c41c8403d955a00dc1c7800d07220684096403792fa00ce03280bb019d00b6006819f000607ac1fc810114d603a43258ac6803308a4006400f885a0422006c19f003200b4007819f001a081434e8035006600c412c8929053e08ec3338042805b04044944019806e00b403b8033006208b400c8929083e075a01bc03704ca003c0cf80350066096449481050ca100b601e8033006a067c007802d12520a7c11d80e2807b00b401bc65b001e067c01a803312520a7c11d8bf0805b003c0cf800d040a00dc01a80330c5a28ec116817f081e00b434c867d0ce21a2c49480b103820a7c0be89c0805b003c006819f147605fc01a8037045a103c090862d040a0444494829f005a05f433786690cd613fc020402d8062258c06389a4801b0034323803d0059041614f823a807b00f4007819f006a00cc0188105042a08ec1f481ca807b0034323800f033e00d40198031020a09643218a85042a08ec14f803d03b60fd41f341258a0e143c1be4111833e081409281110386049623e84890d2504460cf82050d11041600681390c8d))) (q (q (ReplayFast.packedGroup 6 0x15742a480411546020c29281bd14260fe4319807b006602241048115031100ce00a855d0a9201045518083155a000c0a9807901cd0056066807b034e2c1c55683b706aa10241f3853905660054019812d00a2005c0118aa080a30e1455080db023d00ce0808a6b010e06d4550401594d60814019801480830fe400185370332158c04d81bb0aba02142b88b0702022b24020802301d101060368016806f014401b81990082104458340418006039414981d903c60102028c03707f215742928563013602140cc80031546014413a8a130822109403880ff03aa0106556806701cd00de2ae85630136021429283f9026e008c03a800314f2025c5168a75001202940c38037008102360a08b54810f0a9415181d9041502162a4854f07cd01fe00186eb04961bda03bc0f3018e053a039c7c90006092c412406d85920cc4550406b82de01ac4988447127d01ae1828301138d006e01680d105c2006c05b817080c3122c24187e280bb1284025405782c6129c18182ef128d013604b8172807f1bd412586e8805b0b8c170807b0099000e3168002802b041438882610fcd0016241802c8007000c3f480050006099447d4005800600fc2f04003955a000c00a800504c21fe2001c0150006001438c40538582030a00cc01903da1bea024c5b90bd6043200ac62d007e005400cc26704c21eb200ac0030df6000c0f640138582015a005c09501d1001e003813b0322250a003c16902b605ac4a8400380fe00145568003000e2e6c5c8808c800f0014556800700160234001400b800e2ab42a6800b15ea01aa005c007155a04240018007002a004c00c808f155a1fcc14180ed0f5a11ec26a829909ea18342fa860100162bfc15d830d00c21ef418780f48033000c04780188043122c0ab401984fe21dc13f8225155a220c076848b0266183c5614013802a001c0018aad0992086454a8aa5032e0a440478013050610d406a801900ee01740364015800e000c5568752800f073c001803f155a00143fc800517a1000e04c8b9b0132000c0108099039e026400384b10aa6072a003c015000a02640018aad000e05141fa8b8903820212003c099170e2ab400a8003000a01cc25189111226070c00340118a6e070a001c09917360264001803f000a2ab45c38053117e004405680c8802312cc21481bf00220de41bb80490ff1014e04c8003007e08441f581108007000c00ac03f0131000e04c800500062b145c38b9b031e028400a400d856a0c7a001c00301320a34006400780e6001a006c2a1054628fc040400381320014146808707fa014c04380030a720ff455d810e800714e42a8814d085e0f7c11081a9001a2de40788002810f0ff404381bf0a722aec556807309f6001a043c551029a0f7c0d480b5054210bc1018081010e0f2a014c4c700f60c5c014411180e6128c4dc405386d62de42a9805303262f2a087c4a300e60fa40b0840b033e2822078c42f05b20c6407840e38252038a078c2c5057101560a482c100a901ae52a808f076e0f8408480ed00d603c2085cb0b1582003a04cc0cd1722026457a8aad0216046c07881090582122c07681790bf616ec2f78419021b0f3c1b0810c8217023c0664099819a15345c88aad0132295404783b701da0424035c06b01a61f5a035c25d015a21b4160836500d605e204cc0cd0a9a2ab404c8a5507c203c204cc0cd155a10645568b910a6203d42b3810906c2026455a886c82131fdc12e888681ef097443b40f58bca21d2078c7cb04ba219a076c7ed04ba21fa071c47f0365037e15f810b028d0336556821281931fd423d87ea80d701ac2fd408d8ff209fc444402d805a04ca035c5cf06fd015e2148531087613442fd850f07010156286850f1766122c06140498342089c076402d8c16003a008c531146e134411387ea800f004400385310c2a17e40088ac3005a0afc3aa40118a620044268877a805b04a421c8b310f7500560958908802314c45f184d10fd5001e15f889e800b0014556810e800b2ab400880f7000a001c08483b7034e07242988265019a03241e88721035e1acc30c858f17b2037a008c281000a03dc008802d04ca0052016c0050212001c2aa8a6b034e03d40fb8035160e10241f340058502001c08480f700422aa4002402182022f7a002c3f50a72086414681cd02220a8453b81750009001e55683d9000d005609887cb002a0122003c2650fc2001c132810900220a043e58b871736045c0d287f6800f0f6401080f7002209b4003806b0059001e00880f70042042413285310d7e1f7c00a856707e615dc07881210bd61fb40e880070fed00861ec810901ee008429c8219051a2b145c4809301aa090c56d855100aa10bc07140218042042407b828d00ae024a010c0f702b204240088119170e045c010861e805b02340164119850a046207bcaad01ee04740fd8280823b2e0407b40218bea0082087c2650cc1043657e830a82132ab407bc5550425015e26382c700ae131c16283190651036e1ff83310719017e00e8b7480af015c0cd805e800f1f84003836101b502f624d8416800b03dc002833b017a2a14002828301ee00142aa8445017a0f64008810c81ef2a1405ec0050aaa2ab4196402d824e0fca002c005005a2a14140402d800a2ab406b4005800a2ab40eb4015802a0a1c14286aa802b) (ReplayFast.packedGroup 6 0x54004801f000e0edc00c8287000600a42508841109a20e402a88268033007c00a80190a6e000c015803100fa1b32018c007076e000c018811b1082000c41c80031036000c016882e8063000c4208429001211e40018839104e01dc40d402b84ba00ca00cc0150a6e007c12e800900062bd400c84a100561b0440388030ffe00c41e287fb004b0afc0a3829d004900ae00c80030d9a00540048af5000629ac08081830172031200cc0150a6e110c004801d00060064352817714d613e42524029803a01fa00fc0030f31007612a800304c21e62006caad000e298c3cc8007006a003405f8ab314c61f5c05882d5078a006c4d9400f955a1fda003c00714aa148c1c5800f003a2acc53180290496007a014c00f003a001c0068a63107a26b416081aa803f20ac1df8822803b09842b18a63049600a2003c00f14c6092c426824b0446158c53184a1007600745a181ff099a007c01480070056017c046402989421bda00eca631566158c12584a1007602fc0688223026a007402b400f84962acc531882f006e0aec01a856308f22104214843b0bf616ec00788390782028a007c03514c6210421480370576158c23c843b0be617a452a853d156620bc16a844f027e029c269800f109213ac29b83b30bf616ec01480351566298c41782d50ac611e401c83c5061100a6531884100520484094818503f61cfa014c0e1034e2acc05f80d10446158c52a85210a4a015c0bf8373054202f4014828f007900de01a8a550a462acc531824b105e210401b8839157a00fe0698826806f00b440d80d3013e209a01ac035017e298c1258842806b2ab405f87ec801b295429280bf045a003401b87ec801b2acc01a800d14aa1494116808a8077011c02682a4806b00d401b8a550a4a08b429180bf15660b543e580eb07161f84205816501a20f0450340378496003201ac0ad001a2954292822d15661f5c01b87e1006a1bac1b287e901fa05745d94035956600d43eb403794aa14941168375034e04c201ac4730fee034c3f4400d94aa14941168523017e158c5598a63105e210c3cc800d0942210401a8827015e008436683ef103500d60758639006a00b440d400d94aa14941168a630f3214d4559882f0a4600ec36680af050e209c0758639071620e440d800d024a0aec01b832f01ba106a01dca550a4a08b453187990a4603ec0568826806f100c41b403584c21bba011c0c7004500be250817a80530fdc014402d88fe037a013c0030dd9009624182068047122c0774021969e2d940a3401f886615e40dc401d82461b9436f81290de1005e55687f8800300241258001155a1f82004c001000620e45568009002b000c0d1884e8013000c4208af710862ab400a87990012213423d855d0a9620bc00083e501be001440d83f11091002600180090aba152c417853d15ee210c025873f08fe037c071881b09a6132c27e401580061e64130807e801b0d6c0ca40098006202c12e8aad0f31000655680150332000c00f8561002a0664556801f019a00dc0708009002e008c5158aa9004e05140398001145215bc0104001802a0664556801f019a00dc0708aa900e600240118001028a28ac0138025003a000c01f82bd00b2243c4d78151151e07ec02581b702da016c137817d0a9e003200bc01503322ab400f80cd006e03840048003002e00ec54781fb03160634089809d029600d420482db0176060200bc01503322ab400f80cd006e03840048003005a00bc54781fb00de14740c5818d022602740a5803508120b6c05d83b5002e29c4059402d805a0fdc0cc800300820114125884b107e02042048029017620d40218846808b010401681990fce1fd404083f7081200a405d87dd0fe6010e2b680728083038400182a1031606340f184e3022600d420b82db002d00861fb800314ee018c1e7804104961fcc3fa80210fcd0106423884b004220fa01dc00302a20074034803f00b200ea01fc00310321eea01dcaa90003051400040378006035c15b800301ae00fa00acaad002a007c2ed8003003e0054427402d840a033a00fc0030359007600e824b04b22ab435e401d80061b2c1328aad0d590056004800301362bdc5568037002a1b2436286c30d5a0b54056801d136a11fc3634015806e000c417800315ee00dc4218003002a2bdc556809b006e011401d804105aa00744da84831099007600180d1005a0b8c17089f10106007405c8155008601ac060801f05f6248201dc00301362ab401b804515ee013c3c9878d0dca121c16a803b136a00b4495404f8006098437b40418096000c1028065019e008c01680410e621cd43998739057a0b540b389a6808b02ac054878a80830814067800100b2203440982d5136a11fc408403784962ab43eb809b155a092c3e5824b155a2bdc01b82d50fd900de1b280b10012026c5568563076e157429e824b072e17540488af90d6e2b945a7863c802b00240668563013615742a483b70a7a2ab400a8003006609743cc40338006202a00ac24b04a21abc3ce879f0f4a0d9457c80b105aa032a005c00b00061e6412887ac8017000c125825d10150026004800b006e0332005c00907f22a8c5358101009e07640058034801301ec04183f900060054020855d154614942a481bd0c66284c0198a2b008a002403381b101120672019c003002a)) (q (ReplayFast.packedGroup 4 0x1452980290942000c00580650002104c017805d012628bc54e4005800e092c007800704961fa40048001000e092c12c801700522cd400987cb02361fb43eb8005005a1fcc1f887bc800b1fb400287d68013001c1258259002e00a459a80608003001c125801d0dd60004003824b04b2005c3f08af504a2000c250849f001200343d487a30f3e0f1416a80b10022034c3ce401187c2040c00d89ce801b005400680070496096400b80110fc10036003824b04b2005c3f0800d07c2000400484a108f22bd400c87e50f9e1f0c09c87b48033001c1258259002e1f841f083b7001200042508af50852006400f87bf0f62008c0a1401f81a600943d740198f8e1f4c01087b8802b001c1258259002e1f8400683e100020024250847915ea1fcc3f4800f0fae042c3e540098002001c1258259002e127c3f64007803a01fc0048015093e001c001884280272c0c1608048800f007c00a80070032007403f825d004e2bd4004800309422104054800908f2000c21480131056208c0298af880270a1c001802b00262072015c003007d009e00183e1001a202a003c01f00320a1c06c801504ba14d40048003000e009c07b8107094203e440383d506c2245452e4007803e005400e800700fe046c0048003094200c40e0884d105e20e40028848800f) (ReplayFast.packedGroup 0 0x155a001c1258259002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16094 : (runProg 6 (evenMask 217) (s16094,get4 s16094 0) p16094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s16094 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5435 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1224,(R Z7810 u104 104),Z1224,Z1224⟩,Z2401,Z3803⟩,⟨⟨(R u71 Z329 71),Z5648,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u62 Z1515 62),Z2671,(R Z4642 u109 109)⟩,⟨⟨Z800,(R (R Z5867 u63 63) u127 127),Z800,Z800⟩,(R u36 Z1834 36),(R (R Z2929 u104 104) u128 128),Z5148⟩,⟨⟨Z1012,(R Z6885 u74 74),Z1012,Z1012⟩,(R Z2161 u46 46),Z3385,Z5310⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5469,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u93 Z1280 93) 121),Z2493,Z3860⟩,⟨⟨(R u65 Z427 65),Z5748,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2710,Z4904⟩,⟨⟨Z864,(R Z6740 u74 74),Z864,Z864⟩,(R Z1923 u109 109),(R u121 Z2955 121),Z5198⟩,⟨⟨Z1077,(R (R Z7048 u74 74) u104 104),Z1077,Z1077⟩,Z2222,Z3545,(R Z5344 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1391 u92 92),(R Z2586 u54 54),Z4126⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5792 u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u36 Z1726 36),(R Z2770 u125 125),Z4953⟩,⟨⟨Z926,Z6789,Z926,Z926⟩,(R u7 Z1984 7),(R u57 Z3021 57),Z5236⟩,⟨⟨(R u7 Z1132 7),Z7263,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2247 36),Z3675,(R Z5374 u109 109)⟩⟩,⟨⟨⟨Z293,Z5613,Z293,Z293⟩,(R u28 (R u12 Z1408 12) 28),Z2651,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z680,(R (R (R Z5836 u63 63) u109 109) u127 127),Z680,Z680⟩,(R Z1815 u100 100),(R Z2872 u127 127),(R Z5065 u109 109)⟩,⟨⟨Z977,Z6837,Z977,Z977⟩,(R u36 Z2047 36),(R Z3121 u92 92),Z5275⟩,⟨⟨(R u71 Z1171 71),Z7490,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2280,Z3738,(R (R Z5402 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1229,Z7849,Z1229,Z1229⟩,Z2432,Z3824⟩,⟨⟨(R u7 Z341 7),(R (R Z5652 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u62 Z1520 62),Z2677,(R Z4682 u114 114)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5871 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R u36 Z1842 36),(R u57 Z2939 57),(R Z5157 u109 109)⟩,⟨⟨(R Z1020 u92 92),(R Z6889 u74 74),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2185 u74 74),Z3445,Z5316⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5473 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1313,(R u57 Z2509 57),Z3868⟩,⟨⟨(R u12 Z452 12),(R (R Z5760 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,(R u1 Z1672 1),(R Z2717 u100 100),Z4934⟩,⟨⟨Z882,(R Z6745 u74 74),Z882,Z882⟩,Z1937,(R u121 Z2962 121),Z5205⟩,⟨⟨Z1087,(R Z7146 u74 74),Z1087,Z1087⟩,Z2233,Z3566,Z5349⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5505 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u28 Z1396 28),Z2623,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5801 u63 63) u127 127),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R (R Z1759 u100 100) u114 114),(R u126 Z2807 126),Z4961⟩,⟨⟨Z943,(R Z6801 u104 104),Z943,Z943⟩,(R u7 Z1993 7),(R u121 Z3046 121),Z5243⟩,⟨⟨(R u7 Z1141 7),Z7268,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2253 36),Z3708,Z5380⟩⟩,⟨⟨⟨Z297,(R Z5617 u109 109),Z297,Z297⟩,(R u28 Z1412 28),Z2657,(R Z4346 u114 114)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5849 u63 63) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u36 Z1820 36),(R Z2877 u127 127),Z5086⟩,⟨⟨(R u28 Z981 28),Z6859,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u57 Z2095 57),(R u62 Z3183 62),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z1182,(R Z7547 u104 104),Z1182,Z1182⟩,(R (R Z2293 u76 76) u100 100),Z3757,(R (R (R Z5407 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5458 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3829⟩,⟨⟨(R u71 Z361 71),(R (R Z5724 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1590 93),Z2681,Z4696⟩,⟨⟨(R u1 Z823 1),(R Z6162 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1893,(R u57 Z2945 57),(R Z5181 u114 114)⟩,⟨⟨(R Z1044 u29 29),(R Z6894 u74 74),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2198,Z3500,(R Z5321 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5484 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1346 28),(R u121 Z2547 121),Z3876⟩,⟨⟨(R u12 Z503 12),Z5772,(R u12 Z503 12),(R u12 Z503 12)⟩,(R u65 Z1700 65),(R Z2740 u54 54),Z4941⟩,⟨⟨Z902,Z6751,Z902,Z902⟩,Z1969,(R u62 (R u57 Z2970 57) 62),Z5211⟩,⟨⟨Z1106,(R (R Z7153 u74 74) u104 104),Z1106,Z1106⟩,Z2239,Z3615,Z5364⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5599,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u28 (R u12 Z1400 12) 28),Z2640,Z4254⟩,⟨⟨Z599,(R (R Z5816 u63 63) u127 127),Z599,Z599⟩,(R (R Z1764 u100 100) u114 114),(R Z2821 u114 114),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z966,Z6807,Z966,Z966⟩,(R u71 Z2018 71),(R u121 Z3059 121),(R Z5260 u109 109)⟩,⟨⟨(R u7 Z1148 7),Z7275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u12 Z2258 12),Z3715,Z5386⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5628 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1485 93),Z2662,Z4362⟩,⟨⟨(R u7 Z714 7),(R Z5855 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u36 Z1824 36),Z2888,(R Z5096 u114 114)⟩,⟨⟨(R u28 Z988 28),Z6866,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u121 Z2125 121),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5290 u109 109)⟩,⟨⟨Z1205,Z7586,Z1205,Z1205⟩,(R Z2318 u46 46),Z3763,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5462,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u93 Z1274 93) 121),(R (R Z2477 u46 46) u64 64),Z3840⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1617 28),(R u36 Z2686 36),Z4722⟩,⟨⟨(R u65 Z851 65),(R Z6713 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1903,(R u121 Z2949 121),(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R u93 Z1060 93),(R Z6898 u74 74),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2216,Z3519,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5493 u63 63) u127 127),Z141,Z141⟩,Z1386,Z2570,Z3881⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5784,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,Z1706,Z2758,(R Z4946 u114 114)⟩,⟨⟨(R Z914 u114 114),Z6760,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1975,(R u126 (R u121 Z2997 121) 126),Z5217⟩,⟨⟨(R Z1124 u94 94),(R Z7168 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2243,Z3653,Z5370⟩⟩,⟨⟨⟨Z267,(R (R Z5607 u63 63) u127 127),Z267,Z267⟩,(R u28 (R u12 Z1404 12) 28),Z2645,(R Z4290 u114 114)⟩,⟨⟨Z652,(R Z5829 u109 109),Z652,Z652⟩,Z1805,(R Z2851 u63 63),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨Z971,Z6814,Z971,Z971⟩,(R u71 Z2023 71),(R Z3092 u64 64),Z5268⟩,⟨⟨(R u71 Z1163 71),Z7287,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u36 (R u12 Z2262 12) 36),Z3722,(R Z5393 u109 109)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5639 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2666,Z4546⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u36 Z1829 36),Z2917,(R Z5121 u114 114)⟩,⟨⟨Z1002,(R Z6875 u104 104),Z1002,Z1002⟩,Z2151,Z3335,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩,⟨⟨Z1217,(R Z7798 u104 104),Z1217,Z1217⟩,(R u126 Z2390 126),Z3780,(R (R Z5417 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5437 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1225,(R Z7823 u104 104),Z1225,Z1225⟩,Z2402,Z3805⟩,⟨⟨(R u71 Z332 71),(R (R Z5649 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u62 Z1516 62),(R u36 Z2672 36),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z804,(R (R Z5868 u63 63) u127 127),Z804,Z804⟩,(R u36 Z1836 36),(R (R Z2930 u104 104) u128 128),(R Z5149 u109 109)⟩,⟨⟨Z1015,(R Z6886 u74 74),Z1015,Z1015⟩,(R Z2162 u46 46),Z3386,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5470,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1288,(R (R Z2501 u104 104) u128 128),Z3861⟩,⟨⟨(R u65 Z428 65),(R (R Z5749 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2713 u100 100) u114 114),Z4905⟩,⟨⟨Z875,(R Z6741 u74 74),Z875,Z875⟩,Z1925,(R u121 Z2956 121),Z5199⟩,⟨⟨Z1078,(R Z7049 u74 74),Z1078,Z1078⟩,Z2224,Z3546,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5502 u63 63) u127 127),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1392 u92 92),Z2613,Z4130⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5793 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,Z1729,(R Z2771 u125 125),Z4956⟩,⟨⟨Z938,Z6793,Z938,Z938⟩,(R u7 Z1987 7),(R u57 Z3022 57),Z5237⟩,⟨⟨(R u7 Z1135 7),Z7265,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2249 12),Z3677,(R Z5376 u114 114)⟩⟩,⟨⟨⟨Z294,Z5614,Z294,Z294⟩,(R u28 Z1409 28),Z2652,Z4326⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R Z1816 u100 100),(R Z2873 u127 127),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u28 Z978 28),Z6854,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2054,(R (R Z3123 u92 92) u128 128),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7496 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2289 u100 100),Z3739,(R Z5403 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5442 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1231,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3826⟩,⟨⟨(R u7 Z342 7),Z5715,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1553,(R u36 Z2678 36),(R Z4686 u114 114)⟩,⟨⟨Z811,(R (R Z5872 u63 63) u127 127),Z811,Z811⟩,(R u36 Z1844 36),(R u57 Z2940 57),(R Z5168 u109 109)⟩,⟨⟨(R Z1021 u92 92),(R Z6890 u74 74),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2186 u74 74),Z3446,Z5317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5478,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1336 u92 92) u94 94),(R u57 Z2512 57),Z3873⟩,⟨⟨(R u12 Z453 12),(R Z5764 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u65 Z1689 65),(R (R Z2718 u100 100) u114 114),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z891,(R Z6746 u74 74),Z891,Z891⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2963 121),Z5206⟩,⟨⟨(R Z1098 u54 54),(R (R Z7147 u74 74) u104 104),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2234,Z3568,Z5350⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u28 (R u12 Z1397 12) 28),Z2632,Z4190⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R Z1760 u100 100),(R u126 Z2812 126),Z4964⟩,⟨⟨Z950,Z6802,Z950,Z950⟩,(R u7 Z1996 7),(R u121 Z3047 121),Z5244⟩,⟨⟨(R u7 Z1143 7),Z7270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u12 Z2255 12),Z3710,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5621,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u28 (R u12 Z1413 12) 28),Z2658,Z4350⟩,⟨⟨(R u7 Z707 7),Z5850,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1821 36),Z2878,(R (R Z5087 u63 63) u127 127)⟩,⟨⟨(R u28 Z984 28),Z6861,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2112 121),(R u62 Z3190 62),(R (R Z5286 u109 109) u114 114)⟩,⟨⟨Z1193,Z7548,Z1193,Z1193⟩,(R (R Z2294 u76 76) u100 100),Z3759,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5459,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1239 57),Z2454,Z3830⟩,⟨⟨(R u71 Z362 71),(R Z5728 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1604 u79 79) u127 127),(R u36 Z2682 36),Z4698⟩,⟨⟨(R u65 Z840 65),(R Z6163 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1897,(R u57 Z2946 57),(R (R (R Z5182 u63 63) u114 114) u127 127)⟩,⟨⟨Z1046,(R Z6895 u74 74),Z1046,Z1046⟩,Z2207,Z3501,Z5322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5485 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1347 28),(R u121 Z2548 121),Z3877⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5773 u63 63) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u65 Z1701 65),(R Z2741 u54 54),Z4942⟩,⟨⟨Z904,Z6756,Z904,Z904⟩,(R Z1971 u104 104),(R u62 (R u57 Z2971 57) 62),Z5212⟩,⟨⟨Z1115,(R Z7154 u74 74),Z1115,Z1115⟩,Z2240,Z3619,(R Z5365 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5600 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u28 Z1401 28),Z2642,Z4262⟩,⟨⟨(R Z625 u29 29),(R Z5821 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1765,Z2825,(R Z5015 u114 114)⟩,⟨⟨Z968,Z6811,Z968,Z968⟩,(R u71 Z2019 71),(R u121 Z3060 121),(R Z5262 u114 114)⟩,⟨⟨(R u7 Z1149 7),(R Z7283 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u36 Z2259 36),Z3716,Z5387⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5630 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u93 Z1487 93),Z2663,Z4364⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z1825 36),(R (R Z2899 u54 54) u64 64),Z5098⟩,⟨⟨(R u28 Z990 28),Z6867,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2131 u109 109),Z3321,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩,⟨⟨Z1207,Z7605,Z1207,Z1207⟩,(R Z2320 u46 46),Z3775,(R (R Z5414 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5463 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1276 121),(R (R Z2478 u46 46) u64 64),Z3854⟩,⟨⟨(R u71 Z368 71),Z5736,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1623 28),Z2697,Z4724⟩,⟨⟨(R u65 Z853 65),Z6723,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1919 u109 109),(R u121 Z2951 121),Z5193⟩,⟨⟨(R u93 Z1067 93),(R Z6899 u74 74),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2219,Z3527,Z5341⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5494 u114 114),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1388 u92 92),(R Z2581 u54 54),Z4058⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5785 u63 63) u127 127),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,Z1712,Z2761,Z4949⟩,⟨⟨(R Z915 u114 114),Z6761,(R Z915 u114 114),(R Z915 u114 114)⟩,(R Z1976 u104 104),(R u126 (R u121 Z2998 121) 126),Z5218⟩,⟨⟨(R Z1127 u94 94),Z7198,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u36 Z2244 36),Z3658,Z5371⟩⟩,⟨⟨⟨Z288,Z5608,Z288,Z288⟩,(R u28 Z1405 28),Z2646,Z4306⟩,⟨⟨Z655,(R (R (R Z5831 u63 63) u109 109) u127 127),Z655,Z655⟩,Z1808,Z2857,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),Z6816,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u36 Z2041 36),Z3105,(R Z5269 u109 109)⟩,⟨⟨(R u71 Z1165 71),(R Z7372 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2269,Z3733,(R Z5394 u109 109)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5641 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2667,Z4582⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u36 Z1830 36),(R (R Z2925 u104 104) u128 128),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨Z1003,(R Z6876 u104 104),Z1003,Z1003⟩,(R Z2157 u46 46),Z3337,Z5305⟩,⟨⟨Z1219,Z7799,Z1219,Z1219⟩,(R u126 Z2391 126),Z3782,Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5439,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1226,(R Z7825 u104 104),Z1226,Z1226⟩,Z2405,Z3806⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5650,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u62 Z1518 62),(R u36 Z2674 36),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5869,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R u36 Z1837 36),(R u57 Z2933 57),Z5153⟩,⟨⟨(R Z1017 u92 92),(R Z6887 u74 74),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2164,Z3388,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5471,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1299 28),(R (R Z2504 u104 104) u128 128),Z3863⟩,⟨⟨(R u65 Z431 65),(R (R Z5752 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z2715 u100 100) u114 114),Z4906⟩,⟨⟨Z877,(R (R Z6743 u74 74) u104 104),Z877,Z877⟩,Z1928,(R u121 Z2957 121),(R Z5200 u109 109)⟩,⟨⟨Z1081,(R Z7143 u74 74),Z1081,Z1081⟩,Z2225,Z3547,Z5347⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5503,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1393,Z2619,(R Z4166 u114 114)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,Z1743,(R u126 Z2800 126),Z4957⟩,⟨⟨Z940,Z6795,Z940,Z940⟩,(R u7 Z1990 7),(R u57 Z3032 57),Z5238⟩,⟨⟨(R u7 Z1137 7),Z7266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u36 (R u12 Z2251 12) 36),Z3696,Z5378⟩⟩,⟨⟨⟨Z295,Z5615,Z295,Z295⟩,(R u28 (R u12 Z1410 12) 28),Z2655,Z4334⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1817,Z2874,Z5073⟩,⟨⟨(R u28 Z979 28),Z6856,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u57 Z2086 57),(R u62 (R u57 Z3129 57) 62),(R Z5277 u109 109)⟩,⟨⟨(R u71 Z1174 71),Z7498,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2290 u76 76) u100 100),Z3741,(R Z5405 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5455,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1232,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3827⟩,⟨⟨(R u7 Z343 7),(R (R Z5716 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1580 93),Z2679,(R Z4688 u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z6030 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,(R u57 Z2942 57),(R Z5170 u109 109)⟩,⟨⟨(R Z1022 u92 92),(R Z6892 u74 74),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z2187 u74 74),Z3449,Z5318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5479,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1337 u74 74) u92 92) u94 94),(R u57 Z2518 57),Z3874⟩,⟨⟨(R u12 Z456 12),(R Z5766 u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u65 Z1692 65),Z2719,Z4937⟩,⟨⟨Z892,Z6749,Z892,Z892⟩,(R (R Z1949 u46 46) u54 54),(R (R u121 Z2964 121) u125 125),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R Z1102 u54 54),(R Z7148 u74 74),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2235,Z3570,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5507 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u28 Z1398 28),Z2634,(R Z4230 u114 114)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5813 u63 63) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z2813 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z952,Z6804,Z952,Z952⟩,(R u7 Z1997 7),(R u121 Z3048 121),Z5245⟩,⟨⟨(R u7 Z1145 7),(R Z7273 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u36 Z2256 36),Z3712,(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z5624 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u28 (R u12 Z1414 12) 28),Z2659,Z4354⟩,⟨⟨(R u7 Z710 7),(R (R Z5852 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u36 Z1822 36),Z2884,Z5089⟩,⟨⟨(R u28 Z985 28),(R Z6864 u104 104),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u121 Z2119 121),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5288 u109 109)⟩,⟨⟨Z1197,(R Z7557 u104 104),Z1197,Z1197⟩,Z2310,Z3760,(R (R Z5411 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5460,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1265 121),Z2463,Z3833⟩,⟨⟨(R u71 Z363 71),(R Z5729 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1606,(R u36 Z2683 36),Z4702⟩,⟨⟨(R u65 Z843 65),(R Z6331 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1898,(R u57 Z2947 57),Z5188⟩,⟨⟨(R Z1049 u29 29),(R (R Z6896 u74 74) u104 104),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2212,Z3505,Z5323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5486 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1349 28),(R u121 Z2550 121),Z3878⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R u65 Z1703 65),(R Z2744 u54 54),Z4943⟩,⟨⟨(R Z912 u114 114),Z6757,(R Z912 u114 114),(R Z912 u114 114)⟩,(R Z1972 u104 104),(R u62 (R u57 Z2972 57) 62),Z5213⟩,⟨⟨Z1118,(R Z7156 u74 74),Z1118,Z1118⟩,Z2241,Z3620,(R Z5367 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5602 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u28 (R u12 Z1402 12) 28),Z2643,Z4274⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u36 Z1773 36),Z2826,Z5019⟩,⟨⟨Z969,Z6812,Z969,Z969⟩,(R u71 Z2021 71),Z3071,Z5266⟩,⟨⟨(R u71 Z1158 71),(R Z7284 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u36 (R u12 Z2260 12) 36),Z3718,Z5388⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2664,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1827 36),(R (R Z2900 u54 54) u64 64),Z5100⟩,⟨⟨Z997,Z6868,Z997,Z997⟩,Z2136,Z3326,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1212,Z7615,Z1212,Z1212⟩,(R u126 Z2386 126),Z3776,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5464,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1277 121),(R (R Z2480 u46 46) u64 64),Z3858⟩,⟨⟨Z387,(R (R (R Z5742 u63 63) u114 114) u127 127),Z387,Z387⟩,(R Z1630 u64 64),Z2699,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6731 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1921 u109 109),(R u121 Z2952 121),Z5195⟩,⟨⟨Z1072,(R Z6900 u74 74),Z1072,Z1072⟩,Z2220,Z3531,Z5342⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5496 u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1389 u92 92),(R Z2582 u54 54),Z4082⟩,⟨⟨(R u12 Z551 12),(R (R Z5787 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u36 Z1723 36),Z2764,Z4950⟩,⟨⟨(R Z916 u114 114),Z6762,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1977,Z3018,Z5220⟩,⟨⟨(R Z1128 u94 94),Z7212,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2245,Z3663,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5609 u109 109),Z290,Z290⟩,(R u28 (R u12 Z1406 12) 28),Z2647,Z4308⟩,⟨⟨Z663,(R Z5833 u109 109),Z663,Z663⟩,(R Z1813 u100 100),Z2863,Z5057⟩,⟨⟨(R u28 Z975 28),Z6817,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u36 Z2042 36),(R (R Z3119 u92 92) u128 128),(R Z5271 u114 114)⟩,⟨⟨(R u71 Z1167 71),Z7462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2271,Z3735,(R Z5395 u109 109)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R u93 Z1499 93) u125 125),Z2668,Z4614⟩,⟨⟨Z798,(R (R Z5865 u63 63) u127 127),Z798,Z798⟩,(R u36 Z1831 36),(R Z2926 u128 128),(R Z5140 u109 109)⟩,⟨⟨Z1006,Z6878,Z1006,Z1006⟩,(R Z2159 u46 46),Z3382,Z5308⟩,⟨⟨Z1221,Z7801,Z1221,Z1221⟩,(R u126 Z2393 126),Z3784,Z5433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1228,Z7827,Z1228,Z1228⟩,Z2423,Z3823⟩,⟨⟨Z334,(R (R Z5651 u63 63) u127 127),Z334,Z334⟩,(R u62 Z1519 62),(R u36 Z2676 36),(R Z4674 u114 114)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5870 u63 63) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R u36 Z1839 36),(R u57 Z2938 57),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R Z1018 u92 92),(R Z6888 u74 74),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2183,Z3443,Z5314⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5472 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1302 28),(R (R Z2506 u104 104) u128 128),Z3866⟩,⟨⟨(R Z436 u74 74),(R Z5753 u109 109),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u1 Z1666 1),(R (R Z2716 u100 100) u114 114),Z4927⟩,⟨⟨Z879,(R Z6744 u74 74),Z879,Z879⟩,Z1931,(R u121 Z2961 121),Z5204⟩,⟨⟨Z1082,(R Z7145 u74 74),Z1082,Z1082⟩,Z2226,Z3550,Z5348⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5504,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u28 Z1395 28),Z2620,Z4182⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5800,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,Z1756,(R u126 Z2806 126),(R Z4960 u114 114)⟩,⟨⟨Z942,Z6799,Z942,Z942⟩,(R u7 Z1992 7),(R u57 Z3034 57),(R Z5239 u109 109)⟩,⟨⟨(R u7 Z1139 7),(R Z7267 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2252 12),Z3707,Z5379⟩⟩,⟨⟨⟨Z296,(R (R Z5616 u63 63) u127 127),Z296,Z296⟩,(R u28 (R u12 Z1411 12) 28),Z2656,Z4342⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5848,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u36 Z1819 36),(R Z2876 u127 127),(R Z5080 u109 109)⟩,⟨⟨Z980,(R Z6858 u104 104),Z980,Z980⟩,(R u57 Z2089 57),(R u62 (R u57 Z3130 57) 62),Z5283⟩,⟨⟨(R u71 Z1175 71),Z7499,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2292 u76 76) u100 100),Z3756,(R Z5406 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5456 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1233,(R (R Z2452 u79 79) u127 127),Z3828⟩,⟨⟨(R u7 Z344 7),(R Z5717 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1581 93),(R u36 Z2680 36),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z6138 u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1879,(R u57 Z2943 57),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩,⟨⟨Z1023,(R Z6893 u74 74),Z1023,Z1023⟩,Z2189,Z3456,(R Z5319 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5480 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,(R u121 Z2544 121),Z3875⟩,⟨⟨Z459,(R (R (R Z5767 u63 63) u109 109) u127 127),Z459,Z459⟩,(R u65 Z1698 65),Z2735,Z4939⟩,⟨⟨Z901,Z6750,Z901,Z901⟩,(R (R Z1950 u46 46) u54 54),(R u62 (R u57 Z2966 57) 62),Z5209⟩,⟨⟨Z1103,(R Z7150 u74 74),Z1103,Z1103⟩,Z2237,Z3613,Z5363⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5508 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u28 Z1399 28),Z2637,Z4246⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5815 u63 63) u127 127),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,(R (R Z1762 u100 100) u114 114),(R u126 Z2818 126),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z964,Z6806,Z964,Z964⟩,(R u71 Z2016 71),(R u121 Z3058 121),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7274,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 (R u12 Z2257 12) 36),Z3713,(R Z5384 u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5626 u109 109) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1484 93),Z2660,Z4358⟩,⟨⟨(R u7 Z713 7),(R Z5854 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u36 Z1823 36),Z2885,Z5095⟩,⟨⟨(R u28 Z987 28),Z6865,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2123 121),(R u126 Z3204 126),(R Z5289 u109 109)⟩,⟨⟨Z1203,(R Z7583 u104 104),Z1203,Z1203⟩,(R Z2316 u46 46),Z3762,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5461,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 (R u93 Z1268 93) 121),(R (R Z2475 u46 46) u64 64),Z3837⟩,⟨⟨(R u71 Z365 71),(R Z5730 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1611 28),(R u36 Z2685 36),Z4704⟩,⟨⟨(R u65 Z849 65),Z6370,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1900,(R u57 Z2948 57),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨(R u93 Z1058 93),(R Z6897 u74 74),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2213,Z3506,Z5325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1384,(R u121 Z2551 121),Z3879⟩,⟨⟨(R Z543 u76 76),(R (R Z5782 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,(R u65 Z1704 65),Z2757,(R Z4944 u109 109)⟩,⟨⟨(R Z913 u114 114),(R Z6759 u104 104),(R Z913 u114 114),(R Z913 u114 114)⟩,(R Z1974 u104 104),(R u126 (R u121 Z2992 121) 126),(R Z5216 u114 114)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7158 u74 74) u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2242,Z3644,Z5369⟩⟩,⟨⟨⟨Z247,Z5606,Z247,Z247⟩,(R u28 Z1403 28),Z2644,Z4278⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,Z1791,Z2848,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z970,(R Z6813 u104 104),Z970,Z970⟩,(R u71 Z2022 71),(R u28 Z3091 28),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z7285 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u12 Z2261 12),Z3719,(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5637 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2665,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z758,(R Z5860 u114 114),Z758,Z758⟩,(R u36 Z1828 36),(R (R Z2904 u54 54) u64 64),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z1000,(R Z6874 u104 104),Z1000,Z1000⟩,Z2145,Z3331,(R Z5299 u114 114)⟩,⟨⟨Z1213,(R Z7625 u104 104),Z1213,Z1213⟩,(R u126 Z2388 126),Z3778,(R (R Z5416 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5465 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 (R u93 Z1279 93) 121),Z2487,Z3859⟩,⟨⟨(R u65 Z424 65),Z5745,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1640,Z2701,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6733 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1922 u109 109),(R u121 Z2953 121),Z5197⟩,⟨⟨Z1076,(R Z7038 u74 74),Z1076,Z1076⟩,Z2221,Z3534,Z5343⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5497 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1390 u92 92),(R Z2585 u54 54),Z4114⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5788 u63 63) u127 127),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R u36 Z1724 36),(R Z2767 u125 125),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z917,Z6763,Z917,Z917⟩,(R u7 Z1981 7),(R u57 Z3020 57),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1129,Z7225,Z1129,Z1129⟩,(R u12 Z2246 12),Z3670,Z5373⟩⟩,⟨⟨⟨Z291,(R Z5611 u114 114),Z291,Z291⟩,(R u28 Z1407 28),Z2649,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,(R Z1814 u100 100),Z2864,Z5058⟩,⟨⟨Z976,(R Z6834 u104 104),Z976,Z976⟩,Z2044,(R (R Z3120 u92 92) u128 128),Z5273⟩,⟨⟨(R u71 Z1169 71),(R Z7463 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2274,Z3737,(R (R (R Z5396 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5646 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u62 Z1513 62),(R u36 Z2669 36),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z799,Z5866,Z799,Z799⟩,(R u36 Z1833 36),(R (R Z2928 u104 104) u128 128),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨Z1009,(R Z6884 u74 74),Z1009,Z1009⟩,Z2160,Z3384,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z1223,(R Z7808 u104 104),Z1223,Z1223⟩,(R u126 Z2394 126),Z3801,Z5434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16094 ok16094)
