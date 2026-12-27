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
private def s21895 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 810742497637990444) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 8265105231896812109908) (lf 3288719399) (lf 3288719399)) (node (lf 8120901719) (lf 972859988790345750) (lf 8120901719) (lf 8120901719)) (lf 3391845)) (node (node (lf 7527046280383705464964) (lf 7822257255745224917044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120705079) (lf 1117021358502264932) (lf 8120705079) (lf 8120705079)) (node (lf 61029808136231) (lf 8781559997477323096102) (lf 61029808136231) (lf 61029808136231)) (lf 11543863340)) (node (node (lf 102264984453258) (lf 9150449851752004452406) (lf 102264984453258) (lf 102264984453258)) (node (lf 6778691653) (lf 7969732104954111623176) (lf 6778691653) (lf 6778691653)) (node (lf 132507192058031) (lf 8560262136579375169606) (lf 132507192058031) (lf 132507192058031)) (lf 123154362826848)) (node (node (lf 8486285992611741450374) (lf 918839883140268096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495237412451287052) (lf 6272586616372495335436) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211535) (lf 10469720092))) (node (node (node (lf 7158066364012550996100) (lf 8486340038001930223660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 8634112170965712289876) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454570708) (lf 792721500716531744) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391859)) (node (node (lf 3288473613) (lf 918833286070501428) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 882780302010253320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 8781541985277836836906) (lf 66528037642343) (lf 66528037642343)) (lf 918834388870463542)) (node (node (lf 4228112407) (lf 8855401025763917086774) (lf 4228112407) (lf 4228112407)) (node (lf 963883583311200390) (lf 8560054936911655288840) (lf 963883583311200390) (lf 963883583311200390)) (lf 1657386792661942320) (lf 15436144742)) (node (node (lf 97318121824421) (lf 9150548936441364922432) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 6272613643467817746454) (lf 6375989319) (lf 6375989319)) (lf 3375405) (lf 9150395800859894513704))) (node (node (node (lf 581639) (lf 918828888695078956) (lf 581639) (lf 581639)) (node (lf 106114751733905) (lf 14362116182) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832738461) (lf 8781695102167609573408) (lf 14832738461) (lf 14832738461)) (lf 3506557)) (node (node (lf 14295474323) (lf 9150548929844295155764) (lf 14295474323) (lf 14295474323)) (node (lf 4094074909) (lf 7969624018563054534664) (lf 4094074909) (lf 4094074909)) (node (lf 136355549880550) (lf 8560172060188781084734) (lf 136355549880550) (lf 136355549880550)) (lf 12214919222)) (node (node (lf 2886000675) (lf 9150639002936354357302) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 8781505937789120135176) (lf 7047094341) (lf 7047094341)) (lf 958565) (lf 7084324429206577840156)) (node (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 7969741119849947774998) (lf 5839167571) (lf 5839167571)) (lf 3350935) (lf 105564391079976))) (node (node (node (lf 352267) (lf 11543461932) (lf 352267) (lf 352267)) (node (lf 11363716799950764785700) (lf 15704342618) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123709958095008) (lf 792724799251415078) (lf 123709958095008) (lf 123709958095008)) (lf 954855489039663144)) (node (node (lf 117659959222406) (lf 131953475846196) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362477601) (lf 7305604282303086018568) (lf 4362477601) (lf 4362477601)) (node (lf 129758144315562) (lf 7969885260326791331908) (lf 129758144315562) (lf 129758144315562)) (lf 1035944471588290644)) (node (node (lf 95119098552453) (lf 8634031091878768312378) (lf 95119098552453) (lf 95119098552453)) (node (lf 99739700883462732043010058) (lf 8560199052099731406856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007675) (lf 98966515908636)) (node (node (lf 26941055082509) (lf 1117004865827717196) (lf 26941055082509) (lf 26941055082509)) (node (lf 12617969311018801217558) (lf 855766397941694486) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3539285) (lf 1116985074618417192)))) (node (node (node (node (lf 1204357) (lf 6863008545114027376684) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 8191327228716233981974) (lf 66526963769429) (lf 66526963769429)) (lf 3539301)) (node (node (lf 1187979) (lf 102266661453876) (lf 1187979) (lf 1187979)) (node (lf 4362510377) (lf 16643981412) (lf 4362510377) (lf 4362510377)) (node (lf 131407277777095) (lf 8781695105466144456742) (lf 131407277777095) (lf 131407277777095)) (lf 864790093561856052)) (node (node (lf 1279055281669775386) (lf 918834386253217846) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 117111747289221) (lf 7010510420318724866056) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317913796782) (lf 8781695125257353756746) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15033524320)) (node (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 7969759128750899150860) (lf 990904631520952460) (lf 990904631520952460)) (lf 3490073) (lf 9150638988642703196188))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (node (lf 91880723694654925561987088) (lf 128657088397396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007638) (lf 855771895499833376) (lf 136354476007638) (lf 136354476007638)) (lf 3408249)) (node (node (lf 5436219409) (lf 112162266251316) (lf 5436219409) (lf 5436219409)) (node (lf 12752216234) (lf 87969185267744) (lf 12752216234) (lf 12752216234)) (node (lf 66528037642341) (lf 8560145030894435418160) (lf 66528037642341) (lf 66528037642341)) (lf 100064886997046)) (node (node (lf 4362346525) (lf 1080963973643976758) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 7453277314084833198088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507057856689) (lf 15704612970)) (node (node (lf 97318121808009) (lf 1053947873035239488) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714443) (lf 7453205264187376533526) (lf 16040714443) (lf 16040714443)) (lf 3244337) (lf 819747497869492264))) (node (node (node (lf 1630343) (lf 8265096202707324796972) (lf 1630343) (lf 1630343)) (node (lf 7084346957107568115856) (lf 128657222615126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123710025162959) (lf 8560036937906308562980) (lf 123710025162959) (lf 123710025162959)) (lf 100064618266635)) (node (node (lf 14295670917) (lf 1116991671688183860) (lf 14295670917) (lf 14295670917)) (node (lf 96111964126363120197550110) (lf 6124994647185017716744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136355549880488) (lf 8191246185913173721150) (lf 136355549880488) (lf 136355549880488)) (lf 102263641899066)) (node (node (lf 93469629776035) (lf 136351656640566) (lf 93469629776035) (lf 93469629776035)) (node (lf 7046995977) (lf 7969876220142187741192) (lf 7046995977) (lf 7046995977)) (lf 2040023) (lf 8633850931400998748188)) (node (node (lf 129205167022243) (lf 131954281152576) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531287650886656082) (lf 7231889371298733047830) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3293511) (lf 8633995053186144632872))) (node (node (node (lf 1400971) (lf 11543543852) (lf 1400971) (lf 1400971)) (node (lf 4228309015) (lf 8855473106447699329120) (lf 4228309015) (lf 4228309015)) (node (lf 7181475939) (lf 7453340380972290916390) (lf 7181475939) (lf 7181475939)) (lf 92368305684520)) (node (node (lf 270345) (lf 837769592960401462) (lf 270345) (lf 270345)) (node (lf 12953567408) (lf 7010483398720960593928) (lf 12953567408) (lf 12953567408)) (node (lf 15906726061) (lf 972885277557784644) (lf 15906726061) (lf 15906726061)) (lf 1008923973335646294)) (node (node (lf 774711505958748292) (lf 1116994970223067194) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129206509461699) (lf 1071931485487497224) (lf 129206509461699) (lf 129206509461699)) (lf 1941725) (lf 7084387479601361141788)) (node (node (lf 130304007577771) (lf 1035940071327170636) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564384967) (lf 8781505945485701529622) (lf 14564384967) (lf 14564384967)) (lf 3490135) (lf 1080956277062664232)))) (node (node (node (node (lf 1335431) (lf 8633895976193365557292) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 14227816532) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 8191102050933888303130) (lf 8120901717) (lf 8120901717)) (lf 3441003)) (node (node (lf 1433739) (lf 864790090541957172) (lf 1433739) (lf 1433739)) (node (lf 991285) (lf 131956831289446) (lf 991285) (lf 991285)) (node (lf 16040911015) (lf 7453340383171314171946) (lf 16040911015) (lf 16040911015)) (lf 1035926879670681652)) (node (node (lf 10537361549) (lf 7896161326730020814902) (lf 10537361549) (lf 10537361549)) (node (lf 116561454579844) (lf 747672310303211528) (lf 116561454579844) (lf 116561454579844)) (node (lf 1076488969238724782) (lf 1044957166320730192) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 136348502524004)) (node (node (lf 2751782921) (lf 8486457142587358347328) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097415308) (lf 8560145011103226118156) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3391773) (lf 6641602578033813061672))) (node (node (node (lf 13221601413) (lf 864785692495446060) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 1053959967663145046) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844703002650) (lf 7453367399271520305184) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506553)) (node (node (lf 10805715081) (lf 8486457135990288580660) (lf 10805715081) (lf 10805715081)) (node (lf 4362575931) (lf 6051162634893771505672) (lf 4362575931) (lf 4362575931)) (node (lf 7047258153) (lf 891809488611885104) (lf 7047258153) (lf 7047258153)) (lf 100064887078966)) (node (node (lf 123705863938193) (lf 9150593966940080570422) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294601) (lf 8781442887394336833544) (lf 4765294601) (lf 4765294601)) (lf 132507124957360) (lf 16644104312)) (node (node (lf 792726454291169416) (lf 9150593972437638709312) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1071978770998051014) (lf 8560009908611962896406) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3424565) (lf 100066832859176))) (node (node (node (lf 79174032212100) (lf 116559775957036) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 1117015860944044122) (lf 3691421747) (lf 3691421747)) (node (lf 14967029966) (lf 891802891542118436) (lf 14967029966) (lf 14967029966)) (lf 1035913685262712860)) (node (node (lf 116560313335940) (lf 1035926877187637300) (lf 116560313335940) (lf 116560313335940)) (node (lf 864796144299327662) (lf 7305586267904576503816) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13355992209000575549482) (lf 972881979022901310) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 12483387450)) (node (node (lf 55528357437477) (lf 864793389747929146) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159817) (lf 7453376393276635529224) (lf 7047159817) (lf 7047159817)) (lf 1761463) (lf 6715425576528734748700)) (node (node (lf 8633913990596238000266) (lf 8634031101774372962380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564368581) (lf 7969759134248457289750) (lf 14564368581) (lf 14564368581)) (lf 3457357) (lf 7896161319033439420456))) (node (node (node (lf 24740957888517) (lf 9150638997438796218412) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819292311) (lf 9150666047623862812768) (lf 12819292311) (lf 12819292311)) (node (lf 13134604255219359170596) (lf 7305793449980110340134) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 810742500255236140)) (node (node (lf 1269787) (lf 7527136373262611120182) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7969714090555602108424) (lf 13356277955) (lf 13356277955)) (node (lf 1080994218401956012) (lf 8560262135479863541828) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 14362402902)) (node (node (lf 1368103) (lf 8855473085556978401338) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 8560289124092278980616) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3350935) (lf 864776897073512476)) (node (node (lf 130303739076749) (lf 8634112166567665778764) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 7969876227838769135638) (lf 1777753) (lf 1777753)) (lf 3473755) (lf 131952670539816)))) (node (node (node (node (lf 1597579) (lf 7527109346167288709164) (lf 1597579) (lf 1597579)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (node (lf 991321) (lf 8191210137324945391642) (lf 991321) (lf 991321)) (lf 3408241)) (node (node (lf 1695919) (lf 9150449850652492824628) (lf 1695919) (lf 1695919)) (node (lf 991273) (lf 136355146301546) (lf 991273) (lf 991273)) (node (lf 1908841) (lf 7305793452179133595690) (lf 1908841) (lf 1908841)) (lf 12080701492)) (node (node (lf 990879889489084556) (lf 8855392018564662329398) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151171) (lf 6494019600652427411464) (lf 118211393151171) (lf 118211393151171)) (lf 62129856716849) (lf 1053968765970890854)) (node (node (lf 7046766629) (lf 963875879414054976) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 6272586621870053474326) (lf 6376005711) (lf 6376005711)) (lf 3162407) (lf 6715425583125804515368))) (node (node (node (lf 1105927) (lf 8855301941074556616748) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 8634085150467459645526) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101305037) (lf 1044923081460154400) (lf 15101305037) (lf 15101305037)) (lf 3391869)) (node (node (lf 1237139) (lf 116560312827956) (lf 1237139) (lf 1237139)) (node (lf 4362575925) (lf 7231754255613330292744) (lf 4362575925) (lf 4362575925)) (node (lf 136905372803303) (lf 7305793463174249873470) (lf 136905372803303) (lf 136905372803303)) (lf 1080963975187660854)) (node (node (lf 123156108116112) (lf 12214632502) (lf 123156108116112) (lf 123156108116112)) (node (lf 7047159879) (lf 855758701360300040) (lf 7047159879) (lf 7047159879)) (lf 811091) (lf 6715371533333206204444)) (node (node (lf 1044931881915941000) (lf 12885721152) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 7231871356900223533078) (lf 62128917192781) (lf 62128917192781)) (lf 3227961) (lf 8265006128515753967656))) (node (node (node (lf 92368641532036) (lf 117659287601196) (lf 92368641532036) (lf 92368641532036)) (node (lf 3959840787) (lf 819290) (lf 3959840787) (lf 3959840787)) (node (lf 1585320401054597152) (lf 7305676356389798494246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 10470121500)) (node (node (lf 5838921751) (lf 9150620987438333214772) (lf 5838921751) (lf 5838921751)) (node (lf 105015844192430) (lf 8191029983444245594120) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407411765419) (lf 8560262132181328658494) (lf 131407411765419) (lf 131407411765419)) (lf 12886040640)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 8560181037701221892104) (lf 1663051) (lf 1663051)) (lf 16712016089) (lf 7896017197248293535772)) (node (node (lf 26941055131661) (lf 963882476483821644) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 8781442895090918227990) (lf 48934106488855) (lf 48934106488855)) (lf 3391829) (lf 116559507521576))) (node (node (node (lf 112710479093893) (lf 136350985551916) (lf 112710479093893) (lf 112710479093893)) (node (lf 450613) (lf 1080990361923141732) (lf 450613) (lf 450613)) (node (lf 1892455) (lf 891803991053746214) (lf 1892455) (lf 1892455)) (lf 94567328858156)) (node (node (lf 102814874558611) (lf 864791190724673590) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 6272631650169745866760) (lf 1613893) (lf 1613893)) (node (lf 132507192090855) (lf 972886377069412422) (lf 132507192090855) (lf 132507192090855)) (lf 136348502523994)) (node (node (lf 100616656707747) (lf 9150666026733141884986) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 3383707) (lf 9150449837458353291292)) (node (node (lf 1062944631225090188) (lf 128656551526476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401685) (lf 8191246163922941165590) (lf 5973401685) (lf 5973401685)) (lf 3408225) (lf 7527082324569524437036))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855247897879028072492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 8486466160781729382484) (lf 4228259887) (lf 4228259887)) (node (lf 729175) (lf 999881586957221910) (lf 729175) (lf 729175)) (lf 3424613)) (node (node (lf 7527046286980976582794) (lf 7896044232040197341236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 450601) (lf 15704342628) (lf 450601) (lf 450601)) (node (lf 13208364209916567371846) (lf 972868784883367974) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 819754097288069172)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 6778560517) (lf 8560027915313891016712) (lf 6778560517) (lf 6778560517)) (node (lf 131407411994831) (lf 8560289158177139441734) (lf 131407411994831) (lf 131407411994831)) (lf 1035951068658057312)) (node (node (lf 8486322021408760414342) (lf 8265060184905422045248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495239061920055308) (lf 7010456379322219577356) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3244303) (lf 8486511165991677591580))) (node (node (node (lf 2483134469) (lf 8633913990591875072044) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 9150621005030519259220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159866687700) (lf 7969786161343779700768) (lf 123159866687700) (lf 123159866687700)) (lf 3424627)) (node (node (lf 5435957261) (lf 918833286741590068) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 720652914045222924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161895) (lf 8560262121186212380714) (lf 7584161895) (lf 7584161895)) (lf 954863185621057590)) (node (node (lf 6375596055) (lf 9150548930943806783542) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 8781415865796572561416) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657386792259289136) (lf 15436177510)) (node (node (lf 92919941079177) (lf 117660629778496) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 7010483406417541988374) (lf 7449862223) (lf 7449862223)) (lf 3457325) (lf 98967321215016))) (node (node (node (lf 1122439) (lf 9150503889449974857772) (lf 1122439) (lf 1122439)) (node (lf 132504104607913) (lf 9150621006130030886998) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008927826794610844) (lf 6494001601647080685604) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539325)) (node (node (lf 14295670931) (lf 117659824472116) (lf 14295670931) (lf 14295670931)) (node (lf 4094009373) (lf 5682272789415183171592) (lf 4094009373) (lf 4094009373)) (node (lf 131957033582760) (lf 8781532989073698357310) (lf 131957033582760) (lf 131957033582760)) (lf 12214951990)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 7305793433487435923464) (lf 5436383241) (lf 5436383241)) (lf 958549) (lf 7822194192156302082076)) (node (node (lf 129204361732267) (lf 9150639008433912496192) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 8191102048734865047574) (lf 6107603027) (lf 6107603027)) (lf 3408193) (lf 7822338313941447966760))) (node (node (node (lf 614411) (lf 123156845821996) (lf 614411) (lf 614411)) (node (lf 1482916) (lf 16107044954) (lf 1482916) (lf 1482916)) (node (lf 123709958062240) (lf 8560081975002093977638) (lf 123709958062240) (lf 123709958062240)) (lf 963862688294420520)) (node (node (lf 270359) (lf 136351522422836) (lf 270359) (lf 270359)) (node (lf 11806208975238779502624) (lf 7969687068957837836296) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 130857655943338) (lf 8191246189211708604484) (lf 130857655943338) (lf 130857655943338)) (lf 1080980467862077524)) (node (node (lf 99517145063557) (lf 9150539925943575281722) (lf 99517145063557) (lf 99517145063557)) (node (lf 113813212455107) (lf 972852292208951304) (lf 113813212455107) (lf 113813212455107)) (lf 1007677) (lf 7084369465202851627036)) (node (node (lf 11068316686594672508964) (lf 13690945612) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 122610110881991) (lf 7969849206241004863510) (lf 122610110881991) (lf 122610110881991)) (lf 3359063) (lf 8855446054063609479208)))) (node (node (node (node (lf 1335429) (lf 7084369473998944649260) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 116554944168020) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 8560262110191096102934) (lf 6510288981) (lf 6510288981)) (lf 3359079)) (node (node (lf 1187975) (lf 7527136372163099492404) (lf 1187975) (lf 1187975)) (node (lf 532533) (lf 8855491124144743727206) (lf 532533) (lf 532533)) (node (lf 15638257863) (lf 7969786166841337839658) (lf 15638257863) (lf 15638257863)) (lf 864790093830291508)) (node (node (lf 1279055281468424204) (lf 8633995060882726027318) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 116561924366530) (lf 7231871349203642138632) (lf 116561924366530) (lf 116561924366530)) (node (lf 8855513644349823500462) (lf 999917870841004112) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 126452897726564)) (node (node (lf 2751782949) (lf 7896161332227578953792) (lf 2751782949) (lf 2751782949)) (node (lf 1062962225558880396) (lf 792710505600253964) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195163) (lf 128653330300956))) (node (node (node (lf 13221568645) (lf 7527136367765052981292) (lf 13221568645) (lf 13221568645)) (node (lf 91882494582086001678942224) (lf 9150666041026793046100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 7969849211738563002400) (lf 136354476007636) (lf 136354476007636)) (lf 3424633)) (node (node (lf 9731940489) (lf 7896161325630509187124) (lf 9731940489) (lf 9731940489)) (node (lf 12752216218) (lf 855777395541000234) (lf 12752216218) (lf 12752216218)) (node (lf 7584161893) (lf 7305793455477668479024) (lf 7584161893) (lf 7584161893)) (lf 1008906381149601846)) (node (node (lf 6509830173) (lf 1116992771199811638) (lf 6509830173) (lf 6509830173)) (node (lf 5436399685) (lf 792708306576998408) (lf 5436399685) (lf 5436399685)) (lf 132507124990184) (lf 1117024658043895920)) (node (node (lf 128104984289445) (lf 1116998268757950528) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972615) (lf 720658409120333846) (lf 14966972615) (lf 14966972615)) (lf 3309873) (lf 8633895973994342301736))) (node (node (node (lf 1122313) (lf 954857685714108460) (lf 1122313) (lf 1122313)) (node (lf 8855234388183685070992) (lf 9150666042126304673878) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15034212566) (lf 7969759141945038684196) (lf 15034212566) (lf 15034212566)) (lf 819740903148535836)) (node (node (lf 98966516678788) (lf 12080332852) (lf 98966516678788) (lf 98966516678788)) (node (lf 106115691405495) (lf 6272568599774962565128) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925227) (lf 8560181067388035842110) (lf 1925227) (lf 1925227)) (lf 102263910334522)) (node (node (lf 1351717) (lf 7527136375461634375738) (lf 1351717) (lf 1351717)) (node (lf 7047159889) (lf 8191237149027105013768) (lf 7047159889) (lf 7047159889)) (lf 2039991) (lf 8855211860285916020764)) (node (node (lf 6862972516324592599178) (lf 136352327729216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531287650685304900) (lf 7305676347593705472022) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3408201) (lf 8855355982071061905448))) (node (node (node (lf 1663115) (lf 8634112148975479734316) (lf 1663115) (lf 1663115)) (node (lf 3691307031) (lf 126458870415456) (lf 3691307031) (lf 3691307031)) (node (lf 7181492323) (lf 7969849215037097885734) (lf 7181492323) (lf 7181492323)) (lf 1116985075625295912)) (node (node (lf 729121) (lf 8633913996089433210934) (lf 729121) (lf 729121)) (node (lf 12953567392) (lf 7231844327605877866504) (lf 12953567392) (lf 12953567392)) (node (lf 16175177933) (lf 999906875724660804) (lf 16175177933) (lf 16175177933)) (lf 1035945571099918422)) (node (node (lf 810740302977712260) (lf 12482986042) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 927853687049044106) (lf 8191327221019652587528) (lf 927853687049044106) (lf 927853687049044106)) (lf 1933532) (lf 8633913981795782049820)) (node (node (lf 130303739125925) (lf 1053954470105088076) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441649815) (lf 7305793441184017317910) (lf 119311441649815) (lf 119311441649815)) (lf 3359067) (lf 1116985074618499112)))) (node (node (node (node (lf 1597575) (lf 9150404810258172526636) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 1008922871475208276) (lf 12819243183) (lf 12819243183)) (node (lf 8120967257) (lf 7010528444612839030810) (lf 8120967257) (lf 8120967257)) (lf 3457387)) (node (node (lf 1695883) (lf 864790091213045812) (lf 1695883) (lf 1695883)) (node (lf 532521) (lf 136354877866086) (lf 532521) (lf 532521)) (node (lf 131407143297191) (lf 7969849217236121141290) (lf 131407143297191) (lf 131407143297191)) (lf 1080962875944468532)) (node (node (lf 14832345243) (lf 954863182601158710) (lf 14832345243) (lf 14832345243)) (node (lf 116561924366468) (lf 7969741112153366380552) (lf 116561924366468) (lf 116561924366468)) (node (lf 1974385) (lf 1071984262045827152) (lf 1974385) (lf 1974385)) (lf 136348770959460)) (node (node (lf 7046766631) (lf 8634031095177303195712) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 8781505939988143390732) (lf 1695823) (lf 1695823)) (lf 3490077) (lf 6715389554328785485864))) (node (node (node (lf 1351813) (lf 864785693166534700) (lf 1351813) (lf 1351813)) (node (lf 106114751783081) (lf 1080981565830021206) (lf 106114751783081) (lf 106114751783081)) (node (lf 12765696389844702937114) (lf 882793493264105504) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3187075)) (node (node (lf 11879456905) (lf 8634031088580233429044) (lf 11879456905) (lf 11879456905)) (node (lf 4094124085) (lf 6272523563778688778248) (lf 4094124085) (lf 4094124085)) (node (lf 8121098345) (lf 972874282441506864) (lf 8121098345) (lf 8121098345)) (lf 1035927979182309430)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352519) (lf 7231979435594699227144) (lf 5973352519) (lf 5973352519)) (lf 132506990739632) (lf 16644137080)) (node (node (lf 1044931881915957412) (lf 123158187999296) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583965263) (lf 8781370837496880168982) (lf 7583965263) (lf 7583965263)) (lf 3473717) (lf 102265856147496))) (node (node (node (lf 756683911430455428) (lf 963864884297777196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959857203) (lf 15033172058) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 7969885242734605287460) (lf 1843297) (lf 1843297)) (lf 1080949681536499740)) (node (node (lf 116560313417860) (lf 1080962874132430900) (lf 116560313417860) (lf 116560313417860)) (node (lf 105565935583414) (lf 7453160220494521352200) (lf 105565935583414) (lf 105565935583414)) (node (lf 13355992207350703931434) (lf 1044939574134571070) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1035933476740448320)) (node (node (lf 55528894308389) (lf 8486367067296275890234) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532535098593296452) (lf 891787498379329544) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 136354878636214) (lf 6862999529118679597084)) (node (node (lf 8633913991695749628042) (lf 8855392030659290234956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804037) (lf 8191120063133374562326) (lf 14832804037) (lf 14832804037)) (lf 3490125) (lf 954855486019764264))) (node (node (node (lf 42334217805837) (lf 128654404042796) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465886920854) (lf 131956428636256) (lf 104465886920854) (lf 104465886920854)) (node (lf 107598678058756990325784612) (lf 882796791798988838) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 819749699241558060)) (node (node (lf 50031738724379) (lf 7822284278442500816950) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8191075019440519381000) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 8781695121958818873412) (lf 1957999) (lf 1957999)) (lf 14362435670)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 8781695088973470040072) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3416479) (lf 8486367050803601473564)) (node (node (lf 792728653582860428) (lf 8855473095452583051340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 8560172038198548529174) (lf 53332287348821) (lf 53332287348821)) (lf 3490139) (lf 136350717116456)))) (node (node (node (node (lf 1335443) (lf 7822257251347178405932) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 1053958868151599188) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509781) (lf 882790194729222170) (lf 123709622509781) (lf 123709622509781)) (lf 3457393)) (node (node (lf 927837190414745734) (lf 105565196386356) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11511308769138041061416) (lf 136355548954736) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 62129454243941) (lf 882798990822244394) (lf 62129454243941) (lf 62129454243941)) (lf 12080734260)) (node (node (lf 2080595991) (lf 9150539923744552026166) (lf 2080595991) (lf 2080595991)) (node (lf 127007486173379) (lf 7305676339897124077576) (lf 127007486173379) (lf 127007486173379)) (lf 62129454063665) (lf 1080990363466727526)) (node (node (lf 3288670217) (lf 8265105220901695832128) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 7010456384819777716246) (lf 7449747535) (lf 7449747535)) (lf 3227943) (lf 7084360464600666636328))) (node (node (node (lf 73735) (lf 9150449846254446313516) (lf 73735) (lf 73735)) (node (lf 132503030833321) (lf 9150593984532266614870) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101304989) (lf 1071944679627030560) (lf 15101304989) (lf 15101304989)) (lf 3416479)) (node (node (lf 1269907) (lf 963869282344288308) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 7305541231908302716936) (lf 4362575917) (lf 4362575917)) (node (lf 132506789404841) (lf 7453367415764194721854) (lf 132506789404841) (lf 132506789404841)) (lf 1080963975456096310)) (node (node (lf 123158188531868) (lf 8855473083357955145782) (lf 123158188531868) (lf 123158188531868)) (node (lf 5973270537) (lf 7969849198544423469064) (lf 5973270537) (lf 5973270537)) (lf 811059) (lf 9150341751067296202780)) (node (node (lf 1400875) (lf 8634112159970596012096) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 7305658333195195957270) (lf 7584096337) (lf 7584096337)) (lf 3359035) (lf 864783494143279144))) (node (node (node (lf 1138699) (lf 1008900880974168108) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1080990361923141722) (lf 1482805) (lf 1482805)) (node (lf 123710025179297) (lf 7453250308979743342630) (lf 123710025179297) (lf 123710025179297)) (lf 810740300963545128)) (node (node (lf 100065692762246) (lf 126455917625396) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 8559964864919107715080) (lf 1581121) (lf 1581121)) (node (lf 130857723322570) (lf 8781650082664010203198) (lf 130857723322570) (lf 130857723322570)) (lf 1117004866834595916)) (node (node (lf 99517145063587) (lf 7822338323837052616762) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 8781541966586139164680) (lf 58829979623499) (lf 58829979623499)) (lf 16712007896) (lf 8633886960198017777692)) (node (node (lf 33538124898341) (lf 9150548943038434689100) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232641372183) (lf 7231979443291280621590) (lf 52232641372183) (lf 52232641372183)) (lf 3424597) (lf 963862685274521640))) (node (node (node (lf 112711552966797) (lf 819754094939258932) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120623157) (lf 1117019159478976612) (lf 8120623157) (lf 8120623157)) (node (lf 61029942616135) (lf 7969885243834116915238) (lf 61029942616135) (lf 61029942616135)) (lf 1035922481624170540)) (node (node (lf 85772310036618) (lf 8486367065097252634678) (lf 85772310036618) (lf 85772310036618)) (node (lf 6778560579) (lf 6493992579054663139336) (lf 6778560579) (lf 6778560579)) (node (lf 132507192090831) (lf 999907975236288582) (lf 132507192090831) (lf 132507192090831)) (lf 136348770959450)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 675616915288408076) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 105563585773596)) (node (node (lf 1062946280693858444) (lf 9150666036628746534988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288983) (lf 8560181045397803286550) (lf 6510288983) (lf 6510288983)) (lf 3440993) (lf 7822230229749414133804))))) (node (node (node (node (node (lf 1106053) (lf 9150395803058917769260) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 8634040113371674230868) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 1044917583902015510) (lf 8120901719) (lf 8120901719)) (lf 3457381)) (node (node (lf 7527046286980775231620) (lf 8633913994989921583156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120623145) (lf 1117024657037197412) (lf 8120623145) (lf 8120623145)) (node (lf 13208337187768711561254) (lf 1044926379995037734) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 819754097556504628)) (node (node (lf 18143888236557) (lf 7822338321638029361206) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 6272640657369000624136) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411994799) (lf 8781695123058330501190) (lf 131407411994799) (lf 131407411994799)) (lf 1117015862219309152)) (node (node (lf 8486322024707362447494) (lf 918839883811356736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 130305886822541) (lf 7453178237092054122508) (lf 130305886822541) (lf 130305886822541)) (lf 3293455) (lf 9150593952646429409308))) (node (node (node (lf 9463472261) (lf 8855274919476792344620) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570708) (lf 8781442900588476366880) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3506547)) (node (node (lf 3288473609) (lf 8855355988668131672116) (lf 3288473609) (lf 3288473609)) (node (lf 94905178115550791936065562) (lf 720652914447876108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8121032807) (lf 7231979457584931782704) (lf 8121032807) (lf 8121032807)) (lf 954863185889493046)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575395639430) (lf 7231916385199915925512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107241) (lf 1117021359777448042)) (node (node (lf 128104447402149) (lf 1008911876090445888) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 7231844335302459260950) (lf 13893198023) (lf 13893198023)) (lf 3522861) (lf 7084369471799921393704))) (node (node (node (lf 1237127) (lf 112161729380396) (lf 1237127) (lf 1237127)) (node (lf 132503030800529) (lf 126458199326806) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826911) (lf 747687703466000420) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 12147990661) (lf 98962758123572) (lf 12147990661) (lf 12147990661)) (node (lf 1564735) (lf 5903633718300100444168) (lf 1564735) (lf 1564735)) (node (lf 136355080093864) (lf 891817185193279550) (lf 136355080093864) (lf 136355080093864)) (lf 918836587893719098)) (node (node (lf 11476967587) (lf 9150666024534118629430) (lf 11476967587) (lf 11476967587)) (node (lf 7047159877) (lf 7453367386077380771848) (lf 7047159877) (lf 7047159877)) (lf 958517) (lf 774704904525938716)) (node (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 8781397859094644441110) (lf 6107619411) (lf 6107619411)) (lf 3522881) (lf 8265060171711282511912))) (node (node (node (lf 1155211) (lf 1053936877919043628) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 16643981402) (lf 1499191) (lf 1499191)) (node (lf 123709823844512) (lf 7231979452087373643814) (lf 123709823844512) (lf 123709823844512)) (lf 1008898684568207400)) (node (node (lf 188425) (lf 7084387493895012302902) (lf 188425) (lf 188425)) (node (lf 106115691323553) (lf 8559982879317617229832) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177963) (lf 8560181070686570725444) (lf 16175177963) (lf 16175177963)) (lf 1117009264881107028)) (node (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509478091) (lf 999873890375827464) (lf 129206509478091) (lf 129206509478091)) (lf 958525) (lf 9150404801462079504412)) (node (node (lf 11068316686594672459788) (lf 9150593979034708475980) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14967054551) (lf 8191210135125922136086) (lf 14967054551) (lf 14967054551)) (lf 3408215) (lf 9150593959243499175976)))) (node (node (node (node (lf 1597573) (lf 7822239236948668891180) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 1035944469373599828) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 6272640667264605274138) (lf 8120901717) (lf 8120901717)) (lf 3359083)) (node (node (lf 1433745) (lf 7822284277342989189172) (lf 1433745) (lf 1433745)) (node (lf 8120705077) (lf 9150639029324633423974) (lf 8120705077) (lf 8120705077)) (node (lf 128108608413863) (lf 7231979454286396899370) (lf 128108608413863) (lf 128108608413863)) (lf 963869285364187188)) (node (node (lf 1279055281669775372) (lf 9150503894947532996662) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 954875284410613892) (lf 7305658325498614562824) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080995317913600174) (lf 1044953867785797712) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 128651921014884)) (node (node (lf 3288670247) (lf 8265096213702441074752) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472097464460) (lf 7969786150348663422988) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3277083) (lf 9150666010240467468316))) (node (node (node (lf 1155205) (lf 7822284272944942678060) (lf 1155205) (lf 1155205)) (node (lf 91882494649641645491159056) (lf 131955623329876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232909840411) (lf 8191210140623480274976) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 10805715085) (lf 954862083089530932) (lf 10805715085) (lf 10805715085)) (node (lf 104466155389082) (lf 1071984262515638376) (lf 104466155389082) (lf 104466155389082)) (node (lf 8121032805) (lf 882802289357127728) (lf 8121032805) (lf 8121032805)) (lf 1008906381418037302)) (node (node (lf 6510092321) (lf 12214550582) (lf 6510092321) (lf 6510092321)) (node (lf 5973270597) (lf 7969786148149640167432) (lf 5973270597) (lf 5973270597)) (lf 1085498367919587504) (lf 1117024658312331376)) (node (node (lf 128104447385737) (lf 12885639232) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 7969714098252183502870) (lf 16040714439) (lf 16040714439)) (lf 3326257) (lf 8855256902879259574312))) (node (node (node (lf 92918464454789) (lf 8486457131592242069548) (lf 92918464454789) (lf 92918464454789)) (node (lf 8855301943827497320592) (lf 131955757547606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034212558) (lf 7969786163542802956324) (lf 15034212558) (lf 15034212558)) (lf 819740903416971292)) (node (node (lf 116558702723204) (lf 9150593965840568942644) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115691405487) (lf 7010438362724686807048) (lf 106115691405487) (lf 106115691405487)) (node (lf 61030076604459) (lf 8781541996272953114686) (lf 61030076604459) (lf 61030076604459)) (lf 1035930178205564986)) (node (node (lf 55528357404707) (lf 7822284280641524072506) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352457) (lf 8560172030501967134728) (lf 5973352457) (lf 5973352457)) (lf 1892567) (lf 9150359765465805717532)) (node (node (lf 8633859947400709554314) (lf 7896161338824648720460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650886656068) (lf 7453250300183650320406) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3490121) (lf 9150503887250951602216))) (node (node (node (lf 1155085) (lf 8855473077860397006892) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 9150639026026098540640) (lf 34638307581975) (lf 34638307581975)) (node (lf 55531981545509) (lf 8191210143922015158310) (lf 55531981545509) (lf 55531981545509)) (lf 11275395112)) (node (node (lf 729097) (lf 9150422830154240180278) (lf 729097) (lf 729097)) (node (lf 12953452704) (lf 7305631303900850290696) (lf 12953452704) (lf 12953452704)) (node (lf 16175177901) (lf 1044942872669454404) (lf 16175177901) (lf 16175177901)) (lf 1080981567373705302)) (node (node (lf 810742502000967812) (lf 1116994970223149114) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634004080183119200394) (lf 8560262102494514708488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195139) (lf 8855274910680699322396)) (node (node (lf 97318390243469) (lf 1117004865827799116) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038151) (lf 7453367393773962166294) (lf 14967038151) (lf 14967038151)) (lf 3391835) (lf 9150620980841263448104)))) (node (node (node (node (lf 1204363) (lf 100067101294636) (lf 1204363) (lf 1204363)) (node (lf 16040468655) (lf 8634085149367948017748) (lf 16040468655) (lf 16040468655)) (node (lf 794713) (lf 7453250302382673575962) (lf 794713) (lf 794713)) (lf 3285391)) (node (node (lf 1433735) (lf 8486367063997741006900) (lf 1433735) (lf 1433735)) (node (lf 8120705065) (lf 9150666053121420951658) (lf 8120705065) (lf 8120705065)) (node (lf 15503777959) (lf 8560145027595900534826) (lf 15503777959) (lf 15503777959)) (lf 1116991672695062580)) (node (node (lf 10805813389) (lf 954863183272247350) (lf 10805813389) (lf 10805813389)) (node (lf 6912925767) (lf 8560036922513145774088) (lf 6912925767) (lf 6912925767)) (node (lf 62129856913489) (lf 8560289168072744091736) (lf 62129856913489) (lf 62129856913489)) (lf 1138788)) (node (node (lf 3288670245) (lf 9150539929242110165056) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 7969903243938975268876) (lf 5436465227) (lf 5436465227)) (lf 3522845) (lf 774711500924616744))) (node (node (node (lf 1613957) (lf 8486367059599694495788) (lf 1613957) (lf 1613957)) (node (lf 132503030849705) (lf 1117010363385856086) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696388194831515674) (lf 8560172043696106668064) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3219847)) (node (node (lf 11879587985) (lf 8855392017465150701620) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 6493884492663606050824) (lf 4094124077) (lf 4094124077)) (node (lf 7584161833) (lf 8560262124484747264048) (lf 7584161833) (lf 7584161833)) (lf 1053942377423388726)) (node (node (lf 123708011454609) (lf 1035927976699265078) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094343) (lf 7305766411889671651336) (lf 7047094343) (lf 7047094343)) (lf 1007715) (lf 6346436651858344083484)) (node (node (lf 1044928033423917192) (lf 1053947873035321408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223437) (lf 8191093041535610290198) (lf 6510223437) (lf 6510223437)) (lf 3522869) (lf 7822284270745919422504))) (node (node (node (lf 92368171745412) (lf 8265105209906579554348) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959873587) (lf 128649974808666) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457315920) (lf 972867685371740196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1116978478555529244)) (node (node (lf 5838659603) (lf 1116991671688265780) (lf 5838659603) (lf 5838659603)) (node (lf 105565935583406) (lf 675614716265152520) (lf 105565935583406) (lf 105565935583406)) (node (lf 131407546245291) (lf 1071961172301447230) (lf 131407546245291) (lf 131407546245291)) (lf 1116998270033264704)) (node (node (lf 55528894341157) (lf 8633941019886220738618) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532535097922191368) (lf 7969885227341442498568) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 2039929) (lf 7527082315773431414812)) (node (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960776315076) (lf 7453277321781414592534) (lf 120960776315076) (lf 120960776315076)) (lf 3342673) (lf 954855486690852904))) (node (node (node (lf 81000833945388945089052676) (lf 9150666019036560490540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362526773) (lf 136354475212896) (lf 4362526773) (lf 4362526773)) (node (lf 13134604253569890156580) (lf 7969876236634862157862) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 819749699509993516)) (node (node (lf 85231410240267290920763402) (lf 7896071254737473241142) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 8560009900915381501960) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 8560199086184591867974) (lf 62129856929895) (lf 62129856929895)) (lf 9060515930)) (node (node (lf 88858040197222780681601030) (lf 9150639005135377612858) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 5682272791614206427148) (lf 1679437) (lf 1679437)) (lf 3482023) (lf 8633941003393546321948)) (node (node (lf 1062946280693907620) (lf 9150621000632472748108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401685) (lf 891795194960723990) (lf 5973401685) (lf 5973401685)) (lf 3539291) (lf 6715425585324827770924)))) (node (node (node (node (lf 1597587) (lf 7896044227642150830124) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 1117009263874310228) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043093) (lf 8560262112390119358490) (lf 136903762043093) (lf 136903762043093)) (lf 3482023)) (node (node (lf 1187857) (lf 7822338320538517733428) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 675614719150833672) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500755045) (lf 8560172049193664806954) (lf 66527500755045) (lf 66527500755045)) (lf 864791193341919286)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 765686708812726280) (lf 127008023044291) (lf 127008023044291)) (lf 1657386792662138960) (lf 1117019160485757030)) (node (node (lf 7046832169) (lf 963875880085143616) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 8191048005539336503318) (lf 6375989323) (lf 6375989323)) (lf 3309863) (lf 7896017203845363302440))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 123159664394326) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804045) (lf 8191327234213792120864) (lf 14832804045) (lf 14832804045)) (lf 3441021)) (node (node (lf 10403111059) (lf 963869283015376948) (lf 10403111059) (lf 10403111059)) (node (lf 4362575901) (lf 7453115184498247565320) (lf 4362575901) (lf 4362575901)) (node (lf 136904835915945) (lf 882809985938522174) (lf 136904835915945) (lf 136904835915945)) (lf 1116992772206690358)) (node (node (lf 123158188531856) (lf 126456051843126) (lf 123158188531856) (lf 123158188531856)) (node (lf 7047012361) (lf 8191210127429340741640) (lf 7047012361) (lf 7047012361)) (lf 13651140117477859147826) (lf 6641602571436743295004)) (node (node (lf 58827831877675) (lf 8855473088855513284672) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965201) (lf 7453232285785140805654) (lf 7583965201) (lf 7583965201)) (lf 3522875) (lf 8486367057400671240232))) (node (node (node (lf 106507) (lf 94564711612460) (lf 106507) (lf 106507)) (node (lf 3557187621) (lf 15435874394) (lf 3557187621) (lf 3557187621)) (node (lf 123709890961569) (lf 8560054953404329705510) (lf 123709890961569) (lf 123709890961569)) (lf 810740301231980584)) (node (node (lf 117657878806662) (lf 128654940913716) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362592305) (lf 8781325793804024987656) (lf 4362592305) (lf 4362592305)) (node (lf 130857723322538) (lf 8781695118660283990078) (lf 130857723322538) (lf 130857723322538)) (lf 1117004867103031372)) (node (node (lf 99517413499043) (lf 9150503897146556252218) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 909801896888844296) (lf 58829979639883) (lf 58829979639883)) (lf 1007723) (lf 8855247889082935050268)) (node (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996333166656897094) (lf 7305766419586253045782) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3473749) (lf 9150548923247225389096))) (node (node (node (lf 6346382602072256233604) (lf 9150404814656219037748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362526761) (lf 15435874404) (lf 4362526761) (lf 4362526761)) (node (lf 61029942616103) (lf 8191246172719034187814) (lf 61029942616103) (lf 61029942616103)) (lf 1116987274648551468)) (node (node (lf 102265051635850) (lf 8633941017687197483062) (lf 102265051635850) (lf 102265051635850)) (node (lf 5704884293) (lf 7305649318299359805448) (lf 5704884293) (lf 5704884293)) (node (lf 132507192090799) (lf 1044943972181082182) (lf 132507192090799) (lf 132507192090799)) (lf 1106010)) (node (node (lf 127005875314855) (lf 7822338327135587500096) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 7969669056758351577100) (lf 44535388872717) (lf 44535388872717)) (lf 3260685) (lf 9150503880653881835548)) (node (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 8781541974282720559126) (lf 66526963769431) (lf 66526963769431)) (lf 3514795) (lf 7896017206044386557996))))) (node (node (node (node (node (lf 1138821) (lf 98967589650476) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 9150548947436481200212) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 1071939182068891670) (lf 6510288981) (lf 6510288981)) (lf 3506533)) (node (node (lf 81605370723245044590002182) (lf 8855274923874838855732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 991287) (lf 16107044964) (lf 991287) (lf 991287)) (node (lf 16040927463) (lf 8560262118987189125158) (lf 16040927463) (lf 16040927463)) (lf 837768496066019380)) (node (node (lf 33537319477275) (lf 918834385582129206) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 6494001586253917896712) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080995317913796814) (lf 999910174259544138) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15033491552)) (node (node (lf 8486322024707295297670) (lf 9150503900445091135552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 7969732107153134878732) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3326223) (lf 9150620974244193681436))) (node (node (node (lf 1122437) (lf 9150422824656682041388) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 9150639019429028773972) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354006221012) (lf 7231979448788838760480) (lf 136354006221012) (lf 136354006221012)) (lf 3252619)) (node (node (lf 5435957257) (lf 9150503893848021368884) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 765696606900404250) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047274537) (lf 7969849220534656024624) (lf 7047274537) (lf 7047274537)) (lf 963870384875814966)) (node (node (lf 1318945) (lf 1053942375477100598) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 7305703361494888349704) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192107185) (lf 15704580202)) (node (node (lf 128104447402121) (lf 105559827890240) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 7305631311597431685142) (lf 14966972619) (lf 14966972619)) (lf 3178801) (lf 7527091329569755938856))) (node (node (node (lf 1368199) (lf 7896161321232462676012) (lf 1368199) (lf 1368199)) (node (lf 132504104607889) (lf 9150639020528540401750) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690034775) (lf 8191102056431446442020) (lf 53332690034775) (lf 53332690034775)) (lf 100064886702087)) (node (node (lf 14295670941) (lf 1053941275965472820) (lf 14295670941) (lf 14295670941)) (node (lf 35738356244535) (lf 6051207670890045292552) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117024664621465768) (lf 7969885257028256448574) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 102263910252602)) (node (node (lf 11476983971) (lf 131953610063926) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 882780299124572168) (lf 5973254153) (lf 5973254153)) (lf 2040039) (lf 8486276978811053899804)) (node (node (lf 129205167055019) (lf 9150666030031676768320) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308436063486623812) (lf 6494019608349008805910) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3547567) (lf 918826689671823400))) (node (node (node (lf 1269899) (lf 1116987273641754668) (lf 1269899) (lf 1269899)) (node (lf 4228309031) (lf 15033204832) (lf 4228309031) (lf 4228309031)) (node (lf 6913040483) (lf 7305766428382346068006) (lf 6913040483) (lf 6913040483)) (lf 92368037249064)) (node (node (lf 729111) (lf 7822257256844736544822) (lf 729111) (lf 729111)) (node (lf 106115624206496) (lf 6125039683181291503624) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906726093) (lf 8560199085085080240196) (lf 15906726093) (lf 15906726093)) (lf 1117009265149542484)) (node (node (lf 810742502202319010) (lf 117660227125306) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129206375243971) (lf 1044909887320621064) (lf 129206375243971) (lf 129206375243971)) (lf 208915397509180) (lf 100066027552796)) (node (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 8560145016600784257046) (lf 122610110881943) (lf 122610110881943)) (lf 3424599) (lf 1035920280117870632)))) (node (node (node (node (lf 1204359) (lf 819749696892747820) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 1117009263874228308) (lf 11879702699) (lf 11879702699)) (node (lf 729173) (lf 7010510430214329516058) (lf 729173) (lf 729173)) (lf 3391851)) (node (node (lf 1695889) (lf 7896071253637961613364) (lf 1695889) (lf 1695889)) (node (lf 434217) (lf 9150666050922397696102) (lf 434217) (lf 434217)) (node (lf 16040911047) (lf 7305766430581369323562) (lf 16040911047) (lf 16040911047)) (lf 98965375451188)) (node (node (lf 10805813403) (lf 112162400469046) (lf 10805813403) (lf 10805813403)) (node (lf 112163408068740) (lf 7453232278088559411208) (lf 112163408068740) (lf 112163408068740)) (node (lf 1080995317645164718) (lf 1071975465952673872) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131950455947364)) (node (node (lf 26940786663433) (lf 954868680830386240) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 7231979437793722482700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326235) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 7896071249239915102252) (lf 11074117765) (lf 11074117765)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765696389844703002698) (lf 8560145022098342395936) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473785)) (node (node (lf 11879456909) (lf 954862083760619572) (lf 11879456909) (lf 11879456909)) (node (lf 12550750362) (lf 5534653800828964536328) (lf 12550750362) (lf 12550750362)) (node (lf 66527500738601) (lf 7969876242132420296752) (lf 66527500738601) (lf 66527500738601)) (lf 100064618643510)) (node (node (lf 106113677893777) (lf 8855446061760190873654) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047012421) (lf 8560081958509419560968) (lf 7047012421) (lf 7047012421)) (lf 132507124990128) (lf 16107233392)) (node (node (lf 128104984289417) (lf 8634085138372831739968) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 8191075027137100775446) (lf 16040845519) (lf 16040845519)) (lf 3375413) (lf 9150404808059149271080))) (node (node (node (lf 756683911430455428) (lf 9150539918246993887276) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497287824) (lf 136353804124246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123160269340878) (lf 8781505953182282924068) (lf 123160269340878) (lf 123160269340878)) (lf 85770967482396)) (node (node (lf 116560313417874) (lf 123157382692916) (lf 116560313417874) (lf 116560313417874)) (node (lf 106115691372719) (lf 7231799291609604079624) (lf 106115691372719) (lf 106115691372719)) (node (lf 13355992209000575549514) (lf 8560199081786545356862) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 1116994971498381370)) (node (node (lf 29140078370853) (lf 7896071256936496496698) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094281) (lf 8781532959386884407304) (lf 7047094281) (lf 7047094281)) (lf 1892535) (lf 94568469331996)) (node (node (lf 8633913991695816810634) (lf 8486457149184428113996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832836821) (lf 765694405394120726) (lf 14832836821) (lf 14832836821)) (lf 3342667) (lf 112161460944936))) (node (node (node (lf 24740957921293) (lf 9150620983040286703660) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292327) (lf 128657893703776) (lf 12819292327) (lf 12819292327)) (node (lf 13134604255219359170628) (lf 8781505954281794551846) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 11275427880)) (node (node (lf 1261056276323024904) (lf 102266795671606) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 5033746499) (lf 720650712538939400) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 8191327254005001420868) (lf 15906480301) (lf 15906480301)) (lf 1117010364392734806)) (node (node (lf 810742502202318980) (lf 12483067962) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1053955576194228362) (lf 8781623031379431981064) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 3318163) (lf 102265050841116)) (node (node (lf 130304007577765) (lf 13691027532) (lf 130304007577765) (lf 130304007577765)) (node (lf 999917878962077846) (lf 882787995705966614) (lf 999917878962077846) (lf 999917878962077846)) (lf 3440987) (lf 9150666016837537234984)))) (node (node (node (node (lf 1335435) (lf 7084387488397454164012) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 7305766421785276301338) (lf 8120967257) (lf 8120967257)) (lf 3375473)) (node (node (lf 1695879) (lf 8855301945472603127860) (lf 1695879) (lf 1695879)) (node (lf 991297) (lf 131957099724906) (lf 991297) (lf 991297)) (node (lf 1071984270166769830) (lf 8781505956480817807402) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 1116991672963498036)) (node (node (lf 14832378013) (lf 8634031089679745056822) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821735768159698950) (lf 8781397851398063046664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 8781695132953935151192) (lf 62129856913457) (lf 62129856913457)) (lf 1053968765702455398)) (node (node (lf 2751766537) (lf 116561118134336) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 5903651740395191353366) (lf 5436465223) (lf 5436465223)) (lf 3227941) (lf 94569274638376))) (node (node (node (lf 13221798021) (lf 8633941012189639344172) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 14362034262) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 8560181050895361425440) (lf 15101305045) (lf 15101305045)) (lf 3375485)) (node (node (lf 1812127763) (lf 9150539922645040398388) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 7010393326728413020168) (lf 4094124061) (lf 4094124061)) (node (lf 8121032745) (lf 8781623053369664536624) (lf 8121032745) (lf 8121032745)) (lf 1053942377691824182)) (node (node (lf 105563922071696) (lf 1116992771199893558) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436399625) (lf 7453340364479616499720) (lf 5436399625) (lf 5436399625)) (lf 1007699) (lf 6641584557038233780252)) (node (node (lf 1044931881915957384) (lf 1116998268758032448) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965261) (lf 6272640665065582018582) (lf 7583965261) (lf 7583965261)) (lf 3178809) (lf 7896071247040891846696))) (node (node (node (lf 92368641532038) (lf 9150548925446248644652) (lf 92368641532038) (lf 92368641532038)) (node (lf 3959840803) (lf 136347495727194) (lf 3959840803) (lf 3959840803)) (node (lf 1585320401457315872) (lf 7010528451209908797478) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1116978478823964700)) (node (node (lf 5838725143) (lf 12080414772) (lf 5838725143) (lf 5838725143)) (node (lf 105565935550638) (lf 7969669054559328321544) (lf 105565935550638) (lf 105565935550638)) (node (lf 130307900137643) (lf 8191327250706466537534) (lf 130307900137643) (lf 130307900137643)) (lf 12886007872)) (node (node (lf 88253503491431971867082756) (lf 8855301948771138011194) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098593280008) (lf 8191246156226359771144) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 1693419988130267224) (lf 7822230220953321111580)) (node (node (lf 33538393350187) (lf 116561923440716) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 7969786155846221561878) (lf 1761367) (lf 1761367)) (lf 3375445) (lf 8634031081983163662376))) (node (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421737) (lf 1053968763756265572) (lf 3691421737) (lf 3691421737)) (node (lf 13134604255219358924836) (lf 7453376409769309945894) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 837764098019508268)) (node (node (lf 85232590831888008332066826) (lf 8265006136212335362102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 111063963566275) (lf 6125057697579801018376) (lf 111063963566275) (lf 111063963566275)) (node (lf 62129856929839) (lf 8781560015069509140550) (lf 62129856929839) (lf 62129856929839)) (lf 128652189450330)) (node (node (lf 88859811120685952419553286) (lf 128655343566906) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 7231799293808627335180) (lf 44535388921925) (lf 44535388921925)) (lf 3514795) (lf 8855301932278463594524)) (node (node (lf 1062946280693907596) (lf 9150639015030982262860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 7969885235038023893014) (lf 66526426882133) (lf 66526426882133)) (lf 3318163) (lf 6862999537914772619308)))) (node (node (node (node (lf 1597603) (lf 837764095402262572) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 14227898452) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 8560036935707285307424) (lf 136904298930389) (lf 136904298930389)) (lf 3359091)) (node (node (lf 1140957193) (lf 7896125296833490157620) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665770) (lf 720650715424620552) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274597) (lf 891806190077001770) (lf 7047274597) (lf 7047274597)) (lf 918834388602028086)) (node (node (lf 6375596059) (lf 963870381855916086) (lf 6375596059) (lf 6375596059)) (node (lf 127008023109831) (lf 7969759126551875895304) (lf 127008023109831) (lf 127008023109831)) (lf 1657386792662138928) (lf 1117019160754192486)) (node (node (lf 7046766601) (lf 8634040102376557953088) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 6125039690877872898070) (lf 7449731147) (lf 7449731147)) (lf 3244331) (lf 810740297943646248))) (node (node (node (lf 319495) (lf 8265060173910305767468) (lf 319495) (lf 319495)) (node (lf 132504104607917) (lf 1117010363385938006) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803997) (lf 8560262115688654241824) (lf 14832803997) (lf 14832803997)) (lf 3473789)) (node (node (lf 12147990675) (lf 8855401024664405458996) (lf 12147990675) (lf 12147990675)) (node (lf 4094074925) (lf 630578719991365640) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803241) (lf 7969876249829001691198) (lf 136905372803241) (lf 136905372803241)) (lf 1116992772475125814)) (node (node (lf 2885984291) (lf 8855491097756464660534) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 8560145008904202862600) (lf 5973352517) (lf 5973352517)) (lf 991349) (lf 6862963500321660567580)) (node (node (lf 90068884532267569981440010) (lf 9150620994035402981440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 747680006884605974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244351) (lf 9150449844055423057960))) (node (node (node (lf 221195) (lf 1116987273641672748) (lf 221195) (lf 221195)) (node (lf 4094074917) (lf 1117021358502264922) (lf 4094074917) (lf 4094074917)) (node (lf 123709958095064) (lf 8781415882289246978086) (lf 123709958095064) (lf 123709958095064)) (lf 819747500218302504)) (node (node (lf 963870385950048390) (lf 9150666023434607001652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592289) (lf 7010456377123196321800) (lf 4362592289) (lf 4362592289)) (node (lf 1071986469458493610) (lf 891820483728162884) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008922873824018516)) (node (node (lf 99517413531813) (lf 954865382295502906) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979607107) (lf 7969903241739952013320) (lf 58829979607107) (lf 58829979607107)) (lf 1007707) (lf 9150395794262824747036)) (node (node (lf 33538393350181) (lf 112156897656908) (lf 33538393350181) (lf 33538393350181)) (node (lf 12617996333166656897046) (lf 7453340372176197894166) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3490133) (lf 1053934678895706152))) (node (node (node (lf 7526974222789667537028) (lf 100067638165556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532535) (lf 1080992560946430052) (lf 532535) (lf 532535)) (node (lf 57731273252903) (lf 8560199068592405823526) (lf 57731273252903) (lf 57731273252903)) (lf 1116987274916986924)) (node (node (lf 837755303000948874) (lf 8855301946572114755638) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6778626117) (lf 738665111048454152) (lf 6778626117) (lf 6778626117)) (node (lf 132507192058063) (lf 8191327255104513048646) (lf 132507192058063) (lf 132507192058063)) (lf 1138778)) (node (node (lf 6715398561535624495238) (lf 7896125303430559924288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1495239061920104516) (lf 8559964867118130970636) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162383) (lf 112160655638556)) (node (node (lf 3288719403) (lf 963886874530332756) (lf 3288719403) (lf 3288719403)) (node (lf 6510288983) (lf 909809593470238742) (lf 6510288983) (lf 6510288983)) (lf 3375461) (lf 810742496966901804))))))
set_option maxRecDepth 524288 in
private def p21895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34421f8118837f167c0df4dc5875a0c8a6e1c3d30ad5370627384e09b7f001c6a44dbd887a15aa6d7c26301a535c6270850c9adf02cc6a44d6b89f6026a14fc579053d34761d78d1c9ad30bc41904d51844235426b1c253053d357e178830c9a4b007c1874d1d8442143a3bbc0bf02b6008231fc3d10621167e31f859e8bd3088416b453d8bd214f2322c2f10621190e27481f68c8307c42b540298052352231fcdaf1b7516fe01685be8c77154406e4329801a0ca2043c03f010d18d60248d5e831f08040c74633893235aa316c4411add189e21f8d708c4700cc6b4461d869a358a269c55d09a513462ae84d0899f157426744338abe10ca239c54108e511d62a0847481ef017c07b431780820c5a0bbc03f02ed0d86031836080eb017403a42618a8a09821e6c54307990f2e2a183ca8793150c1e441bf80c206fa14fc561053d10d62af84348863157c21842a58ac20a92151c56105450a862b082a0878f150c1e346139a4a1dda301c2bb1a3911de2a0847688df150423744718a8211c22fec62d0c45179e31685e68b8f18b430145918c7616422dcc6270b71165e31385968aff18cc2bf45c58b8e17122dec5c70b7916d62e385b48b4b171c2d245958b8e16522f9c5fd0be517a62fe85e88bbf17f42ef45d38bfa174a2e6c5fd0b99164e2fe85928c1b187430945d18c3a1742302c61d0c0915b6322856c8c17191430645d58c8a182a2e0c5c10ba9000e31a80028acf190c2b346258c82159a30fc63f0acd14f6312853c8adb187c29e40038ada000a6ddc03f1b7536de2af8db69afb01a46be4d7f80d235fa1b5c06b06d50216032808481030194040417f808e05fa1b6c06b06d90dc60358370830f011c0c34183808e060a0c2c0470309074e03481d2839701a40e541cd80d207320e7c069039d34c60348d3083a301a40e8432380920c8a070c04501c1015e021805680ff019403f407d80ca01f2041c0650105037e02280de81bb011406e40fb80ce03ea07fc06701fd0c960248324864f0124193432180920c826abc2f51aad348e0238d228b7f04542df4d4b89ce15aa2d1c61d0b4516fe056806500fe01f4695813881b7011406d417584ce05d22cdc0291a950ca600f816c8593116c09c420b80920ca20bac20b007e047416481750b36189c2df4bbd84ce09a45de45cf8b82173a2c1c0b300a3010c0284059805606bc02c410180ce04020c7c03b031d021e2c180869b77081c0ba4db980d2083c04d436f80d60dba6b3c0b501350dce0358372831f063c1168d6702e915fe2bf80868c4318ec310853c85930a7416445838b0605da6d4c21305b1162e00180871b5215b21f3c04507ce03722c0c581010d03d614e80870b1603d26dbc3c5088e10c230dc0470c35368e03280af03da368a2b8c5710ba935560228d548aef15dc2ef461b8422186a2f6c63b0bd918ae316862a8b0b161404345d98c7617626dac0250156352230ac2ed0b7702b430a45798af216ea02ac02900a936ce1d7844c9b63009c02a45878156161a6d7c6270b3536b632285ba845736941154d338a7a159c699861e9b573564238463d8c7a159a6d1c02f00f9160e2c1859a8bef04cc17645c985fe356a2c3c065004a01f2028c02700a115c604385710b0d16762ce85f70b9125c60de89708b57009c6a545838c4e160a2b7c56f0b55185603281151b45163630a858c8b3318cc2cc404f8086013a029c03300a5162e2c58da98c6a160207ec06701f9355605c80da8c1f01ac6aa416f8c76183a0b3c167001605ba6d3c067021e03f20bac14102e9040605d81009b4b021c2d386330afd368e016807c9b43023416c4d9f808e087430dc14302fd015602180548303011c10e8143030115d62ba861a9b3b019c0804d9b8756117a6ccc2430a6515de2bb86309b2f0a1c4074d95894a155a6c9c0f3021136462ab853f0ae618a22bcc5790c6f18dc2b343dd862a0f726c7c12d1b1b115c31cc5f90ae715cc31c85669b1704b422b46238c4614f22edc62d0bb516262bb85889b13175c2f5c6450bd5361e09984649b0b175c2f1c6450bc516c631685b09b07091c11b809a9b030ffc06c83de9aff08640e54d7d842e07322fdc62b0c5a17ea6bdc54307ea0f041e34d79801200741864d77828a0aba6bac2ab055e35ce0348145043207326b8c437027135be21c81389a770bd469d4d6d80d60e9417a83729ad735ac5b1833516a935ae6b18b6706722d4a6b4c0cb003605aa6b3c5990c66169a6b2c08f0271358e1a5833316b1358602483230a9a0c826afc48b0645357604980970041356e2a084771ab3159c301862d0c79355e02483a5064135561d383729aa714ac29982151aa30ebc04d4d4f88720e326a6c0b10271352e0588d49808601426a3c0b90199351621c83909a8713bc2b54d41899234fe2a384c280a7010c05981a900a534f605a824c9a7701ac1d2836a9a73012417883229a6f11042b5442f8abe0d6c2178d358ace17ac699c6450c6d34c60a381ca9a5f18a4300c63b0c0134b60f185670b46187431f4d2b89de34a621c856a9a4f157c1ad84349a4b0af416188388eef1ddc15d874a99b7158412a82c705620a7a664ccdb199212046364d23828e085c0c34d218abe111c1e2842e9a3f0fec1da8d189a3b089c0f145578a7e155a68dc3b70776279268cc31506a5) (ReplayFast.packedGroup 6 0x1418884c30d4605cc141808b008a010c1da83010d3e2b3c27580e31a6e04e457546a38d461982606cbc50686004c002831101ca01240228c03866e2faa5fccbc5008e01145fc834301ca2eac5dc4bf9808e010c0248b0d17562f4e1958b0a9757004c00283108dd72f140218bd30dd62dc619b833516e11bae024804500862d5c0728bf88dc31b845e2804900862f4c5b5833719fd1b865e28bd3008a01241f7854b0dc20d341ec46e18d4e0ccc5d541738d5e05cc38546a38dc205cc35146638cc61a9c0b986ea8a17139c28543d9809201140218b6b15b20f645ab4bd3812e15242274ac581ce2b125e2cbc5012e11325e2c043008a300c0728b6497570124023804517f209ac63e4b9d847e05a25cbc6a306021aba5c1c04500862e0c56a80e315dd2e0e07480e517552dee0238b7b0336065c6214b7b808e010c583819515ed2dde0d7805696eb10fc1ea47099aba0c8a37fc2dd033a08b2379c03d02461612361c29305161e8235bc29711fd040608081188d63187c30684ce8d5b0c04354c46908dd1a9621d84608d430bfc256846e8d0b101c25583011be50e0e16183828d0315a432cc119005a02021c1c0730c3e17441c1464d81d203b422c464789de01ec0fb45c980ca01a411c815f03e516562eb85e307bd000e00186d0854b111c085407197d2099c5e240038d8601c400186810cd2196415280910dfe03cc1ce82d90b2a06f4394459580d2019c606826718250e76049809100d601a42a38e52800701c433486c3000619fc32b839d0df619fc15a86690cae095407985811c9a1c922c0c4391a950e7671a809100ca019c36e8073073a1bea2bcc2790d2d0e760798b7504d20b645c14071800601c439942578a8638c2038c07104ad0d7e23385411a65095e2a486f280e3095c038435d86ba2dec1bb8b7686bb0de41bd8bee80e31b0c1eb82a51c6a024c04882d9089e01c2152c091002e151c0c3407180d2019c0388259053a03645e9425997ca09ac63642578dfe111c3844121972e03a4561410b81b22ebc0748ad880e32e741358c1080df092c176405b9bea0fca001ce350cea395472e82870c9a1ab409086a90d4a0ad429f856101e60f0c2b386370b2a17ac3058c190862000c35080730215000e1ce80f30c8e0ad4032805b00d2019c15184390d76393c35b81bd06be2e045cc857900de01c4091853b04b2095c268800309ee1602151c4391ca1048635480f3086e191c15a853f0ac201ac032805b00d2019c2b385a50b7a0a44342856b1bf6172435b81bd17020a9460a8b990546078c037807104b2095c1ae835f040604842c545c9856a158427284e70d621aec35084a90b91393e03580650032001c2738e4e9cbf0c142374e5d8cd20a1c3564e578bbe0f1a72ac6751caa395a72dc35b1a41395e1438e569cb311041c64e57856a14fc2b0864d1cae1a9431285df19221aa272bc0c705221a1272ac675056a14fc2b082870ace165435480f302560422729c4e109c613942874675850e19d2728c4eb1c95393e188838e9c8f18142d9468f80ca01a411f8e448cd301940338e468cbb19740a781550cd1197632e81510d1d39360de85789c9701ac032838c9c9311a42384e47887604cc08c4c918816316e1e183c8979b0f041fc83c8954f06f41ad8c91179a09b462d459f80ca005400380670b3d15e62b0806900ce0a9455385789c8b13b40fb4e438c3e18142374e418c1a134271fc6c3058e1b6214fc561056a0a7a71ec15f03f138ee25687d49c73014c1764e378bbe0f2271ac01501b538ce2bb83c89c63379431e4e2f9bea0f1a3eac53f0aae18a430085730a6a11c23e1c7d505fe1f0a14fc1bd053d38b62f685f908ad0c5e22d844e85df0e7c1778481062d38ae1d683269c53139426d4c63841e079c0a281ca965f38a4597819118c538a60ce818d03362c52713c46908e9389670e809b00ce0aba711cbfb17fa11f45dd4bf1869a0d0c5f84e218066034270fc493030d38760348219013534ee6b68d3b09ce137256ecadd099a2b4a70dc5190459386605e80de9c2f0f8c70ac3ab064d37f61d28dfc854f0a9c6bf4e13815e0202708c2eb022e15aa707c2cb0551383644482bf1051382e1348bc09c13119c23843f387820fcc1e44e078baa17fa702c4370ad5034e21b83d4819f034c00480ce9c0702ec07d4d8b8bda17e46c54e0184320b5a6ffc4e50ad537f617a83228c23171c3084dfb8296098a189c4ef06170c2c00683129bf3089c1dd84ab1bef187c2ba85229beb177c3124df38bb218042378539078d37c62ec83c69bdf090c2964ded8c3e18342694deb82660baa6f4c5f908a9379e2f78de58bb60f226f1c24305d937862ca85669bbf057c1314ddd89ae15aa6edc1310135376620285569baf08fc1764dd5838a13726e9c23f0a5d37460a281cc98d3134c2ab862b0c212f7e11c82e8977b2f7c5de826b18d1373e23484d29b9b13a42b54c19878610d25cdc219054e0b625c5c065015a026a092c36f06e60bcc6a240a7824a046c0534125824a2e6c0918c18824b048408e81251739029e08f811d17c9027e053809f014a2e2a6e5c02500fd2f7e5de8bde8c7f13bc1c74059816601620dfc0350c7d05061038141053a09b40df420b803a123c1054dc9887e15aa104c213049903d6030820901e9371e21c83868b3f)) (q (ReplayFast.packedGroup 6 0xdfe1e1835b080e0bf41da83c706fe17442ee4a5193ca285c5288d2714d93cde7078d7d1d7a03e479ac2cb0c7718ec1394f338786349a787c55d1e1d3cbe2598d9098fb105c50c4a1794a20f0c50b4b7796ee101c20b8c7d140d2dde5bb840d1e5d2dde5bb8a009e63019c00b8ef29e5f0fd451d4f2d859603741394de99b6e111c6f44f2b8ff20aec4454f299196111c4614f2791360aec40342ad80ce01a4156459f811204f42cf4f2581f23bca791c85f1b6e215a790c279051e1e9278fc13d02313c76145829104f2240278bc55f0aba297a2f3c5e71e2d3c6e13c89488bcf157c31b85eb0c7a179c2238d21078a36dc1ad80f11d7a36044874f198a8e291278bc55f0c6e17ac2238d211b1a0d6c09689889e2b0ae415f883c9d9710547654f13883a0f52788c3ad06413c3e2af8a609e1b2a0c18289f89e17055415f8d5a9dbb157c76e4f0985960baa783c12b1b193c162f785e71b013c0e2f385ee94ff12cc2568a7e9e0303c475e4ceb99d633ec1988b649dff0a1c4084efd89d615aa77dc23503613be62d8853b8a76098277bc2bf10f13bd6057807c9d531534214430985223aa203cc43d00f20c241c84ef3855e0aac10c81cc910b221444d4ef19a5e155a3cac1550f290ce61a583450672337a777c5b104c13bb613c890c9dd7151450f8ed510a1364e6c988b89ba713b46e94ee98d5a395e72b8606946b0f0c1e08a349dcf0c047174ee5860a38ba771c40706020f1a770c29711353b7e07881bb055d3b761e18e2e9db70c146f94e85857e0554742863c9db309ec40a4ed5857e3b5276bc2bb0c493a2e74588dc9dab055475c4ed38872117a768c2811059174e2ae85d29b9f06ec6e74e319c62181a3cbc1530f2d284e2098a129d9f0b2c766c24305d13b2e09686389c5f150c7174ec98a8618942ef8bcc9d8f090c2974ec59b060bb2761c63d0b8e3b0625686ac9d7f0a044494d9384f62472017c02f0109174e18285430c4a18f46c985d30b8e0e040ee8e6c8b2f0b0c40341578b2e055a75ec2cb05553aee017807e9c63177c1e64df59bea0f321d2c3c11c610db617a83a506d93ae62ae84691b553ade110852e8d63157423486b08fcf12dc25287e69d6b0a1c43f493f850e24fa2fdc5fb0aad3ace1dd8458820304cc0804de98bda37a20b5c00d02d53ac614589ca9d5f08e40fd4ead8c16185a755c01d001a0342754c29711253a1e15982c10edd1d6e743875a9d4f177c3034ea58942155a751c4b30aad3a861d4850c821b37840864e9f8bbe0f2a74ec13905d90a2614482750f613a6e2ad86338a92108a30ec6330c3936261e18c191b120f1a74cc3011be618a274bc03706213a561d4852e9d2736e41744e9189ea2892747c31509053a361808d7a9d1727141468a989d131d8415e889a9bdb15746f64e8785660b043b548878eba0adc44346118c2211c2742c5c70602389a741c2c105721dea740c6290aad39fe25586ac9cfb0fec5024e7b847e0ba270dc147042e074a6c9c55d08d237b2442c28110fd1d6e44282b70eb51dde2ae88dc820310ec080411d82c61dda07ac11d01e91bfe10186fe841702a470d418f875a082a052c0a5031d336e15b8d928e0713a466d46df867a1b7a380c7010e051b0e14b86c29c9f10e47274e798936382270fc21f1c3d34c610b8d30993f00dc1874c9b993e326c1988b1c9cef12ec1914e75875e086c04d4e73874e0dba738c1330d4939be17f846e8307050c0c1461b8342186a736c3051c4d39ae25584a3096629ea734c337182118ce37086328ddb0abc0f38d748c3b1b845b3861d16d91b8637686e09ccf12d425987ea93e30bfc4f84e6594460c144fa4dcb8156372a731c0271a8d39860a281689cbb0abc16c4e55891237126bec1471af939461d3844c9c9b139c1b384da84930924276824e816b02d409b813d0492093c699c43b0dc514260a181868a0f141c04c850899b707140fa4031806201f263ec3f907fe2dde2028a168a1702cc5bb4095812e0254275850a981b01146068331066e2fba636c32b16c930561e183c6982718a41e18df08c7318e422c4c1198220d0c1a48cfc9823337c1a78ce48dd7004c00284370dd52bbe5758aef06562bb25f5c20117d530360228043159e2fe61958ad48dbf0cd436f4beb840e2c622b8c571077d2f4e0de8cda978b0ce41a28b428e071c0c670835119c91c0e1a383491a011c06198833d067633c2376c33b066e0cf468646eb88720c32374cb59065a2d32371c4ed0ad50dee5ae837b157d1b86370834d069e3402370ccf906a233f236fc32f168d1aae29484c88d47004c00284eb061d199635186aa8b2b0f042ca83c68cc7119c23743dd87820f72330c33706862eac63841738a961b845e28049008a05cc3308337068603941e88bea8cc31b840b98bc50092011c0218661161a0f445e946618dc205cc20e86eb178a19841da83bb0cc6199435c869f0ccf13ac6de466581b21992331c6ed097e12e433146658dc2107404b80450086113c56c46618092011402186ab0dd203641418ad10cca0c5425e870282e71bac0228043002600145fc8c0d062205cc35586df18221c020b9c013000a2f141888173008a010c1dd86e3097e197c3308c110ccd1b8e02280430dc61ae43878c11860209ac567417382e612e414186a387761ae20b9c1890026) (q (ReplayFast.packedGroup 6 0xfc452989e71b12286222bc05b0a96115c2ae8469054b15045298863119e0a9415f863c88af110477e805b04c6052c0638a3d14e628645e685dd0c0a39e42a38a6a80db016c03684568acb006c792445793660a2c46742a5926628f422b88ce80db031c036805b0aca152c152456590b620fc2b28848854b016c03682a50a823b5c2f9856d01e238022b6cf3914310a96152898c80db031c02d886300b6110477e89b31e8603c4220855d0a823b5c2f98a7304c6052c0368a191832294a2b2c85507f23622152c99b07f20a9229ec56d0bfe3922152c9a51b12260a0efc0d90b29016e2a482a50a96016c0ef8f0f1482296446b8939078a111c2a285730ac911560a9879480b7016c2a082a50a963c3c22a85f50ae618f42f285c50bda150429e83ff0bcd115678784548bdb292479e894288ab15042b9863d0bca17e42e2853d078a111c1ff8d8108aa0eec4a3453d90b214f449245c590c224b429ec15504a23bba22bc3c5021709442fe405b8a820a942a5805b0eee230c46583c50ae617947a5405b8a820a940638f0f021628dc02d8a108817173430342a58a92102c0ef8869057e235a0efc1df0a963d0c29e8263021e112c176805314b2290415289388817152c2e2810b0816115a2b2c5e51b0114f670c80df00363bca22bc5a308d217b42b2856308ae0afc42c8815078a094429e8d8088af230c45483c506b63d147a5440b8b8a042c2d185c5021617b42208efd08ae152c2058797057e09e440a4797918621fc1e28d810bca18042558e488817097c40381db0a8e102a308c797100d17b62238f29057e2162085c44b03be152c7a1826301e238640a58113018e043c2b582ed00a6042c27885291d35042e77e85ed088e36dc2f785db07e6042c48e45ed9412293464885dd0c0a39e478c45c58b8a17b22fac4411df917b643082bf1195174e1ac83888b8b031c131814b146e29845088bcd0bba181472484991d35168e46e82bf10e5115e47082bf10ed102e40388db093613d40eb8ead1ecd077e78781df0816115c4dc85a313de235c2a28f3a8b47115c4dc85c5018e168a2e2cf0f13be17144628545076a29522e2c0c7123e282a22bcf65134e115c15d880110822194063837f1095115e44980c7130a263a217c447025a174a205c1df0816115c2a4842f0b8a150478785ed0c6e17ac2fa88731cb621622fac5411e1e187c30286370bd617d446e82750a96250a2fac35b1a42230c0aa85c28bdb0ae479345c5885e150478785c488af102c2a081df1e1e115c2f685f50ffe0ae479d45f59e1e077c20584570bda15047878f568bdb228413a854b120d115e2a084568b870bfc7134457912226044d48831057e187c3028f5a8817077c787840b0b86152422b45d387fe38b469044578a8217142a0812d0ba6111c1ff8d8d08ae0aec2fc88730bda396a2e9ca4910b20d6c15d85d3018e28222e2c9dd108a111c2e245f18c0a37ec73645c38b86102a2e2c2bb1b1d170e2a5827f1259102e0ef840a885f15044c489a3135a271444d83c5088e3c54217440b818e26244d689c5132e07962058d8883bf110477e81df150e077c0f289b90516235a0f2c1df1e1e031c4dc81e50b47287c541854310d23b5c171c5df1921079642e8a0b057604b42a182e283bf110477e85a30b8615047878a6310ee272454b82bb1dae187c2ef860503be23840aa8e2705f23c4c1808a2c83bf031c6488a2c83af11a428f81d703be18447b3406d86b2089c15d85410ace16940f2806d0c3e181471382f90711170e2e285411e1e170c2f888071e2a3b2a2f8c5c50a823c3c15d8df88b87171478785c3018e214434280c710a2102c09685f91d65170e2a082bb0ae6159c2e185a51e8d0b8e2b985670b86169417145c5935a271441e85410b8a37a444d45c5818e265c64885dd0c0a39fa2d1cf6901e2110477e8f0f1b1626e454388691482296415d8db70be217d42f985a30b8a18942a28f4711ad34d615f8d349bd312ac76a4d8f825a0ffc6c64d8b9ed215040788f0f1b1637a46c78f1505163daa6c5c85910c220f41ff8db7088e362a6f4c54108823bf46f48f6b0c3e15cc31b85a30b8617ac7b78f47825a0b8e11382e31e8e3db27b7ca631b6e29327b6cdfb0c053dae4d689a31a6b34d46db4de9857626b44d189c907fe0eec6f44f638a823d8a6c7c8c307fe15047948f271b1e226a7b4c54b1c013c861458f209ecf11a42684f6585720afc4194f638aba35643544ecb87763b2a52aca550aba3b2a7b0c3011db93c0e18084ab07863ba2720c61f08d239021efcf0307bd269e4d382bb10b93d7e1e58ea70d513d7624f8e089eb70bfc713815510613d6618082bf1db926164c2837f13693d5e15d8f3a9b9f05447a84d8986b60c1460a8d890bba03c43068dcf055d3cae15c8f2a9e0b0f142238f051b6d3d562f585fe9ea7150475c4f51860a30547538476933315742a183051cda181c30285df0c3e0f1c1e089989e9f002c00d80d09e9b046401680d09e97230c43f8f291b013d26047844e9daf157476b4f47858a06ec1544f459e0634827a1cd7504c53d064e282bb10e53cfe4d682bb10c126664cc82bb10a5247e2a18f3a8fb7247c13b87da8fa7244c13b87d29e7b0f142238d809e770ed47654e01855e3804155438183ba0e0230bc5d50c2d3ce64f38f3314a5) (ReplayFast.packedGroup 6 0xa5c2fa89ad1b122622218c997052e01b21efc06d07be21021f3c83f04c50f7e14b83de87cb184449443df9392271478189ac87030a1c47f427782aa21e20ebc4f51d1d01b603681d70a920e041ef887114be0f0c13b8f170d110f7e03681d70a920e0413b8f1707be36244218795130d0f7e2a0885513c218f42ed85fc870301b40eb854900b6159442789d5144e283c1ad843b070204cc738846508920f9c1b7830b05fe30c40718bec8703283c1ad84690aba15044ca82bb05fe187c6f686050ba20e0471341d780da15240eb827780b60946099843b1ce20f9423241d7945e075c43889c30f2a297a0ebc5f503ad077e2b68c1483af28bc0eb885f1e0621d20ebcf1703be0aec0eb8a6483bf26ac78189c680db14f403681df153229946c489fc83bf14f4517806d80b610ec2b584f100da04cc2a58de31e1e077c1ef82510a7636244228f591151094612887d7116609dc48b425184a21f444558277122109461e28851117224743ec84b104a10f7e1ef84310fbe249c13b88c6886310c43ed88ba88630c041e083c71dd217743028e2708aa12c43cf43df8fa622b20efc06d0a96016c21d856b09e2168c70c80f102660bb413185270a52186c0a58e710a8e111470a81df07be0f0c6f3843087bf28a41ef89cd05fe10ca1efc3c507be24720efc5c3060217c451881df124d170e4ff8913141a036418a8e228b47016c099843b0ad63cc477986810022023c762453b9e1a21cc2d188dd182a05542ee85e10c0a16d429d847480db01b42a589c504fe250a036c87700da170c4298d8912fe3cac7b04853931622ac13a854b1221170e1e2886501e2170c6c48989115209d42a5890e80db01b44ff885313b222ec0aa899880db278c4308a1111960c141e0815500d921de2a585f110ee28246c489dc90ef219407883c50b8636244c4827f121d170e42889d71182349c2f785c70b8517c64f18a3714220c141e083c70be21772432cd751de6098c7a7453d8a7a17d454c8a4f145e2a6c1e089068a7b016c2b2889110ee152c29e80f110ca28a4524894307860f7c2228e7090cb016c448843b1dfa219229ec05b026610ec7a18f4c84a311a42a0815504a214f2432c55f118a0f0c2a3890710c923164628a2c90ef224443b8a29138a1e54439486590ca2a4243bc05b08763bf444888cd123e27243ca8876923f3c0c4664907860212ac77448cd80b610ec77e8a2d0abe23162a3885102162892460c14b02aa098c45c489180b610ec77e8f0f0a8e298450888911466296c1e088649123224443048a1811e1142448c10b0a8e2972432c301093e3ba2431c6051cf11a2651389c313ee0aec77241d787863b9a085c49b09ea075a02dc10b0aa2016a085c5650d12224402dc10b00b60a1c49c468980b6042c14b89b880b7042c02d8a8883cb0a5c344410b83ca042c02d8a7483cb0a44085886510c60794085840d1431218e431810b10cb031c467486390ca157c0f2810b0a82286443183c31bca18f415d89b31e6e0a1c49948658216294a0f2c10b00b60794466485b806e0c3c406c01f02d1079606381e48fff0a1c406410b90b621942b287ff02150b8e14c87a282170b8c43f8287021522467078d7d1e59219608582e31dc1216e148810b85c6016c0858551129217b613c88e28217216c02d82e310ca042c75e80f10abe150452788e31a6a21e2085c85b00b60b8c2b2889101e2228407885ed078a042a450c87d1e0a2302448cd75055e112c52788e310f225246be844702aa037c623826b1769219602d82e310bb3ac4471485b80b62992171c0c705c5216614389268867389c1ad85ff0bd610ca42ac9ab0576217a41fc15b02c600823f8c287122d1dde0878d7485c707943bb82e31e6e20fc29f87f1095a3b5475a483f928609ec46e47f19db2201a3e7c7a304f61ec2171c83f0eee079479b82e3050e250a171cf370f9e2124131814b1c920b8c30347cf9e6e102425484af109236243e782631aea043c6f18287128d1f3e3e785f50fe12126143892c907f1ddc0f28a29107e22e4775827b093a24742a78a24907f28a420b81db095212bc51687d904c635d40878de28eef079429f805b1e1e21043bb883f1d863a2a3bbc8410eee3c3c29f863d0bb60a5c64889ac8eef3d044208f3f07861024131814b095a1dda420c297132d20fe78a8f268f2f0a3445c41e580b62a2402d88790f2e079402d85411e2e238c7428a98854b238c4e58275129107963cb805b03ca29b450b8263029635d407882a514e217d44f28a511eaa39b2152c05b054a29b2418c4eb072107963cb805b03c920061828e311cd9079654c8a65078607944fe85f5054a2a6a3ffce0f1afa3cd23cbc05b145d1e5615d8f608eef392471b86068c230f0c6f245fd860a0f322f9c6850c51076e6fd85e683af15040eb85730c6e3ae430c860b0a3e07547b341d783ae1864300816f1c92076c7b345ed84f2248a085cf170a82042c23488711a6a297a085c10b057e3c8c2f68812821718f4312810b0be636dc49545ed821617ba2f3c5571a5e39222e2c5d907910f7e06c83de8b2b055430843df87be10c22b6cea71c4d01b672b8e6c80b7016c533806d00b629ba036c54900d9115e1e182a589560c047af406d88d2157402d854b054a115c036805b1e86031c089810f0ad60bb427885290ab6)))) (q (q (ReplayFast.packedGroup 6 0xaac14e86ce8e5b12ac3964a5194a2294c52ac49f0e2526b6049844d00ce2b8403589ad0df5294e0498091002e0e742a58511030e2d6c23e8b0c94a31c7c04880170a96061c3598b0d012201a40338e5d04ce2cd2525c0e315d9291e77886a8948712b45024703838a1c0c0fc80af00fd28f60af81f4946f05c40d844739a5e11ca519c17d098128c6100822c944b07147074a1988ce390a509c40d14250106020852a840b02a41024a17838a07240b44a0f887a352a506c2251181282e2a08d5883c70ad40f14a099be63a02503caff06763142493c00b1a49075e1a18cae80830ebc493403d8946075a01dc03b007a010456840ab887603ea012c02501552816760840d1de127fe21b841b13df00d41ea49c9875e27224f3c4f909b5279652183f91445278e10d81d293bf05f40d949dd897e156a4ecc7f518fe33d42408d088feb1fd463b847b19011fd623f847d19ed053e3fa887b029e203a3fac15302a21fd23f7c9d90fd612ac3f749d9896a12c454249d78e2619fc0aa86969393088428649c581c603a40758ad69387006418749ad96ae10b45a8422983b207fc114420b801226b2030c06100be2e02102c2051b4a082a4d6c01d061d260605982ec8f07315c2668c6e842f09ac4c0417f8f0604b43b94147828e085c0bf40bd817a03724d5c02701a126a6058813c934b36d40d849a189da07d24cdc6891d260aa24ccc03702d917962f282f91be10f0e20083c2931b0b3c174498b84721c0a460c4690c0a18344608470931300dc42e49858a8239022e0c56102560adc31c41c1838e070402d45ad8b8216b24c1c4db039d1a3611d816c8bdf17642e541738bde05ca04bc5ef012d0f661dd8b82812f025c0b98428812f17bc0b9868d0bde025c2278707008a0f641ff80e518111a3634682910ddd079614881e48543094c15982a0930309a4633497f866233b24bbc26904ce2f0a4b5c5611b212566719855691833d9c0a581bb03e91bfe276823f0a5918fe03f81fa8b3b13a46ea412586de13ac09245859d063a22105c20504150e2e27288c0871301ec31f40b981720372177c38b0ad20e22101c2030b0a15bc37f417789020bbc2ce8176927f15042b9423d847a08c404d492d806a35e406648fd852e23f2493c2151acd248e046808f0a192246033806511210e3e032806b071d211e3808b49108e2db248fc6d505161a5a055c0ab0101245e0998de285bb0b7465382e1185522160de8d62854b0a9478e8884922704bc17647d9823202ec710479b806a0342361c7d9139503e601080f9055510d621a86c30f35241e14c88cd850e1e920f1c1bd03c5231e2b0855d12ed23162af856112d5230627c84dc916734c443b48998fb614c2448c0891e3d2176035885c90fb21f46458b8d03ba313243ec87d03aa07845c4487d970e07646254877892e15346ab420f841e073a439c20f039521c60a281d090cb0a0c147887c90bb0bcc01042e385220b8a42cc2b50566201a42bc099039521561598d62843308640e9479b85220a643cd485384421442408c81110f11f664bd82c712911efe3ec87be90932cac65683311961211e1978b54908b37142984841856a0aec4ac44d18c1613423d9c7b10f660b1c3e04811953206f44bd47f19a062dc468847df89c213f40e547db811a023c28846fd95b60f6c5ac45ef8e0e1bf422386f08bb7176c2f740c1818200823e8c7d1081a31f23ecc98905fa265a3ebc07b1cb11f4e3eb87d310b91f5e4e5829111351f4e1468ee08fa328bc2038a748f7f272c4e08997135a304c6ca47ab876e346216ec2dd05be308a3cfc28b0f451e5e3cb827f05261eba3cbc90105061efa144c289033b2cbc0cf819d03262c1a31fc4410c7d0a263d182890f811e5605d81188eef0ed417e840719d11a26166809a8d031ddc13145ef8bde26522edc4110bb5115602d843b00da0fc46c384548c23100c523445580da106422a855100da11542a58403149d183e3cb89968bfb10442028a088ba7103c2e945c3881e170a2f0c5e11a9d17c651583f9149517be1fc89a08bc304941b1860e8803103420088468bb710044c5445580da0fc422a45d3880628122e1c403140d115602d843b08a910c6228845e8787213c1fc885680db016c21881331e1201b41e1856585223ad2036c43100da170c2b245d197de300c56745c380b604cc784805b0b86107c78d45658862170c02d806d078615922e1c05b0b4710ec6c34565883e238a218c56508620f0c770456d852222122b2c29108630f0c218885c8a7b10ec2b5453b89821872257c10f1c0110c62a5805b087610c422ace01021e119221aceb10d862262219c08d05ad10c602d806d083e0f0c42e43e585e20c921efc1b7005206ca1e1c0c700d9077e24f8a8e80db0f7c1e181df00b604cc0368f371bc617d41f28431050e204448587ab095e373a218c927050a1f7a1f2cf3700b604cc6f18917050a1f5a1e1c3df1e6e077c03687f110b20f0c1e485df0c62155c254893e83bf0f7c03681df1e6e364c218892d04f6232a0efc3df00da3cdc0ef84330bea21246c48287121d077e1ef805b087615ac03684f108663cdc02d843b050e24b41e1890707ca17bc131814b1aea077c078811105f2174c21a44339e6e0a1c48e43df80da0f7c14b89c488630f0c18084ad1dd10f7e03683df0862) (q (ReplayFast.packedGroup 6 0xdf45ff4395872e0e6c1ca8cf69607310461b8481183d0ea621683a90b39190e2b0897a838b07143214af980d239d24e7c9cf060227a23bdc77b0edd133e1bb84ce8e7f33cc64e84cd19cd054e159873e82a31e8c0a88153100d204e14888068a2f343c28b8cb2900b204c13c88048bdf0c147188e5e80630e34018838686a70fd46bd85ef06a52bce24f84671cdd2bc62568d909387001c4e14add80ca07ca56cc2d504263ada562c56f0de51dee3bd82c70ecd221e4438c210a2e30ea443c51b0a2a30923b6c88705660b043b64a0993462b1233cc3350cf108a605082288b3f031c2cf49e789d6371a4d0c23f134100b608a802c923f043c70147e789ca279a030c05d00c11f7e27287de82ef08340bb410b8aba042a2cac25b0b2916862d0891e8b8710642e146d5895a1f9a19dc43908c9086e10d84d91ba108ae11586d506760ccc1968b46845708ac5048347067e2d4a504ccdf069a2d0a115c22b19c11026182840914111a86300853f0d4214d42b94ad38816347a565c4ed1b912b16136805a922709044894ab3893a3642558ca971d19162e2778dc88af720f4187415782ae15ea06bc0d701aa162a552cd8507c12a8e2a0849f08ce35647374a979d4e11ba547c2c30c7929e6233849f090508ae1158cf894df295469182a894db0eec68c4a6188e2391c1294a5b95262a6c27a8a98808301042994a01882a103c2018a00947b10f41ea426187a228f2129c2530566098252ac21d030d274e20f855a9347139c69b46218ac2095431041998332268a429c30105fe274a3b4c769075e214c2a6845090a70ebc68e8dff10a51da621d8db28a4f149c2b547418ed21d04158873e8ed30aec15a876894a30b0c15b8826927f0e9c49f4a4d8a8637d24e2cb4706f22d123e3c35d17d91f0e4e287c30f8d28f601a8eab0621276604681368f870bf43e149c586021f0a4e0c63d0a6a11ba268c2b709a100b6056802d00fd26b627284e9049906660c9819883bf39ac0ef84ad094a29e20efce6b03be2a124d1c1990322062c58141df9cd6077a2bec57d095a3bc200dc01f0396074410d8e4c8013006c004816892ef13ac694497389da08fc29944fd89fa35aa4b7c03304c5259e27781fa927f0bcc1b9488b886e119241ec01d001a032a3ebc44714991cce3998baf01ca2bca399c0e901c62b62359cd65089d08ae36a834316a904365518aa5021907fe02e81ff03b208aa2e7c9c50d65163e12982c102aa09822c6c23905d915f6256847689c30aec49f442d89d20714270436189de1f5a0f1c4f508d6078a07bc221013500061cc80a306f210b407b858f0b1a173c2be8361000201d2244c48909811cb61788e548e3f05140f381cc8e3315bc1164715801a3522389c0430166026a36cc01d01b51b5636a8b49066e33a236ac32b06622d8a369c03301991b3636682910516261a366c88b052e229a365c4ed047628f2363c9c112e60b1c49e46bb927226e4163896e8d6320f440a82c71051061635881848d671acc57880e517591ace0768ac48d6314240dc4493892638aa34ec441070d1a4e07480e517491a467328a7a805700ac027468b85e60c420ccc1991892067c57b4199832e066458a425992ee0962343c91d12ca0b1c4cb467b92ce249416389a28cf30cdc1958b4c8cef30140718c388ce30d0467c466f96ca0cf467d45c98b921a1c15a867087730ee422c43f787820fdc1e4465780ca01a471e45c985660afc33b45a1852e0a44345416d8e2a12b40b644d19bc2336a168c2970d390a7603280690c8505b6399816d0032005400380170a8e1c2213ac5410d6109b62778d3682db05b42a5872d14aa1c7a0b6c72d14a605b4366849f0d9505b6337816d055a1cb4136804b04ea1b5414e86d2855b294c2e4800284eb1cb40b6866f04da012c16d827514aa0a760488a5305a2005c0c3809300d601a40338499036a38fc0af86910a920e74228851113b226b4664842d0d8e19e213ac09102da294c16d82d10e5a005c0c3866f04da012c24c871f0d660b1c0da827502be19ec0de839d0e3109d6034833d191d078e0f181bd09a216820b6c2ad04da19bc13a804b0932195c0b6823b0e260a740bec17d036d05b6156826d0cde012c003801709321a4c0be816d03691a4e136866f04ea1c7c136866f04ea2952346c06500d2391232bc66f04da09d432b42ad84da19bc2bc8275855a1b642a384990122152c0258007002e061c0db81b50d1a09d2348cc1708fe303a13ac54b0d22128c35d82750d251a4634882750d651bde24c833d18210ab6048806900ce152c72e82ac8cdf09b40cf866e8d8f1b1c0de86f6935b26b423e847b18b126b6650847f18bd078623f8b5a83ab07844d68ab103aa2ad24d6c1d903ba2bea136c26d011236fa14ec49f0e3d09b6136872d053a152c38f429d84da127c2a5871284db1cb4136829c8e532b74565426d812201a40338e5d04da1ca4391c093012201ac0348e5284db38d40488017030e024c03484cb0a2209b43fa847f0e451fd658284cd162d09b60488017030e01ac59b8ad3161e1fd413686b28e5b151c39942ad855a2f7c00146578e5a1c4a0f0cab315f2078458c429d94a2151c0338ae1053a26b452986570df5294e0338069055d15e62bc86be8caf024436782d501e619a432b429d80ce2b840348b1b166a) (ReplayFast.packedGroup 6 0x3c00280cd002207940838239048608940228043050e192c33986a70d72101406b85cf079e00e41618045008603bc0748a9d1e5d00e600881e500860a1c3538405020e08e433982c30a7e012407280e315da2a7c1ed8d8d0e0e00e42b540d783320a1c3538405020e079400882430d72003c00280cd011608940938139086e15ac0778039850e1a9c202810703ca004412186b9047219cc3248225007212cc75186290c5e18042ba85230a3e0edc1de83b30d3e160435a86a90d5e164427b82fb0606053406b40ef9d46085c318858901dd085e024804509663a8c31785750a460cdc34c83d117ed06660078005019a07940838049008e011437786bd01b2100c25882e50332085c1338bc116ca2eea10bc199008a085c5b28be28333011c022804303322b22258c0d9008a010c2e783d10d310046008866b0962193c08381e5008e0114021855104e610a45c4464f802219ac08381e5008e0114021864f050e197c131855104e60b942e78b9d086e109a328c53712b112860f282430ca619442508653893a12a438d465183ca090c387464f8022196c33544b1850e197a1c1c6530c9e39e43284107802219b40838383086e011c02181b70ad612c420d8660896312c40f283830bee1954002800f020e032c34a867d0586010c02381b10e2215040a581b709321bbc33283d10d32036435e854f0e3a382437c85c70dad1a660248045008630342e8870d17e9199637781070706011c02181b7086e15ac3328049008a2e042a786bd01b22fdc56b8337180119961f884030cc21bba258c419096119862a680d30d461302258c107070610dc0f28047008619840a586651ce21184093856b036e0ba424c84b10b230a1c34c44b18932079421b82cb0a9e13042ab8dff0c5212c42c886c90dea336c32746998d5e15f42f382ff0d6a139c34f4665870619840a58107086e07940248047008606dc176856b08b608ac17c86a30982153c143857d0d5d198602380430361196e148865a87071cc4083838305221a621c1c1e501160e0a25ac66517050e0e0638e9c820f07940078005020e17dc06641078092010c055cbab00ff10ac115401183ca022c14c807f0e0e02ac00882ed020e0ed431686da802302ac03f87070532012402384b5076a1b6c21e801103221982008c07f0e0e0a6405584b5076a1b6c21e86e5080e011c021801108562c4a008c07f0e0e0a6405584b5076a1b6c21e86e5080e0114021818b00222c04563842104d6154435e401183ca0e0c11f8189000a00440b444b583ca0e0c11f8189008e010c0028011096a2c440c5816915fd12d60c48047000a00440cb819102d231121c1c07f0e0e0a640c480470e560eec25a838303221324642438385321cac25a807f0e0e0eec0c4804309922d9a0ccc2671611041e57d8047008631840c88b2a815706240238043015606744bf8bad099102ae0c4804700860014008856b0d562e340cc407f83ca06240238045008601fc0558baf16f609cc1728aeb033902ae14c807f0e5612d45e186550092010c00780ab086e1bac21c86f90dca1b6c115855f0a860edc17e845d15f637dc6198107183501fe14c8bc30caa07940458049008600145c284370dd610e437c86e50db601fc1c1867d1bae1174115438385fa150c2af8043058601cc1c18edd069a2ae25c2c189175a2e145da897e978707940c4843b02660bb45d78b85176b1aac2b54baf8312011c02184c9173a0662310c3c10c412dee1418b7a975b001400886e302d12e760f2800500222e742b54ba59b520baa5cec2ed171b07bc0b44b8985ca173a5bdc2990d7925fe4bf819116f52bee023804303362bea5c3c1171bad2e160f2804700860014008819d173a066234ac1e5008e010c11c869496cb0cc41e88b648e1b0d0c568470b80920114385870d062a13d45fe4b658092011402185d095630c042338ab092cf04cc06546d78abe18f2250c4a10e151b0603d89668d2b057c0d841e596ca1b5c34a86c103ca2d9436b808b0092011402185510a9e0a5c377871d062a109c06381370caa04a457680e5174d0e962a183a48d832d9436b86c10aa2153c14b8b818092011402186ef0e3a100c18a8b5516f303945fb4695852e09fc35e41e596ca2de40f2869496f30a2c36b4b658a961b0210bc049008e011410b46c18d8209fc36b4b59883e152404b46a98d5e1aa435a4b51801e001429e80cc842f085c5ee4b09808e01140218b0904d62b3257dc18d16212bae2a5854f098d25fe0218b7b0316200e0c68afa8d2701140218693159e1fb60718aea8e9710a42e745b589ea14722c7c6090b6a163a38bc74b0582200a258c5570c5218042f38e090e2d129e3f684a7096229ea3f6c7eb093e1fb233cc67916ce25fc67e4b4594b63372597cc5d03222c82582c09905b129fe24c89730f8d19e6734867916b1133e27a84cf0a39146e66e8ccf099a325228ac5150a3632da4bcc4ab12f11fbe53f8a8109562a521cdcf29119d08161cd82048fd302c417647c78fde12b473384b70fd10e7e1cd83a3073e341a338c32f0ce10e5e6788d010656343216accff1a160cd468a41a383460152031c05d00c62e1214aca5305a90a162a0854314390a065e38bd9099a2f5213ec27d126e1ea414a88f884fb0a043f5827d136d0a0614282810f750d761ae87c716f2))) (q (ReplayFast.packedGroup 6 0xfcc4cf45c58d32155c31487170ce611a406387530c420ad44a685c5129d188629f8ed1105e188440b47538ce6031c2ab86290e2e0aec1588ed1103a17161e085c487ef0fdc41b82b512a90fde15d82b11045076e20c84a50a9e377c13d875303b611541fb82bb1b2d1d4e06381db9bbe129413d875303b6182a1fbc5570c5217641fb475d85fe291a3a9c753106e0b0c3ba475385760af43a4422f86020bfc48280d91399025e04b86c1045e074a016c02d05d91d1e6da81fa8d7b12ec35e81388e8b0c04482474186020bfc4ad420f841e06ca14ac091052912962a7841904f60a1c2528d908a2f0fc42328b768a2b145428b473d826610ec3ca44018aaa100415d85da8e6f016c35443f7933a0fdc4c74735945225944cb8bd310a11c36143870c83db07b4709470d85321eb237cc70d0e7a0ad43a94459825611620e0c2a90382026a31fc00b02b218fa355c4ed0d562682375c185036d1a5634a82bb0562208234cc6f90d311a8e4af89151436212c5e9898e893b0a1c33e86eb093a1cd2305c6a30c161dc239ac67d050e0a5c47d47318e621d1c15d87728e630af416188348e5f1cbc16082bf0e691cbe39b82c30f211cae27e82628e4f090c0dc81b70a120874174472190b2383238ec11d04c51c6e298861b092d1c5e38b82bb0562202238bc8e5056a202a388c2d704c63744154470f84c61b4e00486d28e1b0b0c15b87f6894b15744a1427b894a12b413d867d050e24d2385c83d0cd51bde48f8d748d6f13bc6de44ff850e1ada259c8a108c109ee259827b09fd1b7e37b86df16860d045a9470794b2111c52046f5852e2332372c833136a06f44a844ff89fe12b437a460b858620ca27fc4ff0c16245c372460b89fe19f424c805b0dca090c3788ecc89ff05b424c860b0dca090c6f181350dde026c27f85308c1705b424c86e50486378c7668d650c1603dc35ec0b1092206da354c6a905620aec41246a990720ad44ab44b78e2e1af4161875c851b14dc1e3427d85860afc3a9427b895a1aa433e8555051a09f413d428d8cfa12dc47c828d1bbe21ea37cc2b10576207a13ecddf04f909ee13d8ebe896f19f425b87a88deb19f414386ea8de30b64377c08d02f60f7a375c29711f11b9614c82870cfa12b43d446db811e0932364c215036d1af612d82bf0e2d1ae6047807c8d6b08e42fb46af896211820bfc12902fd1aae75d81f68d5312644b946a785222252351c2bb057a1d1234fc411080a280a34cc833056a254234ac835056a254a084c2c302111a4e75384748cab0a6432a46738e8219cc15b82c3102d1a2600f800d02d102f605e82728cfb153c33e468386f627a233ec4ad094a29f226fc98309bd0e6e148839a89231244298465f8192197a339c2bd0e8119b62b4852a8cd727fc18780d28ccb114435246618b36378a259c4ad09662a1a32fc0c30041196e12082e68cab0a5c3dd4653884e168a327c1350c970904176464984c6058c6ba863181760332305c2430a6116466d081388b1313ac2994523886e148a29dc41b01a5148e20d845e8a3f08e44d28eae8a07140c282809a821b01cc08644fd9c0635d227bc2410466026a25ac5ff0c163d9a258c08f026d0dee1ae80e5001f003c1bd837706fa2af2250cb6d01ca302a1f3c1b51ade06ca1ecca33037100160028af88083001402043d7800a13f21dec005131103de00280f6847b001411e43b3800a266a07cc00501f10e0e002885c8607001434440c1800a030217dc005107d08960028db8842f001470e41f9800a38920f2c005171506660028dda823b001408e4173800a35420a6c0051b0504860028d528137001404d4021800a0082083c43b1a6637fc03641059a86268c22a40d182aa2982065c4a901573b6c740409789de01ec0fc40958aea283428f408b82be08e40dc80498b560bb2022c11705d9010e00283e6807313ac6a24013821e04da008c3071479003e4e28ab8800b004c13180390022003c0028049007207940228043001e00144b385ce8093107c06840138022004c2a486f0807300442a480ca8027012400880390116011402180970b9e031c09c84370ad6156c06982f90932151c2a5814b0026001418786a3141e025405585ff0baa1c84397803d0e4d02ae354847701b21c2c38740978072004420f8049018e022c09c80aa809300e41eb81e50022003c002809716b2259c024403980720f5c0654039975600e40f2800f000a04cc06640ef866231ca065c173002100f6235803c809300442ad81e505da06ac5ce8569086e2d42023cadb01d22ec2008c10703ca01243988011008e0114148828701560b9413980c70d0502ae02280430b9e0f4401c40498092010c05580110e62079409980450086173c213855117561a4c1438b9680731a4c024804317061a6419583431495004608381e50022090c0228043001e001401c80ef0e56032c06685cf08360f6438340ef8022079401c8551020e090c0228043001e001406680cb0b9e106c14384b4819700e400780050022079406681070486022c02480430272106c2a6853a8073001400780cb0e62003c01c81e5008e01140088273059603fc08382630356052c172854f09421064002808b020e0794008823900fa090c02280430aae18a4300838301de04845d8810516fd03be02180d781ca038c57a40398332) (q (ReplayFast.packedGroup 6 0x2ec50b82ae9213123c7154745969631b45ab462f8e8a2422004cd410012170c21387c712a10026014855b0a9600cc3178423019a11746e680088cc3109c330491599e233a41a78b488cc3203c2e744b99602315419b8c52892700d41884055960a0c82014c2630052124c3308054892712e448a89590052259c12181b70a62124c30e4967922a1c3a4afcf110c39256601484270a8e152c393870e922b12e44b9802890f70c846cd8d648cdb0c2c11544b98cda00a425c84bb02c621ec275830b019a0074460c325045521ee0148ec71c5621ec06644b98e1e00a40af84b9098a121c6e944b98052059433684b9019a0074192886c8cdb19b40148427084612fc22e86e30e1d206e11f86d283af075c659466d8052378c6eb870e88fb125c3368461075605a400f832083c311f40f0478397e23002106cb1318ea0d0c6414207840e08345914749960a0c9a2e9cb2516562c9c5988ab506fa12044e740718f0609a403884cd176d067e0cf826b04ce2f8a0cfce0b18d5013e5898c7b066e320a014c19f0e92174c40d804f101e00a421387ef12be2302014ce9b0c9e00a4131404f809e1d2206bca2705fa27da023c0d7008d03be07789148e93098c4ac815f12b219240cf85d3118e1d2451483a5149125660cf85d312b2259c2ad87ef12a1259e26489591a7e156a4acc2630e1e0594213842312b2151c69589658616033400e86de92b3156421347c986f61f22485c37b12152036406831091ef186c6cf82e8833f067c2aa827b084e170c47b8959101e098c4afc1ad0b37166c4adcc3f01c6302a4accdb111ed255e178861c92ab007400680cc92a72db467883431a1923de47b819f0aaa170c213827b12a3203c250494f811a04e24a6c26b181523de0cf84a58aaa130425284c8833f098c0cf86218b3638e20cfc19f101e170c213881b0b9e00cc066801d062212843e3815f0c9216ec2ae8621108d212e24b8ea105ed206e40d82628c43355c1bd82ef13aa28d4310481b9036067c0d58163035a057c2608649084e153c1748b05019a007418883210455013e01385ab1302013a40dc19f099118864ea881b0ef9067e4258db111ee151c13180331d36033400e83250c420c3433c4191832220d40c987f48323067c0c88b2f1912133463f419b8336065c0c88c42922b245458848f78a8e23da4a5cb6901ca301a48acb0b06562c3247ecb31099a2c6247bc84b098523ce0c880ef81de0d0c19b8c7081df03bc63c48eb95722afc1958aba91d32c7c5b784cd16bd239e193822a91cb2c941958b268feb1fd458748cd836e295417448c1804e36ba450cb6301ce2b52425c5471096193c450826302c600a4066801d06221b7e19286798dbe19e2450c5471bbe19242ac854b04c606ac0b181ad05d22c14066832710f70074436c31104551ca639480e304d62b9a435c0e510ba17423f6c7ed0ba121761a1833117e9216601a88518f5a0c42425ce9b0a96098c6ef884a8453326c4248229157d212e32481ab05da1644174483f90720ccc55d8b2704522c6a41ccb6916ba133458e4837894612ac53e483596c22c842668b728dd31c0437447dd88061f72419c45f0c3a0eac6b4482f89e23bd4177482d866e344a415c4ab151120a60648d48904b03242dd864b00f9208e20a84031475208651e83070186010a28ac5151a2e32d428c8d0c89fb13f4261406f813201ba27ecddf03560ba417684fd0b2101be0478d6500dd1f5e3eb8a728b830eec2a085c08fc325c443647cd8f9a0d6c3f0481f92be06f4425481d94ea04ac3c7481b94a2095a40cc1bd109d1f5e3eb8a62902f2c14227480f84c600cc6a347f784c6380c3fb872a9013202420383f51471202673e8a148fff023c19347f783d60aba3ddc035037e1eb600e80cc8f2b377c26447739c2e0bda3b7c5430c3e1814180846f0a7238ba1a9c3b706a518be5d282ec8c4334ac38745ef8936178623385ee86a70bf418a83528adb178476943fd87fa36421bbc37706fa2e52267c5bb08c9076e314862b0c021dba0b7ce03055d025620c8297050e025414c87a4812b0a1c47e8287012a1e542ae856d03b6188204ac2870ee615b40ed827b052e23e447d88ff08d23a9427a8a470c5218bc04a816f0aea13bc26788f08c430a5c47c8621156623ea3b9c287052e09ec47c87730aad1e56143856d052e031c4798a4311f11dd65108af313a116d61dd85b485630ac415d8818856b20ac15a894a8ee709ec317823b09da1dca3b8c15f09da08ec3b84773918213cc29742118422061a3b8c1f503f6348c4d246d5809628da253ca8b044e21aa082c441020909f636a84a680c70ad413e405f80be018a142c53f05091dbe2a089c089a3158426841ff814207fa1d9ca5307651d4e2ae89848003047c000470389d21c0a34fc69f13c9194e09588f6894b153c3298ddf0ea6129413d876f0ee22814143880f056a23a23b8c7ff056a0a1c473476f9dfe0ad414388ea8ea7031c3a9476b806a36ba3a9c653094a377c3a982b7058620a23a9c76f056a1d3a3a4c74905860ad43b5474990460adc3a446539bbe076c2aa854d0e2e016c06386528e2f377c39545c58b8a20b415a894c8b8b0aec158881a83b715340ed440190960aec4c741db894a09ec6ef81db0ce60fdc2a785c5018e1002310c7630586202a1f9c9af1326) (ReplayFast.packedGroup 6 0x27e04f829b0b7216a4076883e813f013c474809f053616dc2dc85990b5236ec5188c8a81bb13ac2b6400f831a002406983a3094a090c2a7800f0a6238ac33c400f831a00241d184a51d9a00b430a82431c0a378c22d82cb01fa030c06e815b0766153c0c4826505b614940d2800e8153046c0ff400f80c200e42898453001e355c092803b01de0e4c43588eb0e8a081c11480a3015215fc2b885a706fa08b459240a9823e048c561400f801e0e4c1cf8327072a252a007c00f06f627e2007c2811072003c3fa8207105e02a411685ad077d20be47e8b2885030394140882f06862ee40528bc8905f2efc0528bce8fdf0dec4fb44a58012063420f802d0d12153c26286de874700b43f787ed001206341d183d1086e20bc41084a4905f0f4421b8d4110651fbe00483a307a2152c3d382318a9e08c21d1c009031a0e8c06947ed94a6000a1d9c1cd03a2023404c83b283230644141890a8a33077c02343a3874600240c6802d0c2a10dc33c8d5705de1296278856a874700240c6802d0c2a10dc20f87a701c20b6c26484c1094a06240ad82ad0356193c32f82ed05d2122c22d8d730ad60bdc24384f106c6247c04d806103fa21ac3a28a9b04520e8c1958b270a322d6a1d1cb250a322d3a114c8eb16d22cac1148ad50746028456246159b4618523d3c54f098106360c682628f2b0dec3d3476b86f6243227ecaef09fa1fb235ec82f0c2913f6071847f97f22b420c6c009031a11fc21484fd02b6378c09c80890cbe1af4178861d09fa06940c684bb0012056c6f181390112197c35e82f105e6007406e847f0852208c6b2894f031214443ca46bd89fa06346f1847f0852359412186bd11cd13f60c680090cce00b442d84fd031a002423f8429005a1a241ea85690a57257c295471781ba173a27ec18d0012199c0168689193e11fc26284290c8111fe0c6854708fe12fc2a5872688ff06342a3802d001211fc3448667064a0324187822a88ff00b4004855907a21a242a386de84fb011c0f0c47f03c106360c6827d09fa208c0ef84c110da2db41f286e089fb09f40c6855b0a9613f213ec02d001209f40b1871703560f3c2b583d1106a20ba38bc42905da0ba42a587170b2109f6004802d031a130c1e880c902d2007c36f418d805a002443d8547104606340ad827d0ed61fbc0be82ad12ae197a3f7c00910f6151c411818d0ed6056c0d2854f055a197c17882f301c21f760c484870f2b013c225817782ee1dde3bb80e518011dae004802d10f6151c411818d04fa056c32081b702fa0ab432f876b0e7f125417b4641891608aa13ec15b0a8e08cc0d081ab039a153c15680e11042197c25084f11b861fbc4258d57121223a41a48914831b21ec2a388230a8e1f1c264854f01c212820c0c0ef031a23cc593884906562c92016c26300121e5401684ed1c0900b60048795086e00b46ef84c313a609f47028d2b0c8207ac0f782e9030206743ee873f12cf02e4250473f80120f44261873f106b355c33c47dd88321f7239fc0090172130c0ce89d304fa1f2433c8e2b0e7d1e560168795047e13b46eb81390fef1f6c2974795805a377c26188350f2a0024214862105da152c17487f70b2121de2ad827d10d920d60048ddf005a130c0f786210f2b156c13e886d04630f9430e402d801200b40358d5704621e5411f84ed1bae39ec74a813501ee14ba3cac15d00d6197c17980d3083e377c3ca8e050a9e07bc17488f710ee08844254231805a20d411f8230906b00240ae806b0cbe0bcc43d876b947a0dbc386cd6505d908c61188d571bbe3a846a084970a9e186a016c76b005a25cc27684870a5d00b6016870d1bbe0594277830f05e220d42a384c90c3920d601683d100111c360048e050012377c43d8547099205940ae81f112ae0c3a0f8c3d3060e392c32f402d8ed600246ef802d0ad207ac27781f10e1a034c004841f09921f1c05c854f11ee067433c87c9091e1cfe41a873f06860394602470d90f60f52016c0091c0a1dac004887b0e1a28f4016470d9bbe151c264815d03ee01a432f854f05ee051c247819d0fe6106428a870c90f7151c214476b8012377c11f81ef0ed6381443d896583de370a43dc54708521f1c436c95310471064411476b847e377c2a384c88c430f3c2b5400984c6188400443db860635fc07b84e280532f5c0528bd08013098c004816310a200a20bbcb5515ae2dbc5b58b5f07b609ac0bb447b9626039c5644029801211ec0b1876b005208aa3b5c7ad064900a6004815b0052109c2ac886c88f700a40048547084e11ec3b581b903621234115466189d23aba23dc00902c621440048547084e00a4115848b092a06da014c02904c509ce6ab8f1109c500a60048243035611ec21385c30052077c4a8402988f6109c0048273055a06ac0d08233048200a4330809b0a06125c43b84db063615a443d46618cc211ee00481ab02c600a42a38e9b0b0225920f0c1e1161a11ec58b447f808e03a40728ba708fe2e7a139c0090342203c2a58273084e2e224acc30b07063702436c54b0a8e233240dce2b09c51dde19b8b788da71b4c588834718e51b4e1a6833f161500266d88008831f346c4fd8a2b0eee29c2004c2630da6002401484e50066033400a801d103614bc0c783d7026a108c43646d38012375c369400984c600240148033019a))))) (q (q (q (ReplayFast.packedGroup 6 0x19a4099805504c607b408c856b03de13c42a38b9b05b2064408d864f023a07e41b482f6823712cc12540a9801200fc027c0c708450116054803f801201142d180c7140203142a580e104c6151c2ad8055098606240d281ab05da0ba408b803f1a9628242838749102e08ac345804e807f01142ad826300aa151c26181ab05da002408a810f0a9606940c485a3018e280407082db030208ac6ab8e2b00be083401f817701ca046c450417798022fc456b4045808a00d400480c702ee07fe4ab831082ef01542648009008a168c41181ff0982153c0708035055a2084322871d05e6098c0d287dc809f05dc02741ff801206040224149839e0522022c009018e170c0f88009008a0154260854f01c208ac6ab82ef022a173a022c009018e170c0f88055001201142b584c90982153c156871d04c606ac0af82ed05d213c4097822b003e355c18d83da808b002406385c3008a07c648a81f106820d0c5b641f196c60d24686404580aa002413184c9035601120c9c5f506150606063830a80ab00240c080c700aa3bf4185418180aa002421f8441061501560048055030202a42a380c71c2a39c4211418180aa060400480c7084617dc2b585290cf102a600480c7084d015602a897304c602a40c981f10486153c715853083e31a242a783248327098c0c0800900aa156c06385c30ad613ac4b98dff0b46016c0c982431d9a1bc43934193922a23dc3e1820d0326254a054c0550012156c06385c3108d01560c08dff0012168c2b586e30a52016c174822b00aa151c2a5874880ab08ac0c08009018e168c500856b0a520ba41768dff04c61b8c02d8871021e16fc05c80a9040e0152054c513031212ec0d28327041a0e4c01f80a901ca1e0a02ac68900a90606004843f0876108c2b481811b3206044b982630ad21a2429541818012060408b8de28303098c00481171bae1a24115848b064905f6333830e8117380c7794087980a0d0c5f9400f966a0cac59c40098012003c4148db104821fa2007c009001e060404384e51bfe090c70285331d8e12fc25d8e2b08520f4c115408784c6022c0c0800f0012056c04389c309ce07c2043c181010e00240be808a83fb01ac179865e82fb056c32f82f107a21872045c263010e06040ad808b02fa23340db826f05d105f60c08087011606dc0ad800902fa0ab432f88350e7d022e04388350302090411981a102b6022c007800903fa0ab432f855305ee0c6c04d41fd8a9e07f4631872303220bdc32f41fd9d7a0b2c05e408b810e0604007800904c6274c2a3854b141e07fc045816302b60e74070865f106a021417b83271c2a359402387330fae128c2558682810f021c131418d926e1d9449889450b8223b2043c087006a06040af8009001e06341e887a7055a2084042815b0cbe0bc417984c101c206ac0c482db090e138c17482a703f906361318087006a0604004800f141e082c4e189270706151c1f2818905b6057c0d281ab0a96021417682e901c20f441e9856b031a193c1ed8b05123e0abc26a81fd80be048e01d81231142046c1188ad68237039c5968ae316de046c102418d929e3594359850f031a07f423d817701ce08c61998ad083fb0d343bb418d9142048e0768776810f098c0c687a709821904004818102b60ab432f847901c206ac0d2815f0312003c16d8429086e15ac327882505da0ba416485031c06122c17b84d71cba01840fe809f01de09ac43588eb0e8a08a409183990146021a0c6c18d04c506466ab881a831b00240c0854703560bb42ac80d31aca239a0c0c263001e00240c08dff07a60604004800f09ca38146ff8191038a063427c838b01921bfc73041c5879e156a0c8c1810012003c0e280c903221314730838a832313947028dff0322081e2a784c4838b0024007818109ca38146ff85470a960644344832504560f3c6ff4191847e375c73d894f0c4e02b40e282d88303003c0048d41030206440ff803707a2216c3e386891cc216041398823040d06460048d41030207fc01b8191001d081e3708b6c83ff0f442ad41819a8200240c080e1001e081c3e382310d12032473081fe846313a4702862110461282103cd41001e00242ad80c9079e3734730868903ff09cc33c41818012152c264818107a208c20c8c00907a213a40ae8e050f8e07c4411830f16da0bc437041818a9613240c086890a9e1b7a0c6c42910ed0606007800909d23814310854f10ed003e007826281bb0bbc3b540298e5203940748ba9174213345d9400f8746003c0148243005a06dc25f84bb0aa500b61218ecd02b600b2038c35d0efa257442189e1037a03cc5cc402d834a124452a4029805a0e8c004818d00520f4421b885b099e0372014c18d0012034c1d1818d005a0024064800f01c223dc20f861500521a2403884c5091603bc0c087b1024b09ac04fc5d110ba11fa038c6791e2214c2014c68900720dc411b8dd111ee107c01c84371c0a149c2948679064a11f417281910f921e545de87cd00e209ec133851a801f0e8c2898009031a00b416d825b04ca25bc0618615001e0f442a580dd124e216c18789c307660ef40c48ecd0486193c1788e0f01fe02e4167809b1c0a09bc1c981b70a4a027c01484190c2100a601d804f005202a65718b1f15822cb40548ad6813f027c20c804f023f23a4014c0e50051) (ReplayFast.packedGroup 6 0xb0c08640fd860a28aa050c0a1014a126c38340a594ba111c52240a194d6126c533409d94ea29942238a4e80df321c6518c0b183a050466c405f953209d454440338cee00240718c37065630d2004cbf306562fea001c0030b560bb42c1800380121544001800904a2000c019805f170e1b8a02fc0090a9200cc6ef800304da031c0c140338066017c00182ed010e01bc2a48008810f016c08b8dfe80df000c019805f05da04bc17487ed160a0b6410b80f7043a000c1768d550a260b6c0638117022a1f442158dff1dfa0c2c115813902ee0794135811f1215017e00180c5018e002402f8549085601860ff80a880bf00242a480458a9a1302019c0030012098c019804504860314406805f0a92099a02fc263008a090c0018033018a203400485291c220b946aa85cf07d200fa022c2630066000c00480c5008a20342a484c904cd011600481ab0a9a15243e8842b03be35542504033818e000a016ca1b05fa27aa014c853150d000e0048551001215240198045000600a4276826e805300a4019897704c6000c004885b0a761c3a001c029008a0bb409a803300060ba44bb800904c63aec0af815b02c600b42a6805f06061124291864909ca0f5c763405f83123554174851305b603f416c8b051afe0884030805f1a720904091405f80520bb409a818900120b6c29d80cd003a3584052822b01de23ac16485d301420272022c02900660024121823f0fda053422485230e1d00fe43584fc806700a4004854904c600cc695815f11ee13243e3803f033a3554022830b00dd011620d805f0c3900fe00480290a92098c019815f0992059469581e703de381401f856b08ba07c201fc2eb019a02ec1578da8806700a40198263001200fc2a484c90e1e106c29183ed0c3900fe0048549010d00ce019826300121524264870f0a9a080408d403380521fb4131803305ca01140d580090a92203c2a68518806706ac11980290c9e0624019861b0012152416d8d550136112429180cd003a02ec18882ab18c619e418f81df007e05d2037c7c317e603945a6405f883614ec178866a808b002420d888a805300242a480090aa201bc02f82ed00523bf40eb8045045237f431680ad05dd000e529868d0005017e014805f03ae08a46fe82631b4600cc32282ee83af017c014800900de075c02f806f0052083411f870e841b002412181d789d6075c6d9852e82bb34144168b7280df017c11481df098210ac3e8895080bf00a402f820d04c600242a68dfd087a3bf406480c304620c8c384815d00dd08c621e8307070e0bbc27784e70d79083602f802900120ab41f4882080bf00a421e8efd00be08a4263811b8c3a0f4433c405f805210f477e8229055a20841e884c10cf100a6004855100121524014811b00be098c0b181ab085607c202fc02902360ab402f800904c6056c32f82f10356083202fc22900be1304116c679048218720bacb21162a2b940ba8b3e84370c2c33c411b8436017c01480c9018608a4263800904c6046c100815d0e120bc4106c3e901510806118820c823708a4014811b12ca0802014c05f005208a418584c104c908a62a680088437017c0c1c42b0fa2092a014c02900be002413180878a9a056c26088cc80531c34014403f81ca021a014c05f0012098c10d8a7f099215340c1819d007e00a468683d107d2046a10dc26300121534100820d8d120c8a100c85b0235017e00485490012154402f41d79aaa10ac1f7405f80be075c221856b061614a413241d780be002411f87ed048608046b282eb1b52098c6aa854d03ae0c6432f8e031aed075e0eb820d07620fbc1e78526841b0ebc7018e290dd9075e1d381d707dd080602f8247047e1fb411b809a83cb0db41c58dfc83af090408d40a581de049405241398da6083202fc0090aa2017a052c0ef02720cdc1a18c99014a32aa09ccc9b014a212202fc2ed129e0ba416c82ed00be10ac13183cf0dc637fc37b409d81de027c43588eb17d61d1402e811d04521bcc38c88e480bf00242a882e905da253c16c826304e6377c0ad805f1bfe022a02fc56900be0f4c185405f85da359429781390012098c01982730a9a1c9c24c81a51bbe062404e894f03ca144c02f80cd003a18d4115405f84c6355416d80c301f61134157821b00be075c14086d3040208b42b7829b068e0d340728bee8537228419f8acf16960e64379428182ee083413580dd0aae18a43b388151272243c16186a083af075c1408347069a32b2140cb2b067e2c920ebc1d7165909ce13784ed09ca1caa137c0090a6615342624267818e099621580a8849713240f0424187a224b2118c099011e092a105ccd1068632fa0f8c61d1abe02a605481f106a20d141a58b46840f211c3808bc50dd10816102800f801e0cc41a18cc4840b32f459983371971021e0438ada83c30c2c0f8411d87420e645a9411b898a19e2054c1f101520d1c19f8b6681532d341a68cec80ab1394299404589d614cc396852e807f00fc1da83bb0f9500fe3f183b70f8900a620c84150fc900260148009018a16ac6d8864b1a9100a6022854b001200fc0228055018e108c13185f70c3603842208d4b1bd6084c38f81331a5611843b485590a8e0b6470b845508a20e9c02381e114ee00a449a4055808a152c00480c5008a00fc054841f061637ac2fb82130876)) (q (ReplayFast.packedGroup 6 0x60c1a08bdb01c6309a029c03300a2009c2d5841b086e12ca019c03304c6058c0018053013f033405d8e0080e306dc3778a6e80a7014c019c0330006022409b8e350b9e00cc00c8093000e00540018089026e0334013841b06420f4471a803e806701c44aa80330926027c2a4854712aa0c94249822a813f000c0388955006602a411580fb096239dc04f40fb806608a204fc48b098100ce6ef803300e203ec3dd800313b2009c2a3809f12ee34f42ac86ea813f000c2a384b10a920c9c6aa867305a6081404f86bb0d8e05fc11780e501fe2a8450540fb804e00cc03885bb08ba000c16980fb1a96025436187bb05de35b410240fb80e20c2c001842705a619cc1f8808507d20812019c02701f6075421c8d4b0a8e1524070807100060b4c10b88c7000619cc1f886bb02fe00ca0eac0fb0a8e152407080030ce601c416982170d761b1c0bf80ff118a282a07fc46708de2bcc1808741120a0b1c4be40fb9aaa0fc4001867305a6085c042c8c50d762bc436140719bbe01c401384370006030c06483d5010a0c3c17880fb096203fc21841cf85a61b0c08bc11717c6039459d40ff9aaa10dc16985490a9a08b42608dff012a1b0c07f811781ce03b456640ff99a22cec19b8cc681f701c41144085860e010a038c027083e106c1f8843700060b4c06183d101c202144ec80ff0b7603ec04a81cf0d8602541028d5701ba0bbc03887ee81f716ec00182d313b203843398dff1a7a03ec0a582fb0aa6017c10286bb1c761b0a07dc2d3037206c42608d31091a0814358886b03a90216013841f083610dc04280031bfe025416980e10d86085a06dc4611ce61dca042c0270836038420f80030ce6098c0a58085012a0b4c54c8a9b1056085c7a986ba810b030c13182fb004e107c20d80e107a2154c01f805f85ea123c24a848b09c6318c0db404788a21182013c003004e0224529829500a238d409d82171c7e1b42013cddf004d00ce3b78686804f00cc0238649008e00cc02f800305a6025409d808500a2009c73180b31b5e06b40d180db13ba1f4416e819f1201036e04a89231d361f4428a8a9a810b000c09d822880bf07f4023c04700a7000c07d4047808e000c09d80c300a6161c04240538186000c02f804713ba0b4c01980950276098c17d801101b6045c2e7818d00a2014c0d6853103061f6c1a58335091e331a042c0db0b9d011e131815b02c6197c00e805f0066000c09d83d1079e011c2c3808509d6036c1c38d6d007d011e131815b0cbe000c02f8033012a011c0288053035a14c412087da808f0f4400e800305a604ec0f3803f07d2090421484bf042e05fc02341e787a20f3c41882d301be0fac2a48117040907960c1818d066a0d0465c418d97c2038c614405f8006017c07dc0c301f5017e019800304c6052c0ad865f003a07940d681a301b6017c008818d0ce604ec2ad81e6831b0b4c04a85470a9a208c0cf818c80bf0794028826302b6197c01981a3035a000c02f41e7812a077c33b8d1b0281017e00e80db1246023c339809502760f44120805f1e920c9c16981e70ef61b1c0bf8b030cee0804134800880bf10741f482f714b60d6402f41e78306028411841e584c6056c32f81e5000604ec36c85ce83cb000c131815b02c60794019813b07a20f3c12081e7083a15ac278803f04421ae419342418a8e3aa211bc1df0982011a08bc13b022e1ac2118cbe501c630b2019cddf006508a66aa85ce8417082c59d422185de37f401f4217842e03a40718acc842f2e8c0728ae884030b7c32941fd884601862a4842a806700cc03081fd03ff12fc74d41fd80c200cc131816303fa151c0ff87ad064a28040b18851040108365f180e3185508062a3822b00a206b47a482d501420e5a0ffc54900c107f603080330c650716255849f127609fc4de417f8d8e127c35d406f8a8236aa030c26302c6056c01988510006018440787ad004202ec3e8842b02763804169806f09760e2c3f384f9116501be2e78053035a068c42282dd033e0e5c47c849f11f50186001813b04c600cc0b18851101e033405d87d10856132c0bf854d00de1904030406f82b6000c0c4805100a606b40d1808d086601bc70081ca82ff077c260895a8067098c01984e502fe014c0d685328323067c16e88f90afa24020bfc03309ca0714131815b0cbe0074001813b032205fa0e2c56b097e07120c8c26302b6197c001813b0db206420ebc4e50fbe136a0c8c5cf07d20f4401f403384c6056c32f801d0006075c07d803282ff037c3a54033803a037c0ad84cb000604ec0c482d301fe07fc0288053035a068c046808f039601bc2a381cb003a037c287832709c60d640fe844b05a60644225813b00660284251888704b205fc47d406f904610a416e819f00de240447f84a911f107fe00e80df02761d2c2a3844b0e66173c0508559008d075e001826302b6197c00e80fb03ad079e26081df0276011a07dc0fb1c01079636c865e83af197c00e813b0a9a15240ef84c101b6011c028808d011e072c28784e31a7607f401941918fae096447f892f125210bc490418397ce038c6174175864e215c0c841659c9239e4546414d946a095a0a0ca951ea62a1209cc24300a9028605087d680e301c41bd80d913b5048e53289fd15123d44517411f86ce370208dc4f514f9045e3c7881d13fa) (q (ReplayFast.packedGroup 6 0x46e08d8a8283cb0794004829b027a03fc726801f012e063c26080c703b2126400d88c700060b4c1348cc3191a32ec13a8267099a1524404876e84d3002409e80ff1c9a031c0ec801f012e006c001830105a60844140422d835a0812114ccc31972323465d8ca518ca133424084a713750796004813d031e03fc72684c1003e025c00d854900060b4c00480c704d107660018009027a03fc72686bb0932007c04b818f018e1a1c180810a812f057c04b410b8d76150436388c70d62198c30281d70a82187c08583f683af231c39b861e831f04f40c7854d01fe00240018e4d012a0b4c2a386c3018e2ddc2108a9b151212ac66c418f8006002409e80ff1c9a025425e86c305a6031c25e854d045903fe0c781d705e2079400480c700060a6c00f813d03b203fc6ef802d85a607440168229046320dc54342298956127c4f9885314d20ed465e402d9982337428d802d0602099a07fc00302fe03fa0ecc18f03ae0794004829b003e04f426d84e309d2072c4398d23011a0f7a0c7c1d705e20024063829b027a000c169831d03b202542a38b770842063a0f2cddf03c9082e5a080e517d103fe343840f01fd0796004813d03ae0a6c17880c704d6000c0ec801f03a2079400182d3001204f40638499040208444638263029606b41188567045216f453386a3080e082a118c27504610796004813d03ae0a6c063826b03c909d635483f709ea1a52100c8c70d622104100426b85e2000c169831d097a2ddc21081d9012a063e361818f19a10766006801d003e0762115c6870cf60fe416441d7801206040eb41e7811a1baa0ebc1d705ed07962ac84c083b3136c271856909d2072c04680811b3a3c7a0ebc1d903ae151c00482f3018e377c00182d303ce07560f281d519720d0466241e7918a1ac442081e683b30bcc0ec822b035a098a10ac549140103fe35d86870d8e0c0471880fe83b315640ebc2f30012075c0ec41f1918a12742ab8d910c521a642e28edb04e9076606384c1085604920ebc0c70a9a098c21082a6827b000c004813d0536075c22088910e3a0bc4063826b0bea000c04a82d30a0e0c742a386c30459075e004813d0536000c16981d70e3a005c0348007002a38d470f88910ad2195c0ec8095058e151c39286fb0dba19fc3678aa70d7d0766448806901220eb42b48d710fce0c8a0ebc009027a0a6c1d6801f1c3e031c0f881d703b212fc2a387db0a22014436441d9803e278c3658003012a1b0c00f89e305e200341d682d301f632ec646822d063a1f6c2888081042a32f45c78ca506f2076442141d78fce1dc40eb41f1827a07c41d685470a920c9a0f8c2d9027a007c70f800d03e2057c1f341f185b2002409e80c7003e387c006842b0fa207c401286d905b7123c12542d9891204f214dc06b05ea1c7209ec009053617d409e42ad998e334419a8cd88503231c2e285670b7a0a02135c4e708820e3c1c4871d023f006c08f413d84d6002414d84411a9634dc49182ad070a002414d84410006224409e871d023200746ce42ad8012000c44882f70e390a6e004829b055a0b564ee80c703f90b2635d86870d8e19ec1e084670d260f1a163c71d1aba024428842b597ca039459e42ad8536002415680c71d350ab60048181053612f4158805100120ab411542b1811a023c28742ad818e18ca153c18104e50a7e6ad8a888537002414d80c7061609cc131421f853e087c364429f8a1e1b6c375429b8012031c215426f8d761b0c34383010af909ae6ef800900d61c7417980c7003e000c169826b04de09a6070842304d10a562e283f7100209d2140c735123908462a0821084eb0ac415a426f8012031c2a4842b04dd09ce11581ad024909be6aa8db307dd09a6500826884d713640e84269800608ac0928db50b5606bc0d381ad05ba067c43e880a83cb334c0f28cca84cf28b47488a28814b029453542658cde0d3c5b88b5684b3157c508404d809a3642128c2bd0e9904961288339024a33b41998ce484af1f44128c251072d095627c85010e2109463388ce9066a3382092c33f065a33f2077c12501dd092e0ef830b072e34346788c871bfa0ddc4a6862e848f2cfc6698337199508c65a08cc306863352117c4c103be2d12116c42116ee112c04e8cd681f7038c07d8a1c819b025436180cc8453150431e8f531ab6171c180877484431b0c20686868423150c555881f1435080635d86c70a82356407f41b5837208440da41e78d761b1c505817f01fd03364b689371502095406640d7997e035c64941bf81c606367ae8e271519035e06b80e3103e03ee17e830113d9038e17f830113a903364b6829f10cd01363ea804c8167293c1d28a2e8143256c050809f987a038c604408585860aec3bc4053825604a44d8404d8ca2287a019c6511b21009e64a8ca903b22e42004c003004e00cc0288db50b560134219800900a636bc0af81ad010a0cec18540858ab6027c6aa8085019a10643614053804e00cc2d5888b001300cc028804d00a636bc0af803300a2000c0268053013e36bc0d181ad011e10cc6da808d016616ac0138d5501f615242a38955037e063400441e5865633020eac335065e32f20c6c05511310026193850f03ca05fc36386771606038c00440fb813e0fc4042cd55010a21440668d450d86139c04a40858ce60c2c04280cd831a) (ReplayFast.packedGroup 6 0xa600d85530012006c01487230e3900a600482630006031c0a58ddf05a6006c02281df004600a4726830b198203ec20c81f080530884137402583da020401281e6804f01442d584b28047006c001806a8037002400d8003001e12bc06385470a9a10ec21384648037000c00785470a9a00241698ddf018e013c011871d00d20194044809102da006c727824d00521b0c013867e805305b4032806905a600a40138674805305b471f86870d7617f405586c480470024063854d01c2000c1698547005200b42e18427092a067c011402d8006151c0048029012a1b0c02780c70a9a0b4c2e18427055900a60278009018e153413180e10a8e000c014805f0b86109c0164029809e002406380bf0a9a377c131816302b6151c03f81a3092e14140e58427005101fe0278009018e02fc131816302b6377c03f80871a6225641034087836e318c4ac827280ff002406380618a8e1534213404f8012031c2a6826301c2000c1698547035a06942e18427033e073c04a804f05a21c72027c0190012003c2a6826301c206b42a380c7084e173c098848b0a063934336401b8126024404a850d003500b60d485ab05a60b74169895b041a1b0c35d84a9070100a64ac8124804702544a4400f8012003c52982630e3a377c0ad805b1aaa008c01484e509b60bd4728802d14de013c2a984bf0a5a021c0d4827d014a1cca027c00f0012031c529871d1aaa377c02d80230052139426d8e5105ea07f41f7402d85ea12ec38d40298012003c6ef826302b6031c001802d00c2013c0148a6f00fe112c6aa82ab021e2804050402980c20024063804f0a8e2ddc0168ddf0046000c01484330412145427f8a9a80530184004800f018e013c2a38b77000600b46ef805b14a61c740118e4d04c635540a582ab0552044c087856b09ae02a424a81e10352064428a802881530c2c17b404f80c2013c0044061805a003c131815b1bbe000c2a68a6f00c201fe219820907bd0186030800f0012294c38e8ddf00b615240638263004639340ad802d0a9a29bc6aa82ab02221f442a6824a80c300240638060805b003c0048ddf00b6294c38e80231c9a098c0638003035a00b42a3830b0a92108c03f88e7012f026416b402d801e098c0d680091bbe016c529871d00463934063802d098101fe6aa82ab021e173a03ac40118b6269a016c48b061601fa011c0091bbe031c001802303fe00b42a3806b8562014410f402d8012003c00185e91412002400780c7004607fc131830b097a0ac40d68a531aaa0aac0e0810f075a00fa011c00f0012282400780091bbe016c00180c704c6355421587d1004600b427d8255061601ac2198051015101ae0078009018e1f44215800314a60aac0e0810f048a0b743df402d94120c2c0f08257004a068c16d40238012003c063842b1aaa377c13181ad0046021c2e74023890e130200dc16d00d601a416987250d86146a007c0090006006c38e8069000e04f4448856909ba025432b84410b3e05b40358017061a008c00781ff0a8e0804016400f8012006c38e80030b3e224422085690cae01a4003813d09ba0254011809301120c340b6809100d6005c16984bf097a08041268323030e08a4028800e80471c9437d86dd0e0a0dfc373401b9bbe000c004801b05aa04f40118075012a1b0c46382d3012e0be417880e3018e0a145448a9308ce127c0858e4281c700742a6849704c609040d180df022d025e00f81d10006025416980c703fe1b0c54480970a9a28bc1808a93093e330204bcb77084232fc08d8c9280eb377c03a4023803604f40018009093212fc25d809700ea0254463802305f2031c1428a891526198c0858d588047006c07184eb0012007c04b8003027a01d40e88095004612fc25d849905a6031c544813f145e0c0434e82f51972081407f8481034e319209fccc3192e046e180826a81c7007c004801b012e000c09e807503a2008c25f818101c5042e420887881c7025416980c71512038c4088c8c81ff1a547b18a8c80eb007c272807509b9025e25d877080eb21cc2974023800612fc25d84990d861b1c35d80c704421a1c74c8d948037007c09e800305a6002407f8e4d012a063c04b801b004604fc17c80c7021608bc0bf811b00ea12ac24f8a9082ff0b4c66e8c97031208c2085c6c70d76127c085413f827a03fc0048023031e04fc0bf411b82362a1a0bfc00305a6007c7268097018e006c10888c702fe1a645438a67143e15cc1dd84070c3218e408d8c970a420b84372417f818e007c72680970036000c169817f04ce0c046608c8d0313127c25587e1151505fe00182d3038a337209fc009018e04f407f8e4d003e025c011818f000604fa0abc4670906381c238413f8d76150434386c7118e0c040bf8cf30cc609d46ac402381fe002400f813d1c9a025c00d818f118e000c169849903b2031c1088269027a03fc7268009003e025c0f2818f0982031c0ec84990006008c03ac8c704ea099c10a876e80470be424c8e4d003e025c00182d30036325c011814b08ee180430c8605035a2d041788ccd04220cdc28e81d680470dd4081825b0312313c09f8d37070a2e4c66a80a3004601d40ee815684d7289c40c896283cb002406381d9093203fc00f813d1c9a025c00d818f118e000c169821103ca09a634c8a8714ce187c2ba83bb0a3a)))) (q (q (ReplayFast.packedGroup 6 0x22c32f816f0296000c6ff81df01220be41ea8ddd00310246040807f053d023618a8156811300042a58003002a377c3398a89118a021e4fe8aa3152501ae4628a890a8201aa03ec2850c3e181454480750d2239e403e4085813a112c09d8429104600e601c8085187901f607e89fa80eb189430f85df0c0a11d429c84670796288a02ac4c100a901b650e89ed147e2a0453d8a5706b62f3423585dd0bae18342f584d31dbe3cca035cd590319015621381df0616170c07d8cf0808301044e34039827601fc01c40538ac215744ba4039807220ea026c84310de213c2f78866808326dc2ed89bf130e17bc4ca40398ef2261c029810c802b377c00a80298a9e000200ac0010aa20052013c5570c52180423b85e71c1227c200ac029002a098c0ad8027018e022a013c029000200541318d750cfa155400180270d02044c787851700da36442ab857700e9009e00a80290c91005600a801b8aa2000200ac04d00aa0104063843d09d600a4001801500d6006c064802700be00e200ac04d00aa000402080c700521554001813b085201f400380150112352438b407d887a031c27580c9001201f40bc815b1df6052203ec0110cbd01062fe804d00aa13ac01480010aaa000c213807d08720a8c769833b00822b64035801b017e098c0d2863a80fb00a4000800304c6052c33e85570c5201f434c808c80fb155c31485d90c02392414b83f280d709143fb405f80fa02bc3fb4055883200a40008055018e231c00186730cfa364202ac003000200a4131814b0832231c33e8d91052a1a62014c029141e00042a8855500060134014897704c6000433e842516ee01544b380b91352256a02ac977000606b405c85f5010d008639180208053098c02684e5000219f42aa800300aa154401480c700be381409d8419085201c4138806b035a256a038c0bd055501ae05c85ce80bf00a400080c70cfa000c339841900e100a600082630aa219f42aa85c3084e00a4407805f0b36128202fc0290002098c2a881ad012100a62aa800104c615442e1814b009a139433e853f000614f42ab86290c5618042ec802900be11c4704806a81231554213830b12aa230202ac263034a068402a804c80e323146c84021823e0082026c4190002153c000804d018e19f400182630296155c31486010122155c315853f0faa01c204ac0c9023e197c0bc84c107cd0136000854f0002098c0a580030cfa155c31485d9012a01d402640958c0211c4704853500d714e42ec83c900d5024630586131cf21cc2046c67d0a7e15cc2b0855d0ca2258200cc43707a2006417b40878276173a042c12d02521e12040c55f14c9017e02f863c80ff021441d808504a1014e029877880e326e452c886905761b5a035c84d09c2264202fca1300e9013e5278a2f07f21e3c4e582bd0165011e16b82a8805b089c2f840298a6e0f2412c402787a22162012cb3f19820d0c669400f801e00c46a780ad0965008e3eb8d14803704dc23240199c2e1abc193400f85e624fc35783728013161c6a48009071a023c18383728013161c1c8400180060024007843b003237fc00086e30e2210ec6ff86e304c635d44bb809906de08d4046811102b61a046aa80c700060254185805100e212fc0d280dd08ca118421383e301dd0006007801912ee000c0078009087600646ff826302be052c0b1887100460384014801b097e274c01680bf061600944ee815b05a6040c01380011aba0c8c1024001829600b418582d301b6116c6ce8835009e0ad4000804586920d3c65e401b85a6025400d402984c6057c00780090032008c21d8dff10e2000c16980950a8e006e36180c70035008e007801912ee000c007854904c6002421d80191bfe025436180c702be21c40a582d3061603ec646826b0a9a03ec14280cd037e181c2ef840f0799006e18584270b86035a00cc01b003200246aa8003001e12bc6ef843b00461c44046809900a208dc2a48046804700640048d550006003c257843b0052008c0138217012e1992014c0090032294c38e801b0006003c6ef80c708760b1415481c7004600a429e89a3004e135c18580450dd609343ff82f6808b003c004843b0032009c6aa8003095e15642e74029803200246aa8003095e031c00d84c103be109c2e1895a80470064004826314a61c7400d8003001e12bc0a58ddf018e152426081df004639342a4802907da0fa42314029861604941f887bf052e048a00cc00900321c7400380c7012602240148003012a0b4c00d832300a2017c2a48311008a081202fce350a0e0b4c3618a5b041501166fd802c8033003c02285490052000c00d80090876031c0138ddf04c6052c016853d09e200642ad805f05360bc470a82ef022a118202fc01d1b3a037c1698103009e085c08a845b056a07541798001069e0cf46624019801e002421d80450a92006c00c8e150ab2117a00cc009001e011400182d308761524013801b0052377c0638263029600b429e84f10356007c0e88507034a088c00e80df0032085c08b845b03320d8c1d84001966e2b3456f8b39156e02dc0004045803600a42838003012a0b4c361822e8053000c1698009018e003c01482630a7a139c18585490036056c6ef8175029600b421d8027008a19e2027cbe7030603942d58b3e808b139c185822c805b1a1c35d83010455) (q (ReplayFast.packedGroup 6 0x5e40ac81b2812b026c11e898c80bf017c001802900bf017c17140899c0a033a03fc60100fd01ee148869a80bf154402f40758c9a0d5a02fc05f018a017c04a807b09de00042aa842900ea08e4757864702b205840348011017e153c2608ecf043239ea03ac41900be0254000867d0b16183c1808089097608ec03a86c10aae119c0a58472812b017c04a80c58d6a031204ac0010cfa025402f8acb011315543d3405f80be000435b80ce80bf153c02f407d801a052c3ea85e70eb5017e00681ad02b2031433e855509823b3c73d82cf00be02dc32780890156074a02fce7b1bae13b400681590472000402f807d0c9e0864044405f8aaa1064214805f1aca0e6c1938cff16d60cdc68540c7834a386c4d040c5800203062aa87d2816f000404ac291012901e60348adc80ef139c03c80b709ce0c1c1b3869c800b139c6a784db1b8201dc00240bf80f6139c7578441017e1f62008c011018101be31e8ef900dd030e19083ab1ce102fe09782390c8e070c04d836506c102f600f816a816f03e40e482a88087233c02183bb08b102ae3478dd31cf6375c27d813501ed02a62c78e48813f10643ea401b924e2662006c263001a0c24131800d0b0a098c00685550d9a006c20c867d013d006e006801b001a155400082a4814305443ea400d801a098c171400d801a0004054402d805a0b0415f874e805b165c3b0400d805a003400084170522233a021c413119d0036050800d093209ec254813900850036148800d0142000401688e1119e22a43b082c3100e08e417681270bf60ee2006c0a101560b0415f8e870efe1d3c00689a10f1606ec3c0846906b631a2055c0a1000222a43b082b705862224403800d0eba2372050c4ad05220282052c1550fa9028600088a9013f155c3508628812b233c45c84091151010e00080a4805f16543ea402d84c60b8c016809f0aaa02e40174039826a196a017c2910072027c33e82630a7e010c0508dd90c5600ba021c09f04c600e433e88d71152230c04a8dd88073098c0548263015600b405b84b7008601340658038816f027c13180ab0cfa0a4420c8033117100b6131802d05c5013e14c84050f3900e61488038805b027c33e8263048602b4016804f01530a4446b404f8522106445488c300fe236c17f83150bfe181c23385d50b9a121436a8354805b027c33e8263015202b476780ab016e013c14888af005a228a027c67d118a0a4402788b91152178446d404f809e1044551889c817308e45ef864f059602e41ec81b0817308e46e58d490cc207cc0058218816f3b3c03140ad848612ec4ef40ab88361c2a054c24309da1a3c4d08bdf0c9e18fc165821907ae374a052c4b713161db2050c7fd05861d62017c02f0ec1027e0018564812b0bfc0ed4015802a1592048c2990f9d022e4f7857b07a9022611f86aa810b12ac558407f91522bcc46d400d8e06003421683a906d501f62748e04805b103417e802c80eb0a5c353402d8a7e3a042ec802c80db04cc21d865880d715441658e0f1afa01c2031c6f900c60b040a9405f889e0ebc297405585960862027c41111610136208804380860b0415f874280871fec161875680731d5416182c10ff100be2b18a8f0582201a016c28d0ae500a6000829705321f0200ac003002900863cb801b852e241a00cc4b51c91005614c80010de9003e1e2835e801312ac3b74001805200bc00085510032003c2fa80091bbe098c0ad808b001e00644bb8a0f16ee000c00a880f02761094225809d013d003e0048ddf00320054001800f018e268c78b8455136e219c51f8a1d05763b22007c00904c6056c6ef808b001200546ef826302c6052c00c8003141e0a1403f8631055e06ec040887900aa34b401685da8013006c0078019001200540018ddf04c6031405f814b02b6008401c807d09d614f201cca9b139600e44088a931cf218242d2860310f100e64b68a7b10ce2a0411381e2801f031c004c0010aa2002401c8019002a000c4bb8b7702761094225809d103a30f2004c01b04c6058c0218ddf0072006421e84eb0006002402f800f0721002621e8ddf002a000c09d882308520024225809d187a03a45b540439bbe006406180c90e46008400f80428083052c037403984c6052c00a803914b6141c0018ddf0ce6077c2608aad0c8618f42e38a8903be05940a040398002154400180150072190c0274039803200046ef80c301921c8c010815b0129006601780010aa2005401c8ddf04c600640a580c7000601343408d7500b6044c03680410a2e041a026c019018e098c00a8ddf0296000c02084e50a7a10945bb844b013a03ec1858cee808302041428041009a0f0c2f8869f0576187c3028e791511013602a82bb009a21d202ac285029a187c5118a1d10c628aa01cc0010a9600e46ef801904c6052c0638015000603ec085806a8073006c01c80551bbe098c0ad807480fb190c0858b77016501d6185842302ea09ca02ac03900320054001843b1bfe00046ef82630296152c08588c500f900e6063801980360064017c54b000100661318ddf029600540018055003200546ef8263000600bc21b83cf0276208c225809d00710156040828501f601fc2e18a4d00ea287200cc0150112098c00c8ddf02b6022c6ff8054803300546ef8263000600bc04280150112098c529815b1bbe) (ReplayFast.packedGroup 6 0xbc1f28325003a037c0bb40558956128c4684053897e25ca026c4b9140e0d341998afc805702c401540458f5e09e43d04021800a0082020c119017626aa009c0131c010096012804516720d045994039869e0cd459a40338f4a03643db402f864e0c940478714800f21c41074005800e00bc00080050a9619543f58293136d00be0018006805b33ac3a283370686338a014c2650fe100462518010800f001446b854b000a0a4454440058052152c00280070fe60a4c4e54029800600a42a58007051e238a014c54b000a001c3f9402386022a5a00bc0170f3e1f0200cc5cb0bf2017a00bc293051e226a007c30100510036006819b10062bda006c1950316065c58340058002001c002854b0d2e019c2d08ebd0d9e0acc2b0816d001a1c94234800f0472010403c400f88d21a5c0b689d714c1003600085a1001a08e414e400d80021a5c4eb82b30ac205b40344005800e0004002800d001e152c016400f8a96000476788e3056625ea006c007000200342a5802d0009003600080070a96238c002800d001e152c00382b3002e0b2c4bd40178566152c11c800705ce25ec7078ebd0a9e06ec52d810f0031003e000854b000e238c2a5800505660034512800712f50036002854b0002001c47180071ded0016019800f000a090c48b8ecf0002003473d897309da193c04a8e950a5e02ac0b980c700aa147c75d89e704c23b4a006c007005e001c019800f000a00347668017004500be000854b11c5008e2a58ecf12f5005e1628ecf0a9600bc12985b30b5e18146d682a10a9e245c000802301e6005c42f402f8a9609da011cf5d0f0d00360028033001e3b3c121800d059e193c03d400d89ca090c01c8022800b00cc00780070a96003400088e302663c24321858d0a8218dc6d68005104e25e40374005922637ac16281330b1a0a84078806d000a01c2006c0070066003c2a5800d17be0b2c32182c50002150431e86370b6236b44bd88e30472094c42a814b037607d427780b8801b152c0038033001a3c5c2a0800100d618f42d88879005e238c0aa825312f1003600080cf0a9e152c003800103be283c006402387ae14ba007c551001e152c5bb8007010202ca007c54b0066001c026800f1c1e153c76781bb14b6008a007c04d000e003c333854f00a6021a007c007009a014c00085410c7a171c2a785511532238c5278a651526077c724825d001d01560fb81fb028a0152026c04d006601dc165807480ef0134003807680f7139404d83d71d2a137a03bc5510c8602742a08a750f1e293c1ff8f0680eb0ba41758d6509ed013600385510a9e10fc6ff804c805f21e454c878f11c600bc4bd40718266245c2fb8deb1e12040427b8db51ce227241d5854f14b6077c260815c8063139c0478365006100162fb84f706ca0014738406588ce0342026c4c103be10a4411844b013a3452013c155009900260048301004d018e3568e070079017e20783bb00e900ce2a58032809f0a2c4d9404d893e0232021c2ff15a62bca019c0010fa500be0aa80a88033097c16087890f0e1e3424d8018805b238c15c89ca802300442da402988ce15042378a190c0e14dc74f40278a6a14dc77184ab152d004630b803c801b0204008800d0a82187c30280111c12009c17f8842802315040088a1910dd009e0aa846d1cde229a011c7531531005e4b488c9110a297a008c5411e16286446c400d85fe27d2003c011001a001c00b802302d2098c00680110046019c33e8555086a01f475e865d0b92027a011c00d000201ea006c027000600a4008800d0046009c1f885a3009a150414880eb08221fec12c8757115a1894268859311023c04084402985c60034008867d005a0a44014402d801a009c01185550bee168c4898233013639c42248426801b00b400685510522013a006c023004e00b41f885a3002215042a8800d052203ac202875911761344441402d85c60a440118027002219f42a0802d0aa20034031896b111100b633e81331e12155c46286290e4215ca006c437059601ac03882e91a9606840064023804e000c20c8022805322e4016803280470a4446780230522009c008867d05c622e4014855f005e3b3c2ab85f311c100be33e80110e420192011c4190046004433e829900861cbc01740438cfa00440118027052215043b088cb005a157c3ea85731566052c2fc88db015a010c470402388320044409807f004e004401182cb00ee016a011c67d0046232c2af80110e42017c559854d11b501fe00888130cfa008c2a7855700fe18a203ec29105321e4202fc7210522017a037c15500d31504037402f805e0282032c76f1171017e46788c3111215841fe402990c2008c465402780520302011c2bf0149004600880030052004617180c1002208e42fb80cf0cfa03040088bdf0596008c27484ef047217dc03e83f10ad2022a011c011018208e42fb80888023153c060802305c60304008805f018a06e43a384e905d201546da81f2804708e4171401181820b8c11c80230182056401384ef0c8e019400880bf00aa2f7a008c4ef00ca05840ac85550022154421440278cfa01a4274814b004d01a6011867d1b9202da011c0c10c4608e4011406580d201940fb40238aa2017c06082ed12e6008a013c419004d008e4a78d650a1e1acc33e8555083210a428a8022818b))) (q (ReplayFast.packedGroup 6 0x152449c80051266001448780050082249200bc033004e00b4145801f000a152400b84bf006e1d8c47f88f911ea041420188f100730bfc579840b007100de00b80050ece009c016800d083e007c2a480050bee04cc0d780e104c23aac061803e802f11e400f802b000a005a019c02708f200b400f802b000a00cc01b8017802e1ce42fb843b0ad614a42614037800a24e414580051206007c25f80370a920014006841f00ae249201bc005128d00ce018802d05160014481801f093200cc002893911de019440a4033800a2f7c2c6859104da24e448788ef0ac20acc5514031805601a2016c00510fd00ae1418005051e21fa014c003001a152c43f800d008e151c2a4854b1186036418a8403003b00740708bf68037000c470400d8052003400d825b0a8e156c2a4802b01a62dd402487d7089620f4192802c8057006c01485490a9600c413c802a8063096c01885a3019d00c600d80290a8e15242a5825b0fae112c7558279064a011467f402b92420fe448c4029851e156c2a582790061003600d854b04f2251c13c825b0ab6152c25f802b005239ec11f84ed006600c40068037017a01b2018c4bf0f6100a62a585490ab609e425f802b0a8e0f9412d81670052013200dc2790a92152c492805105f2011c2ad84991272119c23786070b9a006c49983fb14d9006e023854b1272119c02882f90ab6126423785ff0baa15244928315090a05c453c84f3007a250c2898d410c0e173400d80470a92152c49283150ab61264025840306a9006e2a589390036052c0aa81b10472205200dc64f0b46152c2a4854707ca011c49c846704b6156c24c8a61009a23bc0d5859d05d2006c01882cd03f1014602385490a9609e4492893900a224cc0698057810a2472028c041121e021451e891c8093142c0244047808e151c2a582791279011e001854711b500ae02c802b05d9011649d83151241010e25f8138806310e40184041893e010a01dc0051e4100e625187aa806b3a347538af28067051c6cf81f48053053c3cc879302aa1ea2010c0210052000c01a40298002238a005c01f04f2002c4678001003e002c13f828300061ee200fc00b000a24cc012801f004f00142b28948803f001449c8547127a009400f887f004e251c24d8549124a002c74d80430022243c5078942804f001400a8549124a151c49e8973102a127c0218027121e13cc2758dee804b000c00a401f800a21fc1478068802b0014481828b052621fc00087b08017009400f8549000a00542bc801f0a92009401080350c9e014400f8549004a005401080350c9e002c002803300522f7c11c81b70372050c52a817b0136112418f8523043500ce00f8549004a00540108035001634ac01984390a92001401c804104f2251449b84f7089200c4291892b00762502020c0390066152446a88df09ee10e422480310a46232446e803b88ae019a01cc64f000a0ba40db81b9043a14240a1809b13320c7c33c4029800a20140148083007601cc01c80e701da3554557403b800a3bb44534039800a033c20d8d55158203945be4035800a0244432800501220112012c01f0a92000c010401f803e000c01280150bda001400a8025129100ce1218588802b001400a4029805209e414382830ebe000439d4029800a1d9414882990ea2000439c4025803e002c4e98003019d007e00280210ab6274c2a383f1003e0004012827f05061edc3de87b500662f3418a83c11549009600f8001000a1ec41498902803f007c0028025051621fa012c0051205007e13c827f111a223c44a83c1179a036418a8aa48027004c002887f04fe226a009c00504f20a2c481400b8016007c0098020803f002c6f585f70b4619a41098e7101361c4c057873d08a2000c1f1805f0cf1002e04780990876001402e80291bd6151c00f80470ad6348c0128d4900ae002c1ef81e9135a0732012c025000a01742a380291bd6007c2a48679095e38543524025800a01742a380291bd6026400f80471a4610ec2b589d3011e01841ef803b04c600d40f58e60803f01742a380291bd600142a4808f0132007c02881850dd606743d9803907ca009201dc005030a1bac144401f887615ac02e8099005237ac21d803b08c202d40008547000a15244e9808f00c20104192802f003e06d40f7832880c3023c04c81930626093201dc05d0a8e00a46f5855b07e200142a480e113a610ec22d83ab00c2000401d806a80c3023c04c809304920484127405d80ba008601087d280bb023c2d18e710756112421383d10083014433c4029887600142a4855b13a6025c0308e710266000c70a8029007736d402040298006098433c4013800a00a400982d31b5217da009c0290a92004c2288e70802710ec002843308a2004c23040298876152401482ab08a2247c23040298a920014070854913a6156c1f88061064e01bc0358131062e37ac08181151b4e029c0028029007200ec3634039848e00e4662833d167100ee33c82f90076001433d868707820c541e385d70bc60f8407280d50dfa2aec08e8b5315c2128c02e80a3040603d45938225163501ae6f580050d4a085c222867b0d8e1a1c1e0806b0bca19e2037c9d3087636d42d58db100020102036c17d1d2d01ae1fa83dc80d300143d182790f61019e45b800504f2246a010c0010041017e1e8879a803b) (q (ReplayFast.packedGroup 4 0x2413c801b001209e446b800f0016002413c82870042151c00688b90a92236c46180110082237450788a88023236c00888c2801f002413c82870042151c02a400b801209e401587a30016002413c82870042233c2a4827f000a12fc25e800f002e225c449888f08060c5406c8019010a223200cc41f0039005e00b8019001209e42c088ce8033002413c82870042233c014841f0016003c25f84990a92006446988bd115e0d4c4514019801209e41438021119e107c1f8800f001612fc2a48019003e22ac2f7889e803f021401c889c803322d445f80351149005e0048279050e00844678029083e002c00784bf0932152446e88d70036230c03188b8801f002c0048279050e008425e88da801300ac034801f004e12f400480051279003634283010031002601680270012005c0158069051600342a4801f000a12fc49c801f09320014233800f124224640118bcc801f0b040028033001e2442019c00500ad0036002841f0052240a004c02d002e0b0408180270516151400f8005001200ec027813b097e04ac47f841507762aa431c4009804e00ac00480690a92007c00284bf006e283c4a38925126600444a14009804e007c016800d07e2005c1608005006212fc49c89471266002448e4017804e00cc00b8005006e28243b34037800a) (ReplayFast.packedGroup 2 0x28003000e00043e0827f0029001e1418025000b002413c8287004200342a38031097e0014009872700a615240058453008600bc07088dd001e230c06c88db100e222418a81bd179635f4003400f80a6016c6a68de2801b002413c827f1136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21895 : (runProg 6 (evenMask 217) (s21895,get4 s21895 0) p21895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h94 h100 h104 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s21895 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5202 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z5754,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2250 36),(R Z7283 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3776⟩,⟨⟨Z296,Z5330,Z296,Z296⟩,⟨(R u28 Z1401 28),(R Z5858 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2632,Z7622,Z2632,Z2632⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5441,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u36 Z1726 36),Z6802,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2858,Z7828,Z2858,Z2858⟩,(R Z4650 u114 114)⟩,⟨⟨Z966,(R Z5600 u109 109),Z966,Z966⟩,⟨(R (R Z1949 u46 46) u54 54),Z6920,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3384,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5230,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),Z5779,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2289 u100 100),(R Z7439 u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3835⟩,⟨⟨(R u7 Z337 7),(R Z5365 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1470,Z5999,Z1470,Z1470⟩,⟨Z2671,Z7672,Z2671,Z2671⟩,Z4328⟩,⟨⟨(R u7 Z722 7),Z5478,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u100 100),Z6827,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z997,Z5623,Z997,Z997⟩,⟨(R u7 Z1995 7),Z7190,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3527,Z5086⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5262 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1225,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1225,Z1225⟩,⟨(R u126 Z2394 126),Z7488,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3878⟩,⟨⟨(R u74 Z473 74),Z5388,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u62 Z1519 62),Z6727,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7774,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5504,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),Z6855,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u62 (R u57 Z2970 57) 62),Z4924⟩,⟨⟨Z1051,(R (R Z5646 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z7223,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3613,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1313 u10 10),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7583 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z4150⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5416 u63 63) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 Z1623 28),Z6772,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2770 u113 113) u125 125),Z7799,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4570⟩,⟨⟨Z902,Z5547,Z902,Z902⟩,⟨Z1893,Z6872,Z1893,Z1893⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1088,(R Z5730 u109 109),Z1088,Z1088⟩,⟨(R Z2213 u59 59),(R Z7260 u104 104),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3715,(R Z5170 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z7287,Z2254,Z2254⟩,Z3783⟩,⟨⟨(R u71 Z318 71),(R (R Z5339 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1405 28),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2645,Z7632,Z2645,Z2645⟩,Z4262⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z5458 u114 114),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨Z1756,Z6809,Z1756,Z1756⟩,⟨(R Z2873 u127 127),Z7842,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z970,(R (R Z5607 u63 63) u127 127),Z970,Z970⟩,⟨(R Z1972 u104 104),Z6978,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3437,Z5052⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5234 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R (R Z5785 u63 63) u127 127),Z1203,Z1203⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7456 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3859⟩,⟨⟨(R u7 Z344 7),(R (R Z5372 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z6331 u104 104),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2677,Z7703,Z2677,Z2677⟩,(R Z4340 u109 109)⟩,⟨⟨(R u12 Z770 12),(R Z5485 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1817,Z6833,Z1817,Z1817⟩,Z2917,(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z1008,(R Z5628 u109 109),Z1008,Z1008⟩,⟨(R u71 Z2019 71),Z7196,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3547,(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5270,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1229,(R (R Z5813 u63 63) u127 127),Z1229,Z1229⟩,⟨Z2432,Z7499,Z2432,Z2432⟩,Z3915⟩,⟨⟨(R u74 Z486 74),(R Z5395 u109 109),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1574,Z6751,Z1574,Z1574⟩,⟨(R (R Z2718 u100 100) u114 114),Z7779,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4398 u114 114)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5508 u63 63) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u36 Z1834 36),Z6859,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u123 (R u121 Z3047 121) 123),Z4933⟩,⟨⟨Z1067,(R (R Z5651 u63 63) u127 127),Z1067,Z1067⟩,⟨(R (R Z2159 u10 10) u46 46),Z7230,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3649,Z5144⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1347 28),Z5844,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u57 Z2512 57),Z7599,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4168 u114 114)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5425 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6784,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2807 126),(R Z7808 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4594⟩,⟨⟨(R Z913 u114 114),(R Z5564 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1909,(R Z6877 u104 104),Z1909,Z1909⟩,(R u126 Z3207 126),Z4966⟩,⟨⟨Z1106,(R Z5738 u114 114),Z1106,Z1106⟩,⟨(R u123 Z2223 123),Z7264,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3722,(R Z5180 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5218,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2258 12),Z7329,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3805⟩,⟨⟨(R u71 Z325 71),(R Z5344 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5867 u63 63) u127 127),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u123 Z2657 123),Z7654,(R u123 Z2657 123),(R u123 Z2657 123)⟩,Z4296⟩,⟨⟨(R u74 Z683 74),Z5464,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6813 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2877 u127 127),(R Z7846 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4686 u114 114)⟩,⟨⟨(R u28 Z978 28),Z5612,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1976 u104 104),Z7007,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3452,Z5057⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5239 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1210,(R Z5792 u109 109),Z1210,Z1210⟩,⟨(R Z2318 u46 46),Z7462,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3863⟩,⟨⟨(R u71 Z365 71),Z5377,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1504 62),Z6717,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u36 Z2682 36),(R Z7713 u104 104),(R u36 Z2682 36),(R u36 Z2682 36)⟩,(R Z4348 u114 114)⟩,⟨⟨Z799,Z5492,Z799,Z799⟩,⟨(R u36 Z1822 36),Z6838,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2929 u104 104) u128 128),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R Z1017 u92 92),Z5636,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2024 u104 104),Z7200,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3566,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5276 u63 63) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1239 57),(R Z5821 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7547 u104 104),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z4102⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5403 u114 114),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R Z1600 u79 79),Z6757,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2741 u54 54),(R Z7787 u104 104),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z877,(R Z5515 u114 114),Z877,Z877⟩,⟨(R u36 Z1838 36),Z6863,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u123 (R u121 Z3060 121) 123),Z4937⟩,⟨⟨Z1074,Z5713,Z1074,Z1074⟩,⟨(R u74 Z2177 74),Z7234,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3675,Z5148⟩⟩,⟨⟨⟨Z264,Z5308,Z264,Z264⟩,⟨(R u123 Z1386 123),Z5850,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R Z2582 u54 54),Z7605,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z4192⟩,⟨⟨Z599,Z5432,Z599,Z599⟩,⟨(R u65 Z1689 65),Z6789,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2821 u114 114),Z7813,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z917,Z5578,Z917,Z917⟩,⟨(R Z1922 u109 109),Z6881,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3328,(R Z4985 u114 114)⟩,⟨⟨Z1121,Z5743,Z1121,Z1121⟩,⟨Z2242,Z7268,Z2242,Z2242⟩,Z3738,(R (R Z5191 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),(R (R Z5773 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7367,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3827⟩,⟨⟨(R u71 Z332 71),Z5350,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5871 u63 63) u127 127),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2666,Z7660,Z2666,Z2666⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R Z702 u94 94),Z5470,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1802,Z6818,Z1802,Z1802⟩,Z2888,Z4696⟩,⟨⟨(R u28 Z985 28),(R Z5617 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),Z7176,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3498,Z5073⟩⟩,⟨⟨⟨Z88,Z5244,Z88,Z88⟩,⟨Z1219,Z5798,Z1219,Z1219⟩,⟨(R u126 Z2388 126),(R Z7481 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3874⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5381 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u62 Z1513 62),Z6723,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2697,Z7769,Z2697,Z2697⟩,Z4358⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u36 Z1826 36),(R Z6851 u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u57 Z2945 57),Z4906⟩,⟨⟨(R Z1022 u92 92),(R (R (R Z5642 u63 63) u114 114) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2044,Z7219,Z2044,Z2044⟩,Z3583,Z5120⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5284 u63 63) u127 127),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7571,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u12 Z503 12),Z5410,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6761,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2761,Z7792,Z2761,Z2761⟩,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z891,(R (R Z5520 u63 63) u127 127),Z891,Z891⟩,⟨Z1871,Z6867,Z1871,Z1871⟩,(R u123 Z3105 123),Z4943⟩,⟨⟨Z1079,(R Z5717 u109 109),Z1079,Z1079⟩,⟨Z2198,Z7247,Z2198,Z2198⟩,Z3708,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5312 u63 63) u127 127),Z291,Z291⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5854 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2613,(R Z7613 u104 104),Z2613,Z2613⟩,(R Z4224 u109 109)⟩,⟨⟨Z631,(R Z5437 u114 114),Z631,Z631⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,⟨Z2852,(R Z7823 u104 104),Z2852,Z2852⟩,(R Z4642 u109 109)⟩,⟨⟨Z945,Z5584,Z945,Z945⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,Z3341,Z4989⟩,⟨⟨(R Z1127 u94 94),(R (R Z5749 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2246 12),Z7275,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3759,Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5205,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z5756,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z7284 u104 104),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3778⟩,⟨⟨Z297,Z5331,Z297,Z297⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R Z2634 u59 59),(R Z7623 u104 104),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z4254⟩,⟨⟨Z652,(R (R Z5442 u63 63) u127 127),Z652,Z652⟩,⟨(R u36 Z1728 36),Z6804,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2863,Z7830,Z2863,Z2863⟩,Z4654⟩,⟨⟨Z967,Z5601,Z967,Z967⟩,⟨(R (R Z1950 u46 46) u54 54),Z6923,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3385,Z5037⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,Z5781,Z1177,Z1177⟩,⟨(R (R Z2290 u76 76) u100 100),Z7440,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3837⟩,⟨⟨(R u7 Z338 7),(R Z5367 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1471,Z6041,Z1471,Z1471⟩,⟨(R u36 Z2672 36),Z7683,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4330⟩,⟨⟨(R u7 Z723 7),Z5479,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1814 u100 100),Z6828,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z999,(R (R Z5624 u63 63) u127 127),Z999,Z999⟩,⟨(R u7 Z1997 7),Z7193,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3531,(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5266,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1226,Z5809,Z1226,Z1226⟩,⟨(R Z2396 u109 109),Z7490,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3879⟩,⟨⟨(R u74 Z476 74),(R (R Z5389 u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u62 Z1520 62),Z6748,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7775,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5505 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),Z6856,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 (R u57 Z2971 57) 62),Z4927⟩,⟨⟨Z1053,Z5648,Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z7224,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3615,Z5138⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5297 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7586,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4154⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5417 u63 63) u127 127),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R Z1630 u64 64),Z6775,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7800,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4578⟩,⟨⟨Z904,Z5549,Z904,Z904⟩,⟨Z1898,(R Z6874 u104 104),Z1898,Z1898⟩,(R u62 Z3183 62),Z4953⟩,⟨⟨(R Z1098 u54 54),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2220,Z7261,Z2220,Z2220⟩,Z3716,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5209,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2255 12),Z7288,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3784⟩,⟨⟨(R u71 Z319 71),Z5341,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5863,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u123 Z2647 123),Z7639,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z4264⟩,⟨⟨(R (R Z677 u10 10) u46 46),Z5460,(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6810,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2874,(R Z7843 u104 104),Z2874,Z2874⟩,(R Z4674 u114 114)⟩,⟨⟨(R u28 Z972 28),Z5608,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1973 u104 104),(R Z6987 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3443,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5236,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1205,Z5786,Z1205,Z1205⟩,⟨(R (R Z2294 u76 76) u100 100),Z7457,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3860⟩,⟨⟨(R u71 Z361 71),Z5373,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6457,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u36 Z2678 36),Z7705,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4342⟩,⟨⟨(R u12 Z771 12),(R Z5486 u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u36 Z1819 36),(R Z6834 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2925 u104 104) u128 128),Z4722⟩,⟨⟨Z1009,(R Z5630 u109 109),Z1009,Z1009⟩,⟨(R u71 Z2021 71),(R Z7197 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3550,Z5098⟩⟩,⟨⟨⟨Z141,(R Z5271 u114 114),Z141,Z141⟩,⟨Z1231,Z5814,Z1231,Z1231⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7508,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z4062⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1580,Z6752,Z1580,Z1580⟩,⟨Z2719,Z7780,Z2719,Z2719⟩,(R Z4400 u114 114)⟩,⟨⟨Z864,Z5510,Z864,Z864⟩,⟨(R u36 Z1835 36),Z6860,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u123 (R u121 Z3048 121) 123),Z4934⟩,⟨⟨Z1070,(R (R Z5652 u63 63) u127 127),Z1070,Z1070⟩,⟨(R (R Z2161 u10 10) u46 46),Z7231,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3653,Z5145⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1349 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2518 57),Z7601,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4182⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5427,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6785,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),(R Z7809 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4602⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1919 u109 109),Z6878,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4975⟩,⟨⟨Z1109,(R Z5739 u114 114),Z1109,Z1109⟩,⟨Z2224,Z7265,Z2224,Z2224⟩,Z3733,(R Z5181 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5220,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1163 71),(R Z5768 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2259 36),Z7334,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3806⟩,⟨⟨(R u71 Z326 71),(R Z5346 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5868 u63 63) u127 127),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2658,Z7656,Z2658,Z2658⟩,Z4304⟩,⟨⟨(R u74 Z685 74),(R Z5465 u109 109),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6814,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2878,(R Z7848 u104 104),Z2878,Z2878⟩,(R Z4688 u114 114)⟩,⟨⟨(R u28 Z979 28),Z5613,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,Z7008,Z1977,Z1977⟩,Z3456,Z5058⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5241 u114 114),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1213,(R Z5793 u109 109),Z1213,Z1213⟩,⟨(R Z2319 u46 46),(R Z7463 u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3866⟩,⟨⟨(R u71 Z366 71),Z5378,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1507 62),Z6719,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u36 Z2683 36),(R Z7723 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4352⟩,⟨⟨Z800,(R (R Z5493 u63 63) u127 127),Z800,Z800⟩,⟨(R u36 Z1823 36),Z6848,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2930 u104 104) u128 128),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z1018 u92 92),(R (R Z5637 u63 63) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2036 36),Z7201,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3568,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5277 u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u57 Z1242 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7548,Z2454,Z2454⟩,Z4110⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z5405 u114 114),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6758,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2744 u54 54),(R Z7789 u104 104),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4452⟩,⟨⟨Z879,Z5516,Z879,Z879⟩,⟨(R u36 Z1839 36),(R Z6864 u104 104),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R (R u123 Z3069 123) u127 127),Z4938⟩,⟨⟨Z1075,Z5714,Z1075,Z1075⟩,⟨(R u74 Z2180 74),Z7235,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3677,(R Z5149 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5309 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5851 u63 63) u127 127),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2584,(R Z7607 u104 104),Z2584,Z2584⟩,Z4194⟩,⟨⟨Z609,Z5433,Z609,Z609⟩,⟨(R u65 Z1692 65),Z6790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z7817,Z2825,Z2825⟩,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z926,(R (R Z5580 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1923 u109 109),Z6883,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3331,Z4986⟩,⟨⟨(R Z1123 u94 94),Z5744,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,Z7270,Z2243,Z2243⟩,Z3739,(R (R Z5192 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5225,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),(R Z5775 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2269,(R Z7372 u104 104),Z2269,Z2269⟩,Z3829⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5351 u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1416 28),(R (R Z5872 u63 63) u127 127),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2667,(R Z7662 u104 104),Z2667,Z2667⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z5471,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1803,Z6822,Z1803,Z1803⟩,Z2897,Z4698⟩,⟨⟨(R u28 Z987 28),Z5618,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),Z7179,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3501,Z5075⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1221,Z5800,Z1221,Z1221⟩,⟨(R u126 Z2390 126),(R Z7482 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3875⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5382 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 Z1515 62),Z6724,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2699,Z7770,Z2699,Z2699⟩,Z4360⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5500,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z1827 36),Z6852,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2946 57),Z4919⟩,⟨⟨Z1023,Z5643,Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z7220,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3589,(R Z5121 u114 114)⟩⟩,⟨⟨⟨Z194,(R Z5285 u109 109),Z194,Z194⟩,⟨Z1288,(R Z5829 u109 109),Z1288,Z1288⟩,⟨Z2487,Z7572,Z2487,Z2487⟩,Z4126⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5411 u63 63) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1606,Z6762,Z1606,Z1606⟩,⟨(R (R Z2766 u113 113) u125 125),Z7795,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,Z4546⟩,⟨⟨Z892,Z5532,Z892,Z892⟩,⟨Z1879,Z6868,Z1879,Z1879⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z4948⟩,⟨⟨Z1081,Z5723,Z1081,Z1081⟩,⟨Z2207,Z7257,Z2207,Z2207⟩,Z3710,(R Z5157 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5321 u114 114),Z293,Z293⟩,⟨(R u28 Z1398 28),(R Z5855 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2619,Z7614,Z2619,Z2619⟩,Z4236⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5438,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u36 Z1715 36),Z6795,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2854,(R Z7824 u104 104),Z2854,Z2854⟩,(R Z4644 u109 109)⟩,⟨⟨Z950,(R (R Z5586 u63 63) u127 127),Z950,Z950⟩,⟨Z1931,(R Z6912 u104 104),Z1931,Z1931⟩,Z3375,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z1128 u94 94),Z5750,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2247 36),Z7276,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3760,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5206,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),Z5757,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2252 12),(R Z7285 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3780⟩,⟨⟨Z298,Z5336,Z298,Z298⟩,⟨(R u28 Z1403 28),(R Z5860 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2637 u59 59),(R Z7625 u104 104),(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z4256⟩,⟨⟨Z654,Z5454,Z654,Z654⟩,⟨Z1729,Z6806,Z1729,Z1729⟩,⟨Z2864,Z7832,Z2864,Z2864⟩,Z4668⟩,⟨⟨Z968,(R Z5602 u114 114),Z968,Z968⟩,⟨Z1969,Z6926,Z1969,Z1969⟩,Z3388,Z5040⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R (R Z5782 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2291 u76 76),Z7443,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3840⟩,⟨⟨(R u7 Z340 7),Z5370,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1472,Z6043,Z1472,Z1472⟩,⟨(R u36 Z2674 36),Z7697,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4332⟩,⟨⟨(R u7 Z725 7),(R (R Z5480 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u100 100),Z6831,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2905,Z4716⟩,⟨⟨Z1000,(R Z5625 u109 109),Z1000,Z1000⟩,⟨(R u71 Z2016 71),Z7194,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3534,Z5089⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5267 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1227,(R (R Z5810 u63 63) u127 127),Z1227,Z1227⟩,⟨Z2401,(R Z7496 u104 104),Z2401,Z2401⟩,Z3881⟩,⟨⟨(R u74 Z483 74),(R (R Z5391 u109 109) u114 114),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1553,Z6749,Z1553,Z1553⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7777 u104 104),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4380⟩,⟨⟨(R u65 Z843 65),Z5506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1832 36),Z6857,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4931 u114 114)⟩,⟨⟨Z1058,(R (R Z5649 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z7226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3619,Z5141⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5299 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1341,Z1341⟩,⟨(R (R Z2506 u104 104) u128 128),Z7597,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z4162⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5418,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1640,Z6777,Z1640,Z1640⟩,⟨(R u126 Z2800 126),Z7801,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4582⟩,⟨⟨Z907,(R (R Z5550 u63 63) u127 127),Z907,Z907⟩,⟨Z1900,(R Z6875 u104 104),Z1900,Z1900⟩,(R u62 Z3190 62),Z4964⟩,⟨⟨(R Z1102 u54 54),Z5736,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u123 Z2221 123),Z7262,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3718,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5212,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),(R Z5763 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2256 36),Z7320,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3801⟩,⟨⟨(R u71 Z321 71),Z5342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1407 28),Z5864,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2649,Z7652,Z2649,Z2649⟩,Z4278⟩,⟨⟨(R (R Z678 u10 10) u46 46),Z5462,(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨(R Z1760 u100 100),Z6811,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2875 u127 127),(R Z7844 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4678 u114 114)⟩,⟨⟨(R u28 Z975 28),Z5610,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1974 u104 104),Z6988,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3446,Z5054⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5237,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1207,(R (R Z5787 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2310,Z7458,Z2310,Z2310⟩,Z3861⟩,⟨⟨(R u71 Z362 71),(R Z5374 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6709,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u36 Z2680 36),(R Z7707 u104 104),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4344⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u36 Z1820 36),Z6835,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2926 u128 128),Z4724⟩,⟨⟨Z1012,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1012,Z1012⟩,⟨(R u71 Z2022 71),Z7198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3551,Z5099⟩⟩,⟨⟨⟨Z179,Z5272,Z179,Z179⟩,⟨Z1232,(R (R Z5815 u63 63) u127 127),Z1232,Z1232⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7518,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z4064⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5401,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1581,Z6755,Z1581,Z1581⟩,⟨Z2735,Z7781,Z2735,Z2735⟩,Z4404⟩,⟨⟨Z871,Z5511,Z871,Z871⟩,⟨(R u36 Z1836 36),Z6861,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u123 (R u121 Z3058 121) 123),Z4935⟩,⟨⟨Z1072,Z5708,Z1072,Z1072⟩,⟨(R (R Z2162 u10 10) u46 46),Z7232,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3658,Z5146⟩⟩,⟨⟨⟨Z247,Z5304,Z247,Z247⟩,⟨Z1358,Z5848,Z1358,Z1358⟩,⟨Z2570,Z7602,Z2570,Z2570⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5429,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6786,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2813 126),(R Z7810 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4610⟩,⟨⟨(R Z915 u114 114),(R Z5575 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1920,Z6879,Z1920,Z1920⟩,Z3319,Z4976⟩,⟨⟨Z1114,(R Z5741 u114 114),Z1114,Z1114⟩,⟨(R u123 Z2232 123),Z7266,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3735,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5221 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1165 71),Z5770,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7337,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3823⟩,⟨⟨(R u71 Z328 71),Z5347,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1412 28),Z5869,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u123 Z2659 123),Z7658,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z4306⟩,⟨⟨(R u74 Z689 74),(R Z5467 u114 114),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u36 Z1773 36),Z6816,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2884,Z7849,Z2884,Z2884⟩,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u28 Z981 28),Z5615,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),Z7023,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3458,(R Z5065 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5242,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1215,(R Z5794 u109 109),Z1215,Z1215⟩,⟨(R Z2320 u46 46),Z7466,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3868⟩,⟨⟨(R u71 Z368 71),Z5379,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1509 62),Z6720,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u36 Z2685 36),Z7728,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4354⟩,⟨⟨Z804,(R Z5494 u114 114),Z804,Z804⟩,⟨(R u36 Z1824 36),Z6849,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z2942 57),Z4904⟩,⟨⟨(R Z1020 u92 92),(R Z5639 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2041 36),Z7212,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3570,Z5117⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5278,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u57 Z1248 57),(R (R Z5824 u109 109) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7557 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4114⟩,⟨⟨(R u12 Z497 12),(R Z5406 u114 114),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z6759 u104 104),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2749,(R Z7790 u104 104),Z2749,Z2749⟩,Z4464⟩,⟨⟨Z882,Z5517,Z882,Z882⟩,⟨(R u36 Z1842 36),Z6865,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z3071,Z4941⟩,⟨⟨Z1077,Z5715,Z1077,Z1077⟩,⟨(R (R Z2183 u105 105) u122 122),Z7242,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3696,(R Z5151 u114 114)⟩⟩,⟨⟨⟨Z269,Z5310,Z269,Z269⟩,⟨(R u28 Z1395 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2585 u54 54),Z7608,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4196⟩,⟨⟨Z620,Z5434,Z620,Z620⟩,⟨(R u65 Z1698 65),Z6791,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,Z7821,Z2826,Z2826⟩,(R (R Z4626 u109 109) u114 114)⟩,⟨⟨Z938,Z5582,Z938,Z938⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,Z3335,Z4987⟩,⟨⟨(R Z1124 u94 94),Z5745,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2244 36),(R Z7273 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3741,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),(R Z5777 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2271,Z7393,Z2271,Z2271⟩,Z3830⟩,⟨⟨Z334,Z5363,Z334,Z334⟩,⟨Z1461,Z5963,Z1461,Z1461⟩,⟨Z2668,Z7665,Z2668,Z2668⟩,Z4320⟩,⟨⟨(R u7 Z719 7),(R (R Z5472 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R Z6824 u104 104),Z1805,Z1805⟩,(R (R Z2899 u54 54) u64 64),Z4702⟩,⟨⟨(R u28 Z988 28),(R Z5619 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1992 7),Z7185,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3505,Z5079⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5246 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R (R Z5801 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u126 Z2391 126),Z7483,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3876⟩,⟨⟨(R u65 Z424 65),(R Z5384 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1516 62),Z6725,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2701,(R Z7771 u104 104),Z2701,Z2701⟩,Z4362⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5502 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u36 Z1828 36),Z6853,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R u57 Z2948 57) u59 59),Z4921⟩,⟨⟨Z1032,Z5644,Z1032,Z1032⟩,⟨(R u36 Z2049 36),Z7221,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3596,Z5122⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5286 u109 109) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1290 28),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2493,Z7576,Z2493,Z2493⟩,Z4128⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5414 u63 63) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 Z1611 28),Z6763,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2767 u113 113) u125 125),Z7796,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,Z4548⟩,⟨⟨Z895,Z5540,Z895,Z895⟩,⟨Z1885,(R Z6869 u104 104),Z1885,Z1885⟩,(R u62 (R u57 Z3129 57) 62),Z4949⟩,⟨⟨Z1082,(R (R Z5724 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z2210 u59 59),Z7258,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3712,Z5163⟩⟩,⟨⟨⟨Z294,Z5325,Z294,Z294⟩,⟨(R u28 Z1399 28),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2620,Z7615,Z2620,Z2620⟩,Z4246⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5439,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u36 Z1723 36),Z6799,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2855,(R Z7825 u104 104),Z2855,Z2855⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z952,Z5598,Z952,Z952⟩,⟨Z1937,Z6913,Z1937,Z1937⟩,Z3376,Z5010⟩,⟨⟨Z1129,(R (R Z5752 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2248,Z7277,Z2248,Z2248⟩,Z3763,Z5199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5207 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z5759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2253 36),(R Z7286 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3782⟩,⟨⟨(R u7 Z317 7),Z5337,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u123 Z2644 123),Z7628,(R u123 Z2644 123),(R u123 Z2644 123)⟩,Z4260⟩,⟨⟨Z655,(R Z5456 u109 109),Z655,Z655⟩,⟨Z1743,Z6807,Z1743,Z1743⟩,⟨(R Z2872 u127 127),(R Z7834 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z969,Z5606,Z969,Z969⟩,⟨(R Z1971 u104 104),Z6955,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3390,Z5049⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5233,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1197,Z5784,Z1197,Z1197⟩,⟨(R (R Z2292 u76 76) u100 100),Z7453,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3854⟩,⟨⟨(R u7 Z341 7),Z5371,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,Z6245,Z1487,Z1487⟩,⟨(R u36 Z2676 36),Z7701,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z4334⟩,⟨⟨Z758,(R Z5484 u109 109),Z758,Z758⟩,⟨(R Z1816 u100 100),Z6832,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2908,(R (R Z4718 u63 63) u127 127)⟩,⟨⟨Z1006,(R (R Z5626 u109 109) u114 114),Z1006,Z1006⟩,⟨(R u71 Z2018 71),Z7195,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3545,Z5091⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5268,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1228,Z5812,Z1228,Z1228⟩,⟨Z2402,Z7498,Z2402,Z2402⟩,Z3914⟩,⟨⟨(R u74 Z485 74),(R Z5393 u109 109),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1554,Z6750,Z1554,Z1554⟩,⟨(R Z2717 u100 100),Z7778,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z5507 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),(R Z6858 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u123 (R u121 Z3046 121) 123),Z4932⟩,⟨⟨Z1064,Z5650,Z1064,Z1064⟩,⟨(R Z2157 u46 46),Z7227,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3620,(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5301 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1346 28),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u57 Z2509 57),Z7598,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5421,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6780,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u126 Z2806 126),Z7806,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4584⟩,⟨⟨(R Z912 u114 114),(R (R Z5558 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1903,(R Z6876 u104 104),Z1903,Z1903⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z1103,(R (R Z5737 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2222,Z7263,Z2222,Z2222⟩,Z3719,(R Z5178 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5216 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),(R Z5766 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7323,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3803⟩,⟨⟨(R u71 Z322 71),Z5343,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5866,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u123 Z2656 123),Z7653,(R u123 Z2656 123),(R u123 Z2656 123)⟩,(R Z4292 u114 114)⟩,⟨⟨(R u74 Z679 74),(R (R Z5463 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6812,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2876 u127 127),(R Z7845 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4682 u114 114)⟩,⟨⟨Z976,(R Z5611 u114 114),Z976,Z976⟩,⟨Z1975,Z7001,Z1975,Z1975⟩,Z3449,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5238,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1209,(R (R Z5788 u63 63) u127 127),Z1209,Z1209⟩,⟨(R Z2316 u46 46),Z7459,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3862⟩,⟨⟨(R u71 Z363 71),(R Z5376 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6714,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2681,Z7708,Z2681,Z2681⟩,(R Z4346 u114 114)⟩,⟨⟨Z798,Z5491,Z798,Z798⟩,⟨(R u36 Z1821 36),Z6837,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z1015,Z5634,Z1015,Z1015⟩,⟨(R u71 Z2023 71),Z7199,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3563,Z5100⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5275,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1233,(R (R Z5816 u63 63) u127 127),Z1233,Z1233⟩,⟨(R (R Z2452 u79 79) u127 127),Z7538,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,(R Z4098 u114 114)⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z5402 u63 63) u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1584,Z6756,Z1584,Z1584⟩,⟨(R Z2740 u54 54),Z7785,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4416⟩,⟨⟨Z875,Z5512,Z875,Z875⟩,⟨(R u36 Z1837 36),Z6862,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u123 (R u121 Z3059 121) 123),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1073,Z5712,Z1073,Z1073⟩,⟨(R u74 Z2175 74),(R Z7233 u104 104),(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3670,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z5305,Z261,Z261⟩,⟨(R u123 Z1385 123),(R (R Z5849 u63 63) u127 127),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R Z2581 u54 54),Z7604,(R Z2581 u54 54),(R Z2581 u54 54)⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u12 (R Z568 u10 10) 12),(R (R Z5430 u63 63) u127 127),(R u12 (R Z568 u10 10) 12),(R u12 (R Z568 u10 10) 12)⟩,⟨(R u1 Z1672 1),(R Z6788 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),Z7812,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4614⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1921 u109 109),Z6880,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z3326,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1115,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1115,Z1115⟩,⟨(R Z2237 u105 105),(R Z7267 u104 104),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3737,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5222,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2261 12),Z7363,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3826⟩,⟨⟨(R u71 Z329 71),Z5349,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5870 u63 63) u127 127),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2662 u113 113),Z7659,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z4308⟩,⟨⟨(R u74 Z691 74),Z5469,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1791,Z6817,Z1791,Z1791⟩,⟨Z2885,Z7851,Z2885,Z2885⟩,Z4694⟩,⟨⟨(R u28 Z984 28),(R (R Z5616 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z7173,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3491,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5243,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1217,Z1217⟩,⟨(R u126 Z2386 126),Z7472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3873⟩,⟨⟨(R u1 Z398 1),Z5380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),Z6722,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u36 Z2686 36),Z7729,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4356⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5497 u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u36 Z1825 36),Z6850,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2943 57),Z4905⟩,⟨⟨(R Z1021 u92 92),(R Z5641 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2042 36),Z7215,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3581,Z5118⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5283,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u57 Z1253 57),(R (R Z5826 u109 109) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7569,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4116⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6760,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2755,Z7791,Z2755,Z2755⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z885,Z5518,Z885,Z885⟩,⟨(R u36 Z1844 36),Z6866,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R (R Z3092 u59 59) u64 64),Z4942⟩,⟨⟨Z1078,(R (R Z5716 u63 63) u127 127),Z1078,Z1078⟩,⟨Z2189,Z7244,Z2189,Z2189⟩,Z3707,Z5153⟩⟩,⟨⟨⟨Z288,(R (R Z5311 u63 63) u127 127),Z288,Z288⟩,⟨(R u28 Z1396 28),(R Z5853 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2586 u54 54),Z7612,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4200⟩,⟨⟨Z621,Z5436,Z621,Z621⟩,⟨(R (R Z1706 u105 105) u113 113),Z6793,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2829,Z7822,Z2829,Z2829⟩,(R Z4636 u109 109)⟩,⟨⟨Z942,(R (R Z5583 u63 63) u127 127),Z942,Z942⟩,⟨Z1925,Z6909,Z1925,Z1925⟩,Z3337,Z4988⟩,⟨⟨(R Z1126 u94 94),Z5748,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2245,Z7274,Z2245,Z2245⟩,Z3756,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5229 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z7421,Z2280,Z2280⟩,Z3833⟩,⟨⟨(R u7 Z335 7),Z5364,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1469,Z5971,Z1469,Z1469⟩,⟨(R u36 Z2669 36),(R Z7668 u104 104),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4326⟩,⟨⟨(R u7 Z720 7),(R Z5473 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1808,Z6825,Z1808,Z1808⟩,(R (R Z2900 u54 54) u64 64),Z4704⟩,⟨⟨(R u28 Z990 28),Z5621,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),Z7189,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3521,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5261,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1223,(R Z5805 u114 114),Z1223,Z1223⟩,⟨(R u126 Z2393 126),Z7484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3877⟩,⟨⟨(R u74 Z472 74),Z5387,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u62 Z1518 62),(R Z6726 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2710,Z7772,Z2710,Z2710⟩,Z4364⟩,⟨⟨(R u1 Z817 1),Z5503,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z6854,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u62 (R u57 Z2966 57) 62),Z4923⟩,⟨⟨Z1049,Z5645,Z1049,Z1049⟩,⟨Z2054,(R Z7222 u104 104),Z2054,Z2054⟩,Z3609,Z5125⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5290 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1299 28),(R Z5833 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7577,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z4130⟩,⟨⟨(R Z543 u76 76),Z5415,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1612 28),Z6770,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2769 u125 125),(R Z7798 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4562⟩,⟨⟨Z901,(R Z5545 u114 114),Z901,Z901⟩,⟨Z1888,Z6870,Z1888,Z1888⟩,(R u62 (R u57 Z3130 57) 62),Z4950⟩,⟨⟨Z1087,(R (R Z5726 u109 109) u114 114),Z1087,Z1087⟩,⟨(R Z2212 u59 59),Z7259,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3713,(R Z5168 u109 109)⟩⟩,⟨⟨⟨Z295,(R (R Z5326 u63 63) u127 127),Z295,Z295⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5857 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2623,Z7621,Z2623,Z2623⟩,Z4248⟩,⟨⟨(R Z650 u109 109),Z5440,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u36 Z1724 36),(R Z6801 u104 104),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2857,Z7827,Z2857,Z2857⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z964,Z5599,Z964,Z964⟩,⟨(R (R Z1945 u46 46) u54 54),Z6915,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3382,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z5753 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2249 12),(R Z7278 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3775,(R Z5200 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21895 ok21895)
