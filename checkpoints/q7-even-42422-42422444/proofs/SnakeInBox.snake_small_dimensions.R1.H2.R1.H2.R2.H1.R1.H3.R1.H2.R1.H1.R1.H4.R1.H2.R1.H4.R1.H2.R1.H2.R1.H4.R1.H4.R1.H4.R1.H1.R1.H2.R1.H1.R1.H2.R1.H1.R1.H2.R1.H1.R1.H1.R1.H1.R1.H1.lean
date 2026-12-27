import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32283 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740901202378780) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1026920777310076982) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929871) (lf 7453367386077380771848) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 7527091329569755938856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 918836585679126586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1130493675819008012) (lf 7449731143) (lf 7449731143)) (node (lf 16779215084) (lf 7305793441184017317910) (lf 16779215084) (lf 16779215084))) (node (node (lf 117108525670533) (lf 819749698637578284) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 12885934144) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1130522264463933472) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195211) (lf 1071964470836232254) (lf 3195211) (lf 3195211))) (node (node (lf 86321998758028) (lf 864790092957876276) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414162721943142426) (lf 126457528238156) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727339076) (lf 1130534361642156102) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 954863185621057590))) (node (node (node (lf 1597587) (lf 864776897476165660) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 8412670160794827784246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1035951066711900256) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856913457) (lf 666609714825691148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 8855301938875533361192) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8855446063959214129210) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430988) (lf 1130494775867523092) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178765) (lf 7231916398394055458848) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 1080958476085690412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550840499) (lf 1080969472141819968) (lf 12550840499) (lf 12550840499)) (node (lf 136354006221012) (lf 1130511269750145062) (lf 136354006221012) (lf 136354006221012)) (node (lf 3506533) (lf 7969930296323065118788) (lf 3506533) (lf 3506533))) (node (node (lf 14966579355) (lf 8265105214304626065460) (lf 14966579355) (lf 14966579355)) (node (lf 4362592305) (lf 1117004865827848268) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 7231754255613330292744) (lf 57731273252903) (lf 57731273252903)) (lf 105561572507659))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 1008906379203444790) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1080990361923174502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1071933684510949388) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 918826690074476584) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 963875879145504832) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 137998776123414) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 972867686445547556) (lf 3178785) (lf 3178785))) (node (node (lf 729109) (lf 9150593961442522431532) (lf 729109) (lf 729109)) (node (lf 4228309015) (lf 15033172040) (lf 4228309015) (lf 4228309015)) (node (lf 12913288357382309134366) (lf 138000118644778) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3457393)) (node (node (lf 864779649745649808) (lf 9150611980239078457396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 1008922873220038740) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498665) (lf 8191029983444245594120) (lf 57731273498665) (lf 57731273498665)) (lf 1117018060974129252))) (node (node (node (lf 4899086345) (lf 9150359772062875484200) (lf 4899086345) (lf 4899086345)) (node (lf 57727649128457) (lf 7527136375461634375738) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 720658410730946582) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 8855473075661373751336) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 7896161332227578953792) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522869) (lf 93465468190762) (lf 3522869) (lf 3522869))) (node (node (lf 102265051635858) (lf 8264961099116549947444) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120705079) (lf 126452293746760) (lf 8120705079) (lf 8120705079)) (node (lf 123709958062240) (lf 138003608223806) (lf 123709958062240) (lf 123709958062240)) (lf 3408255)) (node (node (lf 12013887651) (lf 8855274924974350483510) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 126458199326806) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500509225) (lf 7305658325498614562824) (lf 66527500509225) (lf 66527500509225)) (lf 6715389547731715719196)))) (node (node (node (node (lf 286739) (lf 837755297430192156) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 100064014434358) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661100425350) (lf 136354877866086) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076833871) (lf 7674737322161552801800) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552868493) (lf 8412535045109425029160) (lf 112711552868493) (lf 112711552868493)) (node (lf 95669055742114) (lf 9150539925943575281722) (lf 95669055742114) (lf 95669055742114)) (node (lf 53331750395977) (lf 137998105034764) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563509310) (lf 7674737329858134196246) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954848892909928580) (lf 837764095804915756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030800529) (lf 8486529200181396406336) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901717) (lf 1130494776941264932) (lf 8120901717) (lf 8120901717)) (node (lf 3342673) (lf 1071965570347876414) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 1026919677798449204) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 13691240524) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 138002266128458) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1035927978913873974))) (node (node (node (lf 872488965) (lf 954848888547246108) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 954863185017077814) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120437257) (lf 1080987063388291168) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792662138928) (lf 6272586616372495335436) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1433735) (lf 954855485617012776) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 1026922978078392378) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1130511268542185492) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 936836688792502304) (lf 3326221) (lf 3326221))) (node (node (lf 1543675913) (lf 918828890439909420) (lf 1543675913) (lf 1543675913)) (node (lf 12282388643) (lf 1008918473160097864) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 1130522264866586662) (lf 794701) (lf 794701)) (node (lf 3457383) (lf 909835983359918150) (lf 3457383) (lf 3457383))) (node (node (lf 6509830173) (lf 125356405981236) (lf 6509830173) (lf 6509830173)) (node (lf 12953452704) (lf 8265105231896812109908) (lf 12953452704) (lf 12953452704)) (node (lf 108203214782563847118569510) (lf 5903624711100845686792) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 1008922873824018516))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 3288670247) (lf 8855464076158700388406) (lf 3288670247) (lf 3288670247)) (node (lf 1671371) (lf 1080990362862747750) (lf 1671371) (lf 1671371)) (node (lf 2007251) (lf 7674521155976508391444) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 8855392010868080934952) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1035933474257174592) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 1130517865746268182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260711) (lf 891803990382592038) (lf 3260711) (lf 3260711))) (node (node (lf 729097) (lf 1035922479409578028) (lf 729097) (lf 729097)) (node (lf 65425170161703) (lf 1032264) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967029918) (lf 1130512369932877872) (lf 14967029918) (lf 14967029918)) (lf 3252619)) (node (node (lf 1008911880453062800) (lf 9150620987438333214772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161633475) (lf 1026937271729553492) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 720650711330979848) (lf 66527500755017) (lf 66527500755017)) (lf 126452293746699))) (node (node (node (lf 92918464454789) (lf 7822230227550390878248) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 8486367067296275890234) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 1130511267736879112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 7969741119849947774998) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1080956278002286632) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 954868681233039424) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917328870719638) (lf 1130525562596212762) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244351) (lf 8781541985277836836906) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236557) (lf 102266661453876) (lf 18143888236557) (lf 18143888236557)) (node (lf 532533) (lf 1117024657037197384) (lf 532533) (lf 532533)) (node (lf 6913040483) (lf 1130514570298343492) (lf 6913040483) (lf 6913040483)) (lf 819740903148535836)) (node (node (lf 55528357404707) (lf 7527136373262611120182) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 14362329174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 7527082315773431414812)))) (node (node (node (node (lf 1106053) (lf 837755301054070812) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 8412634131997808754742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 1032298) (lf 44535120453701) (lf 44535120453701)) (node (lf 16108085478) (lf 909801898499457032) (lf 16108085478) (lf 16108085478))) (node (node (lf 774704907479523460) (lf 7084387486198430908456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 963872583295090746) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 1130517865075179532) (lf 62127843385361) (lf 62127843385361)) (node (lf 3252619) (lf 936831192845123606) (lf 3252619) (lf 3252619))) (node (node (lf 5838659603) (lf 7822284272944942678060) (lf 5838659603) (lf 5838659603)) (node (lf 8855234388183685070992) (lf 1035933474525855808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901705) (lf 1130512369127571492) (lf 8120901705) (lf 8120901705)) (node (lf 3178845) (lf 999917870841004094) (lf 3178845) (lf 3178845))) (node (node (lf 6375596059) (lf 98964502806580) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 9150593979034708475980) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 1130534362313244752) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 100064618856502))) (node (node (node (lf 1409392645) (lf 8412634117704157593628) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 1080987064327864416) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192107185) (lf 7969732107153134878732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1140957193) (lf 92366090862632) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 1035930177333149754) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 8781532972581023940640) (lf 3260687) (lf 3260687))) (node (node (lf 5972959255) (lf 954857687458938924) (lf 5972959255) (lf 5972959255)) (node (lf 1387137825643986964) (lf 1008922871206674504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 630813) (lf 1130500274902138922) (lf 630813) (lf 630813)) (node (lf 3441003) (lf 8781623065464292442182) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919820304) (lf 136351522422836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953452704) (lf 14227947604) (lf 12953452704) (lf 12953452704)) (node (lf 130857387704518) (lf 666607518621007880) (lf 130857387704518) (lf 130857387704518)) (lf 15436144742))) (node (node (node (lf 319495) (lf 1008892086894460956) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 1035927978309894198) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 136347898544234) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 720657308400746516) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 11275157544) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 105561572573248) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1130534358420930582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375405) (lf 909818391173873702) (lf 3375405) (lf 3375405))) (node (node (lf 10404098780955983101962) (lf 1116987273641803820) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617260679318) (lf 1117015860944044104) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332690018385) (lf 1130525564072607792) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 1035944470984310868) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454227529) (lf 7969714090555602108424) (lf 62129454227529) (lf 62129454227529)) (lf 1117024658043895920))) (node (node (node (lf 92368171745412) (lf 8412526037910170271784) (lf 92368171745412) (lf 92368171745412)) (node (lf 792726454291169416) (lf 954865381221662778) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465227) (lf 1130522262853320712) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 882787994900611094) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 6863008545114027376684) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8486466149786613104704) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 1130494776672829472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178821) (lf 882802288551772208) (lf 3178821) (lf 3178821))) (node (node (lf 18143888187405) (lf 7822284277342989189172) (lf 18143888187405) (lf 18143888187405)) (node (lf 991285) (lf 8265096220299510841420) (lf 991285) (lf 991285)) (node (lf 15369789635) (lf 134703328591940) (lf 15369789635) (lf 15369789635)) (lf 819754097288069172)) (node (node (lf 95119098552483) (lf 8486367065097252634678) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 1035945570495938646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177901) (lf 8781442887394336833544) (lf 16175177901) (lf 16175177901)) (lf 6863008536317934354460)))) (node (node (node (node (lf 1204359) (lf 7896071240443822080028) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 918834387998048310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1026943867457142880) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436235950) (lf 8191327221019652587528) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828892453707908) (lf 864783492264230952) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1130485979774369812) (lf 132506252353741) (lf 132506252353741)) (node (lf 3514795) (lf 720660606935629850) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 864785693569187884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 1080969471202246720) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375461) (lf 7674737355146901635140) (lf 3375461) (lf 3375461))) (node (node (lf 10805829787) (lf 116560312827956) (lf 10805829787) (lf 10805829787)) (node (lf 96111964126363120197550110) (lf 9150611993433217990732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 138003608305758) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1008908577555300359))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1117018059967381604) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 882782497342472204) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731785) (lf 7822338313941447966760) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 9150666026733141884986) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 1071944679627227168) (lf 3277079) (lf 3277079))) (node (node (lf 2214764553) (lf 136350985551916) (lf 2214764553) (lf 2214764553)) (node (lf 1098977826827436180) (lf 116556688949320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364418639) (lf 1130514568553513002) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309935) (lf 1071971067906293840) (lf 3309935) (lf 3309935))) (node (node (lf 106113677893777) (lf 9150593965840568942644) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 7231799291609604079624) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1106046))) (node (node (node (lf 1368199) (lf 7084324435803647606824) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 9150666024534118629430) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126034062429536434) (lf 7231844335302459260950) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1204243) (lf 9150593959243499175976) (lf 1204243) (lf 1204243)) (node (lf 1071953480082866342) (lf 918839884214009920) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 1130496975293464602) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178801) (lf 1071947978162110502) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 7084369478396991160372) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421737) (lf 1117018059967332424) (lf 3691421737) (lf 3691421737)) (node (lf 123710025179297) (lf 138001997414462) (lf 123710025179297) (lf 123710025179297)) (lf 3219847)) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 9150666041026793046100) (lf 55530236715013) (lf 55530236715013)) (node (lf 57731139051561) (lf 6125057697579801018376) (lf 57731139051561) (lf 57731139051561)) (lf 92369446043676))) (node (node (node (lf 352267) (lf 810740300359565352) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1116994970222919738) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130484879725854732) (lf 5302214727) (lf 5302214727)) (node (lf 2040052) (lf 972859988790198294) (lf 2040052) (lf 2040052))) (node (node (lf 99516339626131) (lf 8412535047308448284716) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882121) (lf 1130511269347491872) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260743) (lf 909834881834975294) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 8486367063997741006900) (lf 86322065875085) (lf 86322065875085)) (node (lf 991273) (lf 954875279644983372) (lf 991273) (lf 991273)) (node (lf 1035953273856082082) (lf 1130517868967493702) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 864791193073483830)) (node (node (lf 125905692565667) (lf 864791192469504054) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 972852292208803848) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 286725) (lf 9150404801462079504412) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 1035927976699035702) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768226848774) (lf 15301853284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929839) (lf 7674728314962298044424) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 7822239234749645635624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 918836587021303866) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1130494775330652172) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 7453367393773962166294) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136348821) (lf 7084387488397454164012) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 8412724209487914467392) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1130525562998865952) (lf 6510288981) (lf 6510288981)) (node (lf 3293515) (lf 936857579513495614) (lf 3293515) (lf 3293515))) (node (node (lf 87971467526284) (lf 954862082686779444) (lf 87971467526284) (lf 87971467526284)) (node (lf 137451504287914) (lf 13691076684) (lf 137451504287914) (lf 137451504287914)) (node (lf 1603338648727339044) (lf 1130517869235929162) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 963870384875814966))) (node (node (node (lf 1597603) (lf 9150449837458353291292) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 954863183674900534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 8855473106447699329120) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 7231799293808627335180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 9150449844055423057960) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 9150593969139103825978) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329734800) (lf 1130496974890811412) (lf 123159329734800) (lf 123159329734800)) (node (lf 3195149) (lf 7305703374689027883040) (lf 3195149) (lf 3195149))) (node (node (lf 963870386419851398) (lf 1116987273641525292) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148170915) (lf 1116998269160849472) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007638) (lf 1130512369261789222) (lf 136354476007638) (lf 136354476007638)) (node (lf 3539301) (lf 936856481612562500) (lf 3539301) (lf 3539301))) (node (node (lf 14966579351) (lf 9150548929844295155764) (lf 14966579351) (lf 14966579351)) (node (lf 4362592289) (lf 9150666036628746534988) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 7453115184498247565320) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726536))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 8855446061760190873654) (lf 2751782949) (lf 2751782949)) (node (lf 12175328513094859710474) (lf 1117019159479009382) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 811059) (lf 5903633724897170210836) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 8855355982071061905448) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 12885491776) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130511268676403222) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 765703200279183398) (lf 3162407) (lf 3162407))) (node (node (lf 270345) (lf 1008900882987483180) (lf 270345) (lf 270345)) (node (lf 3691307031) (lf 868424) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162911) (lf 1130534359763107882) (lf 123710025162911) (lf 123710025162911)) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 1026919679543509044) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 1026937270387376212) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 675614717875765256) (lf 66528037642343) (lf 66528037642343)) (lf 1080990363466727526))) (node (node (node (lf 40134926016521) (lf 6715425583125804515368) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766601) (lf 7822284280641524072506) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323533) (lf 1130496974085505032) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 6272640665065582018582) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 9150620980841263448104) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 116561118134336) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917878962176198) (lf 1130514567479771162) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3359035) (lf 1071950177185021994) (lf 3359035) (lf 3359035))) (node (node (lf 102265185853586) (lf 8412535051706494795828) (lf 102265185853586) (lf 102265185853586)) (node (lf 450601) (lf 131948912394312) (lf 450601) (lf 450601)) (node (lf 123709957996704) (lf 16845176894) (lf 123709957996704) (lf 123709957996704)) (lf 3473791)) (node (node (lf 15235113123) (lf 9150422830154240180278) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 14362165334) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 7453232278088559411208) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 94568469331996)))) (node (node (node (node (lf 548883) (lf 7527109337371195686940) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 7822338321638029361206) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457193447558) (lf 15436071014) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 7969885227341442498568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 8855256902879259574312) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259734699) (lf 954865384040333370) (lf 102266259734699) (lf 102266259734699)) (node (lf 62127843418185) (lf 1130511268005314572) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248530) (lf 9150422824656682041388) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607889) (lf 1026926275271098432) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 1130496975964553252) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473749) (lf 111057654333502) (lf 3473749) (lf 3473749))) (node (node (lf 4228128799) (lf 1035926877187407924) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 8412724216084984234060) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307497681093) (lf 1130534361910591562) (lf 130307497681093) (lf 130307497681093)) (lf 100064618692662))) (node (node (node (lf 1409359877) (lf 10469572636) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774371) (lf 963870382929657910) (lf 127004935774371) (lf 127004935774371)) (node (lf 57730333745221) (lf 1117015860944126048) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657386792661942320) (lf 693631312589963276) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433759) (lf 1008898681950765096) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 1035930175990972474) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1130512368053829652) (lf 5704933395) (lf 5704933395)) (node (lf 3162383) (lf 972865486348337184) (lf 3162383) (lf 3162383))) (node (node (lf 188437) (lf 116559775957036) (lf 188437) (lf 188437)) (node (lf 12282388627) (lf 1080976068271767624) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 1130525563401519142) (lf 794653) (lf 794653)) (node (lf 3342697) (lf 7969930297422576746566) (lf 3342697) (lf 3342697))) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581232) (lf 9150548947436481200212) (lf 1581232) (lf 1581232)) (node (lf 131407143526599) (lf 666607515802435592) (lf 131407143526599) (lf 131407143526599)) (lf 1117009264881107028))) (node (node (node (lf 1105927) (lf 10470015004) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1026920779055136822) (lf 26940786663433) (lf 26940786663433)) (node (lf 13691871426) (lf 1117019159881777254) (lf 13691871426) (lf 13691871426)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 9150539916047970631720) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 105560230395968) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 1130522263792844822) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309863) (lf 909818389160509478) (lf 3309863) (lf 3309863))) (node (node (lf 10330573015638220111880) (lf 8855473077860397006892) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 100617327796375) (lf 1026943867054456904) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 1335331) (lf 1035926878798266420) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1035944469642133588) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 7231844327605877866504) (lf 66527500754985) (lf 66527500754985)) (lf 8456585223))) (node (node (node (lf 756683911430455428) (lf 7896017203845363302440) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121808009) (lf 864793390150582330) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697804) (lf 1130512367248523272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800679) (lf 747680008495218710) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1116985075021316136) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 9150539929242110165056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 137999044902938) (lf 1777753) (lf 1777753)) (node (lf 3277119) (lf 936842187961401386) (lf 3277119) (lf 3277119))) (node (node (lf 2214830107) (lf 837768493851426868) (lf 2214830107) (lf 2214830107)) (node (lf 8120705077) (lf 131949851967560) (lf 8120705077) (lf 8120705077)) (node (lf 7181475939) (lf 1130517868833275972) (lf 7181475939) (lf 7181475939)) (lf 819747500218302504)) (node (node (lf 55528357437477) (lf 7822284278442500816950) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 9150593984532266614870) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545428901930) (lf 7969759126551875895304) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 864776895194464284) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 918834386655871030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 136355548954736) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235950) (lf 7969930263337716285448) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918820095555379332) (lf 837761894499958824) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1130525561656688652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 972859989864153110) (lf 3318163) (lf 3318163))) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 8855473088855513284672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509781) (lf 1130514568150859812) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277151) (lf 118754235842622) (lf 3277151) (lf 3277151))) (node (node (lf 4228112407) (lf 112162266251316) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705583) (lf 1008918475173527628) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260004) (lf 134704670769240) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 864793387331960843))) (node (node (node (lf 2483134469) (lf 918820093004709916) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 8855473108646722584676) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507191877809) (lf 7231889365801174908940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 1080956277062434856) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 1080966172667363386) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1130534358286712852) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 8781541979780278698016) (lf 3293455) (lf 3293455))) (node (node (lf 188425) (lf 123156845821996) (lf 188425) (lf 188425)) (node (lf 99517816152213) (lf 116555346772040) (lf 99517816152213) (lf 99517816152213)) (node (lf 1567305452520833052) (lf 138000118300714) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3457387) (lf 1071965570348154950) (lf 3457387) (lf 3457387))) (node (node (lf 106113677910173) (lf 12080627764) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 130857387704486) (lf 5903633718300100444168) (lf 130857387704486) (lf 130857387704486)) (lf 868359))) (node (node (node (lf 581639) (lf 9150611967044938924060) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 1080963973644107830) (lf 3288670245) (lf 3288670245)) (node (lf 5436448843) (lf 1117024657439916144) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 81370840285204) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 136350717116456) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1130491477735243802) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 936839988938145830) (lf 3391789) (lf 3391789))) (node (node (lf 10404224882845128286218) (lf 94566456573996) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12282282134) (lf 1035953265466703944) (lf 12282282134) (lf 12282282134)) (node (lf 53332690018337) (lf 138000521297968) (lf 53332690018337) (lf 53332690018337)) (lf 3473785)) (node (node (lf 11208532131) (lf 1116991672091082804) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1080980466318524500) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227497) (lf 8191075019440519381000) (lf 62129454227497) (lf 62129454227497)) (lf 7084306414808068325404))) (node (node (node (lf 92368641532038) (lf 8486313014205142695976) (lf 92368641532038) (lf 92368641532038)) (node (lf 92919873962120) (lf 12482838586) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436465223) (lf 1130525561388253192) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 891795194289569814) (lf 2039929) (lf 2039929))) (node (node (lf 3557007381) (lf 7084369473998944649260) (lf 3557007381) (lf 3557007381)) (node (lf 106114751783081) (lf 963875880487796800) (lf 106114751783081) (lf 106114751783081)) (node (lf 5973401685) (lf 1130496975696117792) (lf 5973401685) (lf 5973401685)) (node (lf 3162439) (lf 972874282441359408) (lf 3162439) (lf 3162439))) (node (node (lf 2214830093) (lf 105565196386356) (lf 2214830093) (lf 2214830093)) (node (lf 532521) (lf 954875278302806092) (lf 532521) (lf 532521)) (node (lf 15369789603) (lf 138001863475268) (lf 15369789603) (lf 15369789603)) (lf 98965107064884)) (node (node (lf 99517145063587) (lf 864791191127326774) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878448541828) (lf 125359358771296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 882780298319216648) (lf 15906676941) (lf 15906676941)) (lf 7084369465202851627036)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 7896161326730020814902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729796874311) (lf 8855464099248444571744) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040902830) (lf 972852293282758664) (lf 16040902830) (lf 16040902830))) (node (node (lf 253969) (lf 7527136365566029725736) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 136351925076026) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556881) (lf 1130488178797658132) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 936833391868379162) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 9150449846254446313516) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 1116998268758081600) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570708) (lf 1130496976098770982) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391845) (lf 7969885260326791331908) (lf 3391845) (lf 3391845))) (node (node (lf 10805829783) (lf 8412670159695316156468) (lf 10805829783) (lf 10805829783)) (node (lf 96114251527134608856825886) (lf 8855473095452583051340) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (lf 1035930177937129530))) (node (node (node (lf 11074084997) (lf 8265096193911231774748) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 136351656640566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829174317131) (lf 125352782151780) (lf 58829174317131) (lf 58829174317131)) (node (lf 1085498367919390896) (lf 7453367388276404027404) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473609) (lf 112161460944936) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1080966173606936634) (lf 3288719403) (lf 3288719403)) (node (lf 5704933445) (lf 1130494776001740822) (lf 5704933445) (lf 5704933445)) (node (lf 3293463) (lf 747687705076613156) (lf 3293463) (lf 3293463))) (node (node (lf 270357) (lf 11543756844) (lf 270357) (lf 270357)) (node (lf 134152566636692) (lf 14362001480) (lf 134152566636692) (lf 134152566636692)) (node (lf 12913153249393488019486) (lf 1130517867088445482) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375473) (lf 999917871512141912) (lf 3375473) (lf 3375473))) (node (node (lf 123705863938193) (lf 1008905281033994292) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 1008922871877861460) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 7305586267904576503816) (lf 62129454243941) (lf 62129454243941)) (lf 1117015861950873696))) (node (node (node (lf 1630343) (lf 774711499716657192) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 1080963974583681078) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 1130488177992351752) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 7674566193072293806102) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 8486529186987256873000) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8855355995265201438784) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130500273828397082) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211569) (lf 7969786166841337839658) (lf 3211569) (lf 3211569))) (node (node (lf 837756402579759250) (lf 819754093060210740) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450613) (lf 126450951569480) (lf 450613) (lf 450613)) (node (lf 123710025113761) (lf 138002265882686) (lf 123710025113761) (lf 123710025113761)) (lf 3416479)) (node (node (lf 11476983971) (lf 8412553067204515938358) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1080980467258097748) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 738665112659066888) (lf 66528037642313) (lf 66528037642313)) (lf 8264898035527627112476))) (node (node (node (lf 614411) (lf 6863008542915004121128) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 102263037689914) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130485979237498892) (lf 6375989323) (lf 6375989323)) (node (lf 16712106200) (lf 999881586957074454) (lf 16712106200) (lf 16712106200))) (node (node (lf 117108525670547) (lf 819749697295401004) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390276241) (lf 12885770304) (lf 97318390276241) (lf 97318390276241)) (node (lf 5973401673) (lf 1130512368859136032) (lf 5973401673) (lf 5973401673)) (node (lf 3293511) (lf 936856480001851454) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 864790091615698996) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 9150548943038434689100) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (lf 864791188308672523)) (node (node (lf 125906229436579) (lf 954863182198407222) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 136354475212896) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 74773770518536) (lf 1957999) (lf 1957999)) (lf 100066027552796))))) (node (node (node (node (node (lf 548869) (lf 819740902544556060) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 1080963973643829302) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 15435907174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 100066832859176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 116560715481146) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1130496974353940492) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 7674728322658879438870) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136283269) (lf 837764093523214380) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751733905) (lf 1008911876761583680) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526426865737) (lf 137999447556128) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178833) (lf 972886377069330494) (lf 3178833) (lf 3178833))) (node (node (lf 1302559) (lf 12080185396) (lf 1302559) (lf 1302559)) (node (lf 137451504287898) (lf 131955086458956) (lf 137451504287898) (lf 137451504287898)) (node (lf 13134550210374361710628) (lf 1130522267282505802) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 1008906381149601846))) (node (node (node (lf 873787397950718084) (lf 864776898818342940) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952419553286) (lf 8855392018564662329398) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852101) (lf 9150621011627589025888) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454063665) (lf 7453160222693544607756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433745) (lf 864783495888109608) (lf 1433745) (lf 1433745)) (node (lf 130304007577771) (lf 1008908579568877626) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955422757008) (lf 1130500273425743892) (lf 131955422757008) (lf 131955422757008)) (node (lf 3244301) (lf 7969786161343779700768) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 112161729380396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 954875276826345544) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 1130514568285077542) (lf 136354476007636) (lf 136354476007636)) (node (lf 3359079) (lf 972885278631592004) (lf 3359079) (lf 3359079))) (node (node (lf 999887088878043286) (lf 963869284760207412) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356162593) (lf 1117004866230616140) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 7674476113383164837896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 136348502523976))) (node (node (node (lf 11074183301) (lf 10469851164) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 9150593966940080570422) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 126452293779558) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 675621312126959636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 8265096200508301541416) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1008911876090298432) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 1130512368188047382) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211559) (lf 765703203097755686) (lf 3211559) (lf 3211559))) (node (node (lf 5972959241) (lf 1026915280154820652) (lf 5972959241) (lf 5972959241)) (node (lf 34638307680295) (lf 16107044936) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212566) (lf 138000520953904) (lf 15034212566) (lf 15034212566)) (lf 3359091)) (node (node (lf 1008911880453079196) (lf 1035926877456089140) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 8855464092651374805076) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 8781325793804024987656) (lf 62129454243913) (lf 62129454243913)) (lf 1117019160485757030))) (node (node (node (lf 4899282953) (lf 7084360464600666636328) (lf 4899282953) (lf 4899282953)) (node (lf 97318121824421) (lf 105565599039546) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 1130500272620437512) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1080956277062713384) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 8265096213702441074752) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917878962176150) (lf 1130517866014703642) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3391803) (lf 882798992432857130) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 819754095341912116) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 136347495776328) (lf 8120623145) (lf 8120623145)) (node (lf 123709555343520) (lf 138004682096702) (lf 123709555343520) (lf 123709555343520)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 837769594705231926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 131955757547606) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459)) (lf 774704904928591900)))) (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121478) (lf 16107044970) (lf 126458200121478) (lf 126458200121478)) (node (lf 110621361578709332299202606) (lf 891787499989942280) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112711552835717) (lf 9150404808059149271080) (lf 112711552835717) (lf 112711552835717)) (node (lf 102266125508770) (lf 117660227125306) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192781) (lf 1130512367516958732) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 7674755344256643710998) (lf 3195139) (lf 3195139))) (node (node (lf 954862087049461892) (lf 837764097147093036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7084346957107568115856) (lf 9150611986836148224064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510288969) (lf 1130500274499485732) (lf 6510288969) (lf 6510288969)) (node (lf 3490133) (lf 972891874627551294) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 1080962874132201524) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 1008918473831350348) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 1130525566220091472) (lf 125909316706469) (lf 125909316706469)) (lf 1080963975187660854))) (node (node (node (lf 2483101701) (lf 7822338307344378200092) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 9150548930943806783542) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 123153758896224) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792259289136) (lf 6493974566855176880140) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 95668115996806) (lf 1026913080728682536) (lf 95668115996806) (lf 95668115996806)) (node (lf 130303739076749) (lf 8855473085556978401338) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1130514567077117972) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 999887084515213344) (lf 3211535) (lf 3211535))) (node (node (lf 2214780937) (lf 8412670155297269645356) (lf 2214780937) (lf 2214780937)) (node (lf 12550824099) (lf 1117004865827602504) (lf 12550824099) (lf 12550824099)) (node (lf 696397) (lf 137999850209318) (lf 696397) (lf 696397)) (node (lf 3359083) (lf 936857581124190278) (lf 3359083) (lf 3359083))) (node (node (lf 6509830161) (lf 12080463924) (lf 6509830161) (lf 6509830161)) (node (lf 1581216) (lf 123159530176596) (lf 1581216) (lf 1581216)) (node (lf 127008828350631) (lf 7674512142180183867400) (lf 127008828350631) (lf 127008828350631)) (lf 1035945568885194763))) (node (node (node (lf 73735) (lf 8412724189696705167388) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 1035927976967716918) (lf 2751782921) (lf 2751782921)) (node (lf 1663170) (lf 1117024657037197418) (lf 1663170) (lf 1663170)) (node (lf 2056419) (lf 693635710636474388) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 9150548923247225389096) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1080969471201968192) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 1130525562327777302) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195179) (lf 972868784883220518) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 9150620983040286703660) (lf 1269787) (lf 1269787)) (node (lf 12282380454) (lf 1035951066443415624) (lf 12282380454) (lf 12282380454)) (node (lf 6510338129) (lf 1130517867491098672) (lf 6510338129) (lf 6510338129)) (lf 3408249)) (node (node (lf 2617548835) (lf 1116991671688314932) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8855473099850629562452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273269289) (lf 7305631303900850290696) (lf 57731273269289) (lf 57731273269289)) (lf 9060728938))) (node (node (node (lf 79174032212100) (lf 98967321215016) (lf 79174032212100) (lf 79174032212100)) (node (lf 792726454291169416) (lf 9150449853951027707962) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062962225558880396) (lf 1130514566271811592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 8781397859094644441110) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 954868682575216704) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 972870984980430890) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 864790089333997620) (lf 15944730714125) (lf 15944730714125)) (node (lf 434217) (lf 136347898544200) (lf 434217) (lf 434217)) (node (lf 7181492323) (lf 1130522266879852612) (lf 7181492323) (lf 7181492323)) (lf 1116985075625295912)) (node (node (lf 55528894308389) (lf 105565330604086) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1035945569153761366) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 765686710423339016) (lf 16175177957) (lf 16175177957)) (lf 8412526031313100505116)))) (node (node (node (node (lf 1335429) (lf 7527136358968959959068) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 8855355989767643299894) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 16107159664) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436235950) (lf 936823496263729160) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891648401540) (lf 102265856147496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131661) (lf 126456320278586) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 137998105378828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3350935) (lf 1071939182069088278) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 8412580083304722071596) (lf 5838921751) (lf 5838921751)) (node (lf 8855301943827497287824) (lf 9150620994035402981440) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136903762043093) (lf 1130525563267301412) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 1071975465952673854) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 8855355988668131672116) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705567) (lf 8486529206778466173004) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099004218327990436) (lf 138003205652568) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 12482723847))) (node (node (node (lf 4630618117) (lf 9150503880653881835548) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9150621013826612281444) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057660081) (lf 7969759128750899150860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1116985074618269736) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 1116994970223198266) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1130488178931875862) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 8191327234213792120864) (lf 3326223) (lf 3326223))) (node (node (lf 5972877321) (lf 126455380754476) (lf 5972877321) (lf 5972877321)) (node (lf 134152566751396) (lf 1080980466318344264) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826911) (lf 1130511270018580522) (lf 1826911) (lf 1826911)) (node (lf 3539307) (lf 8191327260602071187536) (lf 3539307) (lf 3539307))) (node (node (lf 123705863954589) (lf 8412724202890844700724) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 136353669906516) (lf 4765294659) (lf 4765294659)) (node (lf 127008761233574) (lf 6124994647185017716744) (lf 127008761233574) (lf 127008761233574)) (lf 1106026))) (node (node (node (lf 1122439) (lf 85770363551772) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 1116992771199942710) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 1130480481410842632) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 936830093333495828) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 11275321384) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 8265060184905422045248) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1130493676758532122) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440941) (lf 8781587019075087368230) (lf 3440941) (lf 3440941))) (node (node (lf 10404224882845061103626) (lf 9150666019036560490540) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 100617260679318) (lf 125351439925320) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332689952801) (lf 1130534360165761072) (lf 53332689952801) (lf 53332689952801)) (lf 3506553)) (node (node (lf 11476967587) (lf 837769591081353270) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1117009263874359380) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 720650714149552136) (lf 66527500738633) (lf 66527500738633)) (lf 7527028272577902870556))) (node (node (node (lf 106507) (lf 8855247895680004816936) (lf 106507) (lf 106507)) (node (lf 96768366002312) (lf 1035930175722291258) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 137997836943368) (lf 6376005711) (lf 6376005711)) (node (lf 8121032793) (lf 909809593067487254) (lf 8121032793) (lf 8121032793))) (node (node (lf 5704491029) (lf 7822239236948668891180) (lf 5704491029) (lf 5704491029)) (node (lf 132503030849705) (lf 9150548936441364922432) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 1130500274231050272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211591) (lf 1071953475720249392) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 8265006135112823734324) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705065) (lf 8855392030659290234956) (lf 8120705065) (lf 8120705065)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363)) (lf 1116991672695062580)) (node (node (lf 125905424130211) (lf 8855301946572114755638) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276495052932) (lf 126458870415456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676909) (lf 891787497708175368) (lf 15906676909) (lf 15906676909)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1597575) (lf 8265006121918684200988) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9150612004428334268512) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 999873891047030792) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 105564391079976) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 12483280954) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 1130491477332590612) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 972862188887408666) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 864785694911365164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 105561572851776) (lf 3959873587) (lf 3959873587)) (node (lf 123159866687700) (lf 1130500274633703462) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424613) (lf 891820485338775620) (lf 3424613) (lf 3424613))) (node (node (lf 14966595743) (lf 9150539922645040398388) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608588390430) (lf 9150621000632472748108) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616135) (lf 138004682096744) (lf 61029942616135) (lf 61029942616135)) (lf 1080969471201902599))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447494) (lf 12214845494) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 58829040083011) (lf 9150666049822886068324) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507124760752) (lf 8781532961585907662860) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957257) (lf 8265060171711282511912) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 1116994970625966138) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 1130496975025029142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3490073) (lf 7969759141945038684196) (lf 3490073) (lf 3490073))) (node (node (lf 172041) (lf 8412724198492798189612) (lf 172041) (lf 172041)) (node (lf 1499191) (lf 1008923970718318664) (lf 1499191) (lf 1499191)) (node (lf 12913288357932668928030) (lf 1130522265135022122) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408241) (lf 1071975465952804952) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454621) (lf 1026919678201331764) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 7674521149379438624776) (lf 66527500755045) (lf 66527500755045)) (lf 1035953267681312868))) (node (node (node (lf 1122313) (lf 774711501998358568) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 1116992771602710582) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 1130491476527284232) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 7969714098252183502870) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 8855464068462118993960) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 9150503900445091135552) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 137999044558874) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391797) (lf 882798990016888874) (lf 3391797) (lf 3391797))) (node (node (lf 86871888846994) (lf 7527091336166825705524) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120623157) (lf 1080990361923141704) (lf 8120623157) (lf 8120623157)) (node (lf 123709622460577) (lf 138002668585022) (lf 123709622460577) (lf 123709622460577)) (lf 3359103)) (node (node (lf 12013854883) (lf 8486340043499488362550) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1117009264277127252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642281) (lf 6272640657369000624136) (lf 66528037642281) (lf 66528037642281)) (lf 8412471988117571960860))) (node (node (node (lf 1155085) (lf 7084369471799921393704) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 112162668904506) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1130488178260787212) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 82470351912982) (lf 2056379) (lf 2056379))) (node (node (lf 117110136283283) (lf 8855256905078282829868) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901719) (lf 1130514567882424352) (lf 8120901719) (lf 8120901719)) (node (lf 3342663) (lf 972885277557686334) (lf 3342663) (lf 3342663))) (node (node (lf 87971467575444) (lf 8855301945472603127860) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414164371814629418) (lf 123158993305676) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 55531981545509) (lf 1130525565549002822) (lf 55531981545509) (lf 55531981545509)) (lf 100064618414134)) (node (node (lf 99517413531813) (lf 12214403126) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687883331) (lf 15033417824) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 1071931485487349768) (lf 62129856929895) (lf 62129856929895)) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 286731) (lf 7084387479601361141788) (lf 286731) (lf 286731)) (node (lf 125905424130181) (lf 1116992771199664182) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044291) (lf 131956831289446) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324327) (lf 882780300735184904) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479126669) (lf 8264961092519480180776) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 8412670162993851039802) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62127843434569) (lf 1130500272888872972) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884563640382) (lf 882787997316579350) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810733704834072708) (lf 102266124582956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607913) (lf 9150593972437638709312) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973385289) (lf 1130534359092019232) (lf 5973385289) (lf 5973385289)) (node (lf 3244369) (lf 108858631045182) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 1008905279020531764) (lf 2214846491) (lf 2214846491)) (node (lf 137451504222362) (lf 136353133035596) (lf 137451504222362) (lf 137451504222362)) (node (lf 1603336999258325028) (lf 1130525565817438282) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1026920779659116598))) (node (node (node (lf 1089541) (lf 918820090991411228) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 9150539923744552026166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 1035951068054077536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657386792662138960) (lf 7674521151578461880332) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302663) (lf 918826688061177896) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 9150611983537613340730) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430928) (lf 137998641905684) (lf 131956429430928) (lf 131956429430928)) (node (lf 3293453) (lf 882793492458749984) (lf 3293453) (lf 3293453))) (node (node (lf 2214780949) (lf 9150503889449974857772) (lf 2214780949) (lf 2214780949)) (node (lf 12550856883) (lf 13690830920) (lf 12550856883) (lf 12550856883)) (node (lf 794709) (lf 1130517866820010022) (lf 794709) (lf 794709)) (node (lf 3424615) (lf 1071964470836527172) (lf 3424615) (lf 3424615))) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 117661971955796) (lf 4362477601) (lf 4362477601)) (node (lf 108203214782563847118798886) (lf 5534689829625983565832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1117004866834595916))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1026920777712959542) (lf 57727112241189) (lf 57727112241189)) (node (lf 13691871426) (lf 9150666050922397696102) (lf 13691871426) (lf 13691871426)) (node (lf 2056437) (lf 7305586274501646270484) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 8412670153098246389800) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1026926274868215872) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 1130514567211335702) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227943) (lf 792724800862027814) (lf 3227943) (lf 3227943))) (node (node (lf 729121) (lf 9150611975841031946284) (lf 729121) (lf 729121)) (node (lf 34638307581975) (lf 16643981384) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212510) (lf 1130511270421233712) (lf 15034212510) (lf 15034212510)) (lf 3391859)) (node (node (lf 1008911880453079184) (lf 8855473082258443518004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243881) (lf 6493974564656153624584) (lf 62129454243881) (lf 62129454243881)) (lf 126452897923174))) (node (node (node (lf 79791760605864921497911300) (lf 810740296735686696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 8412580091001303466042) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697860) (lf 137997836599304) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 7453232285785140805654) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 9150666016837537234984) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 8412670166292385923136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 972895731106496662) (lf 1130522264061280282) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3473723) (lf 891806191687614506) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236565) (lf 9150404814656219037748) (lf 18143888236565) (lf 18143888236565)) (node (lf 991287) (lf 8456585288) (lf 991287) (lf 991287)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (lf 100064618266635)) (node (node (lf 1351717) (lf 864791188845625398) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 136353804124246) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 747672311913824264) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 7084360458003596869660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264979100320919928860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 8265060179407863906358) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 16643981418) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192058031) (lf 7674755336560062316552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552966797) (lf 819747499614322728) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266259726498) (lf 9150548933142830039098) (lf 102266259726498) (lf 102266259726498)) (node (lf 62128917192777) (lf 1130514566540247052) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227907) (lf 7969930271034297679894) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248516) (lf 7527136367765052981292) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827497320616) (lf 1026926276613275712) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967257) (lf 137999715647524) (lf 8120967257) (lf 8120967257)) (node (lf 3490135) (lf 114356189265982) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 1116991671688036404) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 8855446073854818779212) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307497435301) (lf 138002668781648) (lf 130307497435301) (lf 130307497435301)) (lf 1116992772206690358))) (node (node (node (lf 4630585349) (lf 8265060165114212745244) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 963870384271835190) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 9150666047623862812768) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192107217) (lf 720652910354235404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 1035920280117641256) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 9150620990736868098106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1130517865612050452) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 87967910051872) (lf 3244303) (lf 3244303))) (node (node (lf 270359) (lf 9150539918246993887276) (lf 270359) (lf 270359)) (node (lf 3557072917) (lf 14227767368) (lf 3557072917) (lf 3557072917)) (node (lf 696349) (lf 1130534359494672422) (lf 696349) (lf 696349)) (node (lf 3391851) (lf 972886378143219782) (lf 3391851) (lf 3391851))) (node (node (lf 6510092321) (lf 131953475846196) (lf 6510092321) (lf 6510092321)) (node (lf 12953452704) (lf 125358553464916) (lf 12953452704) (lf 12953452704)) (node (lf 131407143297191) (lf 7969660047360073564168) (lf 131407143297191) (lf 131407143297191)) (lf 1117010364392734806))) (node (node (node (lf 188423) (lf 9150593952646429409308) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 8855473083357955145782) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 131949851967594) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1116998268757803072) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 137998776467478) (lf 1761367) (lf 1761367)) (node (lf 3244331) (lf 1071947978161766438) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 1080958476085968940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282380438) (lf 1080987063388209224) (lf 12282380438) (lf 12282380438)) (node (lf 6510338081) (lf 1130522265537675312) (lf 6510338081) (lf 6510338081)) (lf 3424633)) (node (node (lf 2885984291) (lf 98964503085108) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 9150621005030519259220) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7674566185375712411656) (lf 66528037642341) (lf 66528037642341)) (lf 8456585227))) (node (node (node (lf 756683911430455428) (lf 8264952085320225423400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002340) (lf 864793391492759610) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062963875027648652) (lf 1130517864806744072) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800631) (lf 8781442895090918227990) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 810742498040643628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 8265105220901695832128) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 1130493677161185312) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 1071950177185366058) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 7527136372163099492404) (lf 1946378253) (lf 1946378253)) (node (lf 8120606761) (lf 116561923440716) (lf 8120606761) (lf 8120606761)) (node (lf 15504023779) (lf 1130525565414785092) (lf 15504023779) (lf 15504023779)) (lf 819749699241558060)) (node (node (lf 55528894341157) (lf 8412580088802280210486) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 9150621006130030886998) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177933) (lf 792708308187611144) (lf 16175177933) (lf 16175177933)) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597573) (lf 7822284264148849655836) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 9150503894947532996662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 16644030584) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085422) (lf 8781587002582412951560) (lf 16108085422) (lf 16108085422))) (node (node (lf 918828892453732493) (lf 8855274917277769089064) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 24741897609229) (lf 12483117114) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 1130534357749841932) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 6493974574551758274586) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 8486367059599694495788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827363070096) (lf 1035933475868033088) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136904298930391) (lf 137999715991588) (lf 136904298930391) (lf 136904298930391)) (node (lf 3514795) (lf 130849266532414) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 9150503893848021368884) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672815) (lf 8855464088253328293964) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 1130534362850115672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12483354682))) (node (node (node (lf 9463472261) (lf 918820094346887196) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 12214681654) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745161) (lf 1080989262411546724) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124990160) (lf 7969786150348663422988) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5435957261) (lf 92367433039912) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 102263037968442) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 963886882651390098) (lf 1130491477466808342) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3227927) (lf 972865487422292000) (lf 3227927) (lf 3227927))) (node (node (lf 729111) (lf 11543593004) (lf 729111) (lf 729111)) (node (lf 134152566751380) (lf 1117009263874179144) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701911) (lf 1130512369530224682) (lf 69825498701911) (lf 69825498701911)) (node (lf 3285391) (lf 972891875701358672) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454623) (lf 8486511179185817124916) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 14228111444) (lf 5033730115) (lf 5033730115)) (node (lf 130857387475110) (lf 675614715057192968) (lf 130857387475110) (lf 130857387475110)) (lf 16644104312))) (node (node (node (lf 1237127) (lf 1116978477951549468) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 100064014712886) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 720658407912374294) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 8855446054063609479208) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 8412634137495366893632) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 1130494776270176282) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522861) (lf 972868785957175334) (lf 3522861) (lf 3522861))) (node (node (lf 102815008792731) (lf 1116987274044571692) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362526773) (lf 1080989262411497544) (lf 4362526773) (lf 4362526773)) (node (lf 123710025179345) (lf 138001863180350) (lf 123710025179345) (lf 123710025179345)) (lf 3187075)) (node (node (lf 12013838499) (lf 7822257256844736544822) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 116556689129556) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 8781370829800298774536) (lf 66527500738601) (lf 66527500738601)) (lf 7822176177757792567324))) (node (node (node (lf 221195) (lf 9150395800859894513704) (lf 221195) (lf 221195)) (node (lf 96768365985928) (lf 1080966172667084858) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449747535) (lf 1130534357481406472) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264484952) (lf 936831191234363414) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704687637) (lf 8264961094718503436332) (lf 5704687637) (lf 5704687637)) (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288983) (lf 137999447212064) (lf 6510288983) (lf 6510288983)) (node (lf 3227975) (lf 891820483057057854) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 8412580087702768582708) (lf 88521223397517) (lf 88521223397517)) (node (lf 991297) (lf 9150539935839179931724) (lf 991297) (lf 991297)) (node (lf 15504007331) (lf 1130514570432561222) (lf 15504007331) (lf 15504007331)) (lf 98965107228724)) (node (node (lf 99517413499043) (lf 9150449851752004452406) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 15033253984) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906480301) (lf 936823494652968968) (lf 15906480301) (lf 15906480301)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1335443) (lf 8412580074508629049372) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8265096208204882935862) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 1026943868799320160) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 1071931485487693832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044590002182) (lf 8412580081105698816040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8412724206189379584058) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353681) (lf 1130493676355878932) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 1071941381092343834) (lf 3326217) (lf 3326217))) (node (node (lf 963857191810515078) (lf 954857684640268332) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12282405043) (lf 9150666030031676768320) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570708) (lf 137999849865254) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3457381) (lf 909834883848290372) (lf 3457381) (lf 3457381))) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1035940072937799756) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 5534653800828964536328) (lf 61029942616103) (lf 61029942616103)) (lf 1116998269764829248))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8412724203990356328502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 1117018060370149476) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132506990543024) (lf 8781587004781436207116) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288604689) (lf 8412634124301227360296) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 954868679756546112) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1130500273559961622) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195163) (lf 7969786163542802956324) (lf 3195163) (lf 3195163))) (node (node (lf 5972860937) (lf 8855446056262632734764) (lf 5972860937) (lf 5972860937)) (node (lf 4228309031) (lf 1117010363385823304) (lf 4228309031) (lf 4228309031)) (node (lf 105785658228184424395685918) (lf 1130525563669954602) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3441009) (lf 1071978764487688286) (lf 3441009) (lf 3441009))) (node (node (lf 123708011454609) (lf 8855464075059188760628) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 7969669054559328321544) (lf 57731273498697) (lf 57731273498697)) (lf 1080989263955099748))) (node (node (node (lf 40134925950981) (lf 8855211866882985787432) (lf 40134925950981) (lf 40134925950981)) (node (lf 7046832169) (lf 864793387868880954) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1130493675550572552) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007253) (lf 8191075027137100775446) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 9150611973642008690728) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 918839885556187200) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 1130511268944838682) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473717) (lf 972870983906476074) (lf 3473717) (lf 3473717))) (node (node (lf 102265185861787) (lf 100067638165556) (lf 102265185861787) (lf 102265185861787)) (node (lf 532535) (lf 1117019159478976584) (lf 532535) (lf 532535)) (node (lf 123709958062288) (lf 138003205521470) (lf 123709958062288) (lf 123709958062288)) (lf 3383707)) (node (node (lf 15235080355) (lf 837769593363054646) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 125358687682646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 6494001586253917896712) (lf 62129453998121) (lf 62129453998121)) (lf 9150341751067296202780))) (node (node (node (lf 42334217805837) (lf 819747495990444072) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8486421110491804434490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1130491476795719692) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 1071939182068744214) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626117) (lf 9150404810258172526636) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 136352327729216) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1130517866417356832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162443) (lf 107759119401022) (lf 3162443) (lf 3162443))) (node (node (lf 87971467575436) (lf 9150449850652492824628) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814629402) (lf 125358016593996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 138001997692998) (lf 57731139018789) (lf 57731139018789)) (lf 918834388602028086)) (node (node (lf 95119098552453) (lf 1008906378532159542) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 15301689444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 7305793433487435923464) (lf 69826572574827) (lf 69826572574827)) (lf 8412535038512355262492))))))
set_option maxRecDepth 524288 in
private def p32283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc33e8cd9051a0a2c00a802303aa076c05282b9059a0b542268cd519ae336c6768ce305320144110807b08fa31f436580950e2a113c359870308820edc66f846119ca18ec0618623013e0e5462748fda10e4234844838b11f925ee217802f00cd23f64de82910c8e194447e897b04ca0d3433c837114a925ee3238651075627cc1a68231162219e46758b1b0b922b2a47ec6470ca223f41d5897b13e608141a68b0b04622c4433c8ceb138b16f458d48fd8c8e1944132834d0cf233ac4f9896514aa0c1c10288fd0b9e291a4dec2910c8e1944326867f19aa0a5c63e8335211e0d34118867919d6164c84889bd138a16f44e65091852207bc1978b0b19363f8c1d6508f93e625941d6832f1fc6326a844ca57211219441a6826519b60eac1d08b1ca11b421c1c88389163a4224845c3ab04ca0cfc66b50898c8e1944326867f19aa2e5c4e781ef0b2630ea843d08707220e2458e86470ca219f41d681990cf2058c62880e1066e0dc44e75087843619441a78a36a10b19441a78a56a1073f8c1d850818526335283fc037018a3dc283dc67d19ba086c660907b19ee066483ec16301c204a4653507b843641e60968cc08437067c10d50778cfa03840bc8160a0eb0c741c8837e9fc7031c7f14c79825a04a464e8fd918f141ce66c85e519c541c601d8740a0df19fc7ad906d8c7e185a835c64d20d316d430d506780721d02832c47f08f6412a831c0c5203941860518fb4a0a7414c8308c7902ce31f2830c17102d2326a829cc9d19a605b463f5039a0a640e4642505f825a331282ecd39173634da82dc44908ba113c0148082a0b307442d18226a0af01447df82250b4634da82ac0bb016a3152829c299052a342a34ec7490d3941466368b9b18d5413e2f28d24a09b11f4240904b9a4a2e6c69146b7809e027c35b8116a093030c04f46e38ebe1b8a823c59f0b4635fa822c55d038d410e1de846e97db134c5f650418686293222ecb9b0892323422e8d78a07f02fc05d8c5ca07b2c445908605163940ee4f082e889a313445f150398526320281bca5714a6181452650359a4a168c6bb4fb99f720ba2819ccd719c6168c5cd8ce0a0633d1c38c502f9af240046c647458b0619143a28718a05b18142fe8c10a057032c814c04101211b1603c805103a2402c14086c50eb21b327f6cfed0d8d409e0de83b0a04b17fc6055023830e05a404f808320431aac3ab86a0a03f010c04a501d806e024280dc67d156217fc555501980ae405e0369015806e00e40c0469588fa12046bb46938dfa027c34a86b48d171b0c365868b0d261a6c37d8fe88d23027c35586af0d161a4434d86f71fd33fa40335013813e100435787490ded404636587150df5403e02880531a4540360e5828ea0170744111500984f62ab2803c3b909a61012802c5a30801400e7ec8cf4a00313842a44fff88fa12047fecd4b173635227fdc5e5077211127fcc0391ee53fde5cd8d7c91cb33845cd8ce2912f239413d88969feb03347f9c03b00dd27863ac86da91fb19f44f088fd04f6294a590cb211632181c5894ff1817e0e9c7dd4fef80b201ba35bc6b71fdb1d243574feb84ba316a7f4c00508013f9e2f28cc69fcb01dc03c8cd89fc705ec7da4fe182ca059c048803f193d3f7e33e81db051d3f762cd84049fb70be40374fd982ee3f327ebc05500d53f560ea828e9fa71d5c3794fd18eb21ab27e7c03700dd3f3633e815e9f97037c08e4fc9889e10fa3a2c75f0e893f1e01b806c9f8b11742244fc3837a158a397c75b0e5d3f06365809f0d261aca10dc67d1f79084e109801504353efe0e882209f7b039c0b14fbb85ce3ee604f86d90eae1aaa7dbc16502ce05a46598c971f6b00fc0484fb388fe11ec7d8cd811736362a7d7c1d3046d1d0602a80708d2f1a5c3a04fad8cfe1934323803b007a165a7d5c03d00dd3ea6062806c9f4f198c3438f499e9219da7d2c017004608427d1c03d1eb93e86062806e9f3f03340354f9d840a2e5a33dc67d02c5077e32f85150cf507760ee81df0cb13e6e32f86809f3319942e486768dbb1d6c36e4f978cc20c7c19b46bd9efa009234cc6990d793e5632d86789f2706f42b243878cfa0e141c3832d05113e4618582f701593e3e00f80210af13e3616982889f1717cc1f384668ebb1a14313875d0ebe1cea7c4c65d09893e1e009802107e12e6e1e1844c972f198419a4b95972a2e5c2dd85cf17392e5e5d185bd17352e565cc8b970b862e527c2cf851c26106c7054f859f02385420f8e089f071b0c3ab86d89f0310c420c8e0c9eff0c8419a4f7d83ae076432c4f7b80b610227bcc05501aa01b27bbc0cd033607027bac6370c7e0b4405644b781ca12da7b9c0cd1ee3015403641c981be04220e2c1c9014607127b7c65b0cf53db633e8ab69ed70154067826b00dd3da63798f678eae1c127b2c2d10c313d8e33082050b31111e1de84469ec3016c7afc3bb08153d7602a80d100dd3d6e0ce855b0a8d3d6602a840a9eaf01547aac0d100d9111e22d84468c9312cc25a86570c920cd47a9c20f03f600927a8c2d505153d3e0ed82869e9b1d3438dc75b0e353d2e2fb86809e931d2c7a3c75f0eb93d1625784b1004918063008603013d2bbe18e838906f92b060ed82d3047d13d656084f509f22b12560cac10a162bba7a1c2e105353d06245848f1721) (ReplayFast.packedGroup 6 0xe4067806e94a7316c362826319d5291e328834c8d531c2437686a8939f1c54353496581920a9c186494981920a9c81447cd80aa060480a8fa08f97076c169828e8ee703c43e586c506da1b141208773027a04ec62d8cd3019a01ca3e5c6470ca20cda3a7c21b0342185c1accccd0d0633420f6c2cf046d06b60f689490e9e0e440d686c50c8e194419b8359139d07b63e681ed035a1f2c64d821b026632623e5c13d03db07b40d68c5b18ae086c0958c5883db06b44a4874f0d8a03343e582410c8e1944327806b007600f47d683390996291c4b28a2303da03dc64f47cd8f9a1d3a48cc013006e060c0b041ad8e9e19f40d680e102c205d43e6485590aa32dc0a28c5890ab04d40988c5c8f9f332c680812d18e11f364a983ad12891f2e3e683910f1506b63a78953128a1b1412081ad196a04cc62d8055007201ac0678553819a0eba0d6c9490e9e254c4a2805701be047409080ab014606140cd81a3075e334c6748919035a33b430b863319ca15546168391148106b666984cf00ae1b1412082cb0d06120c3e787cb185a154c2aa81a9035a339c6728855013e13740bf86af19c200fc7e287491f42338c37b8c5b077201941ff491999d21d3c4a989450d8a090448c8ced00e61a0c62d806516cd252633e8a9692330ebc2b1890985a223be31986168ecb0b3c7d7474f8eca1d3c3628cdd06da42223b2c3630d891d3e1b986c48e1f1d443a746c58d8a2342381ccdd0436330236dc70f0e2e1d92362c67d0e0623f4484821b12923514660804f0db633dc0c488ef015606846b086c51a660a3c7ef80231a3e113415e8d5b00f611ec7f846c5817e01e415d89191aca185c30d861d0b363ee4362847f1a3e16bc6ac4919890630ea477c21b1292330436d8cf70312013c6a2867d02c6057c00f8019004203840c189191a6623bc5298d65187611f4622c44d1ab530ee15d80791fe1294e33f80ad0c2e032c31f48ef9a8a34cc15d8079017e11346ad88ef05ae347c36281d10b360a0430886cd0c3a40ea477cd451a660aec03c88ef1ac9246610d8cc10312013c33e908f051e023c15c82d5089235946ad807b11df11f47f846db9292294c10d8cc1009e351433e819902c6057c7ec801f004203840b28c89194e01d405a803101021a8c3ac86ad0db623bc14782b905aa11341748d651ab6188c23e8d5d013e3d6c0ca8d6091df191c328867f056624641a7833711f60d5c4774a539a8a19f41cf83af0332058c0af8fd9003e03840b28c89194e01d405a803101021a8c3ac86db05ce0ae415d896b851e34ca4a4c21b12d625244e2c651069d25ae328834f12a70e7c33e896a921319f466e890912a60e7c4b5ca5321163db24a9ccdd121223f44a4c3ab128b19f44a4490992121944116834c921323f43818909128a335a484ccdd0cfa3f7c4b58231138a24244a9838b075624624e2ccdb19ba191c33f82b104020eac33c8ceb07422c2c4e28b1092d7336c66e867d07560e844a4ca5314d5251647e821d075623f466d8cdd0cfa427466e8651069a294a47ec70311fa191c328864d0cfe25ac66e894505fa0be452989490716313c1a68265046233ac2c98c450b7630ea4a4c8fd12d633744a282f914a60bb417e865112924246118834c9293184c81e8cec928b25ac66e88fd0c8e1944326867f12a60e2c1c8891911f60c1c4a7834d04ca08c46758593129216ec4a24a5394a60e241c88b1c94a7295c1c589f292d7086c47e86510cfa0d3c4b582f9075a254c47d81990722425c0b1496b8ca20d3c47e8a5305fa254c47d8919071625ac6604a538ca20d3c47e86470c9a19fc52989f316322c741c88cc10686347c13286790b26358c58d85cf1615294e328834f11fa294c1c5838914ad294e328834f0c8e33044b588fb2122080433c8d63148e29542e78a52a123191c328833506d22592842ca230a4e29024b5c6470ca20d0c1ab83611a3e099419a908491fb191c328867d1eda242417c8a6b11fa086c1a789df071a33041a183571a3e25ac1328334937b185c2d948fda1423372381c8fd0e06427c4de508b871a277a4deccdd0cfa0a443238651214229ac179828b19b226f48458cd5066a0a5c849896b212231f24dec2910cfa33748508a6b05e60a2c66c865113be26f4132834ca1433db432386510cfa0e344ef834d04ca0cd433c896b06d62ad284fc6470ca219f410d834f13be427c53583610cf22ad284fc67d0ca2086c1a789df0c8e0eb40cc816301c20cdc1ad896a91fb1c0c84f8291211e086c7b686510cfa0eac1a78a6b13be0e346a28d33074e0a5447e8cf6a13f1c0c33e8cdd19b60eac84ec3a114d5426e33f84990c754266175861d0c21424e323864d0cfe079c2c946898cda14dc34447038e06337410d8cc121261c0c66e821b212f3304070812b194d42566ad847d1ac9423e33e908ea12719ec0cc812f19ed421633c89cc91fb06647ec8c888e070a4433e88fd0e060e441c48b1d210a336414582cd07554216148867d04364214847c28d0516007c055867aa10b0d0465e470391fa0a44328867d210a0e2c381821b069e27cc1d683ab03320bcc0b1828b01c232f40958ca28e070a4433e8702a10b23f4148867d210a086c381ccd90e0642360e5828ca113086c32386510cfa0d3c4f98965075a0cdc843c199159703840b147038522)) (q (ReplayFast.packedGroup 6 0x168c661841708021bec38a86cb049a088a300c133034632ec300877b84a2333a300c133034633040ce8cb707461802304c471013d180609981a319761a9c21e8cb500ee3304163819d196e02e43288355030a02ac02686010446166c304861b197e33442d18cc51736331c23e809f0d561ab43ab87590d421b348588cbd06f6179414246098d4e10f465a8077196e02e46608185009a0b6c1d789451f063344304903c8d4f02ac33e81cb03a20a3c65e4601809a04cc0d18cc1087a32d465d819d196e02e43bd8077058e19441aa818501561b2c36187150eae1acc36c86a7213e0ebc17589450c3a180430b8cd08d4f068c099819d196e02e421e8cb500ee32ec66082c7030a013436587150d66027c36387490dd21b3c35380ab0c9a42c465e81d106f60e6c142860b19a2186c30b86330b6a33245cd8471198d42c621e81a3196a01dc0ce8cb7017202ac33e828b05460a448638c7a8ef701dc1638185015619f43bd86cb0d861b1c38a87570e921acc36c86e9013e0e641bd8cbd051e0a2c0118291089a0b9c6638cbf08fa11c485850d788fa120485b503d8592013405d809f0d561abc3ab87490db21b1c17582230c3a17f42cd903c9f070af4055861b0c2e166c30e82231f060baa4e7c28f19e51d1e0ce8cf68c8b1d6c3a38644911f02044e786ca90f719f4447838b10f54356148827ea1a733a40ce8cd2a17319f485c8389071a2a72868c67d13da2c041c88a64a19f0dec1cc496b815619f40e581d112d543362308092a197133c2a58544a18f00a486350c98b36186a863c169010143166a188551a31430e30d8d54887b04cc21e50c185860aec6a250bf815611e423e8d7d1b3642b62d7861aa157366c851c5e51b0d40fe1658d42a01b30ec33f861d0c7216bc69b8d4919f6356416180bb1fd30e941754fdd8156029c6ad8b9b089a356401183b309a63f7411f479389a62a423b9c3411ac91d3e0968d06887b10f40a686c50332068410d8185009a32ec65b8cc1199a30ec05c90a7197a01e4161809f0d561abc3ab87490d361bdc3a7833d1fd2331c2f28cd10f26333c3b98261197d3fa605580a7009a2e6c2268cc500460ecc1de823f1986166c64ec41708011d3e10d81a1199a429c660843d197630ec65e82c3033232dc05c8185009a01e404f86b10e6e1bac35787490dee1aac3ab869b0e9e1e4c668868307460e72529c59b04711e4e055804d0c3616bc2cd8cc5199e108c7f4474f84361d3c65f8261199d1d3e120821b034233348538cc1087a32ec61d8cbd0586066465b80b9030a013403c809f0d661c5439c86b10e6e1bac35587570e0a02ac053874f1972074c11c859b0f26334430b85af199e18743198cc51992108c442c555092d1e4e0c280a301561a0c306839d0c3a0e7c18a474f84361d3a3b9c241043610f465d80a70eca32e43a7c25b199d10f60a686c50332068410d818501560134328867d043a0d543c98773196e330466680b9058e429c3a790ab215a027c63d86ab0d5a1abc01487570eb21d24350868d0d8e1dec1228cb910aa32f40e8843d044e05842cd81650c360204668827b0d0627923bdc0ab0cfa3efc110900d19791d3e10d877319820b1c0cc8cb701721e4c328821d06aa0534362804d075e32fc12583a50ef61d3a3b9c19900ba22143b980b9207e33d23b9c88503321dcc125812d19e91dce3c981990342086c0c2804d0cfa428c1638773025a3274681907701c231fc0b0807502ca42f4365871514a542f6055867d1f7e08848068cf2910b06640d08885025a340a85dd00d1a7d42962418fb29fdb3fb41124885a14a428c3c9821b0ca208741aa8199015628f444290b90d0627b409683070c2e341a85cc67d147a0e2c4ec50b799fa2e6c67d50a584a2429285ac8551a8142ce679885519dd42960cc812d1a091e4e852814d0d8a066410d804d0cfa32dc66080b9058e42cc1d7909f04960e943a7879307221e823a7c21b033232dc66083a5034233348538185015619f404f8fbb0d560a443ab908f0db232f4175827b0c3a1d3c53750b38436068466690a719820b1c0cc8cb70172053436281850156013433e90ab013e1aac3ab86a1215a31ec0148773193203840b081650106020422782910892423c6638cbd08aa1794858ccc911de3342857c39f05220c3221ec21b033232dc01080d901c211340078c99198e10f40b88082a15b086c0cc8cb720ee04e464c50ab80f201d465e90a9854631ea853c47b08fe331c5cd8cc4a14b06641a390a0a1470664850c12d19ed427e6a28347197d42764a98a6a9fa3003c04f8fd10d193f5633e8d0d1faa34c2849d09319d921560ea8854a12f015c0d184db023d424e1bd8d42a11711346a55089859a346a37ec6ed0df90a8e33e82a305154086810809ea077027c24b8f670d5540a6698837b1a89215633e82a105191dce09487728f9f21543e74feb808a074c10849bd8c9a26f27efc0a306193ebe1bd827e9edb01643b24d0180f209fa64fc67d059e0c3405180c902be19ec070818298f304fc09a8c98989f0b341474c3b8cfa1f2a529c6b30d4e027c23a847b08fe416c67e46e58eb61b924e2c67d02be19ec070818300fa086c63c8c990ee704e465b46c58d8a086c4e281ac8d8b1b145298cdb1fd61dcc64d86c50482419a529c77319361b141208a5300aa) (ReplayFast.packedGroup 6 0x419403b80b9013e1aac3ab86d9207a34747f482611a5940f6353819b044a33c405c843d19ae01dc12d8185009a18046959065013e1aac3ab87050156017c30b861d0c6634b46938ff78aaa10d424b422584b602ac02f861b0b361a9c0cd8601087a013433e8ff7044a33a46818077017242ec85b90c71aa20e947c181cb03a240f2863c0ab0c2e186c32686330b6a36345cd84711b0d42ee112860104a2366285bc185013e1abc3a486c7015619f44a2900b217540f61478d3e844b096c055805f0c36166c353819b087a0614026867d207a089466980b911ca273c1478023039611344a2807b19c5273e7f28cd903a22512472c47b08fe2392112d03d04b602ac02f861b0b36185c353819b030a013403b8225139e42a44a2847b08fe42da854c0bb017a33d43198cfe939f02ac33e81cb03a2273a112c077207a3fdc12d80ab00be186c2cd8617030a0134326867d017216d41fc8b9b2152072c00481d1051e417423d809f0d5a1abc35887590e921cdc35f86c70e2605540a88225072242f60d4853ca15318744a2822308ea11ec3618d830eae18cc36c8fe91a9540f67fb805f0d4e066c300843d049609141288d0519d6354c05586170cfa18cc68b85631b1e21542aa8d41200b0dec5494ff784b602ac02f861b0b361a9c0cd860102660614026870319ee25ac6b08077017234544a28fd584a2358a68ac47b08fe356c3edcb9b1ab1096e055805f0c2e1a9c0cd8601026610f433e825b058e0af4160870319ee35846998d4505160a8c31982fd1ac605fc64485631aba09443ed425b8156017c30b86a70336180421e867d19ae33c468f8d2b05860afc68d8d1d05160a8c42a863305fa34b40bf8c831a12158c693825b0fb705a42aa87da80bf017c164cd1505920b2c68f4d159a5e0b1c6b2405f8d4e066c02f81431a0d1e8618383ae80bf42a4300843d00be34ac6b08ce90f4234fc1bd8d1508fa1204690cff71b0d34563d08d3f03a210f46748077030a013404f86ad0d5e1d643a486cd0dee0a142f28d87173611346be83b3077a168c64ecc9d1add1e8621e8ce900ee061405580a7009a19f41478023039607542268d151b0e091423e89450b36168c2058d7c80bf42a4353819b1a420ebc02f87a11faa33c468f8d1d0d0640f27eac0ab217a401412582451fa942f60cd83af015619f40e581cd12d60a3c7ea8683216733cc81ec3a5160140162418185009a01dc04f86b10e6e1c4c35787490d8e1aac3ab86d903360ebc4a282210b460cf4802859b0906061405580a70cfa35646998d45051e0a2c0118291081e0ba426786050a81401634190b916011e86353819b075e120c21e8185015619f466b8cdd19a6336c66c868304960e9414787a1039640f202fc6a7033634841d78483087a061403c805f19ae33746698cdb03a2092c1d2903c9a43120c854843d030a013469086c519ae40147f28cd920e6027c2f28b9b089a1abc8198ce107660ef43a48cdf0dee3272802c43d030a02ac053804d0cfa0a3c15188550046072c63e8cd500ea09144a2859b0b46102c6704d21890642a4353819b030a02ac053804d0cfa01dc04f86af0d621d2439b86c70e26017c6908cf119ee33cc8598683051e09142a0801f217a133c19e81209a43120c8548185009a01dc04f805f0d621cdc38986ab0eae1a8469090c70d064012863c077015619f4699828b05460a448638c88a00b1a9c0cd8185014e19342a0853d099e401469b905b8b661032802c43d01560a8c0bf81a91095348624190a9030a013403b809f00be1ac439b87130c9a0fe42dc8d211a3e153e341854f0a7934862418185009a01dc04f86af0e921b1c35587570d4202ac33e85a303560a3c14582a310aa072c1488223048a431c64041ab9a6605ae3418c0a80bf120c8548185009a01dc04f86af0e921b1c37b86ad0eb21c0435f86ab0eae1a84353819b0c9a05ac5cd8449089a16e422783b303560ef42428fc5200a348402f8c8d02d2416a690c0771a42320c01781690105017e03b804d0b46402c200805f082e408c6455005809a33c467d8cf90b4632720d5c6a70336120c0c2804d00ee027c35687590d7e1c040b5844d07662e6c35787490dee06ac6788cff19f6107480241ab8c021a9c0cd8563090606140268077013e1ab43ac86bf0e021ac439b86eb02d611242278b9b0d561d5c38286a10cfa436c341837b07362ac455281ab0aaa416c2d18d26a1b735746ac8555083a124a0b5c0770906061485390d91ab617940b550d98cfa1a0c1bd8a9ca14f19f48538cf6a1531a9c0cd843d015619f405c80bb016202f46698cf71a0e33d463f8cff05463f1467990a799fa3f061bd877b8bca2a5a353c601026610f40c280ab009a19f465a8cbb199a01dc35390a70ef632f4147802303aa32e41228fc119a20b2486c8945017602c48548cbea1b3029c2cd85a3081633127e0c133087a32d43008ccd0cfa02ac3bd8cbd051e32ec0ea8cb9048a429c3538077030a013430d86170b3642c44a282c7198125167e082228ef704cc3008ccd214e32ec353843d196a01dc0c280ab009a0b044a28cd10c36185c2cd877b04461b2c38a86b3013e42c605d80bd197e18cc6644945826632ec1608601199a429c4a28cc70bca30443418cc082d71114005816b02a12516353804d1736113466283b3077a))) (q (q (ReplayFast.packedGroup 6 0x4b43bd8cc6825b0dec21e805f18763f940c2804d013e1ab43ac87010d9a1afc06e814f02ca32740968c7f19fa1794141807f0881294e1bd83f90cfa193c29a8a53033613a481f868319a2429e2698a8ca07f19f454e503d80be30ec21e8cf98d8a41cc6764a53830a294c0b28c9d19f205a4811d0a71a0d33e66478c97198717942224c9d81464332529c37b02a51e4e21e805f18763f942418185009a0e3c37e809f0d621cdc389854f9a861e4c67986a70a9e34fa353c05f18761a9a3c9c185033606743a3ccbd1a7e134c2a0c6830a811bf6161903e8107120c1c7843d00be30ec7f281850156029c02684390892113422d8fc5089e020c6a18d3505961be404f40838766005c010802309060e3c21e805f18763f940c280ab014e0134161809f01061be46ba8cdf19161a0c1bd80290dfa408c0cd8cf88dfb14d41fc867d0c9e13a43c98cc28df31abc3a486f70d561d5c34d83b300460134017841700ce10041208a52810710f402f8c3b1fca120c0c2804d0586027c35787490dee1aac3ab869b0156029c041819d1ade327401784170b36019c1208238810710f402f8c3b1fca120c0c2804d0586027c35587570de21a840bf86f919f231fc017841707ba020c25c810920a51be61618483087a017c61d8fe5009a1bf40d18ce91ade1be464946fd8586120c21e805f18763f94026812d198631ec65a86f9805e408a241c38f090211fc1cbcd9b033a068c683812d19a10e3e1cd80ab0c2e18cc1c7847f08e636340ce81a3216e33fa1c7c39b0156185c319861d0c36166c02f843d18763f940c2804d0e8e0e3c6a08d8f0586107404f908b0d5e12543a4844f0dee112420083b91b110e3e3a380ab0c36166c21e805f1876013421184830dfa0e3c201840109a60ecc1dc844d198e066c67e438f9fca061433e86f70df21d2439b86af0d72027c1618cf319b2066c65e80dd09a6045c1cb838f15391bf6026818500be30ec21e8fe50156186c2cd87470846422c1cd86170c66187481e819d1a7e1bf46c6503d890601340c2805f187610f47f280ab0c36166c3a3842321160e6c30b86330c3a33cc67f86fd8586125c04f854b0d6a1bf48694483809a061402f8c3b087a3f94055861b0b361d1c211908b0c2e187424190c3092e152c86986f70e921abc04f82c32079434e02684030802133c1dc85451939430e241839b0156185c3198d8d034642de0968cc8890701340c2805f187610f47f280ab0c36166c3a3842321160e6c30b86330c3a221469d82c304c6120a845c7070e121d2437686f70d6a100404f83b307720b0c2268d38a0773f9466c8ce505862a462aa903a8e8f050c67b819b02663302348c7471ac10e6e1cd8d4500be30ec1cd8d31087a336c055867f0cfa0dec3488fff1aaa185c856863f1aa63524211847f08f235446a5819d1f8a33d40bf8c87101305a4404469180be30ec1cd8d31087a336c1bd80ab0cfa1a446a48b9b1a9642b43bd8d548ee70dec00581548d2310f402f8c3b1fca0e6c69882c3030a013404f86af0e921bdc6a984230d2210041d983b921151a46055859b0b3a430a1cec4d30d062a421cdc43d00be30ec7f28185015601340a1839b0c36185c2cd85af073a0afc3b9819b033a1a4404f86af0e921bdc85b90c71b32333c80384d31b1210141d9844ca18f09842118482a16f10f402f8c3b1fca0afc0c2804d013e1ab43ac86bf19c234dc6628fdd86f63ece06e81548d2319fc31f848500be30ec21e867d0d2233846be8d371afe11ec1bd8d7708ba3f1422382950566359c21789048d2319fc31f805f187610f433e847f08f2434c69f8d991b0e0dec2118fc519260acc3484773873a0afc055839b0c2e19fc02f863f0c3616bc2cd8143087a30ec7f281850cfa334c6798d0519f60dec1308423090611e467e8fc5056631fc348c2951209120e0268690873b050c67b81430e8e0e6c02f80ab0c3616bc2cd843d18763f940c2804d0336330412d8d631ab2358421184d308fe1a4c201439b828610f402f8c3b1fca0614026825b1fba42dc02f8c3b04b6050c21e8fe5030a013433e8773073a027c1cd86af19a633cc1d7874906f629bc53586f70bca431a1cec47d09050e6e0ce819b0286017c61d825b216e1dcc21e8fe5030a013404f86b10e6e1bac1cd868321a634fc666837b06820e621cdc43d00be30ec7f2825b030a013404f86b10e6e1bac0cd90b707360e7465e837b19690e7621e805f18763f9412d8185009a027c35887370dd642dc1a0839c8ee710f402f8c3b1fca06140268d072126066c0ce8cd11b363ecc04f86b10e6e1bac3b98398a16f013421e805f028630ec12d83a1216d431e241804d0d06181c64e819d19fa2e6c2268cfb07660ef4200841719f132760268d87173611346be83b3077a3272241d0d70906431a86dc68301ba0544295853ca18f12040ce8d20a1772e6c6c350b798763f940c28fdd8e8e33dc66e8d651a6635840cd8d151982027c06e86ad0eb21afc3808fdd0bca0544832c53108853f760c28d15013e1abc3a486f71ab63f745cd833d1ab2134c35b503d9a7e1a9e0d1812d19791a5634a8d8108f2362a300c3a506f6240a12dd0c1057e34ca112c09f1f721aac3ab86d91fd234cc1498d0e80bf10f40c280ab009a1804353819b00be185c30e825b044a335c6788d1f1a56) (ReplayFast.packedGroup 6 0x10f4055802d073633845cd90ad20790e6e016839b087a017c61d8fe5030a02ac026854f0336067437e8a53013e1ab435887590e6e1afc38087130d4e42b435a81511f6e1baa35ac6a717361ad43848fe101ba05541bd8d5b0bca4192384ccd11fba359235acd33197a34fc86d8d428d4f331469b8fdd1ab1153e016843d00be30ec7f281850156013433e86b503461bf4384854f19022e6c3538fb70d7e1d64356874f013d3ede0a8815301ba0dec660454f8e121ad40d1802d0cfa3edc2a78ff717361d3e654909506f62a7454b860b0e9d3fde6c08cfb0d2a11dc0b4845c8a9f3edc38480ab00be00b435a86fd03460e6c21e8c3b1fca0614051804d013e1ab43ac86bf0d9a1c043a3854f17363f8406e815506f642827f0ccc1198e1dcc661454f9ab20dec2a74fb78d4e1ad2384c0ab00be1ad48568c808d6b00b402f80ab0dfa1ad402f839b005a294c21e8c3b1fca0614026809f0d621cdc38986ad0eb21c0436686bf1fca0614051870902a605440058fb706f635646b28b9b1986356a7dbc6b10e6e1c4c35687590e0234cc82e8cf31a7e350c21f8683089e14f42a58555094634ea384c1850146059438487471f6e356467b8b9b02ce05a46ad8ca71912179401f8443089e024a7dbc67d06f6153c54e8a9717363ece34190a28e8f341c6b28fb706f60a440aa800904fd1c266998cf31a7e350c34190bc8d6b017c1cd802d14a610f461d8fe5030a02ac02687470e121bb437e86b5013d32a6668847d198d32060d1802d19011bf637e82c3058a35648568d648dfb30ec6998d37215a1bf2353c05f18761a9c679468f8e921a3a645d05d08fa350a640d05f19f50e3e37e838e8a9f059467d816702d232ac646894920c2153c6884a5381561e4c8528d7d217e42ea3c9c617215a18cc6be84751af11d1e016839b00be02ac30b90ad0c3a18cc6be8cfb1afe3fdc6bc46eb81ba32f2241cd5b0bca2f8a1c7cd33058a3592016c02d09060e3c21e805f18763f940c2804d1a663594162809f0d5a1d6438086eb0df33fec6ad46eb887a017c61d8fe509060614026802d071e359469982c5013e02ac0538083889a1be41de8d56805b120c1c7843d00be30ec7f28185009a1bf404f86ad0d621d6439b86bf0e26020c016819b033a0d667f2867d0dd62a740aa80dd06b11bae849837b0e8d04b6051867f0122025c00b8043089a119a041c483071e017c21e80ab014e40f422686f9077a337a016c083087a017c61d8fe509060614026838f0dfa027c35887370e2600b46a18d3b19e61a9c69f86830aaa14f2016c12d010610f402f8c3b1fca120c0c2804d071e1bf404f86ad0eb21b3435f837b029e002c004827f052200b4211841d1b1d0e6626185248507113c224412d887a017c61d8fe509060614026838f0dfa027c35687590d9a1afc1cd80a30156029c0b2812d20a60e641bd828302aa002406d827f19520a44220c04301210e666798167194504b60b28083087a017c61d8fe509060614026838f0dfa027c35687590d9a1afc1cd80a30dd60dec09681550882002c004839904fe0a44048802d083a3242375c165010610f402f8c3b1fca120c0c2804d071e1bf404f86ab0eae1c140518d3b19e610740b48c85007e024c22781a90925153e0e790d4888305a46798cef039e0a5c13f439980be30ec1c786fd09060e6c21e8fe5030a028c05580a7008e00fc642828319150e5e1de844c825b017c1fc80ab014e19340e982650881020e21e805f18763f942418185009a0e3c37e809f0d621cdc389854f071e020c81e843d00be30ec7f28483030a013437e809f0d5a1d6436686bf06f604b41cb827f05220e6400583b9029e33f40b2816702d232b48308c8e872f04b41c7843d00be30ec7f28483030a013437e809f0d561d5c34d83f90156029c0e580030dd609041cb842300cd1bae32684418b6208e21ccc12d071e020c81e837b005a108c1cbc1431a0900b621e805f18763f942418185009a0e3c37e809f0d621cdc37586af0e921bdc35687590d7e1aac3ab869b0736028c05580a70802166c1cb824104ca019c0008029005a053c6778fe119010e5e11e830d067a0e7c1cc4283809a027c35887370dd61abc3a486f70d5a1d6436686ab0eae1a6c0178417076a1004033859b048208e411e81cb067a09fc8578398825b0e3c041903d06f610f402f8c3b1fca120c0c2804d0dfa027c35787490dee1ab43ac87010d9a1afc051819b033a04b41cb8d6f199a366c6c383b701ba17940a7828308820594148844f00fe025c6494397809a40fc3418d751b16334420b83b709a60ffa096c19d03360e3c041903d06f610f402f8c3b1fca120c0c2804d0dfa027c35687590d7e1a340968027008e01240218397207e1a0c6c58cd11a320ee406e81cf001d0e5e6668cb1192603740b6814e825b06741c78083207a0dec21e805f18763f942418185009a1bf404f86ad0eb21c0436686bf025a072c14290ab06f6294c81f83b9072d04b61c78083207a0dec096843d00be30ec7f28483030a013437e809f0d5a1d6435f80a7004a03640aa43978d06362a096c38f010640f421e805f18763f942418185009a1bf404f86ad0eb21c0435f83f90c9a193c00b83b3079a1e4c1bd8a53072e04b40cd819d1f663332096c37b0cfa04b40d18c9d8ef6361a096c37b0cfa)) (q (ReplayFast.packedGroup 6 0x19f45408a830c0e29fa882c2a31a65440e1a391018bca277a87fc059059e02b287eccf51eb63532878d0ef1eb633cc1518c7ea1df32441518d3aa0db350c1518c96a01b19348774d6b8cfe121423b8fb1120b0b5c8364809889a0ef400e802d0a8e11241bd82790cfe19f48068d6b1f8a3d6c2ab849905660ebc4048d6d14ee24141708a5e9adb108420b8d6c901305340bf867d1a8e321c67a8417101135ae161804d1a4e35346b5824b005e105c033869b0eae1b0c87850ab889a0ef400e84490cfe0b3c23090ab015942b616b90aca0df126431f500d8c9a0b4430d90e30b6935fe016854708f211cc6c18f5b0aae33f40a28d8484c300b42a3854b05ae42b430b861b21f635248378d7f04c2403287ac02d0a92360487a84d9026a365a87dc2cf05b6120c85686170c3a125c21a8d7ea1f340bc66450f7809a166c4a2824b04a2354a87acd8120023342162c18f00ee0b1281fc04d0c2e186c319859b207e363a879c421083a36142ab8d82a1e30cfc7df50ef85a241a2876c4211b2d43ae016804d0a92151c26783ff080a10842cd861b1b22155c6cb4813889a0ef40168439029a417469a848108e6105c6a18d3b1f8a41947ad8c8502fe0b4467983af02d234c41d288129a7b34dc8008cbd0a92136409a8d3c9adf30ec1dc802d009a15242a384cf07fe108420e8d6e9a5300b469190011976152426c81351a5143a66a78135197d439e35787490d8e1aac3ab86d9059600b4026867d1a92092c8738291051a007c0e58221067a0d1c08e8cc4a1cf0b2c17382e9074a188c67d8f5b1af1439669485571a4d438e2a48547015a136406b80d30ac943861658077031e013404f86af0e921bdc0168d391a36438c69b900121c232f2871c02d009a0ee42d190dda1ba1012870c54901ba0d1c26786b6a1bf155c2a350dd899e1522861c6af0e921b1c6a18c3b1a5e0b24016804d0cfa43141668245039a0a3c110801b003e0cf41a3811d19a1429e0c78077005a01342a3854b218630ec16b90ad0c2e34dc86a861d214e350437986f708461d5c3a487050d5e125c04f82bf0a9d430e01685490f36434c86190d52002136486690db9a7a04d465e50d59566018469b4ab387f211e455950d3857e0b1c68e50c3805a1e6c0c78077009a027c35787490dee1b1c85390d31a6e430c16a90c8a1a71524267818f00ee40048668d1b058a32f2866c67f05aa185c1ce863ea187013433e8d231a6e352416a828f0496072c11150a7805a15242678547009a2aec1dc840507fe166c210841d0c360b546b7cd3b0aae34f255dc3f91567018469c479b8a92151c32682d10c2e186c31985b500b613642b2874f81a602b2162c0dd068e1ada142c2c500ee063c1bd8284858b02c405e874e850b366c1628b9b1afa1204026809f0d561d5c35082851aa21e6c5598d8d1f8a428c6494ab38cfe19f424286230c762aec3038ab28f37431c6cc4285973635bc6cd8d7d09020b14026809f0d561d5c35787490dee1b1c3cd86ad0eb21b34382802d059e11846c68285207a16746cc4285858a0ecc006844b050a113c85385ff09291e6e6cd82c51afa1204016804d0c9a19f469585b903a2168c113879b08060cf41a384cf024633326b7cb9b1afa105c20e8d6f088e363285fc59d155542f66958d9b0c9a19f46be85b9216f168c55542a3859a0a8a851c295214542c62fe8b66a1470a0c85150af877a42ae064846e88c3035c230844ca15301346978d811aaa35d4125802f082e019a853c67d14f5428e0148084a1430cfc6925065889a007421ec43d0c2d417e05d8479218d40fe1288944a04711c402683b9204540f60269023883a10027eec0bb0162321a7dbc0bb08fe16848634c8184962512477c02d0c2e18cc1ce88ef015a016402d906a873b19f4147801b073923be6a58d390cfe19f406a80cb19fa0ebc300cc8f05660a54300443d887a11221cec67f0cfa0a2c14780ad03aa0e72375c3ff0d6b133c08f44d18c3a0baa230c01d015910f624e80ac873b032c15b439b8cfa0b541478023089901863268c3b05aa41a202fc2d5051d00b6055843d005a02ec05880bd00be336c63e8ce51f8a23bc81e405f805a02f405880bb00be02ac33e839b033a0e7422e84830d6a01846b08d871f82366a030c461005a19f40308a7288c31ad4055805f005a02ec05e839d090602c422e839b033a066c327837b198235946ad85e508c213942688d5e88c30e6c055805f005a02ec05e839d09061ad41bd8d65016211746ad85e519123574051855d1686128c2308d57085e358a35ac0ab00be00b405d80bd073a120c61d8d43073634cc0ce8d3f0d4f1a0c0308b488907185c8568d490c6635e21cec39b033a066c01680bd0162017c61d867d0c9e0fe427486a70dd6120c1bd8a97151a2a7452985e50d061ad41ce8ccc94a7366c2698cd08907193c1fc84e91ac233046b28d5d1912134c7e284828dd7193c1fc84e91a6632f469f8d4309a61a0c5f4439d8dd60e743a7cc931f8a36321cec67d07391bae64b8fc51b211ad66c58d870d0640fa353c64f073606740cd83f909d200b405e80bb00be30ec055867d0c2e42c42a786a70c6640a48538d508d4f19f46ae8d8d06f6429a2a7cd310c6634ea1cdc02d017202c463f80bd19fe3f1402f8c3b19e6408c01680b9015642a430b402d80be) (ReplayFast.packedGroup 6 0x10b441547b9805a151c0a6867d07f2120434a8d9108c2111c2ab82cd1ada424c53946338c6642946cd848108fa42ec8994633a01a0b4430b8b9b0c66363423d8d8282df063c0928077005a01340b7879b0592027c35787490dee1ee48728d2902de04940c78077009a00b43cd82c9013e1abc3a486f70f7243942a38549099e14d402e82c521f23d6c2ab8fb320021f3a7d9ccfb028a35ea3dcc02d0a92133c2a3804d1b2243d42ab90ed22351d1e180828a82df063c0928077005a19f481f816f1a56349c697868301ae2a743dc80ad06f642220b7c18f00ee0134092903f0592027c35887370e2619f40b783f917361d1c82d837b152e3ecc54e505b80b600b482d90699b1a34fc06b8fd4a0b7016c03b818f207e19342a084cf20b51d1e0c78077009a027c35687590e021b3435f8d9121863ec406b837b03a21dcc21f815304fe113c03f81650522025c64b416f85920494016864d0cfa16e4899816f0b461ec46028a9518160dec34185ff1a7e44c4603416f8d5a1d6436686bf031e01dc6c890c301ae0dec0e8815302aa09fc3a380db052232cc0b78fe3192d40fe016900d05a2185c02d8633225a349c69d82c703a240fa222c6830a82302c1fd8b4886b31dcc0a98531087d0496092835908e611dc23890691f610d661ac8d1f024a00b42a4854720d2133c2a58d65222a19341fc841d07fa168c2dc86f3181630143ab85ff0e0a125a1acc125005a0d64239847708e21e6c7d84359831e04942428077005a01342a48547099e1e6c164809f0d5a1abc3ac87490d7e1c0437b83fd06b243d4694805b1736400426c82c51fc2159422290e09fab0b340564359805a1524267879b00ee063c026809f0d5e1d2437b83fd0d5a1d6438086bf0d561d5c382869b0a8e152c6918d81058a331426d8d7b0866124c2278359089235da1acc07706b211546618c8d054634da1fec04d083a446a092c077009a049468b83fd1ac2347c6ac819100b62e6c6ad911f0592359404f86ab0d5a1d5c3ac869b0e0244a41d9800d1faa102c2cd80651289447e01682d10c2e186c896859b1ac634cc21a82c1225d345e23a84711a410ff60c7812500ee00b4026867d1a2e0b2404f86b10e6e1c4c899805b07fa34ac6978683153a14f41bd85551a3633c4222c2cd0e9d0ff65cd8077031e013404f86ad0eb21c0433e83fd0866111488f837b153a448c0c780770d5a1d6435f837b02aa036402d802d0e12365c26e811ea23f1ac439b87130d5a1d64380818f00ee4494861444580b601dc0c7804d013e1abc3a486c707660034205859b067e089a1fec6ad0eb21afc35587570d36063c03b804d088a447c1bd815500020ff2891ccc3224d447e5cd86ad0eb21c0403b90c3223e448a899c64d0cfa35f46c085b90d06302c54e8c110f7217f41bd8c151a6e44c6166912c9a2f00b433e900d05a2185c30d805b173618742cd912d1a2e44c46968d1b086a4472898c18f00ee00b402682c7013e1ab43ac8701225e10d46c4843f08aa325406480aca25f093485ac04d013e1aac3ab869b00ce000c4a24d17831e01dc026800b1a2e34ac69684351a3642d4161809ea25b19f41458303015942d603b802d0d561ab43ab87590e0a1afc24b888502a2152c678816501a6070a68bc00d031e01dc02682c7013e25143568251048a1d6468b86bf0ee642d2895c5e508a6110a894ccc3087e34cc22a82a319113f5602680051faa019a893c6831b0d4496242867f22461a0c29e8489087e2e2482e82a308d5448e6c38d3f087e0a8c22a8c92a23f1a0c5a44d118086024a222c6ab0eae1a6c026800507fb09340334359831e01dc02680050ee6019c69b824510aa3442092c077009a19341fc8473083a403416485b9024a358468f8d650322168c04f8c0b180a1aac35785ff0eae1d2438286f7092e14dc88d412587f24034164841d08e601dc0a6802d009a19440c7809f0d5a1abc35887590e921cdc35f86f70e26446c267844501a60ff4226801d004202b4166812506b10ff635787490dee1ab43ac870107f219342dc847300ee0ff481e911f206a168c21f8cc308aa448668d82a31905447e20e867d218644761bd8a7287fb0ee41fe8d8702d6362a222c04d08e610741fc900d0d5e1d2437b911b0d5a1d6438086bf0d561d5c382818f0c9a16e480284450892113422783b3092a40b481e4445890a158c20e847307f201dc88e903d206a168c2228d2b19e217f44425005890a158c33e8d9b1a0e430c2aa9004a23b01dc00583b907fa054467e81a917e9446e1fc83ff08060ecc1dc844d206a362a882d1051911446602686ad0d5e1d643a486bf0dee2aec1ff4125869a049255dc18f00ee002c1dc815506f62aea88bd0ad1ab144566ac900109b2330409a8d5ea0d300b43cd42b98c9a0ae4834511387660ee42268d82a22335742ab8d5ea2170b5c8854c45883a11cc026910b05720b546998d1f1a8a0744125910f07fe0ecc1dc8c44a21f1bcc37d87570e2a1c143658497044618742cd8610a21b061c67b510b88e6185c30d861d1ed3166c7b4510999ee441e7ad8d5ca1cb12041fc802d0a92133c2a3804d21ca0ecc1dc844d206a43cc20150e5890200b42a484cf0a8e01341ff84050842168c8724f6988063da424b4aad8c3a19f455b8605150319f480d8aac94ff19fc03e845508d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3302141c123090a0a0c0418077005a01345488d591a3e2e6c866824b057a356c699809f03a21ab487b87590c36184435f8701014a18747dc8291052a0a4c6448d0f00820254048844f02ca110c13d815295231214041867f0c7e2a4268ec02d21992a4603b804d090a048c14182bf013e1ab43ac87010d9a1afc35587570d36020c33e861115220dec7d981551532002c004848b21ee10fc8254a9182461214141861705aa3fdc21a8d408507020c03b802d0cfe35146a4818f219a42b46988d1d21a6074487b863f0c2104968128c0482471214041867f024a18ec20e802d009a048c61d8d6f0506063c0c88d650a92151c3119005099e152c7b44283824a048c61d838f0106121433f863b1ade107403b804d013e1aac35687570eb21c143808a911aca34cc3118ffb092a0a0c6ad4a91824a048c61d838f00ee013404f86ad0eb21b3435f86ab0eae1c1434d8083090a19fc31d8d6f083a00b4548837b1f652a466a18623182a125c341854b0a8e34fa091c485010619fc092863b07f201dc026864d059216e40918a91013d048e1fc864d0b720b24242867f0c76107401686ab0d5e1d5c3a4869b0dee1b1c1fe84cf0a9231148028a5300ae048a802c6230f71048e267802d009a34bc529824b00ce000c110833d024531161fc864d0b72351468e8d551aa2241634185a31815049604184850d6a00b4092818f032215242a384cf0a96311235ac67f1209049620e808300ee00b402681252182027c35586af0eae1d2434d86f70d8e18cc35a837b1a3e092c85a8fbf00ce166c19e80050c360ffc05484cf022a048c66046b58cfa29ca319c077009a020c860809f0d5e1d2437b86ad0eb21afc13c802d0cfa40a43cb815501b2002c06e83ff0d6a32fa092c083024a18cc86982bd1a3d18ce092841d00ee013404f8ff707360b5486486329fef01dc026809f0d5e1d2436386ad0eb21afc35587570db21a6c68d8d33049642d4033859b0002000c3088155044218741c482ea824b020c6a28d3107360b5485381251aa13fb66ad85e518193ece03b804d0cfa055454c80010012019c16f827e9adf19f48148d55152e2a74654c5ff153132766a884d3197d2a460c78d650f72188c6a247b9982a30343038c0684c3351486c8d54824b10740418077009a434c04f86ab0c6644643ab859b0e0a184c30e84970a6e2d22041c02d05b6049402c8c3b059e020c13087b909062a446b2847d0a9e1e6a548d0a5005a24d48718d7a8f73098416783f908f21e6c23089090d291e6e8558d8284c311cc23b84711f6242b48558d768107020c13086fd831e4434883819084c309840418125059e30ec02c82db005a120c3cd8a910dfa1be23cdc54f1ab91bf686c86fc8df334ec2a7c0d7015909860418125059e30ec03b802d009a153c1c7809f0d5a1abc3ac87490e021bdc37c826119520a142a390ab0f3643cc1dc8ffb21d5098603b804d024a30ec16780830a9e0e3c04f8059005a19f4130837b153a1a0c37ec0ad01ae36422a7c2db009a185c30d89090a9e166c6ae91131b1e0b0c21190128df334cc6ae8d6508c21be2130c6b10e6e1c4c35687590e02020c09282cf187601dc01690c31a761a0c230853d1a720ee4294843e810704941678059005a020c0c7874f2219020e09282cf00b201dc016804d01061bf404f86ab0eae1b6438287b904c22a446b090e31ab12a461678c3b00b200b433e89350a9243d48558a9106f62a5c2f290e31aed2a4669b84e109b2436a49ac67d1afa34fc6cd8b9b06f63272130d0ad04c235f23dcc077009a049416780830dfa027c35687590e021aac3ab8705187624d454887b8926b04941678059005a42b487d85550e9e33ea041c125187601dc016804d083a020c49a838f013e1ab43ac8701195234cc6b28ffb2156356a654c6af0e921bdc35687590e021afc0928c3b00ee00b402682850a92133c85583ff0ee61e6a142c0771b3634fc1428ffb1b0d24d620e812518762aec49a8d6095771074016804d0a92151c267854b221524d633e911d1a7d020e09282cf1876016403b804d126a0e3c04f86ad0eb21c045488d331aca3fec0418d5a952304941678059005a1d3c35887370e2614d40928c3b0cfa40143418a9d0a7a0dec2aa8cf2926b107409282cf1876016403b802d009a185c30e893515221d3c67b4a918a6a09f45484935824a0b3c30d859b0c2e187461d8059005a1d3c20e8077009a19f449a911d19e524d684588848fb719f454e8a930a6e2a323dccd331ab235945cd912b1ab51e6e35787490dee30ec6b78d388323063c0c88d6084fb12140d385550ac609f21c9ccf7058633ca13ec67d15262ff45fb827d072634ca319c6af0e921bdc35687590d7e408c81e8abb1ab505be7f6809e824b00b4092816f1aba035c3198909212a0bc43ed4633824a05bc6ae80d7005a18cc6b0910912120bc46ac900120f118ce092816f1aba035c03b802d009a064448482c91aca027c35687590d7e1c041788d5900b62e6c6ad80ad059a34cc2f28cc30886002c298815085e3359468f864d0cfa0fe42d185b90f62301454a8c0b015a17fc1668c071a660bc413d893482df0494016865102de18cc3cd87b91af62e6c8008355195243d48268347147a182c51b4d7b805a151c0a686951af23f142238f5b0aae05fc6b38ff71af6) (ReplayFast.packedGroup 6 0xbc1db8067087e10b4227840d1abe128c26784d90a9614ec6b04005813e1ab43ac87010cfa166c4a281cb001a0a3421f8291089e3ee430e84a48003049401386fd00ee013403082c9013e1acc38a87390d621cdc3898083005a00046978d231a3634a4693805b1a560e742a086830a7a0294267854b08ed000609280270dfa01dc02680610592027c35587570db20a0c041867d0496183416c82b9059602a42cd8001000a18cc60885fd1f720a44205897b80460a32319c67d0c0e181454b838b05d5001612586ab0eae1b6432890e71afa1a0c60885fd0c650006141824b00ee013404f86ab0eae1a6c7d88d8100023d840338d75085a10340028d9685b304940308283010600b416c8d4320ba34dc21c805b21c224d434180ad01aa0ebc859460d8cfe34ec31d8d910596166c81687b88597027c35587570db219f40b78945067a072c85c828d05220b9a15cc2830cfa0b2a092c0270dfa01dc02680610592027c35787490d8e1ab43ac86cd0d7e1aac3ab869b0506020c1fc82b9024a18341bd8d1f1aca092c2d1900a8c1b19342dc808300ee19f454b8a9d02aa054c54a800901b60594303827f196642a41488295008e325c268c0cb01210496030864d07f216e416480270dfa0a0c03b804d0cfa049468f8d331aca092c2d18c05128a302c0e585ff088b0a341488fb8824b009c030864d07f216e437e8077009a0b2404f86b10e6e1c4c35787490dee049469790e5088a34aa092c083004e018415c864d07f216e437e8077009a0b2404f86af0e921b1c35587570db20a0c016867d049613441ce80a5024a18747dc82eb052242e4146833d03960882092c64d07f216e40928083004e0ae41fc8077009a027c35687590e021aac3ab869b2152111c6c583b90c1913461fc867d1a86415c2d18a950722302a165c28f05960a2a15cc64d07f216e433f8d270c763644092c5a3024a301a030c0270dfa0a0c0418077009a018415c90c1013e1aac3ab869b09a22a446ac8d1f0496074487b8f611aae25ec6b14a9180ee013404f86ad0eb21b3435f8283010619f41bd8a9d02aa054c004816504fe0a4414a829315222a66026809f0d5e1d2436386ab0eae1b641258fbf21ee0e3484c44d1804e1bf403b804d01060ae4860809f0d5e1d2436386ab0eae1b641418d271aba092c0e88fbf21ee0cf430890b909a10ae6041802d05720d668668d3285730d6401386fd00c20a0c0418077009a194415f809f0d561d5c36c8d1d20ba346c12582b90c3a18ce175834d21710ae603b804d013e1ab43ac87010106185c30880a521ee12940068fc880c3018415c808321820a0c03b804d013e1ab43ac86bf0d9a18cc68f837b02aa054c004816504fe0a4414a82931523320c8158d088c671abc3a486c70d561d5c36c804d04963efc805833d0b361684308861d05d642e46b142b98106009c328867d1aba0dec1a683ab21722992030c3f90506018415c8d33031e3fdc2118d408c1b10fc22784a486b30a0c013867d1a4e34ec6ae82c705aa0a3c145818f0597072c148904a8507009c0418d4d00ee01346a2818f05063554165809f0d621acc39b87150e261ce41ac8d4900b635146aa82cb031e00b48128d5104c215043418d31099e14f41ce854b014a11de253861d0c1a166c2064359810635140c78077009a0a0c6aa82cb013e1abc3a486f70d5a1d6438080271a9a00b41ac8c3b1a6218cc1308421050a437c6a743599aaa43946224283810635140c78027050630ec16b84831a6218cc2118d528507020c6a2818f00ee00b402690d3013e1ab43ac86bf0e020a0c7fe90cd1a6240a41ac4283810635140c7807707f2018469890290c6605540a98421082e036406d81651a9e351c652804709860422013c083005a194433e802708e611dc2388d171f6235ac5488b9b2002356c6928283214d2a4623b847308e23ec468b867d1ab235dc226839b10260ef41bd8d67085229ca141c355198e048e1bd834713b1009e24280830cfe0a0c31d8123005a19f46b7802718763fb45488623207a2a6449a837b1a792a46141802718760e3c03b804d02461214041867f0c7635bc7f6818f013e1ab43ac87010d9a1afc35587570d36053433e8fb2804f35bc24280830cfe0a0c31d8123005a3da4013818f031a2a440c8402785060b246b78485010619fc31d812300ee013433e80271aca347c7f68623200a092c2cd8fb9128a0a44846402785060b2403b804d013e1aac3ab86d91ade1214041867f0c76048c33e80270c4640f460a8a9907160bac1258d291a55009e14182c900ee013404f86ab0eae1a6c0918485010619fc31d8d6f1ed2016c7d88d2f0496000403384330852365c6ba83bb0812001626784dd058a3342000c077009a027c35687590e021afc01380050002000c014843f02a2412c64b844f02ca0a4404c4fed9aca3564699862317363fb27d9cfb11a86424c3b9903f1f65412e03b804d013e1abc3a486c704963eec110833d217140fe54c848b087d40f6311868318293da63268d810b7240126b7c485010619fc141863b024635146a48d55204a35443418d6f1ed14096016854909c213648744f69831e01dc02682cb013e1acc38a87390d621cdc38986830a7a18342478b489adf30442fe8c148507121404186b5024600b4141818f031a06446ac8a91a002)) (q (ReplayFast.packedGroup 6 0xfe42dc8d3f076e0e72140c281198914ee1a781ec89a3179465e448399a211fe0948cb284c3098466344779a0e3f6464b445d999a04a465843b79a86168c68d439d9a86346c65e8683068e2942181c3b712120b44000802d0cfa0e74168802d08ba0c0c806847700b6438c68b430385a2185c000802d00b242b487f8f9119c2034c1848303193d11de16886170c36166c48482d9000200b40268651201a016c871912d1f22009c13f83550436335c67582c704a2273a22ec2d10c2e242416c83f908e610748068abb0002009c61d80590c3a0b64016804d21fe3e4406983090606327c674903b19a5111e0318cbc88870b1c68d443b8b4233aa1dbc00120f50e7667281979f9a058c00c80e1032e02b216cc001005a02e405880bd19fe32447ec8ce4859704a465742b999c2086c0b18cc501c20a060948caa84c304a465641978192034c0c140af843632f433e802d02c60384031c129194501761ff8fd30d35009e0c98197199a086c674400b9a7221546894005809a01ec34990228003000405e80bb0172001402e800b21fa09846a8400b805a000400580af21fd002e02e802d000202ec05880bd000a002c057864d004e32246b28fc51ab6179460887b5015a018c46882f5181a18142d98c0480c701740028d65005a000405d80b1017a002c6448fc51ab617940318b4280c3347c6b2864d0b7235642d18c04804f00b400080af0cfa01741bd8797015a194401380831129017600080bb017a001405c805d21fa35146aa86a71aa101760168001016202f4882805d00b230ec16786f880bb00040589121017202f4878800520da00b4057865100ba44cc02d90690d0602b403088d501070bcc1a6827e80c300040318b4880bb19341fc85a30b721ec4605868320d1002e326867d1a9a35746c890ef06f62a5c54e85e50c0e360c54a8b9b0f3616e2002c00b1212000405d8d45050600b40058909000202f405d80051a8a0dec33e80af0f2e02b416b8a468017000405e80b10176191c328867d1a9a3574877837b0016009c44a8265066a19e44b483711535009e000867d00c629ca005cd5d0ca219f4693834d067e2762000c001010619f4005805d214a0034030802706f62a5c54e860b1b363d6c1d78d0702a70e945324027800201748528027212a35946b08b9b090235ea02ec00b000200b4140805d00b242b416b906502a6356423c8d5a82a7185c01690650cfa0dec4778a97087602b424e8a7c80bb0a04000802d00ba054c15c8d151ac235642a48f5b09c213643e742b981060a165238283875609fa0a9c28102a6002c0008027029a00b423c847f050635846ad854722123d6c7e284470aae05fc6448d6d02d220aa141c00108fe11e4013808306f60a0c4048d7e850709e433f867d1b0e3f141598c93052a241a140c00b0002009c041802d0ca219f46ae86b506f6349c1408d791736360c23d90f9205e0d1c1aa89d88503020c00086b5004e11e423f8d83101236320a9c001004e020c0168d4d02a60b5c241906508f2352a0a9c0831a8a009c6a6800b000200b432881531a923ff423d8d511eb640041d7835504ff42e486841538002009c041847908fe352c4048d50801700040138083005a194400590a5001a018406d848108fa322c61d8d211eb635ec1d790d7173640041aa8d5b024b0e9486840db8ca235946a18d9b18763d6c1d78d07074a0d348684061800242940138d911b1a120423e8d7b1736360a006cfff1aa9002e0008083005a4334699800b20ba10e423d90a71a7d002e23f8ab3102634fa002cd4d1a620b541ce40018506009c0418077005a013437e80011876096c04f86ad0eb21afc3668701000a018414280db1aba35946ac8b9b1ab6179466184430016003422781510502059414882951912032c04b40db84b61bf403b867d06f62a5c0aa8153024a002406d80dd02ca09fc14882950526117415c8fe121b2179449a90011aed0a160308005004e1bf403b804d0506020c0008c3b04b6027c35687590e021aac3ab86a1050a35746b28ffb1ab63f148518c88850b018400280270dfa01dc02682830106000461d825b013e1abc3a486f70d5a1d6438086cd0d7e00b433e837b152e2a740aa81530016002406d816504fe0a4414a8293024a0ae486c860721ba0a1215cccb3192e346402284d0824b19f454e8a970cfe18ec6548d9080c3001401386fd00ee01341418083000230ec12d809f0d561d5c36c8d431a66096c1d583a104ba2bec58085ff05d5001601386fd00ee01341418083000230ec12d809f0d5a1d6436686bf05ae0014030861b215a166c6ac90c71ac5018616b8059010601dc016837b02aa002413f82950d6a419430d80ad11de166c0658c95215a417c646400585ae30ec30d90ad0b3634dc8638d408003009c37e828300ee013403082c9013e1aac35686af0eae1d643a486d90d7e1b3438086c7024a00040028d591a3e35945cd824b1ab6402c661859b076e3d846ab4005804e0b2437e80770cfa0dec54b8155001209fc14a845d000a413c6974005804e1bf403b837b02aa036433e8797153a00b4026824b1f7e402c19e8633023a1c22000c125004e1bf403b804d00c20b2404f86b10e6e1c4c35687590e021aac3ab869b0506020c01680011aba356468f8d3300b62e6c1ce824b1ab602940028f611aae) (ReplayFast.packedGroup 6 0x43628c3b00c5000e0158135000a0004016867d0592000c10d816301c200340c9802705023312006c005026a00ac16480030cfa00b40b180e10436098409a82c9000a00ac001821b0ca20d5409c8279015e003423d847d08e2036c6c840afa11e19f4016816301c202bc10d84ab05b201ec0268291049642e47dd41398cfa00b40b180e104360d242414003800200b4676854119b6338c6708cd700f611f40018193004e400465a4003849602ec00086c5009a19f404f86ab0d5e1ac43ab87490e6e1a6c36c86c70e26000c65a834702de08842fe81cb0889000e12580bb000200b433e900119d21a0c001801f01be0a341478c9b0522029417482e7027204fc311839f19a6339c8228ce480070004016900119d2016c026811d023e0cf426784dd044214fc67380030a1a019a015c135005630ec1ee854080c7051403185e508fd05162688cd081b3352c69885e51aa900ae1fc8135000a0b240a2821b0606001409a82c9028a00b410d83f90c9e00ac2a483fd0a8d00ae09a82c9000a051410d867d005a058c07082d9026a0014164814504360d1433e802d02c603643288355015e0fe434a802b032e423c14882ca868b193c1fc84e90c9a16e403d8d8b198e361c81a84d30f590b2e12583f90c9a16e402684771f763ee42d1901b071205ba0cbcd4b213e32fc64e807b0d6d00ae0a2821b015e0fe434a804d00560e741a28d4b00f2074481a8c80828b0fe432685b90d2a000433f8ced19b6338c66b85a3028a062c0138cd31eb618ec6728a810c460e5462441458b4601ec0008cdb049602ec026833f02dd04d60028001005a19f40a2813500b21ad416b90ad19c23f340b180ad01c2118209ac145000a0004016867d026a086c0b180e1032e064c01383030503152426c8c791995065e0028145026a086c016867d02c6038416c802d000a051409a821b0cfa058c00c80e10042065c2058280832f00b422e8549099e00140a2813504363f34057867d02c6006407082cb05aa0364869804d0b3613841258447201601e40e886cb21ee1c5435d8197198e0d1c08b41978ca20d540028471032e09fc7ad83ae89c30014255ccbf0252329222ec005028a04d410d802d0cfa058c07082d9000a051409a821b005a3f34057867d02c6006407082cb05aa008486984470502102c13081d100f243dc23d845c859700b433f8617015a118431f4135a1a600040168ce319c2335c165854909c2136465a813519cd0b2e000802d219a33640e886c500f6336c12580bb009a19f40138ce911ca43dc54c86110c3a3ee413d8a9c828b0014016867d028a3f340b1801901c20b2c35a82d7015a118606a80cb03050b2e1fc814504360c0c00280af0cfa00b40b180e105960b54015826086070004016864f0326062c0138cb70a92151c05cc55909cd02be01680b90176400c7ee402b877211e403d90d30cfa00b40b180e10436013404f86ad0d5e1d643a4868d0d8e02bc01582d9997604a4650402b8cfa00b40b180e101b2086c02681d1001e00ac6528c9904960d1c7df4145800a000466d8ce3057e01ec0a286b505ae186c2cd8ceb20be062c0138f5b19a505161dc8479000a000466d82bf017600b43288cd704960b2c16a8cd903a20b642a48547028a339c26d85570ab232d41aa8ce5075e334c1a3841d074a279a0a2c02d0a8e152c2a484cf0002013421083ff221e33947ad814519a50b660008cd700f60afc0138ce91f6e33aa165c3f920d5096e860825b1a61065e1658cc8800b0004016867d000a337483e8702800b0c0c016867f000a30ec167819708c215042428449089a42bc87f4005800200b433e800505b22e6c202c44d19c20f7e010816285b3001418182c9005a0b640cb82cd07bb19f4016816301c2086c1a28261069319f4016816301c2086c00086c50bca111a1a2c67d005a058c070821b09050b6600086c5005a013433e8ce119da335c671854100b601ec23e885505460b34145912d21c6335463e80ad004e33a40e6824501620bec34189450bfa23a2002c30305920004016804d0cfa00142a484cf05b210e4224844d089e008c01083b3077a19ec66f8ced19ae40cc01784170902101437986f50df61d5c3ac87150de21a3436583df07ba313c00086c50ad601347f28cd903a2402c82c800f04a209141a4834509561d1216cc02d000a1524267854707f20c0c164864f05b2086c1fec4e70ab2271216cc3f90d2a00040268ced19ae338c2a085a3077221542028cd50df6073412287150d96088a002c3030c9a0fe42dc82c9000200b40268027000a10e4226802107660ef433d8cdf19da33a4819841709021a0c20087c90dee1d24357809f01620b647e28c7c800b0c0c32683f90b720b2400086c5005a19443278695000a0ff410d819706aa13a4166839d00f211dc2f290351b0e331c341853c88ef19f4016816301b2086c000802719a2294c69783470d6e02e4058847687fb19341fc85b9000200b46728ced19ae33a42a080d70d06168c16687c70159001618183f90d2a000401382c90d8a00b402686510cfa02f4002821b02c6065c1aa80e1059a0e7422e8079013e1abc3a486f707fa120c2698fe6800b02f41fc8695000233b466b8ce30b4600120cbc67d032d15060008cf888c30004362802d19ca33b423090728a7b134c5f8439d8c9a))) (q (q (ReplayFast.packedGroup 6 0xa3c14881cb017606ac6918cbb19e2448468483b901ba05a401980b3001e063404041ab868e331465b8cb918f6168c0598ccf048e251205dca3504c2411c51a409d8c9a16e433e809d0176348c68d8d2d06f6179485f41978c9a16e46978cd11b020d1c6ce85a1146900be328814506aa009c80680a30156029c33e8197068a00bc14582f1051d0516013865103360d341d6827e81b70d54663834713ba2934528837b071617fc69c89f10e8e293a05dc347028a0dec65e409d8cfa02741bd910080bb0004631837b035500be0178d3e804f000433e8027059a0a3c00d80db0cfa009c166828f0036000405d83030cfa009c166828f00360a8c13c86510cfe092c1fc90e30a9e01741aa83950c6e0b2c6c48d251b16360c690861f0b3e1a0c62442cb8cfe18dc235811705960e6c1a387b91a4e187c696439b946a40dc30385fd14b50b2e697834705950e5632685b28597364483684551419092e181867d004e0b34147801b0ca219342dc805d06aa153c1258d25198e362c81a83471469092e33f82a308d60b3433e828b05220a3c32685b9201e072c13c82cb072a092c33f846b068e332463d8cc508aa29fc2d18391173d0e561518279146a0e6c89083951a4d0e6e2d18d79191a0e5622a8a130c0e2862165c07719a2364483690c51b02037416542f1802a0bc21a4c67d100a1fc41c587f280bb19f401382cd00ba0a3a1a2c64d0b7200046308c7718d624146394303804e19f4166828f003644b430b42f19fb609fa165c3b90066115405b8085001e063634786a4822f19fc235867d199231ec22a8a7d17120e44506405d803e006c328834d023900b68108084804f00b40138cf9031e06340c88d5b1a66359466090010bca0182013c11719ba064c013805d1969045e0c7818d0322330402ed001201900b6328802d06aa017467c81170596356c68f8d65198217941a18a3685d30004633805b00de00e401b901520a6211216cc24100dd0b2e3288355058a0cfc1254223926a436411142c586f60b0633e89d885031fc41c6880684970d0465d41458cfa0d1c6628cd1028a42da0d5c0010cfa318462c910318ed065e1bd865106aa193c2748196822f017467c8651005a0d54015800118c634cc69c8d1b197a350c02a80cf00a203741a3847d013a048c2a484cf058a045c35c87370d9206ac7ad8cf30166321401b806f1ed6090468581cd044106ae2a484d90a8e000463180550c9a19fc69d8565016e321487181ab08ce16cc7af41ab806e033c04a809305da05ec3e641239a7e02be3418a3c813b193469b85b9076e28d202ec00105a2027402e8c5a813b00b404e900d00b60b440578122832f19f44ec8a8d022a0cfc65d41238ca20d54000867d18c231640918c66813b0b440008c6300bb0154057402d80ba027467c8197019e092c02e809d19f206ac0cb80cf00ae0a046ad8cf71aca17940569019005a211415cc16919110a0680083f919f20a0415c90d91a410ae61bd867d0ef50a061bd80cf00ae19f468380ad203200b44068169192d092e09f80cf00ae19441a6811d002602b41798f9e8357065c06781ab05e235620d5c64d0b72033c02b837b035634946bb8d8b0b462a0405682f500e506ae1bd864d0b7219f40d5854909b6092c2f28aab208e0986691859d1a59092e32685b90cfa34bc6c08d971b3a107c2d08a7483570dec33e81ab0bca2adc34190bc835719342dc8d810356366a111c33f1a5d06ae33e837b21b22a5469785a11b39065e000867d18ce31b47e08c76813b015c168874f013904fe80c8f768273322409ac0371ee5027616880570002027406dc0af18b5027648482d100ba00ac7f2900d0c3640042cd809d1a56361c6818d8d1b3201440e88471049e03044a2409d921240042b182d100ae000404e837b0177319c057c0cf0159027648482d100ae000433e8a930fb602b426e80cf18e21544637409b9b06030467e40839aba030467b4063800231740608c6e80bb000463180cf1a66015c05680730ca2020a017cd430c9a34dc2dc83b7035500b601b80cf00ae406403782ed203900ae01582c30582347a015c4431a65001e20d8884800726f430940018002000c83d400588f2445a001c005000200b402680031736001c02c8c3b04b600bc015809b013a062c01385490a8e11342248303099e0ecc1de844f0436136c66d8ce119da334c6b6855b07fe33943798f67015d00ae5cd8001005a19f4202802d0cfa01740158062815f1074311849480c70004016804d19b632d47f28ced0176120404f86af0e921bdc22683b3077a337c20b83ff099e134c2a48ce880bb0004016804d0436336c7f28ced0176120404f86af0e921bdc226802107660ef466f84170dd500be02c82d7087a1ad2003c00317360014000802d009a001c04d809d004e15242268303099e0ecc1de821b09b6337c66d8ce119ae35b4017824b00ba019a003c00317360004016867d05720014001802d0cfa001c015c163001b00842264007a1a6003421c8001009a33b466d8cd72066120405d824b089a0ef466f8417216a1a2c0038222801b2e6c000802d009a0e6c2268021077a19ec66f8cdb19c2335c66c802f082e02ec12580670d361d5c361843b2015000e09a80031876150433e802d02c6038410d8261026a000c61d85410cfa00b40b180e10436) (ReplayFast.packedGroup 6 0x1d5c38286470cf219f40038d031a7e36646be837b0ee6106c1d18a6d0802172c4484007824633cc69b80071a81048e1bd80099f5e00240aa40dd85860e4c69f827d1a75027616784790f2500be2b1867d00a634dc6be8d7919f60dec2aa8798801f0004631837b005d002e007800b050a3372007c00b013a356c007813101ba0eac0ce80010446319a06ec00118ce033402a8d451a3e19f40c88d61075603740918d3305aa0a3c00a81d502dd048e23d8d1f0002319c03b81d1027204fc05a8123191104fe124847b057a014403b86470ca2027c1238fb90d5e0a4414a874919121b1c7f18fbf0cf20cdc1ab8361136104e668f8249057a01440008c670c3a18442cd8945016a04e206ec2491ac206440008c67019a0af402880771aba05ac35686af0eb21d2435f86c7027e330406e834302a208840b2896b038104fe066813e836300f47ab400f813a002c6ad800f026335946a2864d0cfe18e42d98d630c421ee2007cd4519ee02fc0c383af1a3e0af40288077074e09241238d61001e06c404f84791ab204c40e8896b06b104c605f80511f0604c20d8c0bf057a1aac3ab86d905d618740d8861705aa34ca007cd4519ee02fc00786ab0eae1b6412582ea848f01dc33e847b1f76299457d829104f63d4469941318a8e44448008131198106c635787490d8e1aac3ab86c1017e061c0008c670c3a091c30b80ab0a8e152c83f82b90361092e3128d62848f0af4028861d05ca18442cd900a8447033402a90170381036e33e837b01b506ae33e8d3b19220dec14a83a1120506965278607206d036633e80d9205242720a7c67d14c905160a28037018a053a0cbc683160106360b4881a830b18946ce416f84de01ba0b5c0c308ea027a0a9c5c50eb9053e0008f7118d9051669c8d4b0cfe19f43004123806e3de2057c37b02a502760058284805b11c4824402788aa29f2007c471013e030c0608cf48017000433e80270156028c0c2800b19ba338c62d8cd700f60144163800f19f233b442a82a305160a3c23e8cd518fa0a4400a8033013a00b405b80b319ca3de4669409d8002316c227845519ca3d7417e84a4801f335c163805119c601ec0c280ab0cfa242430d8ceb19ca166c238800f10aa0a8c1478cd518fa072c1238144801f338c4848ce508e202ac30d859b19d6335c0008c5b030a028c053800f016e3f1c63e400f858e014412789ce8017009c05580010c9a19f4007800b18ce027409180af1a65051605b89448247002c04e8d651ab61794091412d9aba356c33f8c8908d605fc22a81691065048e6b28d1f0c9a16cc6b1859f18090276005800118ce009c05180ab014e19f430b809d05160a3c17e8117802a01ba04ec02b0016009c055861b0b36358c4848d5d1a3e356c0008c670146029c04e8fc719110276238896b00a201dc0c280b7049e251202ecfab1aad002e007802701560004328864d0cfa002c02e8c6d1a4a02741aa8cc7068e045c69c80af851e008c05741179b16193433e837b13ca277c30385b313b90276005805d1b16009c0cd81a3148e33f46c38683013a0dec69c82a3191e05fc0b490a1075a0d2204ec67d2142279202ec67d004e02ac02e828f0046002c00780a70c9a16cc20540618cfe18dc6c88c971b3a11545ca405d804e01840ce8651028a0d5400580a3014e01747e3809c81b7179484e409d8ca20d5433e817f013a0dec06d85e512a60eb453540db8cfa34bc6838c9719a20d1c0b487f0813b346c6428cbd19e60d1c0b487fa80c319440a283550016003c1fc80270156193433e8061051e008c04e80af8b663d6204ec00118c2316463b8c73068e02ba030c06106f6088c16040619a86346c65e83470245002e0078077004e02ac32889090c2e18740308d251b120144163809d06aa331c1a380db0cfa34e4005828b048e0c0417e887b10f9036e1a382c4813b360c1fc8185014e066c0d18cfd0136361c68b809f0d561d5c3828885084e10c46b48d85077613742044061804e02ac30b86510cfa05141aa806105160c0413f40618ca205141aa80270156186c2cd8617121201dc0c280a3014e0004015809d033a018406d837b022e32ec6308d2719e2013c06e803708e2030404f86ad0eb21afc0a78165025a0bf40374117867e0b0206dc19d00ee061405180a70002318c69d8cf31a3632f401b8471018201441a382d902dd018633f867d08d605fc06d837b0582045c1a38d2719e2018464141178cfa32dc664806118f5036e69d8cf31a36321465e845502d20d1c3fa409d8ca205141aa8909004e069404e827f017702ac30b890903660c04096409d8cfe045c235809d06f60d04160409d9a76346c6428455068e2832030c16908aa202a017c563000219f46398c6f18ba1554549400f80ee009c0c2900f201a1a54164802f1ab6347c6b28d5912d60ee42d180611982037404e85e51a66441442a8d0f0066003c34687590d5a1bd404f900701661a4204ec061198219441aa8d1f201a35946ac85a30c9a16e482040619a3e40346b28d590b4619342dc819b19ee01842f28d33220a0a8c0b4817f108500be013900d0c9a16e405586510cfa00bc6928d8b206a036c8068d8b206a19342dc81a302d6361a017c027201a0b2432685b90d2a403c03b81850156194433e814506aa00bc0ce8197013a09e442a82a30516)) (q (ReplayFast.packedGroup 6 0x3ddc80a8f9e815f19441a7827e813b00241d54027801e0dec00480010cfa31941d583a114c9003e0058c3b0012001c000867f18c634c4007826707560ac41d081352072244a007c0070002002c61d8c63019a01647e7800b18760024698800707420eac69c867f190a003c6a181971a7e3d6c31d8d3b08d6188c22a8ada801f002400580591876001c1d5800118c6194416b800f002a405411b8f77069d003e0008c3b18c603347f740098016001c0078009004e017613480d300b201ca013c37b000219f4636877b18ed002600380d3001630ec02c800118c609a47e7800b187632140008c631a72001c32386510cfe01746858335001200e480a803d194634d4236816d065e115c3f4400f800e002c000800f00e231b2007c00b000e003c013807184d2034c16780590ca2002400a81ed069e066c056405d84d200ce02c8ff4804f0dec856890900ba0004323865118d6009c1dc807104ca19e419a8033013719f45328a9b06d625a2038d0ad000231ac4848c6f18ea106c02982c301a60b3c61d8fe500660c344b2829118be073c7d786cf00c31d2437b90c9080100ce06980bb21fd009e000890918de19fc33e8c5508d6009a007c9090016001c61d80010cfe318c69d800f007200ec01b90151f5a00f46518d0b08d6321469a845502da35042bf8830801f000461d8c63001309a40698fee800f002c61d8fe500b2000433f80070012319c6ad8d451a66003c6b285e500660344030806f007200ec01b9015056240e482987e480c3359461d8d331a8a0004633867f04ce18e46b18d0f05621884149894e806700246ad800b187634cc7f28007001e35942f28cf71a8a0ebc33f863b1aba188c1d38b18801f351467b80bf030e00046338c3b04b60b5c85680051ab2014c1dc809f0d5e1d2437b86b50c2e186c30e859b1ac6100420a8d57007a3d7412082670449002600383af001630ec000800918da051467e40098016001c1d78009001e00cc030837b0136034402c806c80d7074c10a406181a2063c1d78c3b04b63f9402c867f1a62350c679847d017e0e94030803700de090413386391a8218843ce822480c333cc0bf818d190900ce007800b000e0ebc0048c3b00b201ac1bd809b00c23ea4019406188e211f46c84033801630ec00383af001e01ac1bd867d0f2a19fc0058c3b000e0ebc004807104ce0ac432386790482003c035837b031e096c7f28061006608c406c80db030a06aa030c64d0c8e19fc2c9846b00c200cc2f28aac80e3002c00383af001230ec007806b06f6026c02c807080d719fc31d8d311a8633cc69d83a50c462bf2007c00b000e0ebc004818f1876096c7f2805905ae42b400780d10c2e1874035837b01363d52019c033013a33d405a8c7e813b02fc0598c868067027c35587570d42027467a8d0d190e05a401982970101027681c8fb8813719f401c8037202a414c406406b9a6233cc86a8d371a8202fc029809f0d561d5c36c8fe9048209547f98d0a801f002c00386b4801330ec000867d18c631940578c5c800f002c02c80010c9a0b3c0038009001e319c134809b001e356c0058c3b1a6600246b285e50002319c067826919ee01647e7812c801f0024003800b059e0164000864d001e31b4134806b013703742d88239002a3d72035c00f000231b4005800900d5003e00580070012003c13482cf00b2026c06e80cf04d20b3c04e40dd819e19fc0378017006e00f4871840908da150c251409d80b219342d881170471026e0058009001e01ae33f8637019e09a416783ad0629003e61d80010cfa31dc7e08c628013002c16780590002242485686170c3618742cd800918ce356c0028d5d010635646b18269019e014c1dc841b08021bcc3ab8705001e1252004c00b059e001c30d859b0c2e1874856890918763f940c780091a72360c04d8d771b120b0c02984730836027c35586af0eae1d2438286f7092e432c2014009831e002c16780070c36166c30b861d215a242461d8fe5005e09a4067805d075a0c34148809d05860374004806b19fe33ec68280b70772106c63f840112ca1bd46778759039e1b347d7406b9212033c13480591f9e01aa004c37b05860a4402e818f013e1ab43ac86bf0d9a002206ed0ad009e014c66281a321fd027602e8c3b00b233cc69d8d411a6e030420d80530772100437987570e0a12542288fab1a6901ae06080b31921017623c84711af100be0008c6300c631bc6358c75058611c402983b90836404a003c00b18763f9402c80010322001c6338d5b1a6633dc6b08269019e11ec0178d65071e17943d982e91ab23fec38087590d5a027c0598fcf191100be6b0847b0002319c067826919ee30ec02c8909215a35740418d5904fa014c1dc809f0d5a1d64380843f001f114402e4007801630ec33e800719fa361c69c837b001e362c34183ad074629ba007c00118da033c1348d8719fa016433e89090ac6360c2aa806b007200dc80a9053101d001e0058c3b000e0eb40078d031a7e0dec1d1814e801f003c1bd90d9029e0e8c683400f9a8633cc34183a31601001e0c8800b059e30ec7f286470cfa242400780cf215a00bc04e80dd04d20eb418683150522187433c8123000e0304679837b153629941ba8894824719f467f8d3b06f60e8c5324007813e1abc3a486f70d5a1d6436686bf0d56) (q (ReplayFast.packedGroup 6 0xd260098210868f1124821844c868b198432e82168677001473a43398bee11b219bc213042a0c8c09843358b561962197cfe302f600fc15582a71f360b2a18ac3c7078a1962186c0cf04950c0e13083f085e312b409c42eb863e2e5a0d1c1a302390ba606984a505b318d434042d585521a02165c109021e038c5cb42c9819e3dc2162c3b5048d0b0e2f78680858309841fa42bf87763dea15ec3bb07e10ae601183f2855b3df410a42a38cb61a02148c3bb00150a167be821885071a74033427f803e03a4098821884fb0eec1fa426187820efc32c425b80820ab4232809484ab0354251403b80763dc2125c0391ee108862198f8080cf0134033405180a20882042c0750109091e02983fe80f701ec21f423f8ea21c9a11ec7510e3908ee3ad86d284731d5c37f42378dde1b82113c6ef0dad089638b870c84471d0c399421b8e861ca20f6c7430e3d07463af872c83971d7c39241ad8dda1caa0d5c7110a65069602c81ec832f19742c941938cc20ce20c8c059046d063e02c823e831b016411d418b80b208e20c4c0590479061e33e8384830b197c263416f80b6102a08ec057023901ce02a80728243015c090411f80ae047a0b5c65d0b21055632e859882a319742ca414f8cba165a0a2c65f099904fe32f84c88273197c26241358cbe132a098c661066d04b6330833a824f19f41c1412580b61032091c439000500060009050822f19847bf40dd87863dea06dc03d1ee5036602c8ac0819b000463b40c1800231ca05fc00118e102ee0008c6e816b000463640b3800231aa057c00118d1027e0008c64813b0004631409b80023172041c00118ad02060008c5480e3000462d406f8002319a036c00118e9018e2f9868080c3066c02ec0571f9500ce231868080630cfc003402f93c21b32016c03b1ee500ae00c80210815009e0ce85590385002e02d840e801306742a44007858e01440c790cf1f7e1b1c3a486e8800b0cfc1a08e668007001400183ab0ca2001c10d834f04fe356a002c007029a194410d834f035a000433e80050332058c00c802718ce03340058c3b1a6617940048d648017001c00281991fb2009c6448fcd02ea329c018814d0e06013c0018d450cfa058c00f816500f6194410d834f0c9a19fc68f83430492002c699828f05aa359431c85b31ac618840d28a5a80170af405a8fbf052a223a004c2d70159001603d8007029a194410d834f035a000c1d5800900160904013870319ee351402781890056347c61d826704b634cc68785e5052635940028ff080570e9c0a68703068627b2013c0070006194410d834f0505002e00380030012001c01380550016028c037400b800e009c02a867d1f9a058c0708fa10305002610d80010ca2319c632800b075e31740048c3b06aa0492005c07b03323f340ba81651fb2086c0008c6518b2415462a8c57057e013c0c980310016020435187590d5a00b404f8c6f08f63d6c639400b80020a4414a908f18c5002610d800118ca316462e83a50012049c62b40098002318c632867f20ee315415982951225000e003821b029a0004001802b048223f41348c6718b2002c0cc8fcd02ea0022015c00300b2001c10d86510cfa00ac0cc8163003e14ea015c00300b2001c000802b18ce033c013806e8057000c61d8059000e086c0a686510cfe0eb41a78c9f035a1d940f682b500160054064806e8017000c61d800118da318c00585e518ed002e0008c5d031601ec1678c3b215a2424864802e8007001c001821b033219f40b18fcd02ea002c009801901a601b2005c00118b200260958c568007001c10d800b029a19441aa81ad000200243818c671ab6347c67b818900f600cc120826b1a1e358c1a181cd005609e484782cd220a0bf405980030592359484a859f128900ae03d8d1f005634cc7df85e50d96359438a89090d6635740418608806700040198c668013001c10d865106aa002406780271ee100ce01380cf1fad009e01c867d1231003e01d8f6a8017013c0288cba801305340d6821b000219f46308c6d18ba3164163818b068e002463b85e518c60b34147801f0cf6068451e868318e5002603d8051000219f4168890918de018c238809f0d5e1d243638009044e072c0e8828f18c5002616890c8800f000432386510cfe002c61d800719c6316c66c8cf905ae42b467084790012336c007802704ce19e41d5803319a9009e66d800118b6337402c8651075602ec1d08cb5069e0d0411b887d03a6094c66a400f99b642b4670805319ba30ec66c82c30002316c7f28cd3031602fc1d2800f0482099c8408fba801f33746698cdb074a0ebc0008c5b20e2336c61d8cd90cfe3354158829310b209546754009800e338c0058c3b19f242b467083b908f20b5c66e8cd90586000462d8fe512123394675841b001201c4669400980a6062c060809f00c21aba003c00b1876000432386510cfe001c0048c671a66003c6a2802704ce19e41d58d0f00670ac419a829311da24e41b58912804f00240058007001e351461d8d331ab6000463380590ca219fc1d580bb069e009c6b285e50066343c158829304a62172019c0010066319a013c00118ce033402c82d7022e08da007c00100ba319a004c00b0c8e0024007809d004e099c33c83ab0ca2191c19a837b01350276003800b00b2009c04e80af0177) (ReplayFast.packedGroup 6 0x12bc22648958bc2172446d48919e8a04e40c283bd01f60092447c5a306b2201a442c369163521ee29b8bde90ef173c2e88b64873b0fa41ce47318e6208f4304485d86ba27b242cc369164521561ad8a3a90870be415b483389660092409c1d10e75203e337838d0d0d202e1b0895e9013090c2d348078b86184a3f8c65309c51fa62ed86768fcb18142e18fa68fb70d3c0cf80e702b91f3e06a84a68f9b173c31447c9840205523e3c73d0c4d1ee617c8201056d1d960f387648f6b2f4c3028bca8f6717fc3038b5c8f6317fc3038c228f5b17fc3038bcc8e5712d432c42218e5608823cec04907e91e6e7ea83aa8f330f5c77f47978bfa2f423cac5eb0cee199c4d247338e662d8a3c9c4eb1edd1dee2ff8fa68ee7088c3b1868689b7181426d476585b60ada39bc5d10c15140618083aa89ff393c1d08e5089db13fc28084ed167d0a0e05e828284ff037c13f410f8b76043a125c0d104951bae242873684d30b3c13446cd88461b32374c6e90dd519ee1bb867a8c1b197c30644cd8b7a13323afc19b023d1d762dd8462892f0b5c24b41618cfa0584010875b889a000a169c2d31e9d0a760f7829c8eb30c9c1a6475785b60eaa3a8c1d303191d3e32a85b48e93195c1a847478642061a3a2c2651ed91d0e3578dbf025636ba338c6710cce19b462541418282369a393c5d10e4d1ce62e885c50bb630d239bc41d0e091cd639990b116c11cce30285ff16b51cb62b785b08b8f171c2e185dd115d171e45a85c716bd1cae3678f848dcf0ddc1b8896c84431b3c70a82211c351b3e37386ce8e531c9c5ac85dd11591c9e2ef85db11bd1c961ed83d7114d1c7e2dd85d10b9e2d7a265cb5909962d4a163c589039b16643144051839a0b1c028471d83aa085238bc65904c21c562bb80248e27198c7a4868483b7076c7c6471183a6063a087c56908c61814087470f9b5e04cc725470d89e613dc384c4fd177d1c1e00b8f7a8def015c37b8417083a3a12382c705085210bc79647059e3210d478e470382d61c0632981348dff149437ec5230df712b409a46f99b96373c2088dcc8def015c02a8db90deb10446de46cd88361b32379c4ab0c4d1bc613d8aee8ddf195c27446ed883e10ac6ff46eb8dd63c6c21b8f1c8dd710b42178f2e8dd3105c21184211e491b9e210841d08463cda361c0a108be1b0c25246e19c1a104c70346d980320044330865f0219007602a801d089a1b5e09180b488af383c22b8da48da7007400883f50be60fc2367c6cf086610d479746cf9e5610dc79646cd882a380a365c56f032d1b2632984e68d8f15a42c0440f895a103a362c5f7011e11ba361c01d002217bc2f683f28d8307bc2c4469b8d361e12359c05700aa1aca35fc05700aa0cfc1a18db68d37123c3c642478d363f4c12342178b36085a35dc05b00ae12b427346b9826e36ca359c6af0d6604ec35bc12f1b4d1ace02b86af00aa1ac66d9812b1b511abe0a1813d0266390a356c5f5041610fe21f8b968d5717cc1ff46a780b2015c18f83508d4b015c02a86a51b7a04bc6e746a5828604cc72d46a38ade16d2350c05900ae0d4a134c2691fae00540c8469d851e1a5619381868507124c14187068d2700f43a0469183ba0642347c4b30d1b0f2c32c468b81c6005419181068cf70dcc1b488768cf319847a54623837e188a323c17f1596060a319c34708d5189608f83548c47126c2b1461f8cfa1a02309c6650ced183625686588c170f5c304c56b0b0118061ea85d50b0117ae33186768b570c9407e81928b4717f42b685e6856717dc04782b28b431c6c2cfc73d07560b6c314459b8bea1a022ccc23d0e7d165e0fe82ae8b2b39fc19f8e6c8b27164c71384511c45164e22a84571d09164628c8f6e8a2f145c7b7457f872211f22adc655172d155e0f686de8aab144c20145518ad6160a2a7c56b0a8309ec2f4417184f60e042f482230dcd059e0b881671ca205b4717417182e23a6229fc00f076105c672681711c55059e0b381691c4114f616981db031514ee069826503a60b3c10a83110a6717b434044e1859e074c132818a83c7231c45c83d5115107860f081e30cb1136e335868689b3034c0ce80ac850f0b3415081d5050d134601082e71e8a042212ec25d1bde0934763425d84be092412e8de6899b17542e78b5c8997170c2e485bd16ad13262898357895a0d5a263c56b0b0d131631484ab8d2e1d4a24bc5af031d03b60768162892b012401242e78aea1962017c2bb05ce00bc68044838bd2120613c812688ff0aac18bc0c901290c3e18b80a5061d11f613d85ff1dc511ee193812688f3023c0c14477868239a2231c5690b05043e2d381cb0e31042e0878013021511862ff868688bb0f0c0b74447847a1cc2222c1e7172d0fde2f6863e87df0fbc00b83f688871cd41138f42887f19540a7443d8416064a21dc3210261103e1f38134881b09bc16b861a881712b409f4409840a04b2202c653032e05ac02483bf07e1100e256818488030f9c0a743ff8cc21a021fec5ff0bd50f760de83ac876f15cc01243b583fa0baa031c65d00c50e961e78580873b040409a439b8ae615c401241bb8ac606d60dd81b501590e560818192872713f433b438f86020eba1c2c321024d0e0e0ea828886eb040c09643598e1e1cc219dc2f90755001619d800506863b2a1abc1030309)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290c1ae89a8948730dc521496386ce0dc44b14a438f521cec64948878a4e2b9a441c7a91f2a1cec60047a991060dc43d48321064e3174441c8830f520c9c7ca885491071ea41908f9513611ea644388831f2a1ea44838a449483196438ac5750e291896093818703b6055c312488786e21ea2115c577045616d23d4c8830f52221a462ca9d00491ea661b8cad11061ea448383671481221e62d8cac8f531ea444189a68f5332b4658888302b219f44438a43172e079c1bc88c5158a154438c81d117221ea2562ca430b7a1ea628486610f522ee46508ca494872cf46318ba8918b14244624887995a32c43318883158a241c5cb813103ce061c61881750bae173c44387a106ce290a443c367110d2b166568cb10cc6220c5cb81e7186217541bb8ac4996332b44418cb1186e316e4838c5a996b0f8409a4cb191062692656c8831f2a32b44dc4caf80920fcc36dc0230429135636d84d4995b30dc5e0487986f221e24ecc2790e5e325a426c3771099220e44183711959220e483888318ba32b24c2c9d90bd61d3438d860b1309315e5e68c56995b3e5444189b106b6241c51d4ca9956626c2441cc370a4e220a652c1f304060092441cbc1120e220c1b38a22910732a45e08c6f1106143c3318ca49107241c2e785d71106061c09881750f422892441c367110532ae0c38175026132a65e0837715c5329e1b389ea994b11146184c9f86d626ca5e0cbc1193d328e2f7846e994312cc1734c9f9f2a2ed242ecc1d0a4e2f1a405c85d06d6202a42ec85d12e532361af8b1a8e631cc464b4c318cee3d342a84bc19f2a273a56ac37713d507362e982e5039a15424d2c9a517811d8e2b587610ec61c6c11d872f0d2e131c14f85e7191a18aa518ca31071a2ff23d8c7b115aa30c264ec52717ad326e1b4899a858f17441634c8d80fa0f3c21c8c8c9933241c4fe4be58a6e2f92645cc7b19163d0a495c52712551dce3b98c978ad617a264ac36915f1324e2938bae9923149c5974c8f8a4e2662646c48508d1087e10f8ed297ff2ffc49b8c0d0b1208f436a4c8b83ce045a644c26107e5321e2fc8680990b151c2724c8385ae1a42640c16b0092084263fc50d166d31f62598f52944b0d9c5124c7b84f20e1263cc20502a131de259865898eb10e41e7846698e72ecc170892a98e3319c021818098df149c5db4b9385c218a25c7cbc10a5a2e4a5c1c52d171d2b562fe8c268e772e0c56a89bc89071cf439d872f1e8e1a14320848287fb1cf4397848107f931b62ff866f0d0912ae5be84ab100d31ae3a9821b0b4d31a62b7815096df17b436549bd937a2dba633c17d0302031c04a4c65802a008c1f84bad807a09c25b7cbad0a522dba5d5c65d0ade19624ffcb250a522cc2283c57303ea053a281c5030a0e2d42386c06109c91c2650f850513fd13be373898f06d22b3a276c4ef09da143c3868baa89df1c2459e84ee8e131c245d44c6389f22cc259ec4f10a0a2cf2277cb5109de2faa630c511130d317e07d813498bb0d9c4af4c5b86ce258262cc56d0bfa17a262bc96706be25fa62ac5b50b623126117861697072e0c622c321186f040c0984c23984626ca5c1cad517062f4a611c537133d2fc624586f29343143c27e89a097a72f4c4d34bdf97be176c2ee886697bf21d42f0898c97a714a44c9415982b2061a546c69502b22a325e8c4fd0a222cf2546c695151a055c08f4bcd86d20dc41ad89f6979705f40c080c7038d11b6226846c973f0b341444a8d864e0d5654683548a671974299479186ba1e425cac35b0f1d29161ad8a44972315b43038482971705d40c343af83720eba5c4c2310ade16ca5c1c37115aa3e545564b7d8c0a170c3134b7184662d867bd85b4870f02ac1c346d58daa12047a1471796b61c5a56ac65d15a92d6e2938bb08e2f28d45dd432d8cfa0094196871695972b2c5fb4b55877a112a560c4ad15812c6658c85cf0bb62d5258ccc370baa2d8a577c6630cd2295a56ac5f30c3d2b2e2948b82908b14ac4224a658cfa2992560c51509c52aee167863895670da457f4aad97f614a45c34aab94762bfc1c68c16953b15dc32c4a99807e2a5e0648090952b2fec548c52b109125e61bb8978951b076c0934a81934e14ac3f54a7f97fa14a45c44a759e9a19da532c3270c19296e2f7861e883f10c4215841f1e312566583852b104521462f6856f02d5213e1bb8976909b0d9c4ac4835909a20d4294884e909b14c42958b9090632134294852b1061205640a8ad50a62207240ac5290a562052426cb8b0a62213241bc837172614c442848378a5214ac41b482f8bda20ba41ccbad0a5620e2529c2fd056d29362f782a2948f17c430f483f8a5e20fa51ac52717ed20fe293883e93c30ddc4c049d98baa26124e7c52717f527162968b86937b14b42938b7c934b149c5fe496d818e0242134c0cf04d125ae296883487d7149c3fe43b782aa065c1f583b692d30c1c1d54953845a0d4a4a7c527109d25162938c2a920f241c23d49358932158a48cc4990abd18de24c863692130c2417a80ac920f076c3ac460b8baa182a41dc04101311a361e4868c905f0f2c1de816a905b20bc483882d0a5220ea483c52b0a622dc2417c52d0a4e14bc4174905907a14c45bb48fd85fa23be10082b091d316047a685ea91cb0f2c2bc48a981ae0eba22dc45b0272) (ReplayFast.packedGroup 6 0x29f21fec7c70c790a661fe8b8e852f0a6476d8e37052e3afa14ccac505260a6471a4ac59c620a5475e48f1871a0e2c4784ac387160dfa166c2cd05152a360cf811e94df0d9c4f34a5b81563f7a417c65d0bda1a04001882f089929360ea828c83af19540eb8c8092cf0d8c1b689668e1f1c3c09e812b1b7d29160cf80e702390d2600f834894870ef4012487986e221e24fcc44b0ae20ef40a749f78bda156a4f1c16f09cd278608189d9826a275632b8130930719744c1865d0e5631f2338c0a30a9118ae338862a939b1eac29387ba90cb0dc41bc886490b321644ab49a5957a0e2452e4985863e0d324c1c31f0cb1260605f83fe92ff105470549638bda19743408449000525462f6865d1277194434048ab8a4e22aa42acf53101621523bbc7b70cb1097e12f8776926f0e2c4ea48ff91fe2baa0e8c1d10bd1248e1dd880a922729bc13d8b1c91ff149c583488d8a1e2f42442cc6f1349220e075865890b3314413d8abc90ab03e4098455b8ab6065a407c0f90049202e191832500491cde1f287368f6f0ca43db47c7814a186a3dbc32b0049134e6e184d31c191e4e16b818a8f2314242878b308e6f040c39b477794da0e444fb47638a6e2f9a281c50318fe2efa3b0c6d70d011cde2d5819306460092390cab50c0e2aba1fec5270a522de20bcc3fd02f11c2e25a832b0cb11b567a2802501f60612360c08f08d5179e36a86c10bcd1b56591837113011b061b589e08d770e841d18ea48d0b011c1f8810d063e0982312c6250cf60db4451466f8cde0d7c1b9888c8cdf27dc1b188a28c67298c1c889ea89f30ddc4fc425f871a0e2c4f1425d84ba098c12f824f1bbd038e07180e50cb113c6195834c888b0e2c26d44438f221dda0bcc17915d50ff6284844482ef0ff4483817682f313cc57a4177810e13ac39d81790bde126452d85650c96061c0bb863282f305e42218c451015110e2218179010e14241b885111305110e2218179010e1424488835f11e9110e0bc8087088614242888b328887142419085110885111655f84f915c10896112850509e22cea112cba709f22cba0bcc1790d76315a0bcc087188a19bc1128bb5088a254448d895712aa23fc0bc8922888b021c33782250d0a0c84043866f044a1112337c4eb0cde1cec19081870ac2055c2a44443957e2cd44fd844316711aee3c980868d0b323452a466f864232aa336c383070913165da84f317cd0cb67428db9083a3a02043c3fd010d056627381a309c5021e0438371010e1314483884c810f19b4043865f0e7619f4337832702b21a142aa84ad0c1a040409c86bb04c20cb42bc81e1024d1a1e44289cc8d0b2a34337c4c518ae3dbc336c4c5010e1cec28c8ca88c5719ac5f746258cf625fa2f3c85913a514e62b585e689ab09d401d826e898b311404344bd8b7e311a254c5d50bae173c4594481973e049a1edc6631861021e1fe83db064e0c84405808687b7021c1ed837715f50f6e2548087090212f41ed8c9f06d62612254c913010e120425e83db12e62c040f78663095230c21edc3770cc2296c2b58b0115a60f6c25488e8897b021c1bb8907194d12a62ea8ac28903021c1bb8480890732945cb448196022bec57e85ff0b9e17ac3a689d9024d0d562ff84c50bd507ae1ed8962810f021c7ca83fd064e0c8462b41798bfe1cdc818880e810f021c0bc8225138905e60438225181e12040bc873b176a0d5424c8c1703d62d1c609847b07ae17fc2e882790e610d5639d81bd02b23f0c2b2909706aa21544d84481981e05e43308a5b120e1cec5da81eb982e304c51d85ff03d612145a387370ba20b1e38d87c683d73f0c29a8c6d168e1d8438d873682f3303c5da873b0cfa05e424c85ef07fe113c03e8939136207bc5a383d7098e1c8c113829f05b618fa0bcc939176a05e457f8bb5182e26c460981ef05c217fc5a383d7058d05e649c8179090a2bfc60b8c13168e0b842ff87370b3218aa0bccaff0cc2056433e87b7182e304c2ff81eb11a604c45cb8187194a05e4347826108d1111657f8c17155628ec609866f0889110e337838d08890e1e1b4899c844b145c39d41eb83d60732043c08707fa241c441852d141a0d7c56940878e76089404381bd088612642b1854902ae0e1a221cc0f010e305c60985ff176a2f9c254873b037a241c51d8115088614d42908560888719b426a8684810f303c39d8443089e17bc24c80870f6e061c0ab8f748887305c57f8939182617fc24089b103de049c13c8443192d12065f3866d12722bfc0ac84450c4a2aaa222c5ff05c21a1c2228762889f17bc24c8632844b08941fec3dd0e75089633e8a4d044a2f8c49b8afb176230342548b4307ae17441fe80f1097a1c2c0f685890d82079c5cb89ac87fb24dc5ff81e703de064c4d64225844a1cec1fe844f120e19f45268afd06be28e2227c5ff089e0f5c2e884810e61113e561835f19310ff633e8a4d089e152c0b281ab174e2b8c5d9823918e617fc59785d10c521cf424183fd0e3614e430483d100f5089633e8a4d17d2304449d8bb7160230542548b4907ae1cdc390823d044a12f407886d503de04c44d949c5938a2ed2441c88315c5258e1eb8b2c91070d7c50e47a986e226d239dc7a911061cec5f9488394860c9c19088830f521cec4b14a438f521cec52189071465290e44187a90e76)) (q (ReplayFast.packedGroup 6 0x294e2f881ff14a52de625684af16f134160a886550325340e1f48134835f06bc1754d01863e2e5c1a782090232009267fc575080e16c246ac66311aa33f61b889b291ab198c3348a3d0cca302c18f83792122235267dc5f7056d33e6330831f05d63e5c1d583ad069a011429d4c158042005c0834bf997f2392409e8dbc97f304ac0998dac97c32f8429b8bf497cb2fe45f28c14934b0c9c4d24cf799ee397c0998dd299ef050c0978dc08b3719742cd45a987f616a2658c0ab03152aa64ee84291c151ae62dd856919610e0602c8aa8853b035c2534147828e1ae20b6c31b03de0e0413d829d02da0cc267ac4ad0189336619280f908792f462fe85c50c4d2efe2fa814e86fb09ec1be4add879e2f42558c523030916262ea8588939f08240828192907b20f42978bbe8e3f00947a28cb48e1f273c5da46c18bee1b020e8c5fd0ada0742266c5f504021b2a0a0c70f026e05240a044cb8996133438f8b689553074c24a4a519e961292033c41d00cd0a862d6865881cf0cac073818683ab07541508288858b104416249f183c20a3a441c0a3094d03a60748882892b098424a40bd9f2a148a033c0bd00cd02e605c84e893bb2774702841d1e41277620884171c25140e28187918a221e424edcb971f2e265e022810892df25bc1b8836915b925be4b78377132d24362f882fd19b1240e4f88ab107122942479ca4b161e0e2455448f191e227bc1c88a6691e30e341c589da90cb27c41c6838b13b9135e26b86588e231c44479890307222472388c8f112020e2448641898e22062235cc6b91ba204cc72e46b982921ae212fc25f10c933ce1b08a4a8e231c4413b4cf18f6e0d3a677c11b09c933b60a181331cb133ae08d834e98c7318c2d78023001524de01e8fd684b30ef41fa425784ae3aec1318dd884af095c12c8de68d630e3449b46af94522a2c1c48aec82771abc09d86b099d310742088e0699cf109c7954ce5860e09da3dcc6170e591b462fa87b88d3f19cc31240c3818600ba2f1c00307fd0a6e32a85b083a30a6c13d81d10da106b61188274816300a42f180b1035a1a7a382c4230e09338e716816d1d2d33866ee85e51bd1337e32a834c99bb04bc6e643b78be60eda66dc5f302d51c061f3870108012b962ea8667129d205e572852b102d253e53a8608907b253c41e4bfd952614ac406484b909614ac5fe4af7903614ac57b4bf78192024a0fcc57303f21002422c84517ed303632e8c0c99b307f41584cd7a0fe060a5dfc52b177d335621c85388b0b3d342c24cd39e9a1d72668c18f04d903de41e80f70fdd333e17a822d04e90e0618d827b07010bee17d82b6999b0c7c84842b9802a0ae25c7c03f01312c462fa820b0d9529a610089178bea065a062c3e70271014e5c78024809f245c588827b14d10136026804f00a636ea01bc0370189332e3ad83bd00053326305850514e9331e2aa8513198b011c09c437d87220c741be45e98bfe17a2661c5f302a9330624c8466962f08ac65c802493e32c5c534839113e129ce13d8a72816302c40334cbf846209ba46dc3d50b0116362c68cbf198223742e188da998316f42e788e0997f172c2eb85dd186516362c688b511be1744473458d8b1a2da435bc5d9187916362ef85c6828f04bc0a181471b7d01c60b080708433107472341a7802632fa041c0830d0104ee09d81a70d5e1ada03cc049004a0f9410c407780f201dc71441cf8b1a0862017c1cf052600ba65fc02107e531f676185e51d9d2f2e1a18c7c82fb2f2c0cd817c951b039c5464819842601ac0d7c31f008a04c20d4c1af0352206265ed07f04d932ee2f882b08f37037c09043858f360e1210cc049043132e62ba84070b6932de0818f9685cf198417345a18c0a1682658c6270b321602656c23106a516862d0846299573d1409c47578eae0d5231cc20505d510361838b6f081a18e2653c4db20621d7264fc0d904dd11d606184751f750dfe371837e99330124521415b8332056a0eec1dd031932366468c990d421dc264ccc8d06ce3e543ba4c8d8d420dc41ad8f950f1d320624786a498ff0d4c3b84c7d86823b22639c4171e451eee5ca87748f0b3e543dd805900ae0d9c1a9878498df17c4180863898db17d4380814e98c716bc3c9410f8cd6043a41fc08f067120e641f88388f9317d43e444018be61002597c5f5165d317606f875e98b72e6c00144d180461342028c33f00a1315e17e81fd04ed30de17f82ef015930362fa861e97ff011c7c381088727199c1c94bfb83fa2e5a5f7c8010a5e288a5f4c04707e12f8e192813097a3079c2c44bcd86ee27ca5dcc1fd022d2ece15b82b505de0a3a434c37106f221a25d8c0a50c2d2ea6055861692ff1ba4702897f1c352e9e1188b9f82320d424bcc37112f12e4625a89e38232278a5c7c7b70e55183e17a860f0c792de61188b60818b031404a4b438ae20f940b54b3d9ee6060a35dc1bd0f410e9e35d8ef3074e3aaa426cc57179a2132598c655069d18ae331862a965306f40c149ff93fe149c2968b288e6f0fb439b4b2f8ae607e40cb4b018c1e0a3a57ec19902c52b9e023810c934b0cac0b147638ec62fea432c9a5164519ee25983cc848b3b0470d82451dad1896312867b10c92156107885490fb0de41b3887c85cf0c7c173429b84f60a6a570c3e5095e04d2562ca930a52) (ReplayFast.packedGroup 6 0x1df43f484850eaa1a640a5448580b6015c2ed87e90ea61a5c3168485083a1bdc2618e8a8d7f00640088109003a016c02c80570f5e1e3c08a87a5191a13ec1ff86bf0ed60cfc73486c31cc91dae35f805717961b0c73c46bf80b2015c02a86bf1b69006e00d876d00b2015c1b383530ed5156e10585f50ab51ef61028779060e1f0c3df87bd0f8716f42e787c28f7f1de418382050f7d0e4e1b383930f0534de00e86aa8def016c02b80550dee0cb469b8e889a870d9c639878718621e2a6a0c3ab0ef1237646e81309a7f1e1400e805700aa2fe424784890fa234543d34c8d814e028402b8055191a040c0e1879e9a771a6c35246a18d42085e1b3877c8037016402a825d0482007405480a100b20154008801b042e0ffc69d8256842f090402c8055042e095a697c1031a5e0e5269ec10311ba0e5269dc2a91a760c42377c05b00ae1bba10bc0110036085c10843458bde0ffa10bc01d0022006c1a282169a7714cc10a4d3984f61cc269ac3670f191b0e02b8417083a04f469a84c30d86392269bc4291b7534d602d805700aa33b42ae832c9a673d343634d31820604d2697c657026934b608181448f7b170c3de47c58b9e16ec3e24cfb811e33ea3bcc05900ae0d4c7ca877906ee0d7c3c74bcb80b6016402b8bca9a571e1c304878a97972f2c739417382e6367a676c05700aa33b46dc8ce7825e372a641c5f107fd31de02c805706820cfc735479f8a46051a3bcc05900ae0d4c3cf83670ef11e7e7ca879e8dc717f431342378ad216ec2c0416d8e321c8c3718227046e05b2639c6670cd21e0a2e6cc730b9a30d42ec8b5e8b9b17342e08b5898e722d446f85bf11c510362068e1518e63cb2611c70d1e2d2d5e762824d1bd92c661548f9a945f195432886570b6a320c14d48dd8cae0612375c3d514e91036375840d1c191c0e2f983e70e0521de78b8f0b0bca3b82394c57303a6065a393cb19187221dc62647259846269a35bc65f09da364a254c6b709521ca45ab85e111b91ade3928b690d6e239a392c7270e52174c45a46c98be61b2a354c41519cd124e7928f2f08223cda133c26720e10b9627386c90c9e195c02942dd85ba0b944aa44718cce28ba042c47108aa124c354808487933d1409a405398ee014a173c3c905cd164e2c987251c4a116474648618bfe3c522afc8e710c20b84451419d8aca06742af4ce3898212da623c9b906362a8a269c4d312fb0ddc1b8897c945b127c31d44d3963e0da44e8447589a638720cac19508e9289e099812b1b55286e722813d1b6d20460fe812c89ff0e8c1d08ce309fd13963d88c2885a70b4c1a64281850213944084359900e0d6462c496b9e4e3b942f28f1e905314c42968828920b2414297896a929b251c4aa8957194e2532279ca1b09e614245164a1b943613f45134a5b83360eb452d44f7899e223427b8b508e1b311c3864d29893218fc23580c90881349e32b84af096232941ca4d25911a2cfc2868bea9a4719542d9444188d6110423348db8b7e15a446d4d21818a194c2004cd58e5e335253dc6b114f525ce1b8897299df150c67740ef823203ba688c5d70bc22b1a674c89f0baa2262663c16f0d910a062728280903b07c40ff802489cb207441283910fe503de7ad80f5895a1392079c0f701ea03cc4ce4cbb86d226e240ec38b0712201240bc8170a5e149c40e47e799761fbc1bb87e699770dc41b4882292ef32ec4bb4cc186ee2c2265dc37306d221c24bbc97706da227a479ccbb109f0dc442748f191e223ca65dcb0d06d227025a4c64b0ca2195c4f84b418caa194432b81e10f96017c2d9468987221a22517c6690cc628ba3b1c763182d103620d8ce8858b17b420641778af605da043c57b010d090e23982c4839f17bc660417b83b2073a03bc301197501461218050807f05ec01f407580ea01da59dc4ad198d067e0cf8fbc8d0b19343088c5b0b69131662d8d5884ff3e1c3424013802609fa112c225098923f62fa88fc953b0ca454e48958baa2252554c3bb078a04d229bcb3b169214dc5a049dd818e344235ec0450d79108655489dd084210642098e0295532aa4690842d084a3822690cf19086637fa554caa91e35347e08080fb0e29347608a8e8e9a370b5c30b41e5846607923edc695064e1f6a68cc56f0801345e2088d0a822717dc30f4111822604447e846f38de61fa268ac65f0585344e2578c151969342e2b485bf0b492aa65548f2a91df17d417c88ee81b3036409345578b06155c18d4c479a16311c3038c4c9a1717fc3028c428e1b312c62985fd18a10b1e2ff82c70c111ae630286b88ac31c342b0498389ce037c0ac4331808e130c7c3810c86370c6c1984645863e260a18ec31d0c89095e12b8d0a97b32f642938c2e8c6318c4340492380b6248a45fce0308aa3802392c5931d05078e39281e3117d343e18a8f7a803f005400f810883c7078c39283d31159343607f80f90e2930ce02382c08e4b1c940f14ad1818e025a462c5ff192d091e1c4839115a1019e0338473048d20ce13d8c5881cb0394419475b863e0b9c46247398736082c5df409381c2057201fc0c7007e024a265c66110161d6c32c4257849e095a25ec4cb0e7212f42ea85c9186512f639c84bd1879342e12b824d0486376a25ec57b0e7212f253ac5890baa29d2684c01f00260852683c39b02a1))) (q (q (ReplayFast.packedGroup 6 0x16252fc0390269290e32f85570db1134600b84d09123041444844f7864e13da520c527152527360d68377139918de2f78636941302a47cb4271967609c22d7c5af09ce27f608d854693cf33140c249cd9a2233a2138c3f305e106c631e81b104e126fe32984df0b69262635e8134921301245d641ad905606b46668908835b0c1c65f81ad12b700b43d049098ce613bc2ea884e917f1a14053489f80d60d32415c82b0b9e17545a242e593b6007c08c82e4905719cc25e882b0ce612a41188371130a26fa448c0fd004920ae41586730952176c1188371130a2622438c52f108121561bb889e8c8f0a9c323484386e226fa230cb0b08c22c3a415c673097920a634d8052904f1a64175473788760c845cb81f30406198433e80e5104e1d5439b80fd0fa1209e0728658903b12cc3aa480f837e202e18283b08fd31d343978c7b11891f461908b97040612460c3843b01c204220f5c1eb10550f2624883c88f8b030c31347c38bde41ba2b0c4ad0ac11f0628982f08ac3155428985608f77040c3dd47bf84f61dca3dec27b11891eee3bf81848f6f0d5414988c48f5f0be465e88428f570d9c4fd47a7968e1ac61b389fc848f1ac44f386b1048e297a358ca7b07121ac450441e183c20a323d2c0490aad1e8e2e58b528f1f0d9c1bc887e8f1b0d8c503478b895a1d523c4cb590a1e2d2a3c3c37716b1115e02a835285af029416b8f7104e104ae099812b1b6111460c284b10295012e2c981330096115c22884591b45052e0a581808f0b386c0998e9281db0684076478395521d3a164c273059209ba01ec27304de00f4164478182fa13a4291417d948a05f23bfc10313a91df63298b7881b7036c66b4779803e064a3bbc5d70b7a22ba3bac3711311025e0648096879320a4592401180220f22172c01105c9014e00880528d7b004435e47718022349a3b7c01110391db60088cf08ed7004468f4769802224223b3c0111a0d1ce600887388eb7004468040e5802203920ddc01103751c5600887148eab0044520473780223432265c01109951c7e008875a892b004424a46f780223262377c0110e3d1b660088776873700441cd4079802201e236ac01119551b4e0088b168d87004461b438580220e1235fc01114851ace00888548c8b004432246a780221b52352c01110151a8600887368d3700443db4699802232921dbc011076d1a56008889089a3004426844d9802213620dac011036919260088f908c0700447a945a180221922056c0110159009600880248aaf00447a244f78d2a2a341a74421811a0ad20c1cb69165a060c2108b508227044c0bb44918a5e14b4413448583de155a241c52d1655110e330831f1a1d10862468f2087b30dc41b3895a87a317dc04782b4842f07f417c812d04ee3fe41d841eb8a622c9a0c1cb3703d62d620bdc011090505ce27b8d2482972bf40c1410d8be611ba074c3e1027102a600880ff101d029e11985b281431fa42ed8bf080b7016c5378ace80b70ddc1af8a0680b3237c1b8887080af037c08f405581d2047a025c8bf1b41009e2dd85a080233e54008401d9b86050c730401b825e3712008c02700220f743bc401988fe060a008cd410ef2006c183829d0022012c013805900ae015400c837106ce0d4c3b8869b02062fe200cc6a1009500460258d410ef2006c183801d00b6016402b805500220a7429281410db20d4c34086d30842085a008c02700961de40de8d4100360c1c00e801900221acc36c810d0d021a9c3698ced01420d9c3be8781014e0f5c2528d370f0d012e013877900ae0154025814b0152040c4e68521037a051a054c04b004e1de402b805502821acc0de8522814f33b402d80550d4a1bdc208842919b9012e02c805700960d4c3dd404b8f4a009c3bc801d00961eac4e681bd07fe1b4c67683d307ae1e9c69b87c080971e940138d410ef2006c18384c902060a7469f40279a821de400d830700ae015400c8011009602a40b987d1004e029c3d28109028e144c3c2829d190105ce00d87790152012c3538d41060e015c02a80190022009c08480a7028e144c14e821706ce34ea053c04b003200440548027021212b405380a100b6015c05c81c2804f028402b80550262050435980270ddd02a60a5837100b2015c1b38c7e8097012c0b9805700b21de46a0835300360c1c69a404b87a21de402580110032041c02a8d4100b2006c17c80a90ca604d40bd827287a3015c00880190096041c02a83938a420502054c17300ae016400880190096041c1a98055028213ac2218d410ef2006c18382db0152016c02c861703d216e41aa85db0b861e8a0f4c371135905ce025814b8eea016402b83531729012e6a0877900360c1c02d805900ae012c7cb840902621d3c0a587d10f5e1e3c3e081150f8a31dc73e414b9a82006c3bc804b025a016402d81310e9e079c2048f97060e1ef40a58c770f1a1e1c3c48cd30725052e02a8dfb027a394a025c05900ae0d4c0254111826604bc6ea404b8d7e31cc00c80110212006c3bc80a11a820be4048830705b60d9c3b487830f1a13f4025836700ae01540a5814302e5012e1b3878309fa35043bc801b060e1e3417c876f0ece31cc16d804b0efa176c3f4874d0ea61c6c34b862d0c52122c24884870efe34dc3c58d2b0f0e350c30183d107b207a4088414b81e2) (ReplayFast.packedGroup 6 0x283226fc36709bd1a8e35285dd912204c21b2c82f06c917561c1812689bf0dc443144838a62283a1ecc91516160df4533436589be17543a140c181820d9402a87aa86cb03043a485db00aa2892060c0c106ca01541e4c67300b50d9606083d90d460d942ee83c9090608141ee88aa89070f2406086a30d9617cc1ee89fe879303041b285dd07b21a8c1e4820500aa0d9c43f43c981821a8c36585f307910d9602a8749018228141ec86a3090608141b288b289071d2406086a30d9617cc24140c187b21d2435180550bc2176c06087ed01821a8c3a485db00aa1b2c2f9852d142a0d8456d47ed840a22841b0888a81831fb41ee85db0bc20f643a486a303ea1b2406047ed8e92176c29788468d93081436443d987b21f763a485db00aa26bc1ae8a388cdb02ac33643eb8a5e0faa3a4c82f0d451a162ed85d500aa1a12351c0550ce61d243d385d50d451f5e6798b0e8e931d243a184df92d2137a3eac52f0fb91ee615b8777a0fe09da3a4c0550ce617543d3474380aa0d9c3814729814a08bc26a470386ee27ba351c5db0d0b0d9c5244675978a149c60d46458a5e1fb22e5ca210a5e1ffa1ecc05507b114f638a85b289bf0de41b3805510fe175444444b783a6062a253c92b1265115e1f18cda83af14f40eb40e381c604221c9c3e50e850b5e1f38cda835b081426f40798962029a02ac1ad00aa0dc403c82d70b86176c1c942d780f20b5c2e4877716890b5e3bb8c0680f301e402a8777035a19742b7823117121a145d4845680f306b402a877700f20dc416b85db0b8601540d683938c72262a16bc1ad00aa1ddc1b8807905ae172431c898c85af18e44e3423385f2409a0fac1f5177a14a45ba41f58a4e2e0a075cc91169d01e632e856f04622e2465c86850e16029c03c8616814f081c0fa802480f30b44634890905ad01563bb8079035a1ddc02a80eb072608cc33f86a3063e2eac25784b10c06029a119c1ad0ade1b2c5a1816b162e2d8411987430e062c442e54393835a197425685130aaa2cec03c81390ade0f9436c90670ce903ae3bb80790d461ddc0d680eb0cfe2c442b782eb0c8a129a075c1ad0d461b2c0fd865d063e15bc0b58b110eee2c5c3818bab0c8a098424a84b701d619cc1c947038cfa293404e87030bb6177442d88b104f6224a381c7030bc22d8c53b827b12411c0e44b885e8d471ddc2e5c37117bd16f645c85310fad16be29687d480ab1ddc02a807889bf054468283818ae215cc448434999b60844381427f8156028c18842118caa0d3c06f811f01562c9a0ebc18b059e0ac2060c8d70a4e232203cc0790ce6171c45985cb16b901e62f085db0b92238202ac1ad0ade01542fa8b2f1622245c0b5807903ae2d0c5b0874304ce151439280c083af06b42b780550bea05ac3bb81d707c61ee20ebc67300f2146c27681ad00aa17d458b80bf0ade245c1068b2f0cba009436c80e301d6050203cc055035a15bc48b820d0bea05ac32e85bd00aa06b42b78917041a17d40b58b2f0cba19cc58b85250a0616bc05f83e31051015602a81ad00f219cc175888d0a4641c405f8777094d01e602a888d0ce6148c0d6856f00f2029c8388fa5017e2d841198feb0e860512053c56f032e31a433f83ed07ca2dc452140798eee01540d6856f00f23e945b082330422012466d87b880f301543398523035a1ddc634856f032e17cc7c3865d0cfe09fc34980a70e5a2ea403c40a798d20eec0534079823e050202ac1ad0ade19cc02a831f00f2183433f8b43164901e62b785250a060bac83880bf0c8901560d6856f0eee197453783491f4a015425681d70b1e012403c86d90e5222fa0ebc65d02d619fc4c4405594de41c43bb8bdf00aa06b4339852503ae1cb43518221046a2ec4188836b075622620ebca6f20e219cc2928503017e3e941a481ad0ade1974566858f0092075c36c838109be1d22566c1ad0ade336c3bb87b894df06b42b7819718d219fc53783e50c1a0ca43a14a6f8eee06b42b781970be61ee63dc89fe913322642ee8acc894f029c7d284438886129a3dcc5e10bb629bc46447438ade0fb452144a78e5a1a8c06ac2350c2d029e2b78b611ef608d43dc4055835a15bc3bb8673014e17d40b58fa30ade245c10685f502d62cbc32e88830942129c1f383e301aa1a6c01285250a0602fc02980e300aa1d0a053c1ad0eee19cc2b7865d094217cc66d86cb07ce0f8c7d180a70c06149428180bf01c63e5a053c4a10be61b2c2b78cdb009208440538bb1094d25c61b88970969708b40564b37895a144c6774b2b999e02b24b8c37712e12aee08c834e8f27062c3c98aba964f15cc0c58cde87fb02444a483fc964b0bac7cb80fd0c0519d633a80be8fa70de43e94b17a0e21a4c0aa4b098c0615c43224afd89c20eaa567c571198d1e1e24e80ac8eef20bc0d645bd968612b466586d88b5f0fc42028525197233fc20385af09c506b62de8777035a2b3c3398cc10b921e1a2dec5d50b7a1ddc0d6837715912b3e58485c9158d27367c7870a90ab0de442a49cb8046005c10a4895951a0d4a439c371139520ae1b888728f4712b4274477790560eac18381ad0baf22543bb88950f4622b20d6c1ad1056273428085d715270c7c1758819069929ee0d983ac8e4b0dc43924a6f8a4e14b445e45d780b217542eb886786e2219a02cc67306f2)) (q (ReplayFast.packedGroup 6 0x3043eb83890f3219c2115c02f01da19cc115867d06420d1417183c9188a016c1c8c36707210f2628883c885c719842568555167603f43aa422b81da00bc33080c10ce608ac23887a70a2219dc3a6871b0dca0b8c081877f026a0f3c06d806d058631c40a683d90e06253c2c08a5713be27cc3218ac287b30f3c06084710cee1d3437284f906c241d41ec894f14d513e606084710fae253c1af8b1c85c7030423885110cee1d3439782e3072217bc31b8d290bf610e427c8fa711e214e451b44f98fae14e452b43918ffe0e44298837713d10e463fc88010fea0f5457242e3818211c428886770e9a1cbc37282e30bde18dc69485fb08720d8427c8fa707b20e4429c8a6a89f31fcc3eb42e3818211c428886770e9a1b941b085c305c60fac29883d5129e20821f5c749121d0b8e412853115bd08ae33084ad0aaa144c4c18b9b080e000c161827081db03b4115873b0fd908ae07680c10ce60fac11584ed0a3e11c433b8f130e9a23c438d84f90a4e15dc3d3422b818219cc17185250456101c40f45778c162c14842838d09e513e635783770c6508ae115828d094e3bb2171c3670e1105c62ea82f50e5103b60b8867301da23220b8c1710cfa21fa0b8c0c10ce61e9c28882e3095a23240818135079e0dd440f813103ce2aa465a8cff06321e0463885fb0a6a053438981710fad11862bb85dc85c712b46ca84030272279c07e864113050a4e56e89e0805f33340178367147105760ae818681db040c3bf8ab0805f33340174087863e08c41a886610232328434c402f81da19cc3d38293005e0c84288808708c20f745cb81310fa2061c33682e288c30304238867706ce1d3411d846113e6322c47d44618ea61a5c2ff87e913de2e4c47c40878ce61e9c288808706422e5c09881870cda040c171c0fd02b900be33987a70182144412082e3005e1d5c1b38a36805f03040178bcd06c22bea171c36714790a4e07686730f4e223429182930e761f4433987a701da223429182930e760c8406084710cee1d3438d84b1172e04c409c81e703e60f3c448858907c220c2149c0c108e219dc3a6872f0e360b8c2308367210a24241aa88c50c1630c414988f488c3030423886770e9a1c6c23084f30c160d9c51444f3993a30b2230cbc90a4e307a171c24105c611841cf84b1030a040c2f4446188e2030433b874b1e8e00bc5e68361160a2bcc3448a6a85c712c409c89e7030a040c07e883707c22282017c5eb0e9a1cbc331877b0bfe0d544788711192e0b8c61882e104f600ba076c0ed0ce61e9c3f0873708c1021e1b38a29149614bc043880488c30304288846109f217ac1ee874d0e361cbc1b38bef09e6172c3db855089f328f406086690cee1d3438d8c031822182c5db4461818213e42f5874d0e3611843818bcd0c162b52230c0c109f217ac3a68461102e1f12230c0c10bd61d2c7a3866306c2118227cc7d709f2030433486770e9a205c1b08b1c902f1b9438d860b11311f8628984ad0aaa2cec09c80fd1306332c320c66112461d52076c67301da149440b883901db1cdc25687e10206278440f8131196a101c6388a4501da13a20b8c86310be29d4320817115dd1f8633987a70a220904464839f0bd303044228bfd1162212c2f585e90e9a1f8439787bc90ff0c8430685750aee21fa48aca1d0a5e1fea489c81f07c22782488c37713d924265108527147d240e44886990259205e40f8021080e205a47bc4070ff91f863f0852b11ed238619188911a061a92464c37715ed22fe1af891c91330d8444c47c586be2bea253c4a70f8a28d413d8a408f8b1f1413d8a848f8b2d6c5dd45e98cd219dc3a986970e9a1cbc618856b0ef617fc1aa85e907221f122cfc5ff0b3d13ce47a852f0fc11186478846082f305e41b084f291630d9c51944b18cae12c4257817a8de317dc458467197ae2a2c57686f112610c5e0818d2f026a083c33842a7854e0c5a45cc1210f3612c40c248b18cc207f417c8bb917f62d0415848ab86ce27d2450c6a502f52106420853116fd22661be8aec8e13143c38447ff942214c43ff48978cae1a44691408b8116294a432c8651205224e3258a2e8313062413a488b87560eb40d98648910f221c58148158ca6317c1cd44838906205243fc89108750ff602083fc88a3051480f845090c724a4294894290bf2a942948a8290b728642968a2887131abc2968a1915be0e24541484786ce0ddc4f5852d13d120a6489891c903f1fdc10181f30b79205e25981588ffb195c19281588fef2e5c09680ff0d4916f635280a90261120e1b085bd0a56120a3f9c53916391fb61bb83670fe614bc4f543eb902e0d841f58a1f0a561fda3bcc36706ee1fca1bec91114c60df4574474994c20df456c45d58642175408b45db972e04c468489968b930c8c3bc45bd8fea14a43fe45af8b7a14bc2d745c395ae14c440f40c181821d242e483670b8517263a480c10bb6172402a8367149d1f7648681fd05fa327a342c52917e9170e02a8a030b862812338c1fb0aad17860818ae11a7a061425886028183015406086b086cb211c2988b8485af19c42b141ad8ade0b5a060c3650bb61a1406085e100aa1f740d68367111506b60d684091f3a1e2e1f2832311211a161b286848ac3150c2b047058cbe1e2a366c7050d9a37fc2138e088f5703840c347438a62) (q (ReplayFast.packedGroup 6 0x19612285d901822a9c61c894704f601946f543538e86051a023c04701c5098e02383f4841f1d2c107895b20e1083e3a589690fd61fb47b7874b04c6083c2f68634841f098c3a183ad0fd61fb47b78225017e1d2c330863f0c6a083c29d835308ee1fcc1108799140d1fce7bd81250776214231ac5db06460c7c10a87a7002e3dec11042638e96098c31a83aa84c71fb47b782628fdb3e5429047eb8a021d2a366c4990c6a1a0422486d688eb1c046e18475068628aa2cecde71bca37846f48db50d9a16745f647e98cc20b623f1c0451efa196435e85710429179636b83fe8b2b31f41a085950bca398a23bc47706860cfc73c447788ee3b32088cbd507a62e8200ec11100391f8602588c08faf012c50946db8db60fd23d9c74507551d2e330874b0ce6030429082250f661d0c3eb8b97025a194432a803901c51f5e01687d19d6e04bc74947c5824a25fa1f8c3f109420eec11047b78042005c08442cb859604b23d9c74b0ce60894290879981821d0c3c24781814a02ac0e1443f8be60f8c21f477f8b1212822c7c58f07fd1d567198e3b0bca38f2362c70112d6105c362474b9f2a1d54175812d059614841128017008e00e43a5477b8c2e348a3b4c8cb0a5e1f7a3aacf950cc2148411287430eaa156c102820f0d4202fc0a381410f0a0424010883d0d563e1c3b4800b12fe1dde2e38b688ed306fc2b783ab0a760c4416885b28eab1d5429fc02d0a7d1d567ca8743044a14840a08045021200841fa878509520eac13283530e971e9c3a4cf7b12fd1d0e0cd831f0c811ce62ba81788e6f343c2da41d9842a008c0ec8b6084c708944c0424f8a42089405f424d849a1c0412786cc849b098c1268b571db217947684735849a3b62399c55d07611cb615483fe8e3f0d1c001466d8e6a19b2366cce11bc51036366840c865b15741d642198266086419647118bf20ffa384cce70659086621484171d1104f609e813304311c0e023804902591c067088ded0bca387a2cfcb6916b217e45b684690bfe33542cf46e18dd21b82378c4fb1199035e06b84a48dcb17e454b84688dc7107479c46c59e663ca42f28ee6816702ec057841101651b0601d8f71020a04b235fc4c30afb0f842be450d8a1a13ec5f546b3894205ee2588139030a0f8407e840902f51a86833907102591a2e3a281a5172e1a2c09643cd8caa0f32230c6550aea1182344d00912951a1650185bb140119c6543827b125919b63d98b6a8cd309ec49746678a5e2122325c4891745190e14e87cf076119065cb8131008a07222d6c5ad06a110e635684c30871183e3998b668c170e6c34d860c8c130f9c40a401180221c02065c685170100461f385f315c211b4020801103f20244065844d1f1517a648c8499033a15222eec7eb0a62264a2ebc9250a621f8a2e6ca7d0a6220322cbc59715a514e63f5852f133108e638d872f0c1231d429c41ab90e22eba03dc1ab047201ea2e1c5f10b85172e332866715e1170e17e8231197a0ada2dcc3a10c51126e7f180910936159227cc4f90a5a149c5c643598a0a0d622d1c48f0ea61a5c37145978a62206a21ecc9317e510e61058439087a2b841f686a48b130d8430183b68afb1024098429385260dd22bbc52502b115864f083e504750ad615a8c4f056d153e08080fb0735150e36286bf0d8113e65b985291775114e2d184530dc512ee167818e890717b47b144578e861fea18bc205062d10061b38910870310041c08700887316ac39c8bbf0caa273a210c5fd1a2e2f42204c65711c10fae2b78ace87b3175c2e643c98c962d021dbc361076d0c5e350831687232cdc2b043898932328a1bec3bf19c50d862b88456863b12bc65a42fb8cc21c7a14fc31f13b5019e20e806684771acc3fb419b8f362f8c09040ed902204145dc82f903361f2c076422b8a12144455f4171845e0bb4136402f805e07f408b8170842f17dc04482fa839f3c1c6fd84171dfd06c62fb81fd10222fec19181bb0596023415b81b1056906ee1e88cfb03630bb4147419b97f607f4136907f1ee2165c0528b4882f3185c2dc4171805e07f4330817110222e5c17c86f11682165c01f83b082e305c401781fd0cc205e44088bfb1682066c1e880170595066e2fb8661168210843524179805e0ed44238171805e085c017866102e217dc49d8bfa82e300bc0fe81711a5e0ed426686730f4e2fec32b813909d60e44289848282e300bc0fe84cd057205c448682fd0f962c040d84171805e133415c81fd0b562fec481865507763152076c1fd0eee165a03ec661139e3222017c02f040a2dbc2b78c7908123e740238923007a3124396402f999a00bc4b4802f02e208ac01780ed0182066c1b084990c6e1f0c30781790bf60b6c03e87130a6a06ec3f6407d818211c40bc86770e9a1cbc3eb807d13ca295c2a7890080fb030424c81790fae11c433b874d0e5e1b9411d84f90ce222fc1e784bb1946073c03e8439053e14e42be831d156d0d8623880c10ce6148411287a707de19dc7928f1306c21d34478871b06fa0f5c50541798ce605e20cdc389093217bc3e1860f0ed2150c49a81bb033634a42268b9b096613a21c4c6730f4e03041f7851106c2216c33187030bd61d3438d837d14163324509437d818214b41ea860914450d8606086690cee1d34372838906c20df429683ea8713) (ReplayFast.packedGroup 6 0x492128c06500023dbc4f082250a0220bc3d3896913961d22126c00107ba3dbc4f08225017e0ffc2f7897f13fd01960008f6f13c2089405f83ff0bde140433083dd0e7620bc1758b970f4e0c8c4bf824d086a339411281e304ae01940d2863c849b0b6413b85ef024a128c31780a5112d01967a88c6300c9063632784af009234541f9415b9a0a04143b341239d2210a474340ed91120f5444040779bea10446fb400180ee000436086a1060a154a03ac703077a1a8a004c1b7075900160db83b0800301dc0768001172e04b43288323020a0ffc351800507c21e2c2fc896900020bac0968077172e00143c584c31ede1e9c08283230d460eec0cd807504ae224c31a83d90f090016000800904e6001205ac4690096285a002c3ab001201dc0c68001172e195c09c85190ca204b408280ed0646045c14682eb0336198419680b5058614cc17b863101321e9c44b8257081a0f6406e87e10a6e21dc002833f0b2902d6076818d00020bac03b8b970cae04e419685190caa194409683ad065e054405a400980ee06340008b970cae04e428c865107fe04b4082865505d603b4004807507560c1c0a882bf0f4d01d634583aa801301dc0c68001172e195c1968138800300244b48000809b164c5c3400181da002403b818d000201240268353009232bc19b849b089d0136261815b12a204c2000c0750f66002403b8661000204e43278653095e3dbc5b0800b0f4e1f14206863505b20972000c009031a03b403b89d900ea066c330851906c609541d5804d049a272c29980af0176048c2088000849b0e2422582f707061ecc026851907121b5c31880b70fc214dc00288d30b2a030419f887680eb002403b818d01da3e5c07e825500ea113c1268969195d01d618f800900ea214457e834c80eb00244b48074809b1b34399400980ee0024024835301da01dc0c680090092013412881f302f61a8c2fc83bd0bc509460248661066e08542608591095201b47be424d87ca180a03ac0ed0549013626181310ca21a9435f83ff07ca17e2004c07701da276407e8255009a04e425784b10c0604e425786531ede193c1ff80750f662d84005819b13b20414254871d016a17e422d83ad0f4e184400486e908ea167203ac1390c9e33e2026c0ed031a01dc4ec8255020a14640268291049a081412884bd075601b41ff80750dc9094603b824d03e6276408286a3040a0a44076825104ea0bcc39c80dd0dca1792128c265075509361488077009a06344ec84bf0a3203b412a8333049a09441b1c28305771e3c45a42838f1e1e32128c1250819093607680b50cc215bc0b5867f0cb10656144828d014a02ac1c240b7849a0d8c3eb40b5895201b41ff85f908d201d606e840d0d62167c5b2404d80ee06344ec84bf0a3203b412a83330a960a44026857b040a01d457e8125006b184420685c9010a02c47998f271c82387c239803508b21cd414140b181821dda042ce171e7238fc76a82510182171c05840758ade2eac33f816a809b14644ec80fd0a961984152804d01ba11a42fc861f07fe293403680af0176020404e80b50e4e00d421380b714e60212026c40d130a09041cf826503b608c41d8847b097a18442e485590ebe421c79c8e411dde3bd479f804d1d2a01d415d829503290a9640c898485230cb40c642559292420a0c6c0770cc206341758b97025a194419181050d460a9468a829109860eec7b787a704420b6412a453780962202152c077031a2e5c191812d020a03b4351865105221e2c1f08710852306345cb865700ee02f409c41d98df20764384420f8dca420a0ecc12f0dea36ea0c6c29112d20a4403b8f950a4605cc05f8d1501da06342998cae831b0a4403b8f950a4603b410781d9020a21440c6425584aa0ec2148c077054a02f431f81730a76081435984bd0a6e386c30782910d9d14ee05e80770c7e0a9407681d900920a441a9817307b2342430782211106047c3c241d9841e14ec08281d88c7f02f47b742bf8c7e1b92152c077017a3dbc152802f02f620d20b9c2bf02e50a960768077054a01240c6835383f60aae1f286a2854b01dc07680bd041e04140c681d983f6155c7c4418d80d607620adc04909860cda076c0770cc203b41a985ab05d62e5c08b812d0a02066c32883230de2063438386810cf2166c7ca825707b21e9c31a83ab0f0a130c1cf82ef05560a9430a83ad02b6157420680dd0fc225ac43b870108523b4c74d80311dd51c1e5cb8323025a041417586a3017a3dbc2ad853b0f4e0a441f084a104411bc603b8353025a2e5c19186510a02045c17580ed0cf20f2437883b1007e0aba378c2ef034a1dea336c04b117518fe06e840c8c6b14443784027915a22dc45780271165183e0b986110bb33cf42e4c66d0c1d14ee7b783d90a6f14dc15f87c48a6f05cc29b85451e750d4e1d5820b00ee03b418082a91f2a12a403683fe857f2234286420f93aa04fa0c8c40d0f4d01de3a5820f00ee06443d082459ff204b20c8c6a100ef1d2c4b4820f022e0eac3a5820f05d617247ca82bf00ee06444fb824483230a341128521034a06443c087c315a20a5c2eb407780ee017c63742bf9f2a14841a94245841e3e54175874b0616172414682250a421e9c032824504420afc11080dd086a078c2348707012110d67928f21086a3812122c0bf0fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x198408280fd0b1205bc1f089cb02560ce40448a5082f704b45cb8381020a025c321812b88ce11a42fb820e8237101c23084090c19021e0178027000212b4330817b0d7e1bfc07e808702361af419983148237066c1d54087880e04aa017c027068a00bc1b18643010b088435f840c80cb3df43f184950cb21af42fb83cb08cd00be013834502f61afc3d383ab053a1032014c02f1529009e7ca8085063e1984013831502de000404282eb1f2e06bc0138029063e198407186410b5900a618f8661062a12b407e86bc804f02140d78f970002066403284a1010a00a41758001010e3e5c091831f0cc212b407e834f1efa046c58482eb03ce08ec3c081c30316034c12e802684770bac18f8211869a13841d44087800202140d78f9703320c7c230860c8053021431c8065010e12f40d78f970002066403284a1010a3e5c09182eb076a20ec07e82110f0218641208001099e209c1d985c91c823ccc79c80291c3d084604282eb042209941d84211930a02120d2c5c902863ae2043c2eb010e0002042c0850002077c416419b85e6066a091c40d054a0882042c08507560bcc09180650336081417c871083372e5c1398323031d0646224867a8247021403284a10002048c203812b033608141f78190833704b45f4819185f61e9a095c4610c1a0c9419189028247021403284a102460644102812b000106461f7819082572e5c32b83250aed048e04283ab0002118430683250646240c00b81230e8a1b4a091c00108c218343fe8065094204b42618190810b021441640498a4a140c02440ed972e095c19181a4810b0eac03284a100021a2c0958085025a10ec0988949050e0c9417280ed08ba0b5404b82ef0816137430a80b70cd903b6042812b025a0194098832505ca08ea042c06502560eac000810501fa2fdc076839b010a0ccc3c5815a810b156c25684a10cc22e5c30183e51f12135c2068283010903b6032812b07561a2c250800109520a2c19183330f4e224412b82110776060c0cd8ed31c2a3c8c26e8123068603b2145c12b0cc22e5c145831502dd0b564e5816e85170194095823b8756198416a828a825701940008341025a04c4192889305ca04c425084a90f4e025c20584dd025608ea1a0c001020a03f41a083330e090d060008b9706462244185c40711250b965708602842303f425681590986056c10840858ea21284145857b0c060f94206803511661724453848d0c220212145c751195e084212dc641069d01967ca80010cc20eac183830100ca0bac7cb81af063e03d607a85250c82176c1f580e283330c7c330852505c903d618f8661095a03f43f14065905a0eac1838001095a0c2c18082f7015a01940988067026a025e381892280cf296c1d684d909d101961d5830706020bdc18580ad14b61a2c00084ad00ce025c330810501fa0eb40cc84d90e8e112414580f5054a14cc31887a700ca02dc1ec853711a208ec1a0887680cf0eac330825a805300a4033433f80c22f8c08e4337895201b2197c3570a0602fa167c2cf05f714940cd42cf895a34c215ecb9b001a0562152c4c317fd0a46167869084b70b64250425184420af40cdc19b049a10dc21584311c0509164bf86e90dda1b8203bc24500ee105c2148f02848b3bec6f9841d1ded08ee0918dc2843f07ec2b7821e809312841f78048843f1cac40e802484230f64250840d0d620aec503818d043e2d7a0cdc24d033610b42128e148337381c2198f228253060c70a8e5502523a420c1c1830912123c461418391ae122c45e406599721c542654049849a060a00cc02d0489000600080190a7e04b2000c019000203fc7fc906710163dc200cc0010092006412886bf13c1006600083dd0002012428e810313c20dd42b08c450262069c32883ff003206e412d814a8033040c098865107fe27843818019076101267b7800104220a4402483e304750126000821105220afc1ee8173017e0a94024806507ea00841df819b1f2e0bec25e832d9c36050c3c28c5d1d6d066e0cd8141054a0ccc108866100020a4415f83dd02e602fc61942bf820615f2152c001052204b407c83b704221c0c0008d3d05d6089405f829107ea1e9c1dd822108be0ffa148c00104220a442f082a5044a02fc2c742a58422000414885e118ca3e1c112806505d604841ee870307e20a943c7802f007a0ae625d8276854b1284152429187de0ae40818d3d0f4a0612108c00100ca34b41488225057e3e5c31c80f907ba1dfc126821119b627fa108c56f04210afe14880011a5a089403283dd033608ec15f802106c208143bf824d0f1e0a9215fc1511a0a15cc2b880a8854b2cfc503818d1a39060e3588182852300041ee80011a5a089403282bf049a1e9c15282eb199a0a42152c4bd0c1d0a4600082911a5a089405f867913961d2415287a6857f019432142918002019414881bd1f2622a42524291800234b41128065094209344ff41838942060a126c435049a109c2148e1a849b384c2178f36831b2da4596848d16a10196032818d1f2a000429085230d7e06f441786bb049a0e3c657424d82062ca402181bd072a19441c78f9b049a407a0c6cf6f00ca00044178291020634f40c68184852320bc032822507de02fc1a2406580ca00044f0825187ba1472126c47f075d0196417850100ca093412882a5199a) (ReplayFast.packedGroup 6 0x40e28333028e00843308121023a220c8308065062a260a018c0d3000208140f98203006207140bd80f7850214ac5188af681c712f400e40318d4600843308121023a1454071888320c20e64199806500621a02069c00108020714330812d172e16ac08286570ca20c8c48181e101ee034c02380cf014a2ec40c7907f00023dbc67f8173052e0e9c48d40d3828e1e6c02e89830156028c20380d281ef2e5c19185ab120604b408280f7008e2ec41918191014a063e0c782c8832333fc05e415b9cf604bc75640f7825a130c5cb83230b56240c0ad80f6831713740c840f7825a0004200818b01ee06660e2824702f503de0968b9704ee0004200818b0646041414e80b301ee130c0e2802f080e151c0caccf702f600745f285d111e1062e261879b00ba145426e888300b62aac03b417b82f6050c0978db682f7395c0998dc882cf1984023907f019e0294006412b9f2a1492094c5d10b7e293c1af8b12823721942df88f0822b0084090879e81ef02ac051831281eb29140c340e38d460c7404c81310042155c08e8a45034602ac051831301c6248c26e813e81c7071456080e302ce03b63bc880306be208a071c28109fe2bda069c31319a102e608e85470f4502de73e812f1d5d02ce15c82c8812f37c40998e6e80cf1814610404980922f92025c04b170d0136026804b022a2dea024c04900ce16ec43d8c0280cf2f846054049809216ec5f9404997c2309a023c03b1ee200e4096400d93e20aba000c00d0002003c00c83b0804f0c54273400d800204b47fc83b100020c340964001801a0f740008027001a32dc023800d004e32dc02483451379012601381af063e00040068cb70cc20bac04b820b0582019c65083151f2a012204bccf9004d012630885030a4a12f412285d8804f00341ee800d0002009c32881310206011e7ca8525065d009e0068001004e320c0238561041633642fa86ad0b421fdc1dd82a30aed011e7ca800d004e019c19d804700920ec2033c7f703ee08242de4049801a06cc19f81b90f4e009c00086610046008400b804914a2150a024c4b3095219842508049020604c418581dd04ba04a2023c027001a19847a5804916320dd2013c027001a1aac2b089bc80631a3c23485f8804f0eac006888b008e019c0068001004e04c407f80310db60a747ca82cf06c500c6006813101fe03e4000839f0cc2090440f82f3103a3e543a285030a4a075425e8ed70f0a3bb45228e9d00623c4a013c04700ce009a042c9fb16722ccc2bf8a7080fb28fc54f8c19127a15fc60f4027864a009a033c00d0206278462281310e060afc19282a70295011e006888b001a2e5c09680f906ea009e0008f95004d00ae21e84a7110a1c5c2ff87308053306c2728aa1127e34e461440278cae1e9c28185250aee0a7404b824c801b00040068517004e19445cb804700520ed403e4029808e009c3288b970262011400680010a2e019c1d5802903f600ac62d864f075a072405c402980520cda03ec20b0a020cda023c0270ca204c4327800d0002000c5cd83ad00c202e201ac5130f820984138402787560004013831f05d600341d681b7006a33e43e08679041601f201ac31f035e3e5c175866101c619041a8826509c215bc361817a804f0eac0068027075a06dc324402f84320762013c00d0002145c01780270cf207f410587b3095200d41d8825d036e0aec19f804707de04aa023c51301ee03d41104035805e1cb4013c027075500ae15587c0804f00ac01381310caa195c017843b050e0034000855512921d141d680d3036e0c4419f82d10172025c5cd80350d56035c05b85ae806b16cc16a402b804e00bc022833312921d140068001075a0184023857b0d56046c06b858f0a2e152c3e0803500560422023c5171396176c3d3851305c603dc13882d5010900be1d580b30b3600345cb83ad0cae00040968061017202cc33c8661005e195428b84a901da03d4023812b83c63a1c0998e0681eb144c3e083bb04e102ce1d5812d172e19840178657052219540068001075a018406980b90622025c16887c101c6005c2d9816e805f0eac013c2f3001a203c1d681b70159003600080270ca2003401781df04b500be0068027000200bc2808067875625a43288b97069e0d3454980030232074c27086f710a100be0138651172e04c401783370416095432180658cfe1c7a017c00d004e19445cb8639075600a632682650dae2e6c03685b509790036013865102622e5c02280010dae00a40ef800d021100a60138001005225a432780031736019c1d54029804e1944098864f00021e9c00182bd1736149426186430165009e013800103be20e2013c0290a0200bc18f825b005e0bac01483b5004e000418f8f970cc212b430680fd08c201943e782108053000401781af1f2e0bac07a8969005103d618f866101e900a6014802f0002198431c812b139a0a7a095c029005e18e425e82eb03e6000418f81af1f2e009c30688e50af20f841e3812b032a1f3c42286110d8a0694380417b863e176a014c02f063e06bc175800102360c7c0d782eb00021984014806b042a0d444df8a9c8237198410f406785ee0c040338648805f00bc41c40899196149c46c40879e661b8c70f402f804e00041a2802f010e046c22e817b011204c404b86fa8113000408d845d068a)) (q (ReplayFast.packedGroup 6 0x8c01589e112f601744f08023005625ec03e85c900960f5c77f8edd010b16fc2e88689188101f6000836113c23c5c09480eb0b761a141af8ac880d300344f0801d005e0d840188001048e23c403483d702363c9c033c04b0a4e13943d8806709e5017e5ea86691511017633a807d0a4e2a1c5e48bc308fa24b2024c0491669012e05187ad0f690126042891e805707f40dd402980d200ac29380288063007467f802f0d92003400084011f2a016c12f803107762784276851b17b221742e88f12806316dc14d8b9702620994286852302063bcc78a8f130c422f62017c00d00620eec0174031800200c4001800d0802007402e8049062e3e5412f870d00950126006803100060124330805e80bb198414d8f9d17f6321a024c03100460074006800113c201745fd8b97051a081405984a1016e01244ff40b791e201a4123811b07ae25ac27c40b38aea16c202fc3ef02062044643405d8cae0f32025c5250a063c52024c04900963bdc2138f0280933c1c02e8f0e80630ef4006802f93c226f200ec00d003a00bc0018031103e0eec4f083450002100430884071f2a097c0244031801a207c006801d005e0eec4f080b31f2a008c02f890d0002100412f802300be0eec00b882f00b600c477c8edd0092101c3e3861b094602541688efb1c723bc422a8295124d02ce7ca800d003a0eec4f080010802184412f8407009100be1e1881e803b00740178003068a02ca05acf051e1a106c78940b39f2a00040178003003a0ffc200861117622ea412f80b308ca003400081c7103e0f7c0bf40b3801a278400081c7103e00842ba867b023a147c276809b9cf204bc755402f9f2a003440f800108020ef44f0870e803b3e54000800d016600bc3dd882f00b60fbc122801d013501c61688312805f000400680b30f76140c250805b005e2ec4023402f800200bc03840b3801a207c05981fd06ea1492059c001004200342928523020627843b88c7102fa13a40d080b881472f6c3cb8bd68137028c20f809b1e46106478e40a389261aa4790841b1e35026e21284131e5902661348d22810312f461140498a3613b42a287631e2100c60188049178d01fe3338bb480d31abc319838b071a275a032cefd1dbe044401880490ce101865d2807f10ad01261e983d7173100c61ea83d716ed004e7a0818c801f004c090400d801e003400c804701a21594006804700d200c416581fd001a011c051800100d200c41658267040a034483f806500323e54024405d88223bfa025c41b082a3bea024c06100b61484165804b0cc2017416183ef00910186190849080bb0b2c025805b00920fd42008cb904be12f405b4049805e0122025c0130239012609f80b7084e39c40978ea68063003402380d1001e006428982d6801b0034190843b022e080c01887ab021100fe13a872901b100c6006843b01fa0c845fd815d01561752017c40104bd00367ca800d00022454076835f0a5e2b8a006c0010cc200bc5fd81fd1022195c3288323020a2244018813901d2248c7b7805b016600fc0b889dd001a0ba4110403f805e00c44088bfb0cae041409c892313060172018c02f10222fec3288001001e144c28c84c30f3600c42ae8679007e1004224804a8063000428c88110a2600c2017c02f11ba00bc000804900c23dbc200825f00ef01dc73c81331bf101de09b81491b6d01c67868df9083a3c12024c02f0092017645c8146809300bc007814707220172017c00f000213ac2898519005e04b409889d903ce081410183250d4a0f3c35f83bb00b6048409d855d0092097c026ca2717f204f46db404988e229d4420402f801e1464289800109861e6c017855d1fc6100412f840100b601dc06e80b508d20132018c4010f36097c0bd402f801e144c3cd8519000205ec2008aaa801f003c0178bfb064206c4416402f801e2fec32881fd0cae0c840b38323102200040e28105112200bc7b78323016623dc08a402f801e20445fd8323112219440fe86570642059c62b8811020a10e4261802f0a2a2fec1908001038a0c9409081990a8a0652017cbfb0646195432881fd00020714291805b016619e420384a1031600ba007c83900920004200800f1ede2a52007c0010802034c0f982030d46003c18e8f95106900760688046801f034c0f982030d4600840188001038a130c00790630132024483085ef093a04742338199173600ba007c0d3066607cc10186a3040a00c400081c50cc2003c125807105b202040cc80bd0042207400e40818042048408e881d01560622038c06f00e2026c04081690501003e069833303e6080c3518557000200c4200866101ee011c00782670c7a01943e3846119721cda07bc4c30666008400081c50cc203dc0cc802f07860f1c0018658803b05ec08d801c81ef130c651812103be20d2069c0010062100409684c31f2a034c023907f01a203da09fce77025e3aa2069cb971f2a04b4261865100021984069813f153209da09fc40101ef328c41a40d385b209da018c03100930c8421d85d501fa02ac0ae40318062011c06981f304061a8c068826720fe08140008049063a3e5420088348093028c5d886610666008408e8065038a0c5429e8547017203dc05b804902b500c606981f304061a8c010855700020714018818f027e0eec09d81590241063e0f982030aae) (ReplayFast.packedGroup 6 0xbe18f8abb161100ae0068661055900a6337837710f9009e16e8b1f05ba0b7c48d4019939e2e5c0fb86a2801f236429587de801b00346668f95004e003431c83b50032012400781771801009e330800f005600a4006831f1f2e0bac07f81f3006200bc50480e50a4a00741978053062a009c4fe87f0805f00bc00c40318002012400682eb03ce0ed40184029805600640248001001a0ed431c82eb03ce00a4387802f85d60c7c01a834c80531c340148c53163e2ae44aa8c3d189a18ac1c587be805300a448d8b0d16462c545368b1b0eba09ec22388c480531c34017802900be01846258c430c560e2c3b940618eba1c643918f47044e11147a1895680bf1c34017802910b20e2c4a68ca704f6310a014caaf121600a42dd8599172500be5538c35128e00bc61c403195fe304c6048a9b1272303c017c2e103a100ae00c8913001f003c018800d076a012400c8093040a080c41e85ef0055003e018800f001a00bc1168019063e0ed40338ceb0f0d00be4c2800c801f02440498203001a0ed401880190bde003c24c805f005e11ba007c00d076a012400081c502e6148c00785450ec63ad40a18e18806b09943e14031809201fc04980190062012438686110002003418f84bd15fe0d341328ef507420202018c205070100a65578aa70eba2ae200ccf9500310076133834c8033003400c8cb700ed006600c843b022e07cc1908bfb006100667ca80850032077c0068019063e01243308639006a20d200ccf9500922414000804901260814048800d076a07cc07e8699149a079c5c7831f0cc2025c41a80690032175c2e681eb003a165c05781250d021a34091862f00c200a200ec1eb17ce13ec00e80bf092901a660080690e361cf438684bd0b2e0d945c985d6812f30040f583d5170d018604b838b00c21d5204bcc5116360e2c55a409385d60032048cf9700190216024890480fb2e1c298884880ef01244e240698b0e131c2b48c428093012431c803e80cf3e5c07e8cb7104e0f8465183fd05d50196114834c8057017c0158037861200da02fc091019200da01ac7c116aa000c01a405b912a061a024c04b040607cc024803f00b632dc27585571f2e2244074805d8a2207aa02dc001009201361bb822a80970bac01f4049807e0c7c848803f063e2e5c0f3800100aa01241bb8af88093235433b8c310e9a1c6c2318c04808f0ddc2e5403f8002100201bc7c7145900ce28887888063061c04980ab0512049a00ec4c3003900be1cb844108d6031c16b402b893211bc12c84408053073c0148df308463bda014c42f082a37d200ec7b704c5006e27582f102e5005e0ce81c10ac9003e831824b001e11ac1f0844c801f418c125846e801b198400b800d148e175419082f5014a011c01f400d801a00743308017005e003c16186511f2a04c408185210bd1003e000800d003608140fe8a4d005e003c7ca840104be00a408189e101b600aa017c001003a198400b84010a2e097c01785ef05861264001806f20fe0d1a017c001003a145c006840109922712014c3ef00b6148411280648037003400b8b970ca20dd47ca80010cc2100416189c4802f005c0148321022e07cc21d800d01ea000400e8b8b040a2fec33e8661030e17540ab80a5008e038c28b82a3024a15242fc85630226117c67b817b0902184400d85c9158e0e8404b401b803600bc3418b0e805f0e841d18dc71d46105c750401b805e050c00d402f9d623acc20b8dd68047008c75c4029801a00a440f402b944e286a014cf95002e184400680010802097c0408317040a10fc4e24019808e006412582d6802f00340148f95002e0c84622811708762fec3cd8b8b0baa0294290803b028d005e006881f001a005c098810300522fec5cb8f9d001e00047ca86610802097c01583f9078a13141128521066a0a84017402b80023e54006840104be005c5cb8bfb0262040c0148f9d001e016c1128521016a092c03b4017801a207c192802902423e540008017025a08140158aa9044a14840a0826b003200c2015c017025a3e54014829b0e9e099c0154017802e0c9401481210646195400e8f95001a0004081833300660eec63c82250a420b2424b822f036a00c404c814680670a6c68d874e80630e9c3e8809b04be23c42e788aa805f11dc200825f14aa29644308a5c80572ea4000800d0802097c40883250242005c02d86510cc2058c0a58c6700660132014c00d103e33fc68d8cb8803b003400e832117f61cea011c12f1d290076006881f005200745fd890d07921f7200ec001001a00a47ca882f00b60074200825f002e008c1468049077a0eec1df83c10b6200ac42e802f00ba019c2df8877128900be78b8ee30b7e019c02f402b8206061435f813118e20c640a68037009600c401785bf0055012e78b8f09084637f201bc03716790126011828d000210044f0848300d2016c12f885d0096012467f805d07ae019c2df8efe809313b428d8efd00923b7a034c12b1edd019e2938c2480bb2f545e7860717b9012e7808ee300930f5c02f4031987e30d43038c38805f00bc149837f0e3100be3908abc80572e742948c248053008c00e8001001a00bc018802b12f60d8402583cf057e00a40338f171dc60174042804901d616ec2938b4c8053219447880290b7e091a025c01d005e0034018806906c2))) (q (q (ReplayFast.packedGroup 6 0x22e04583710a1e3182045c08b01430dc405040a586f221ba050c37910d9025e4d584ab135d022e67e8371009a25a402a804d135e1d5c4d6406786e22f4a02fc23106a10176067836f1501013600b800d06ee0de444e404796761554083832b02320d441188092803719cc3f386250a6214bc4b789710a262cec2aa809300e2041c34d8ba6802f0ddc4b9400b8016000400b800b05d607dc0f38f97008a0c7c330805500be0284036801b00a6159c2c181ed0ea601342f5401b8ce61484112832c802f002c3308055014201b47a5800b000232dc00680bc8017002c00d83dd01c2002c00b801b00aa011c02e83aa808f197c340806d075a06fc039401b8016011c17c801b00ce140408182db00aa03ac43c401b8016011c17c88790a02040c16d80550ce607a42b585ff06aa1f3400d80a50e7901762fb82a9015d01463028878808f0eac005402d83fe07c40168109008e03ec3b74047863a05d434e403d896a03ba01cc3791055005e19d800b80aa19cc312800b0072005c11886e701162cec0ff89710b8600f41eb897d1ae235cc7a580e4802f00e400586730c4a01544bc86e7002e25f402389710a0a0f5c06340478cca133c33987c10bce0f3c30280510d8e1ae438c84190396342a01cc00b0ce6189406080470462022c0ff82730072149c4b8877d1a060172045c23119720b2434d8b9f0edd017602386730c4a1df432f86e701820154118850b01ba25f4247857b12de12841ea8d8f1e6e3c8c54e81a7007a0cc408740478ce61b9c4bc80c10a163e643a6871b11b625bc2fb87530d2e1994312805501c6023c023897d05fa03dc67d4047891e1d743b2862c801719cc31280550af6002c11886e70a22011c4b8852107ae3c9401e81ff0f3a09f42ba85b4808f19cc312800b04621df4023803d04e6297c164404780aa1b9c28886730115002e00589790ad21b9c28880470ce6189402a82fd0f8625bc1ea88e90bcd011e373851112f2011c4be88070e9a1d4c38d821b0d2e08dc21081e8801719cc31280550182025c005823101ba25f429186e700ba36542478f371e96128206ec6730c4a0bf4137808b8bce07a40f383da801701540748673018225e404b86130e9a1c6c2b486e70c0225bc29187530d2e1894038800b1e5e0fec088897d05fa044c04580dd03e233ea089c1c503523ada088c569091e1d742c08f370c5a079c1e782db04ee092c0a2410f8cbe1dbc3c18494821308b4176827480eb17c417581f70f823e6c03a80028193093c34040bd817a14c40644031863e2e5c0fb80311f2d03e607c8542813306cc04c410386f20dc443a401785fa17c4006805512f215a43328109093218dc2fd8103042e0adc67d801720fe13ac1368677043a31aa081c00d12f219942b4867309de01540f3810312e214141eb85850ced0426006867305fa17c44b7810905620adc83f826d0a5a30ec7cd8970821300344bc86650ce613bc2f881e7020625c428286ea820707fc0f8800d0126144c7cd869500050396006867309de01544b7848b07aa0392074c0e9018103ee34d8aba81ef079c61881e881eb1a6c5cf40ed8a5225ba075c35503d103a6293897081cb179c16381e881c72bdc1b58a8081c30dc429c40c186ee0302032c32900c90366047847901b205fa06ec0710d4d01462f587530d2e086c3a6871b0cc615a423186c716fa1f9430285a70b4a0144808824281b7323c4d340d981c22b9a01fc03f06ce0dc44af40d38492043a061c5eb0ea61a5c3a6872f0cc630c42ff8355118a189c12980c281a317ec11c40cf919e14ac3ec40cb82da1542064c37706f2226a063cd330c2503061b88974817b0ddc3e940b98a621f9a05bc569047a08fc4048462816b0dc44dd40b386f213f443540a58e360e92050c00d0d41026e0108b9080e312bc074406187ce0d22015c02b0509017632d86b68097012c02e809b00c2133434f406180c2026c02e804b0ce618945b78cbf04622e2413980cf00e1026e02e804b0ce625bc4bc8665105e1b9c4be8511014217f40f44099823212d4642407b88a615b444785a5077201ea04bc4f506d62682042c6530a9e04d202ec08509d60eac02e8673105e025c0308791111a006c20183ed01f602541cd867f032d025e06b8f92812b0fb41f2860a80bb0174042c3ab010a0be42fa815505fe02ca042c673015e20bc05b80b50756018402580c10e76025405280910e9a1cbc53f8acb01962b14303856d0a82021204ac73b105e128422480970192407c04a801502021bf404d4097905e09fc39d8097033e26941a74097905e1cec166865d0302000c08080fb0d020e6c0a8809701320e4a05bc3dd015d02d6057882f07560b6c06083dd03ea13e41aa8298816724dc2fa865d13f21d82057c04b01530dc42ee40a59712028e17986168137114408086d481330ca40f240978cfe184434983e507da162c34d860d0a46002c79e82210b91024e2aa8b3b095a144c60a89e3020d016e193847b03b6016a048c5eb0c2621ca033c50910d10186025806700c20dc4048406180ce012c030406780ce0f74200409192ba14a44b04085926614a44924077977e153c636406986f2137a033c04b08ae0d742ee406186ba2f4a02fc00d06ee0de4452404981f20c7c33081f701521254173883e806b03fc44f4027804e157a018c7b70eb5) (ReplayFast.packedGroup 6 0x3d94092870d01ae021a01bc36d132900b60028037000e017c02480070b220f7401687d506da191201bc00712ed00b6463836d1335006624580190a6a00b4296808a805b144c3e084ad1ec2138a004c51319e900160328049005a0024026830700ce17b41628005006e00ec595404d87ba145c02b8093138a0f7402b80930216145c079865d0be61c343088cb30d010026024802d07ba145c003885300120222016c049005a0c1c002807b07ee127c026402d80920f7403d8f9500fe3e5403e805b00ae3e542f983e70a0e0a345f3870d0c22344c0b78c0f127230245a3802d153501ee02483dd009201ec04040898a5e2f1a040c007035501ee0038591180100b61fd802c80f3020446c405f80be237a024c07b009201e4042c37910cd01ee03d807900920dc44c3407b808e20bc03c8049010a011c03d807900aa0124044898d1316181428784ab0a9a1c4a044c37100f102161b8899080f701247ca805709dd01e60248f95168d01c61b880a4809301e4417804880cf2dbc10380708093019c0248371135d01e60338075800e0dc44d440318062270a038c23119721a6c5d380a6808301044b64067800e3e540248c13105e3002024c04906f201247ca80ac80bf0db44e040499f2a017c02488d906e221ba024c05f00e2030403880c700e2019c02f807100ea187402b80b500f2181405e81650cc612e402a804909d60244255874d0ea6121c0f4872f04361a5c03d407986e226da03ac0070f5101c602f8f95015e017c7ca8007183a01c4387861d00ae241c6128aa3095a250454a8aad073a17cc1f3840f0c12053c07881e7188e30ac36f8223106501c602f8f95000e3074291870f00922ab202fcf9500be01ae469837110d9017e02f801700cb3e54654405f808e123c30e8f9500ae017c4d8850b1366187404b405f9f2a0dc460b861d00ae017c604848f0b8a1814313873d0dba14a43878a91170e103c1f380850be603c40a78a6503ce0c6c54d405f891e18ac3b180191811015e5c480a3075501260388d2100f20312023c00713523e541b88045800e3002018c371187d00b613d8ee8803318140a9400f992a26a2005c00b110e149c64d400b936a0da458140078062003c032831f1f2a001c005857b003232dc1758f9701fe00b40fb834d04ce271407c804909320cda00cc065063e096c032804505d60c7c0188f97069a099c11a80b71f2a002c0078661000e15ec00c84d1066e01f41f084990712259435a909a808b019418f80070af6176c032831f000e15ec7cb82eb069a0414035403180ca0c7c7ca80070016000401882eb1f2e03fc0f3804503ee234c04480470be21e4c1a6404580ca0c7c003857b113d00c60038065008a0c7c2bd80570062176a02bc00700ca003c02280011f2a002c2bd805700ea0bac2c681e7008d015e00780451676001c032831f0af6227c175404581a2019418f800700be0112023c0d30e1a011c06d81cd00ae2c8a022c065063e001c2bd82eb008a227a023c8a311d6011c47140898b820222007c0b7001d036e1b98b1a81130dcc58a400f9f2a0194003800b001e32dc044837311fd003e7ca80070016003c1b9895881a72c7c1b988e680af015c58a40d19f2e019205bc00100c9008e011899c80cb3e540058065015b0db44d840ab86da2742050c36d131d02061b689b880cb3e54003800b11a5007e18f801f1f2e017e01581f705d5015e2e9866b0c0a02dc39f862904a6034a023c04708c5007e18f802d003e064c6848035869a12dc1a780ab023d00b618f82eb006a3e5a00fc01f00570d3c1a68cb100ad008e29787ee804315143b184a1002605cc2918f34800f02840038f9500162f041ee807e800f0284015859100160f74004833b000d002600680cf0aaa2cec02f8106800f0f7403e8009000e0c1c24c85ef006e0014220844d004202b2003c009001a15ec1ee8907097a00b43158c130e1a18441cf8241067a020403281b7000a001c74f8a8d00450196004857b07ba1844040800d120e12f4016862b18261c341cf8241067a057c74f83ab000f0b6c16686291dde1cfc1bd8007047e2abc53c85a9151d00261188cad09e2002408f404d96961352016c95718a2215c4e9804d157900ae7ca80a10016036c54a806500560be41598cfb005a0ea2015c969120e2a5403284ad073a197c006857b01ba184438684bd1b3a00ac4e682c904521bbc07880d081bb0eac11884ad073a0c141798f7101ba193436b8b9b02f10376256839d0cbe2a7406e876b0db2101c0bc40dd895a0e7418e80f50ddd019629180650165036e0058aac815b047c2a4862312a602b2068c9b118122a6c49c85690909033e1ee809281433e5405040cb93460da457a40c3962a0da44e440b380e21a9c1f48101028902be65d8b068143002c00689b100162aca045c38715d5017e19580df00bd01360f780ca808f1c6438d8f470e7a18142dc84da8027004c617864b16d1002e02680010016038402683dd0115002e026808b001615ec05084eb07ba011c10980af00e202cc59d8555020e037c3b640b386e202ca023c08b009a02841ee804706e213f44cf40a181420dc400588ed009a022c1b883dd008e33f402a87950e9a1cbc1cf85dd135a030c4d78307093217bc068863a81871ef4061408b809a000404540c786e2036a05ec3711501)) (q (ReplayFast.packedGroup 5 0x11c0088f95000a20bc004801702e6148c0078545007612840108f350206123c042403b83f202ca018c5250a0600142fa865d00121a4c7c38031017e08341818025080a101c65c834b09cd00e6386810300a200e2019c69b004a014c0b0803c806317d43654023965e17d4106815503ae010c3ac82b480372cbc012820d076d00562fa8015041a02345d940198bea2cbc5a1801901f6009200cc5f5041a0fb40aa401180123e54008401780e201e2008c05d1529003e39287628017016402f4009801220bc0074009802200140058517003608cc00c801704021334025897d12f200241e8897109de07a413c835880330014005801b0466004428b84d3000a002c00d82330022145c011896f002e133402085e70cd6006427740238022002c28b8005002e133400d82330082179c302820119f60f44277868705b609e42e286291026316200dc00b002200ec00d802300760044005851712de145c05c4023802e00ec008800b0a2e00243f3852f0115005e008800b0a2e00ec00388f280170014005805500460804266804b002e023c3688030802f002c0028023002e133402a8031818225f4373897903d2142c2d18f988047002c0038843000e19cc018866300aa07a42ff867300461dd4019848f0de5002e002800b008a01247ca80ed015d01260028011001613341008f950092149404d83b6808b080447785f50f5e08a41168c0d051d005e2fa82010f5e08b411488ef0fb60a3a005c007007623cc00881df000e002a008c005002217c417e801704021ee200bc017000e213c00885010009005e00b8011000a29a42b987c90be20bf410082b7008615c4012826f11fa1f2c0738b30802f3e540224011800a003c1008f95002e012c0088ca8802f003c7ca8005099a080400884ef0082134c2e28017024a33ec2f382db0c0a013411285210c223cc41fd80eb019501361f38076802f003c7ca80050022013400b807e809b0014100804987ce330a020c979018500462fa8010801f001c007803b86760012011c9b506e23072008c65d040223bc3d78c3b0d01001600880170009004602483dd000a02a402483dd0046001407085f307ce344c23680111532420a011c075000b008c002802d9f2a1892011c04907ba008a001cb550005008e0028f95004600b401d80411f2a01f2020c5f31a320f9c6898041129211b2020c3a9008211b201dc0490076033c7ca80f3000a00b448280cf021619742f98b17010500f6195803c807700147ca803b00471da41b6802280770eb4024802d0076258c0df849907ce04347da8010807701240168f95000a234c0df80ab00e6028403085df0756) (q (ReplayFast.packedGroup 4 0x74417830f0c22027404f80cd00120e8403740098cfa20a40278605164100160018007000a00bc1754005801200140038851199600240038003063e00144288bab06fa04c2002c003001e0014006800700220c3c8338f950016004e036809f00aa009a005c009000e110c00140078006003400380051f2a002a008c20b05d500260048003063e00347cb802b03f60baa007cf970005002600480028017215446f83731619002618f800d003e3e5c07e803505d500160008003801e002400280070022004c28b800b0c4a19742fa86cb0006409c0de8a7b0c3e191a001c0070012003c0098517001600142fa80110d9608343128501165e19742b78003021600cc65c80d519fd004e00380091f2a002c00880050bea2c5c32e80c9000717d42b7816b0cba1a040d680028023001402385f50cba002458b8f950c4a140434080390c220332007c005008e2cbc0048f950c4a140400785f50cba004458b80150ade05ac00b84a1002602ec38580950061005e2fa856f02d606b41b080d90a4a026400d40158012011c00285f5162e2cbc7ca86250a02003c01180190a4a140c04d802506c21284009825101623cda009c017002602142478489006e060a007c00f001200b2007c0471f2a003c0048005137a13dc276851b002a1d0405f8062801f) (ReplayFast.packedGroup 2 0x706b60d9c7ca8005001200040014009801a26c2001c00300d2259c0354007800e3e540018a3a800f000c01f4005800a00340018028800b2134001c009000a001c0018ccb10a1000e001800d063e0014175801d000e00047ca8011061e004a004c007000600340088005063e19f4169800105d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32283 : (runProg 6 (evenMask 217) (s32283,get4 s32283 0) p32283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h64 h69 h76 h94 h95 h100 h103 h109 h116 h117 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s32283 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4962 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,(R Z5448 u100 100),Z903,Z903⟩,⟨Z1788,(R (R Z5826 u45 45) u109 109),Z1788,Z1788⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨Z268,Z5091,Z268,Z268⟩,⟨Z1046,(R Z5538 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6048,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7265,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z484,(R Z5221 u127 127),Z484,Z484⟩,⟨Z1223,(R (R (R Z5631 u45 45) u109 109) u127 127),Z1223,Z1223⟩,⟨Z2254,Z6336,Z2254,Z2254⟩,⟨Z3663,(R Z7775 u95 95),Z3663,Z3663⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5351 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5727 u45 45) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6652,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4987 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5467,Z938,Z938⟩,⟨Z1827,(R Z5843 u117 117),Z1827,Z1827⟩,⟨Z2885,(R Z6892 u95 95),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),Z5124,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5569,Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u103 103),Z6120,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3372,Z7436,Z3372,Z3372⟩⟩,⟨⟨(R Z543 u76 76),(R Z5255 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5651 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6420,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3782,Z7808,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z746 71),Z5383,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1611 28),(R Z5748 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2623,Z6723,Z2623,Z2623⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5030 u45 45) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z5490 u117 117),Z970,Z970⟩,⟨Z1894,(R Z5863 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7036 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5144 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5589 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z6200 u95 95),Z2171,Z2171⟩,⟨Z3469,(R Z7562 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5296,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1347 28),(R (R (R Z5680 u45 45) u100 100) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2427 u45 45),(R Z6488 u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3829⟩,⟨⟨(R Z805 u76 76),Z5406,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5773 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2670,Z6761,Z2670,Z2670⟩,Z4686⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5071,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z989,Z5510,Z989,Z989⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7200 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5184,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z5608,Z1197,Z1197⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3570,(R (R Z7658 u95 95) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5320,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1401 28),(R (R Z5701 u100 100) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6592 u95 95),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),Z5428,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5791 u45 45) u109 109),Z1743,Z1743⟩,⟨Z2686,Z6811,Z2686,Z2686⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4967 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R (R Z5453 u100 100) u127 127),Z907,Z907⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5830 u45 45) u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2837,Z6864,Z2837,Z2837⟩⟩,⟨⟨Z289,Z5096,Z289,Z289⟩,⟨(R (R Z1072 u69 69) u117 117),Z5549,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2041,(R Z6068 u95 95),Z2041,Z2041⟩,⟨(R (R Z3234 u61 61) u64 64),Z7273,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5231 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1227,Z5638,Z1227,Z1227⟩,⟨(R u12 Z2258 12),Z6352,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3696,(R Z7781 u95 95),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R Z5357 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R (R (R Z5731 u45 45) u109 109) u127 127),Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6668 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4992 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R Z5472 u127 127),Z945,Z945⟩,⟨Z1831,(R Z5847 u117 117),Z1831,Z1831⟩,⟨(R (R Z2900 u54 54) u64 64),Z6920,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5128 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,(R Z5576 u127 127),Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z6140,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,(R Z7456 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z548 12),(R Z5267 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1276 121),(R Z5656 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6436,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3789,(R Z7821 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5391 u45 45) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5754,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2638,Z6733,Z2638,Z2638⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5034 u45 45) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z5496,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5867 u127 127),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2952 121),Z7048,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5154,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5593 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z6216,Z2186,Z2186⟩,⟨Z3503,(R Z7598 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5303 u117 117),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1359,(R (R (R (R Z5686 u45 45) u100 100) u109 109) u127 127),Z1359,Z1359⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6508,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3854⟩,⟨⟨(R Z810 u76 76),Z5410,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5778 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z6784 u95 95),Z2674,Z2674⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z179,Z5078,Z179,Z179⟩,⟨Z1002,Z5516,Z1002,Z1002⟩,⟨(R Z1972 u110 110),Z6000,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3022 57),Z7223,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5191 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,(R Z5613 u117 117),Z1205,Z1205⟩,⟨(R Z2241 u123 123),Z6284,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3609,Z7672,Z3609,Z3609⟩⟩,⟨⟨Z654,(R (R Z5332 u45 45) u109 109),Z654,Z654⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5705 u100 100),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u57 Z2509 57),Z6608,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4062⟩,⟨⟨Z871,Z5432,Z871,Z871⟩,⟨Z1756,(R (R (R Z5795 u45 45) u109 109) u127 127),Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4978 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z911,Z5458,Z911,Z911⟩,⟨Z1819,(R (R (R (R Z5834 u45 45) u109 109) u117 117) u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6872 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),Z5102,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,(R Z5558 u127 127),Z1076,Z1076⟩,⟨Z2049,Z6084,Z2049,Z2049⟩,⟨Z3322,(R Z7285 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z497 12),Z5237,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1231,(R Z5643 u117 117),Z1231,Z1231⟩,⟨(R u12 Z2262 12),Z6376,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3742,(R Z7791 u95 95),Z3742,Z3742⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5362 u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,Z5736,Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6688,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R (R Z5481 u45 45) u109 109),Z952,Z952⟩,⟨Z1835,(R Z5851 u127 127),Z1835,Z1835⟩,⟨Z2908,Z6955,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5134 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R Z5580 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z7467,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z553 12),(R Z5276 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5665 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6452,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3805,Z7829,Z3805,Z3805⟩⟩,⟨⟨Z782,(R (R Z5395 u45 45) u109 109),Z782,Z782⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5764 u45 45) u109 109) u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6746 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R (R Z4630 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z5502 u127 127),Z980,Z980⟩,⟨Z1925,(R (R Z5871 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z7073 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5168 u45 45) u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R (R Z5597 u100 100) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6232,Z2196,Z2196⟩,⟨Z3527,(R Z7621 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z621 u45 45),(R Z5308 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5691 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2459,Z6524,Z2459,Z2459⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,(R Z5782 u127 127),Z1715,Z1715⟩,⟨Z2678,Z6789,Z2678,Z2678⟩,Z4722⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5082,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1019 u116 116),(R Z5522 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1981 7),Z6016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7257 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z5208,Z440,Z440⟩,⟨Z1212,Z5620,Z1212,Z1212⟩,⟨Z2245,Z6300,Z2245,Z2245⟩,⟨Z3632,(R Z7697 u95 95),Z3632,Z3632⟩⟩,⟨⟨Z663,Z5342,Z663,Z663⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5710,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u121 Z2541 121),(R Z6622 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4254⟩,⟨⟨Z891,Z5438,Z891,Z891⟩,⟨(R Z1760 u100 100),(R Z5810 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2813 126),Z6838,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R Z5463 u127 127),Z915,Z915⟩,⟨Z1823,(R Z5839 u117 117),Z1823,Z1823⟩,⟨(R (R Z2876 u103 103) u127 127),Z6878,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5115 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1088,(R (R Z5563 u45 45) u109 109),Z1088,Z1088⟩,⟨Z2070,Z6104,Z2070,Z2070⟩,⟨Z3337,(R Z7298 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z535,(R Z5243 u117 117),Z535,Z535⟩,⟨Z1235,(R Z5647 u117 117),Z1235,Z1235⟩,⟨Z2280,Z6400,Z2280,Z2280⟩,⟨Z3775,Z7798,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5374 u45 45) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1574,Z5741,Z1574,Z1574⟩,⟨(R Z2612 u116 116),(R Z6704 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5013 u45 45) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,(R (R Z5485 u45 45) u109 109),Z966,Z966⟩,⟨Z1871,(R Z5858 u117 117),Z1871,Z1871⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7001 u95 95),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z5138,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5584,Z1129,Z1129⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z3427,(R Z7488 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5290 u45 45) u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1339 u94 94),(R (R Z5671 u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2418,Z6472,Z2418,Z2418⟩,⟨Z3824,(R Z7848 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z798,Z5401,Z798,Z798⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u123 123),Z6756,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R (R (R Z4646 u45 45) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),Z5506,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u123 123),Z7194,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z387,Z5176,Z387,Z387⟩,⟨(R Z1177 u95 95),(R Z5604 u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,Z6248,Z2220,Z2220⟩,⟨Z3545,(R Z7632 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z631,Z5314,Z631,Z631⟩,⟨(R u28 Z1396 28),(R Z5696 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2487,(R Z6576 u95 95),Z2487,Z2487⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R (R Z5423 u45 45) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1728,Z5786,Z1728,Z1728⟩,⟨Z2682,Z6793,Z2682,Z2682⟩,(R (R Z4913 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5087 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5530 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6032,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R Z7261 u95 95),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z472,Z5216,Z472,Z472⟩,⟨Z1219,(R (R Z5626 u45 45) u109 109),Z1219,Z1219⟩,⟨Z2250,Z6320,Z2250,Z2250⟩,⟨Z3647,(R Z7770 u95 95),Z3647,Z3647⟩⟩,⟨⟨Z683,Z5347,Z683,Z683⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5716 u127 127),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2556 u117 117),Z6636,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4318⟩,⟨⟨Z897,(R Z5442 u127 127),Z897,Z897⟩,⟨Z1765,(R (R Z5820 u45 45) u109 109),Z1765,Z1765⟩,⟨(R Z2821 u117 117),(R Z6852 u95 95),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4964,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,(R Z5449 u100 100),Z904,Z904⟩,⟨Z1790,(R (R (R Z5827 u45 45) u109 109) u127 127),Z1790,Z1790⟩,⟨Z2829,Z6858,Z2829,Z2829⟩⟩,⟨⟨Z269,Z5092,Z269,Z269⟩,⟨Z1047,(R Z5541 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6052,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z7266,Z3231,Z3231⟩⟩,⟨⟨Z485,Z5222,Z485,Z485⟩,⟨Z1224,Z5632,Z1224,Z1224⟩,⟨(R u12 Z2255 12),Z6340,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3668,(R Z7777 u95 95),Z3668,Z3668⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5353 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5728 u45 45) u109 109) u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6656,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4989,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5469 u117 117),Z940,Z940⟩,⟨Z1828,Z5844,Z1828,Z1828⟩,⟨Z2888,Z6909,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z5125,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5570,Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u103 103),Z6124,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3373,Z7437,Z3373,Z3373⟩⟩,⟨⟨(R Z544 u76 76),(R Z5256 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5652 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6424,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3783,(R Z7810 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z749 71),Z5388,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1612 28),Z5750,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2632,Z6725,Z2632,Z2632⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5031 u45 45) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z972 28),Z5491,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1895 u45 45),(R Z5864 u117 117),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z2946 57),Z7038,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z5145,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5590 u45 45) u100 100) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6204,Z2177,Z2177⟩,⟨Z3498,(R Z7569 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5297 u127 127),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1349 28),(R (R (R (R Z5683 u45 45) u100 100) u109 109) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2434,Z6492,Z2434,Z2434⟩,Z3830⟩,⟨⟨(R Z806 u76 76),(R Z5407 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5775 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z6762 u116 116),Z2671,Z2671⟩,Z4698⟩⟩,⟨⟨⟨Z160,Z5073,Z160,Z160⟩,⟨(R u28 Z990 28),Z5511,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1966,Z5984,Z1966,Z1966⟩,⟨(R u57 Z3019 57),Z7215,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5185,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R (R Z5609 u45 45) u109 109),Z1198,Z1198⟩,⟨(R Z2236 u123 123),Z6272,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3589,(R Z7659 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5321,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R Z5702 u100 100) u117 117),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6596 u95 95) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3884⟩,⟨⟨(R u65 Z856 65),Z5429,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R (R (R Z5792 u45 45) u109 109) u117 117),Z1744,Z1744⟩,⟨Z2692,Z6812,Z2692,Z2692⟩,(R (R Z4929 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4968,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5454,Z908,Z908⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5831 u45 45) u109 109) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2839,Z6865,Z2839,Z2839⟩⟩,⟨⟨Z290,Z5099,Z290,Z290⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5550 u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2042,Z6072,Z2042,Z2042⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨(R Z489 u76 76),Z5233,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1228,(R Z5639 u117 117),Z1228,Z1228⟩,⟨Z2259,Z6356,Z2259,Z2259⟩,⟨Z3712,(R (R Z7785 u95 95) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z713 7),(R Z5358 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z5732,Z1557,Z1557⟩,⟨Z2592,Z6672,Z2592,Z2592⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4994 u45 45) u100 100) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z947,(R Z5477 u117 117),Z947,Z947⟩,⟨Z1832,(R Z5848 u117 117),Z1832,Z1832⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6923 u95 95),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5131 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R Z5577 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2093 57),Z6144,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3382,(R Z7457 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5269 u45 45) u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1277 121),(R Z5660 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6440,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3800,Z7823,Z3800,Z3800⟩⟩,⟨⟨Z774,(R (R Z5392 u45 45) u109 109),Z774,Z774⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5759,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2651,(R Z6739 u95 95),Z2651,Z2651⟩,Z4582⟩⟩,⟨⟨⟨Z88,(R (R (R Z5035 u45 45) u109 109) u127 127),Z88,Z88⟩,⟨Z976,(R Z5498 u127 127),Z976,Z976⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5868 u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),Z5155,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),Z6220,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3505,(R Z7599 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z568 12),Z5304,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1381,(R Z5687 u100 100),Z1381,Z1381⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,Z3858⟩,⟨⟨Z811,(R Z5411 u127 127),Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z5779 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,Z6785,Z2675,Z2675⟩,(R (R Z4717 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5079,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1008,(R Z5517 u117 117),Z1008,Z1008⟩,⟨(R Z1974 u110 110),Z6004,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3029 57),(R Z7225 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5192 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1207,Z5615,Z1207,Z1207⟩,⟨Z2242,(R Z6288 u116 116),Z2242,Z2242⟩,⟨Z3610,(R Z7680 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u46 Z656 46),(R Z5336 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1407 28),(R (R Z5706 u100 100) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2512 57),Z6612,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4130⟩,⟨⟨Z877,Z5433,Z877,Z877⟩,⟨Z1757,Z5800,Z1757,Z1757⟩,⟨(R (R Z2743 u54 54) u61 61),Z6825,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4944 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4979 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z912,(R Z5460 u117 117),Z912,Z912⟩,⟨Z1820,(R (R Z5835 u45 45) u109 109),Z1820,Z1820⟩,⟨(R (R Z2873 u117 117) u127 127),Z6874,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R Z5103 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1077,(R (R Z5559 u45 45) u109 109),Z1077,Z1077⟩,⟨Z2052,Z6092,Z2052,Z2052⟩,⟨Z3326,(R Z7288 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5239 u45 45) u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1232,Z5644,Z1232,Z1232⟩,⟨Z2269,Z6380,Z2269,Z2269⟩,⟨Z3754,(R (R Z7792 u95 95) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5365 u45 45) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1568,(R Z5737 u127 127),Z1568,Z1568⟩,⟨(R Z2608 u116 116),(R Z6694 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5008 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5482 u45 45) u109 109),Z958,Z958⟩,⟨Z1836,Z5854,Z1836,Z1836⟩,⟨Z2914,Z6974,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),(R Z5135 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R Z5581 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6168,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,Z7473,Z3388,Z3388⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5285 u45 45) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1322,(R (R Z5668 u100 100) u117 117),Z1322,Z1322⟩,⟨(R u46 (R Z2370 u45 45) 46),(R Z6460 u95 95),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3806,(R Z7832 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z787,(R (R (R Z5396 u45 45) u109 109) u127 127),Z787,Z787⟩,⟨Z1659,(R (R Z5765 u45 45) u109 109),Z1659,Z1659⟩,⟨(R (R Z2661 u116 116) u123 123),Z6749,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R (R (R Z4633 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R Z5503 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u46 Z1926 46),(R Z5872 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),(R (R Z7143 u95 95) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5170 u45 45) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5600 u45 45) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6236,Z2207,Z2207⟩,⟨Z3528,(R Z7625 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z5309 u117 117) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z5693 u100 100),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2461,(R Z6528 u116 116),Z2461,Z2461⟩,Z3862⟩,⟨⟨(R u65 Z840 65),(R Z5417 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5783 u117 117),Z1723,Z1723⟩,⟨Z2679,Z6790,Z2679,Z2679⟩,Z4908⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5083,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z5524 u45 45) u100 100) u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7258 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z452 12),Z5209,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1213,(R Z5621 u117 117),Z1213,Z1213⟩,⟨(R u12 Z2246 12),Z6304,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3642,(R Z7701 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z5344 u45 45) u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5713 u117 117),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u121 Z2542 121),(R Z6624 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4298 u117 117)⟩,⟨⟨Z892,(R Z5439 u117 117),Z892,Z892⟩,⟨(R Z1761 u100 100),(R (R Z5817 u45 45) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6848 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4983 u45 45) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z5464,Z916,Z916⟩,⟨Z1824,Z5840,Z1824,Z1824⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6879 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z5116,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5564 u45 45) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2071,Z6108,Z2071,Z2071⟩,⟨Z3351,(R Z7390 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z538,Z5245,Z538,Z538⟩,⟨(R u57 Z1242 57),(R Z5648 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u100 100),Z6404,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3776,Z7799,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z736 71),Z5376,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1577,Z5744,Z1577,Z1577⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R (R Z5486 u45 45) u109 109),Z967,Z967⟩,⟨Z1874,(R (R Z5859 u117 117) u127 127),Z1874,Z1874⟩,⟨(R Z2928 u128 128),Z7010,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5140 u45 45) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5585 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2141 46),Z6184,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3428,(R Z7499 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R (R Z5291 u45 45) u109 109) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5672 u45 45) u100 100) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2423 u45 45),Z6476,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3826,(R Z7849 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z799,(R Z5402 u127 127),Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5770 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6757,Z2667,Z2667⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5061 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R Z5507 u127 127),Z986,Z986⟩,⟨Z1951,Z5968,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7197,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5178,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5605,Z1182,Z1182⟩,⟨Z2222,Z6252,Z2222,Z2222⟩,⟨Z3546,Z7639,Z3546,Z3546⟩⟩,⟨⟨(R Z646 u69 69),(R Z5315 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5698 u100 100) u117 117),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2489,(R Z6580 u95 95),Z2489,Z2489⟩,Z3875⟩,⟨⟨(R u65 Z849 65),Z5425,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5787 u127 127),Z1729,Z1729⟩,⟨Z2683,(R Z6804 u116 116),Z2683,Z2683⟩,Z4914⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5088,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R Z5531 u100 100) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6036,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z7262 u95 95),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z473,(R Z5218 u117 117),Z473,Z473⟩,⟨Z1220,(R (R (R Z5628 u45 45) u109 109) u117 117),Z1220,Z1220⟩,⟨(R u12 Z2251 12),Z6324,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3649,(R Z7771 u95 95),Z3649,Z3649⟩⟩,⟨⟨Z689,(R Z5348 u117 117),Z689,Z689⟩,⟨Z1461,Z5723,Z1461,Z1461⟩,⟨Z2560,Z6640,Z2560,Z2560⟩,Z4319⟩,⟨⟨Z899,(R Z5444 u100 100),Z899,Z899⟩,⟨Z1773,(R (R Z5821 u45 45) u109 109),Z1773,Z1773⟩,⟨Z2825,(R (R Z6854 u95 95) u116 116),Z2825,Z2825⟩,(R (R Z4958 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4965 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R Z5451 u100 100),Z905,Z905⟩,⟨Z1791,(R (R (R Z5828 u45 45) u109 109) u117 117),Z1791,Z1791⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨Z270,(R (R Z5094 u45 45) u109 109),Z270,Z270⟩,⟨Z1049,(R (R Z5543 u45 45) u109 109),Z1049,Z1049⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z7267,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z486,(R Z5223 u100 100),Z486,Z486⟩,⟨Z1225,(R Z5634 u117 117),Z1225,Z1225⟩,⟨Z2256,(R Z6344 u116 116),Z2256,Z2256⟩,⟨Z3689,(R Z7778 u95 95),Z3689,Z3689⟩⟩,⟨⟨Z705,(R (R (R Z5355 u45 45) u100 100) u109 109),Z705,Z705⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5729 u45 45) u109 109),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2584 u58 58),Z6660,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4342⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4990 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z5470,Z942,Z942⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,⟨Z2897,Z6911,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z321 71),(R Z5126 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1106,(R Z5571 u127 127),Z1106,Z1106⟩,⟨(R (R Z2079 u100 100) u103 103),Z6128,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩,⟨⟨Z545,(R (R Z5260 u45 45) u109 109),Z545,Z545⟩,⟨(R u121 Z1271 121),(R Z5653 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6428,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3784,(R Z7813 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R Z754 u95 95),(R Z5389 u127 127),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1614,(R Z5752 u127 127),Z1614,Z1614⟩,⟨Z2634,Z6726,Z2634,Z2634⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5032 u45 45) u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z5492,Z973,Z973⟩,⟨(R Z1897 u45 45),(R (R Z5865 u117 117) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7044 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z5150,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5591 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6208,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3500,(R Z7576 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z564 12),(R Z5299 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1352,(R (R (R Z5684 u45 45) u100 100) u109 109),Z1352,Z1352⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6500 u95 95),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3833⟩,⟨⟨(R Z807 u76 76),(R Z5408 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),Z5776,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,Z6763,Z2672,Z2672⟩,Z4702⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5075,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z997,(R (R Z5513 u45 45) u109 109),Z997,Z997⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z7220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5187 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,Z5610,Z1200,Z1200⟩,⟨(R Z2238 u123 123),Z6276,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3591,(R Z7665 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z652,(R Z5323 u117 117),Z652,Z652⟩,⟨(R u28 Z1403 28),(R (R Z5703 u100 100) u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6600 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3885⟩,⟨⟨Z859,(R Z5430 u127 127),Z859,Z859⟩,⟨Z1746,(R (R Z5793 u45 45) u109 109),Z1746,Z1746⟩,⟨Z2735,Z6815,Z2735,Z2735⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4971 u45 45) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R Z5456 u45 45) u109 109),Z909,Z909⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R Z5832 u45 45) u109 109) u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2850,(R Z6867 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z292,Z5100,Z292,Z292⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5551 u45 45) u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2044,Z6076,Z2044,Z2044⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩,⟨⟨(R Z490 u76 76),(R Z5234 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1229,Z5641,Z1229,Z1229⟩,⟨(R u12 Z2260 12),Z6360,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3713,(R Z7787 u95 95),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R Z5360 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,(R Z5734 u117 117),Z1560,Z1560⟩,⟨Z2596,Z6680,Z2596,Z2596⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,Z5479,Z948,Z948⟩,⟨Z1833,(R (R Z5849 u117 117) u127 127),Z1833,Z1833⟩,⟨(R (R Z2904 u54 54) u64 64),Z6935,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z5132 u100 100),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1121,Z5578,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6148,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,(R Z7458 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z551 12),Z5271,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1279 121),(R Z5661 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6444 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3801,(R Z7825 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5393 u45 45) u109 109) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5761 u45 45) u109 109),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2655,Z6743,Z2655,Z2655⟩,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),(R Z5499 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5869 u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7059 u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),Z5163,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5595 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z6224,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3519,(R Z7601 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z599,Z5305,Z599,Z599⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z5688 u100 100),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R u46 Z2456 46),Z6516,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R Z5413 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5780,Z1706,Z1706⟩,⟨Z2676,Z6786,Z2676,Z2676⟩,(R (R Z4718 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5080 u45 45) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),Z5519,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1975 u110 110),Z6008,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3030 57),Z7226,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5200 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1209,(R Z5616 u127 127),Z1209,Z1209⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3613,(R Z7683 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5340 u100 100),Z657,Z657⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5707 u100 100) u127 127),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u57 Z2518 57),Z6616,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4182⟩,⟨⟨Z879,(R (R Z5435 u45 45) u109 109),Z879,Z879⟩,⟨Z1758,(R Z5807 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2809 126),(R Z6827 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4980,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z5461,Z913,Z913⟩,⟨Z1821,(R (R (R Z5836 u45 45) u109 109) u127 127),Z1821,Z1821⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6876 u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z5107 u45 45) u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1079,(R (R Z5561 u45 45) u109 109),Z1079,Z1079⟩,⟨Z2053,(R Z6096 u116 116),Z2053,Z2053⟩,⟨Z3328,(R Z7292 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z503 12),Z5241,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1233,Z5645,Z1233,Z1233⟩,⟨Z2271,Z6392,Z2271,Z2271⟩,⟨Z3756,(R Z7793 u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z723 7),Z5370,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1569,Z5738,Z1569,Z1569⟩,⟨(R Z2610 u116 116),(R Z6696 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z4389 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5483 u45 45) u109 109),Z961,Z961⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨Z2920,Z6978,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z337 7),(R Z5136 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R Z5582 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6172,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z7483,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5287 u45 45) u109 109),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5669 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2401,Z6464,Z2401,Z2401⟩,⟨Z3809,Z7843,Z3809,Z3809⟩⟩,⟨⟨Z788,Z5397,Z788,Z788⟩,⟨(R u1 Z1663 1),(R (R Z5766 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6751,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R (R (R Z4634 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R Z5504 u117 117),Z983,Z983⟩,⟨Z1928,Z5956,Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7165 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5171 u45 45) u109 109) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5601,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,Z6240,Z2212,Z2212⟩,⟨Z3530,Z7626,Z3530,Z3530⟩⟩,⟨⟨(R Z625 u45 45),Z5310,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5694 u100 100) u117 117),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2463,Z6532,Z2463,Z2463⟩,Z3863⟩,⟨⟨(R u65 Z843 65),(R Z5419 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5784 u117 117),Z1724,Z1724⟩,⟨Z2680,(R Z6791 u116 116),Z2680,Z2680⟩,Z4910⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5085,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5527 u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6024 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u28 Z3091 28),(R Z7259 u95 95),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u12 Z453 12),Z5212,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1215,Z5623,Z1215,Z1215⟩,⟨Z2248,Z6308,Z2248,Z2248⟩,⟨Z3644,(R Z7732 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z679,Z5345,Z679,Z679⟩,⟨(R u28 Z1412 28),Z5714,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4306⟩,⟨⟨Z894,Z5440,Z894,Z894⟩,⟨(R Z1762 u100 100),(R (R Z5818 u45 45) u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6849 u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5465 u45 45) u109 109),Z917,Z917⟩,⟨Z1825,Z5841,Z1825,Z1825⟩,⟨Z2878,(R Z6881 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5119 u45 45) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5565 u45 45) u109 109) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2072,Z6112,Z2072,Z2072⟩,⟨Z3353,(R Z7393 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),(R Z5246 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6408,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3778,(R Z7801 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z740 71),Z5380,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1578,Z5745,Z1578,Z1578⟩,⟨Z2619,(R Z6712 u116 116),Z2619,Z2619⟩,Z4457⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,(R (R (R Z5487 u45 45) u109 109) u127 127),Z968,Z968⟩,⟨Z1877,Z5860,Z1877,Z1877⟩,⟨(R (R Z2929 u116 116) u128 128),Z7015,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z5141,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5586 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z6188,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3437,Z7508,Z3437,Z3437⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5292,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1341,(R Z5673 u100 100),Z1341,Z1341⟩,⟨(R Z2425 u45 45),Z6480,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3827,(R Z7851 u116 116),Z3827,Z3827⟩⟩,⟨⟨Z800,(R Z5404 u117 117),Z800,Z800⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6759,Z2668,Z2668⟩,Z4674⟩⟩,⟨⟨⟨Z141,(R Z5069 u117 117),Z141,Z141⟩,⟨(R u28 Z987 28),(R Z5508 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5972,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7198,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5180,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,Z5606,Z1193,Z1193⟩,⟨Z2224,(R Z6260 u95 95),Z2224,Z2224⟩,⟨Z3564,(R Z7652 u95 95),Z3564,Z3564⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5316,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1398 28),(R Z5699 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2498,(R Z6584 u95 95),Z2498,Z2498⟩,Z3880⟩,⟨⟨(R u65 Z851 65),Z5426,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5788 u127 127),Z1734,Z1734⟩,⟨Z2684,Z6806,Z2684,Z2684⟩,Z4915⟩⟩,⟨⟨⟨Z247,Z5089,Z247,Z247⟩,⟨Z1038,(R (R Z5534 u45 45) u109 109),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6040,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7263 u95 95) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z476,Z5219,Z476,Z476⟩,⟨Z1221,(R (R Z5629 u45 45) u109 109),Z1221,Z1221⟩,⟨(R u12 Z2252 12),Z6328,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3651,(R Z7772 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5349,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5725 u45 45) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2570,Z6644,Z2570,Z2570⟩,(R Z4322 u100 100)⟩,⟨⟨Z901,(R (R (R Z5446 u45 45) u100 100) u109 109),Z901,Z901⟩,⟨Z1779,(R (R (R Z5822 u45 45) u109 109) u127 127),Z1779,Z1779⟩,⟨Z2826,(R Z6855 u95 95),Z2826,Z2826⟩,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4966,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z906,(R Z5452 u100 100),Z906,Z906⟩,⟨Z1805,(R (R Z5829 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2836,(R Z6861 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z288,Z5095,Z288,Z288⟩,⟨(R Z1070 u69 69),Z5545,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2036,Z6060,Z2036,Z2036⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7270 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5227 u45 45) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1226,Z5636,Z1226,Z1226⟩,⟨(R u12 Z2257 12),Z6348,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3691,(R (R Z7780 u95 95) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R Z5356 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5730 u45 45) u109 109),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6664,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4346⟩⟩,⟨⟨⟨Z35,(R Z4991 u100 100),Z35,Z35⟩,⟨Z943,Z5471,Z943,Z943⟩,⟨Z1830,(R Z5846 u127 127),Z1830,Z1830⟩,⟨(R (R Z2899 u54 54) u64 64),Z6912,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5127 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5575,Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6136 u95 95),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3378,(R Z7453 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z547 12),Z5266,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1274 121),(R (R (R Z5655 u45 45) u100 100) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6432,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3787,(R Z7817 u116 116),Z3787,Z3787⟩⟩,⟨⟨Z758,(R (R Z5390 u45 45) u109 109),Z758,Z758⟩,⟨(R u28 Z1623 28),(R (R Z5753 u45 45) u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2635,Z6731,Z2635,Z2635⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5033 u45 45) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R Z5495 u117 117),Z974,Z974⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5866,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u121 Z2950 121),Z7046,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z362 71),Z5151,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5592 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z6212,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3501,(R Z7586 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5301,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1358,(R (R (R Z5685 u45 45) u100 100) u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6504,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3835⟩,⟨⟨(R Z809 u76 76),Z5409,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2673,Z6782,Z2673,Z2673⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5076 u100 100),Z164,Z164⟩,⟨Z999,Z5515,Z999,Z999⟩,⟨(R Z1971 u110 110),(R Z5996 u95 95),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3021 57),Z7221,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,Z5611,Z1203,Z1203⟩,⟨(R Z2239 u123 123),Z6280,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3594,(R Z7671 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z653,Z5325,Z653,Z653⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,Z3915⟩,⟨⟨Z864,(R Z5431 u100 100),Z864,Z864⟩,⟨Z1755,(R (R Z5794 u45 45) u109 109),Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4972,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5457,Z910,Z910⟩,⟨(R Z1817 u103 103),(R (R (R Z5833 u45 45) u109 109) u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2858,Z6869,Z2858,Z2858⟩⟩,⟨⟨Z293,(R Z5101 u127 127),Z293,Z293⟩,⟨(R (R Z1075 u69 69) u117 117),Z5557,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2047,Z6080,Z2047,Z2047⟩,⟨Z3321,Z7283,Z3321,Z3321⟩⟩,⟨⟨(R Z492 u76 76),Z5236,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1230,(R Z5642 u127 127),Z1230,Z1230⟩,⟨(R u12 Z2261 12),(R Z6368 u95 95),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3722,(R (R Z7789 u95 95) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),(R Z5361 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,Z5735,Z1564,Z1564⟩,⟨Z2605,(R Z6684 u116 116),Z2605,Z2605⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5005,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R Z5480 u127 127),Z950,Z950⟩,⟨Z1834,Z5850,Z1834,Z1834⟩,⟨Z2907,(R Z6937 u95 95),Z2907,Z2907⟩⟩,⟨⟨Z334,(R Z5133 u100 100),Z334,Z334⟩,⟨(R Z1123 u94 94),Z5579,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6152,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R (R Z7459 u95 95) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5275,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1302 28),(R (R (R Z5664 u45 45) u100 100) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6448,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3803,(R Z7828 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5394 u45 45) u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5762 u45 45) u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2658,Z6744,Z2658,Z2658⟩,Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),Z5500,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1924,(R (R Z5870 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z7071,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5165 u45 45) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5596 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z6228 u116 116),Z2189,Z2189⟩,⟨Z3521,(R Z7604 u95 95),Z3521,Z3521⟩⟩,⟨⟨Z620,(R Z5307 u117 117),Z620,Z620⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z5690 u100 100),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R u46 Z2458 46),Z6520,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),(R (R Z5414 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨Z2677,Z6788,Z2677,Z2677⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5081,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5520 u127 127),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1976 u110 110),Z6012,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3031 57),Z7247,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,(R Z5204 u117 117),Z436,Z436⟩,⟨Z1210,Z5618,Z1210,Z1210⟩,⟨Z2244,Z6296,Z2244,Z2244⟩,⟨Z3620,(R Z7687 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u46 Z661 46),Z5341,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1409 28),(R (R Z5709 u45 45) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2535 121),Z6620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4194⟩,⟨⟨Z882,Z5437,Z882,Z882⟩,⟨(R Z1759 u100 100),Z5809,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2812 126),(R Z6837 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4981,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z5462,Z914,Z914⟩,⟨Z1822,(R (R (R Z5837 u45 45) u109 109) u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6877,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z297 u69 69),Z5112,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1082,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1082,Z1082⟩,⟨Z2055,Z6100,Z2055,Z2055⟩,⟨Z3335,Z7296,Z3335,Z3335⟩⟩,⟨⟨Z519,Z5242,Z519,Z519⟩,⟨Z1234,(R Z5646 u127 127),Z1234,Z1234⟩,⟨Z2274,(R Z6396 u116 116),Z2274,Z2274⟩,⟨Z3763,(R (R Z7796 u95 95) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z725 7),Z5371,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1571,Z5740,Z1571,Z1571⟩,⟨Z2611,Z6700,Z2611,Z2611⟩,(R (R Z4390 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5011 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,(R (R (R Z5484 u45 45) u109 109) u117 117),Z964,Z964⟩,⟨Z1838,(R Z5857 u117 117),Z1838,Z1838⟩,⟨(R (R Z2925 u116 116) u128 128),Z6988,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5137 u100 100) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R (R Z5583 u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u109 109),Z6176,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3425,(R Z7484 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R (R Z5288 u45 45) u109 109) u117 117),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5670 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2407,Z6468,Z2407,Z2407⟩,⟨Z3823,(R Z7844 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z794,Z5398,Z794,Z794⟩,⟨(R u1 Z1666 1),(R (R (R Z5767 u45 45) u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6755 u95 95),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R (R Z4642 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5056 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5505 u117 117) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7193 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z5175,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5602,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨Z3534,(R Z7628 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z628,(R Z5312 u127 127),Z628,Z628⟩,⟨(R u28 Z1395 28),(R Z5695 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2485,(R Z6572 u95 95),Z2485,Z2485⟩,Z3866⟩,⟨⟨(R u65 Z845 65),Z5421,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R Z5785 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2681,Z6792,Z2681,Z2681⟩,Z4911⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5086,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5529 u100 100),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z6028,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7260 u95 95),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),Z5215,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1217,(R (R Z5625 u45 45) u109 109),Z1217,Z1217⟩,⟨(R u12 Z2249 12),(R Z6316 u95 95),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3645,(R Z7769 u95 95),Z3645,Z3645⟩⟩,⟨⟨Z680,Z5346,Z680,Z680⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5715,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u121 Z2548 121),Z6632,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4310 u127 127)⟩,⟨⟨Z895,Z5441,Z895,Z895⟩,⟨(R Z1764 u100 100),(R (R (R Z5819 u45 45) u109 109) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2818 126),(R Z6851 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5466,Z926,Z926⟩,⟨Z1826,(R Z5842 u127 127),Z1826,Z1826⟩,⟨Z2884,(R Z6883 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z317 7),Z5121,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5566,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2076,Z6116,Z2076,Z2076⟩,⟨Z3359,(R Z7397 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z541 u76 76),(R Z5248 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1265 121),Z5650,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2291 u76 76),(R Z6416 u95 95),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3780,(R Z7806 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5382 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z5746 u127 127),Z1606,Z1606⟩,⟨Z2620,Z6714,Z2620,Z2620⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5029 u45 45) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z5488,Z969,Z969⟩,⟨(R Z1893 u45 45),(R Z5862 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7030,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z5142,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5588 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z6192,Z2166,Z2166⟩,⟨Z3443,Z7518,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z561 12),Z5295,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 Z1346 28),(R Z5678 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2426,Z6484,Z2426,Z2426⟩,⟨Z3828,(R Z7852 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z804,Z5405,Z804,Z804⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6760,Z2669,Z2669⟩,Z4682⟩⟩,⟨⟨⟨Z157,Z5070,Z157,Z157⟩,⟨(R u28 Z988 28),(R Z5509 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1962,Z5976,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7199,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5181,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,(R Z5607 u127 127),Z1195,Z1195⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨Z3568,(R Z7656 u95 95),Z3568,Z3568⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5319 u45 45) u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5700 u100 100),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6588 u95 95),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R Z5427 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R (R Z5790 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2685,Z6807,Z2685,Z2685⟩,Z4919⟩⟩,⟨⟨⟨Z267,(R Z5090 u100 100),Z267,Z267⟩,⟨Z1044,Z5537,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6044,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),(R Z7264 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z483,Z5220,Z483,Z483⟩,⟨Z1222,(R (R Z5630 u45 45) u109 109),Z1222,Z1222⟩,⟨Z2253,Z6332,Z2253,Z2253⟩,⟨Z3661,(R (R Z7774 u95 95) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5350,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5726 u45 45) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,(R Z6648 u116 116),Z2576,Z2576⟩,Z4326⟩,⟨⟨Z902,(R Z5447 u100 100),Z902,Z902⟩,⟨Z1787,(R (R (R Z5824 u45 45) u109 109) u117 117),Z1787,Z1787⟩,⟨Z2827,Z6856,Z2827,Z2827⟩,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32283 ok32283)
