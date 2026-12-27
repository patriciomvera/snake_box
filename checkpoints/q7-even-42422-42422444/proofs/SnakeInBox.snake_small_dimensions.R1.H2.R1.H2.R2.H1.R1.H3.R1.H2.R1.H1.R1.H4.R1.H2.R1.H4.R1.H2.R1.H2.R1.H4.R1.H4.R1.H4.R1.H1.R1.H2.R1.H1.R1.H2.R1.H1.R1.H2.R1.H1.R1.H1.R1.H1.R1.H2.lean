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
private def s27601 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559507701800) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 105561572851776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 666607515802435592) (lf 130306155323589) (lf 130306155323589)) (lf 3195149)) (node (node (lf 112710479093893) (lf 819754095341912116) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 136353669955704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401673) (lf 8191075027137100775446) (lf 5973401673) (lf 5973401673)) (lf 3408231)) (node (node (lf 1237015) (lf 918839889314185270) (lf 1237015) (lf 1237015)) (node (lf 134152566751396) (lf 1130485979774369812) (lf 134152566751396) (lf 134152566751396)) (node (lf 131407143526599) (lf 1071965570347876414) (lf 131407143526599) (lf 131407143526599)) (lf 136353670029432)) (node (node (lf 1297071879269629968) (lf 1080966172667084858) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161584323) (lf 1130511269750145062) (lf 14161584323) (lf 14161584323)) (lf 1657386792662138928) (lf 131955623690352))) (node (node (node (lf 1597587) (lf 1116985075021316136) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 15033417800) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 7231844327605877866504) (lf 6375989319) (lf 6375989319)) (lf 3178785)) (node (node (lf 95668115996806) (lf 864790092957876276) (lf 95668115996806) (lf 95668115996806)) (node (lf 11745452199) (lf 1117018059967381604) (lf 11745452199) (lf 11745452199)) (node (lf 6375956507) (lf 882787997316579350) (lf 6375956507) (lf 6375956507)) (lf 3252619)) (node (node (lf 5972877321) (lf 123158994010166) (lf 5972877321) (lf 5972877321)) (node (lf 450613) (lf 1130496975025029142) (lf 450613) (lf 450613)) (node (lf 66527500754985) (lf 909835983359918150) (lf 66527500754985) (lf 66527500754985)) (lf 112161461600296)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 138000118644778) (lf 125908377182341) (lf 125908377182341)) (lf 1666396739890462770) (lf 774711499716657192))) (node (node (node (lf 10000375941) (lf 9150422824656682041388) (lf 10000375941) (lf 10000375941)) (node (lf 96768366002312) (lf 15034122444) (lf 96768366002312) (lf 96768366002312)) (node (lf 712787) (lf 792708308187611144) (lf 712787) (lf 712787)) (lf 3391797)) (node (node (lf 10805715081) (lf 1008923976355463220) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 1130485978969063432) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709555343520) (lf 747687705076613156) (lf 123709555343520) (lf 123709555343520)) (lf 819747500218302504)) (node (node (lf 102814874558611) (lf 1026943872557416502) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 137999044558874) (lf 34638576050203) (lf 34638576050203)) (lf 1630363545428901930) (lf 1080962877085319220)) (node (node (lf 99517413499043) (lf 105560230395968) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 138003608223806) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147495) (lf 6863008542915004121128))) (node (node (node (lf 79791760605864921497911300) (lf 1117009267364134956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 126458871316582) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 8191327221019652587528) (lf 52232775720983) (lf 52232775720983)) (lf 3293515)) (node (node (lf 14161207443) (lf 1035926878798266420) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827363070096) (lf 1130484879725854732) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 130307497681093) (lf 93465468190762) (lf 130307497681093) (lf 130307497681093)) (lf 100064618692662)) (node (node (lf 2214846487) (lf 1080963974583681078) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1130514567882424352) (lf 1581121) (lf 1581121)) (lf 61030076833871) (lf 1080966175620202554)) (node (node (lf 8412526037914533249156) (lf 8486466149786613104704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 1130522267282505802) (lf 57729259970569) (lf 57729259970569)) (lf 1720444884563640414) (lf 8412580081105698816040)))) (node (node (node (node (lf 286739) (lf 123156577468456) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 14228750408) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 5903633718300100444168) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3162383)) (node (node (lf 918828891648401540) (lf 837768493851426868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 1035945570495938646) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043093) (lf 7453232285785140805654) (lf 136903762043093) (lf 136903762043093)) (lf 3359083)) (node (node (lf 118209782210711) (lf 8412580088802280210486) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1130494775867523092) (lf 1499191) (lf 1499191)) (node (lf 130857387704486) (lf 999917870841004094) (lf 130857387704486) (lf 130857387704486)) (lf 1035953267681312868)) (node (node (lf 106113677893777) (lf 1035940076964331578) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 1130522264866586662) (lf 15235342531) (lf 15235342531)) (lf 132507192107185) (lf 136354475507832))) (node (node (node (lf 872488965) (lf 6863008545114027376684) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1117018059967332424) (lf 3288670217) (lf 3288670217)) (node (lf 1513254010252492816) (lf 8781370829800298774536) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227943)) (node (node (lf 3288473613) (lf 1035926877187407924) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 1080990361923174502) (lf 35737416605737) (lf 35737416605737)) (node (lf 12913288357382309134366) (lf 936833391868379162) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3449251)) (node (node (lf 172041) (lf 112162400878646) (lf 172041) (lf 172041)) (node (lf 450601) (lf 1130512368188047382) (lf 450601) (lf 450601)) (node (lf 62129454227497) (lf 8781623065464292442182) (lf 62129454227497) (lf 62129454227497)) (lf 819749700650844204)) (node (node (lf 15235063971) (lf 9150620990736868098106) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1130512369932877872) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056419) (lf 6715425583125804515368))) (node (node (node (lf 13221666949) (lf 8412580083304722071596) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488291) (lf 125359359623268) (lf 32438747488291) (lf 32438747488291)) (node (lf 14430134467) (lf 1071931485487349768) (lf 14430134467) (lf 14430134467)) (lf 3473723)) (node (node (lf 14027071633) (lf 1026943872423198772) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1130494775062216712) (lf 106114751766673) (lf 106114751766673)) (node (lf 7181492323) (lf 765703203097755686) (lf 7181492323) (lf 7181492323)) (lf 864785690750451719)) (node (node (lf 102265051635858) (lf 123157517156406) (lf 102265051635858) (lf 102265051635858)) (node (lf 137451504287914) (lf 1130517866014703642) (lf 137451504287914) (lf 137451504287914)) (lf 16175177901) (lf 864791194482769974)) (node (node (lf 95119098552453) (lf 123158994092096) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1130514570298343492) (lf 40136939708425) (lf 40136939708425)) (lf 8523800663) (lf 1008906383363850280))) (node (node (node (lf 92368171745412) (lf 1026915280154820652) (lf 92368171745412) (lf 92368171745412)) (node (lf 1351106279510409228) (lf 1080989269122482276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311441748167) (lf 6272586616372495335436) (lf 119311441748167) (lf 119311441748167)) (lf 3359063)) (node (node (lf 99516339626131) (lf 9150666023434607001652) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1130493675819008012) (lf 12282405043) (lf 12282405043)) (node (lf 1099008066820260004) (lf 8781541985277836836906) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 100064014286859)) (node (node (lf 6375596059) (lf 954868686601584698) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 137999447556128) (lf 4362477601) (lf 4362477601)) (lf 16108085478) (lf 123158188490816)) (node (node (lf 88858040197222780681601030) (lf 1026943873228505152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 1130522267685158992) (lf 57730333745161) (lf 57730333745161)) (lf 3195139) (lf 1026913080728682536)))) (node (node (node (node (lf 1106053) (lf 9150611973642008690728) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 14227947592) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027648652) (lf 7305586267904576503816) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3293455)) (node (node (lf 647199) (lf 954868686198931508) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1117019166458445926) (lf 4228243499) (lf 4228243499)) (node (lf 123159866687700) (lf 8781442895090918227990) (lf 123159866687700) (lf 123159866687700)) (lf 3285391)) (node (node (lf 963870386419851398) (lf 9150449851752004452406) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638307581975) (lf 1130512368053829652) (lf 34638307581975) (lf 34638307581975)) (node (lf 62129454243941) (lf 7674737355146901635140) (lf 62129454243941) (lf 62129454243941)) (lf 1117019160485757030)) (node (node (lf 864779649745649808) (lf 1117009268303659066) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 1130500274902138922) (lf 1613893) (lf 1613893)) (lf 132507124990128) (lf 1117019161895043174))) (node (node (node (lf 1409392645) (lf 8412535047308448284716) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 1117019159478976584) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353741) (lf 6494001586253917896712) (lf 132506252353741) (lf 132506252353741)) (lf 3244331)) (node (node (lf 5435957257) (lf 123158993993780) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446953) (lf 1080990362862747750) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967029918) (lf 7305703374689027883040) (lf 14967029918) (lf 14967029918)) (lf 3416479)) (node (node (lf 5972959241) (lf 116560447225910) (lf 5972959241) (lf 5972959241)) (node (lf 8120705077) (lf 1130525562327777302) (lf 8120705077) (lf 8120705077)) (node (lf 66528037642313) (lf 999917871512141912) (lf 66528037642313) (lf 66528037642313)) (lf 1116987276057837612)) (node (node (lf 12013887651) (lf 102263037968442) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1130525564072607792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859763) (lf 7896017203845363302440))) (node (node (node (lf 319495) (lf 864785694911365164) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 15034056830) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 882780300735184904) (lf 117112149942421) (lf 117112149942421)) (lf 3547567)) (node (node (lf 1812111379) (lf 1117015864970772532) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 1130511267736879112) (lf 132504104607913) (lf 132504104607913)) (node (lf 15504007363) (lf 972868784883220518) (lf 15504007363) (lf 15504007363)) (lf 98965107228724)) (node (node (lf 86322065875085) (lf 1026920779055136822) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 1130534358689366042) (lf 69823350956091) (lf 69823350956091)) (lf 1080994217999302828) (lf 1080963976596946998)) (node (node (lf 125905424130181) (lf 963886881375436864) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 1130534361507938372) (lf 57730333745223) (lf 57730333745223)) (lf 8121032793) (lf 9150404808059149271080))) (node (node (node (lf 352267) (lf 9150620983040286703660) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1080990368634110054) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211661586583) (lf 675621312126959636) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 117108525670533) (lf 954865387798216758) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 137998105034764) (lf 12550856883) (lf 12550856883)) (node (lf 1892455) (lf 972874282441359408) (lf 1892455) (lf 1892455)) (lf 1035930177937129530)) (node (node (lf 10805829787) (lf 8855301948771138011194) (lf 10805829787) (lf 10805829787)) (node (lf 12953452704) (lf 1130500274499485732) (lf 12953452704) (lf 12953452704)) (lf 131957436235950) (lf 105563586281536)) (node (node (lf 100616656707747) (lf 1026926275271098432) (lf 100616656707747) (lf 100616656707747)) (node (lf 12175328513094792527882) (lf 1130525566756962392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3318163) (lf 1116985074618269736)))) (node (node (node (node (lf 1204359) (lf 1116985074618548264) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 123159664312392) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 675614717875765256) (lf 7449747535) (lf 7449747535)) (lf 3293463)) (node (node (lf 1433745) (lf 8486367063997741006900) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 136354475262072) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 82470351912982) (lf 136354476007636) (lf 136354476007636)) (lf 3441009)) (node (node (lf 2214780937) (lf 1026920777310076982) (lf 2214780937) (lf 2214780937)) (node (lf 12282282134) (lf 1130488178931875862) (lf 12282282134) (lf 12282282134)) (node (lf 66528037642343) (lf 7969930296323065118788) (lf 66528037642343) (lf 66528037642343)) (lf 1117024658043895920)) (node (node (lf 1008911880453062800) (lf 1026943872825851962) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 1130514568553513002) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 1117024659453182064))) (node (node (node (lf 9463472261) (lf 7084387488397454164012) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 8456585288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131956429430988) (lf 747672311913824264) (lf 131956429430988) (lf 131956429430988)) (lf 3457325)) (node (node (lf 9731940489) (lf 1026937275353432116) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526761) (lf 136347898544234) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622460577) (lf 8781541979780278698016) (lf 123709622460577) (lf 123709622460577)) (lf 3441023)) (node (node (lf 3959676955) (lf 8412679167994082541622) (lf 3959676955) (lf 3959676955)) (node (lf 532521) (lf 1130493676758532122) (lf 532521) (lf 532521)) (lf 108807751488355205353373736) (lf 116560313417780)) (node (node (lf 55528894341157) (lf 116561118036032) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 138001997414462) (lf 127008023044291) (lf 127008023044291)) (lf 2007269) (lf 810740299017388072))) (node (node (node (lf 1368199) (lf 123158993928236) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 117661972119638) (lf 102266125508770) (lf 102266125508770)) (node (lf 9002984002601856041108) (lf 909801898499457032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211591)) (node (node (lf 12013707411) (lf 9150611980239078457396) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320616) (lf 1130522262853320712) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1603338648727339076) (lf 8781587019075087368230) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 963870384875814966)) (node (node (lf 86321998758028) (lf 1080963973644107830) (lf 86321998758028) (lf 86321998758028)) (node (lf 96111964126363120197550110) (lf 1130500274231050272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 62129856929871) (lf 102265050955834)) (node (node (lf 125906229436549) (lf 116561118314560) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 1130525565549002822) (lf 57729796874309) (lf 57729796874309)) (lf 2056379) (lf 837761896781660200))) (node (node (node (lf 1206973497100812292) (lf 1116987274044571692) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739076749) (lf 136353669906538) (lf 130303739076749) (lf 130303739076749)) (node (lf 972895731106496662) (lf 81370840285204) (lf 972895731106496662) (lf 972895731106496662)) (lf 3424613)) (node (node (lf 954848892909928580) (lf 8855274924974350483510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1130517865075179532) (lf 12550824083) (lf 12550824083)) (node (lf 61029808136231) (lf 107759119401022) (lf 61029808136231) (lf 61029808136231)) (lf 105561572507659)) (node (node (lf 14966579355) (lf 116560715382842) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1130534359360454692) (lf 5033730115) (lf 5033730115)) (lf 62129856913457) (lf 14228750492)) (node (node (lf 127005875314855) (lf 8855473088855513284672) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663170) (lf 1130534363252768862) (lf 1663170) (lf 1663170)) (lf 3211529) (lf 112161461190696))))) (node (node (node (node (node (lf 286725) (lf 1080980470076669992) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 9150666030031676768320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 7674512142180183867400) (lf 114912724033677) (lf 114912724033677)) (lf 3244301)) (node (node (lf 112711552966797) (lf 8855256909476329340980) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1117015867252473942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 720658410730946582) (lf 8120901719) (lf 8120901719)) (lf 3424615)) (node (node (lf 5838921751) (lf 954868686333149238) (lf 5838921751) (lf 5838921751)) (node (lf 134152566751380) (lf 1130488178797658132) (lf 134152566751380) (lf 134152566751380)) (node (lf 127008828350631) (lf 111057654333502) (lf 127008828350631) (lf 127008828350631)) (lf 1035945568885194763)) (node (node (lf 106113677910173) (lf 1116994970222919738) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 1130512369261789222) (lf 15235326147) (lf 15235326147)) (lf 1657386792661942320) (lf 136353670201464))) (node (node (node (lf 1597603) (lf 7084360466799689891884) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 1035953265466703944) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (lf 3277089)) (node (node (lf 1187857) (lf 116560312729652) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 125352782151780) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 936831192845123606) (lf 1826911) (lf 1826911)) (lf 3375481)) (node (node (lf 729111) (lf 1026932877441138742) (lf 729111) (lf 729111)) (node (lf 8120623157) (lf 1130500273559961622) (lf 8120623157) (lf 8120623157)) (node (lf 57731273269289) (lf 7969930297422576746566) (lf 57731273269289) (lf 57731273269289)) (lf 123156577878056)) (node (node (lf 11208532131) (lf 1026922978078392378) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 1130534359763107882) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2056437) (lf 774711501998358568))) (node (node (node (lf 11074117765) (lf 837764097147093036) (lf 11074117765) (lf 11074117765)) (node (lf 96768365985928) (lf 14228750442) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430150867) (lf 8781442887394336833544) (lf 14430150867) (lf 14430150867)) (lf 3473717)) (node (node (lf 11879456905) (lf 963869283418030132) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766697) (lf 1130488177992351752) (lf 106114751766697) (lf 106114751766697)) (node (lf 1859683) (lf 972867686445547556) (lf 1859683) (lf 1859683)) (lf 92368037298216)) (node (node (lf 837756402579759250) (lf 123157516992566) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414164371814629418) (lf 1130511268944838682) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630361895557480490) (lf 1116991674104348724)) (node (node (lf 125905692565667) (lf 1080969471201968192) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 16845176894) (lf 44535120453701) (lf 44535120453701)) (lf 8121147479) (lf 7084369471799921393704))) (node (node (node (lf 756683911430455428) (lf 116559776301100) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 131956429455472) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 972852293282758664) (lf 52232641372183) (lf 52232641372183)) (lf 3178833)) (node (node (lf 12013756563) (lf 1080962874132480052) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1130485979237498892) (lf 1466419) (lf 1466419)) (node (lf 125909316706469) (lf 1071950177185021994) (lf 125909316706469) (lf 125909316706469)) (lf 1080963975187660854)) (node (node (lf 4228128799) (lf 1116992771602710582) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 1130517866417356832) (lf 4362592305) (lf 4362592305)) (lf 69826438324303) (lf 1116994972639232058)) (node (node (lf 8412526040113556504708) (lf 963875880487796800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 1130525565817438282) (lf 57730333810761) (lf 57730333810761)) (lf 1720444884563640382) (lf 864783494545932328)))) (node (node (node (node (lf 548883) (lf 1117015864165466152) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 136353133035592) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 6124994647185017716744) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211535)) (node (node (lf 918828892453707908) (lf 9150422829054728552500) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228259887) (lf 125359358820452) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930391) (lf 7969741119849947774998) (lf 136904298930391) (lf 136904298930391)) (lf 3391851)) (node (node (lf 819742003734659206) (lf 8486367065097252634678) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309031) (lf 1130496974890811412) (lf 4228309031) (lf 4228309031)) (node (lf 127008761233574) (lf 118754235842622) (lf 127008761233574) (lf 127008761233574)) (lf 1080989263955099748)) (node (node (lf 123705863938193) (lf 112162669150266) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 1130525563401519142) (lf 14161633475) (lf 14161633475)) (lf 132507191877809) (lf 15033663614))) (node (node (node (lf 1409359877) (lf 7084369473998944649260) (lf 1409359877) (lf 1409359877)) (node (lf 7046832169) (lf 125352782102600) (lf 7046832169) (lf 7046832169)) (node (lf 12396716465226540187664) (lf 6125057697579801018376) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260711)) (node (node (lf 5435957261) (lf 98963160629300) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 1117019159479009382) (lf 62125695672361) (lf 62125695672361)) (node (lf 123710025162911) (lf 972862188887408666) (lf 123710025162911) (lf 123710025162911)) (lf 3473785)) (node (node (lf 5972860937) (lf 963886880704348214) (lf 5972860937) (lf 5972860937)) (node (lf 991287) (lf 1130514567211335702) (lf 991287) (lf 991287)) (node (lf 66527500738633) (lf 1071965570348154950) (lf 66527500738633) (lf 66527500738633)) (lf 837764099160358956)) (node (node (lf 11476983971) (lf 1035930177333149754) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1130514568956166192) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056403) (lf 7084360464600666636328))) (node (node (node (lf 13221798021) (lf 8486367059599694495788) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 126458871251046) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (lf 3244351)) (node (node (lf 14027202705) (lf 1035951071677956148) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 1130496974085505032) (lf 132504104607917) (lf 132504104607917)) (node (lf 15504023779) (lf 792724800862027814) (lf 15504023779) (lf 15504023779)) (lf 819754097288069172)) (node (node (lf 102265185853586) (lf 8486529194683838267446) (lf 102265185853586) (lf 102265185853586)) (node (lf 137451504287898) (lf 1130522264061280282) (lf 137451504287898) (lf 137451504287898)) (lf 15906676941) (lf 100066027700278)) (node (node (lf 125905692598437) (lf 112163071803456) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 1130517868833275972) (lf 48933703852103) (lf 48933703852103)) (lf 8523800631) (lf 8412535045109425029160))) (node (node (node (lf 92368641532038) (lf 9150611975841031946284) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318390292645) (lf 1117018066141511780) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 8781587004781436207116) (lf 122610110881991) (lf 122610110881991)) (lf 3424599)) (node (node (lf 117108525670547) (lf 1116991672091082804) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 1130494775330652172) (lf 12550840499) (lf 12550840499)) (node (lf 1099004218327990436) (lf 936842187961401386) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 864793387331960839)) (node (node (lf 4228112407) (lf 8412580091001303466042) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 1130534359092019232) (lf 12953452704) (lf 12953452704)) (lf 131957436235950) (lf 1026926278626541632)) (node (node (lf 88859811084653856798556166) (lf 123158188081216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1130525566220091472) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 1035920280117641256)))) (node (node (node (node (lf 1204357) (lf 8855473075661373751336) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 131955623329864) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 7896071253637961613364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 136354475212906) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454570708) (lf 891795194289569814) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309935)) (node (node (lf 2214780949) (lf 864791192469504054) (lf 2214780949) (lf 2214780949)) (node (lf 12282380454) (lf 1130514567077117972) (lf 12282380454) (lf 12282380454)) (node (lf 66527500755045) (lf 7969885260326791331908) (lf 66527500755045) (lf 66527500755045)) (lf 126452897923174)) (node (node (lf 1008894837821505680) (lf 116560715825210) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1459205866317692932) (lf 138000118300714) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1085498367919390896) (lf 126454307209318))) (node (node (node (lf 2483134469) (lf 819749697295401004) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 126452293746760) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 7305658325498614562824) (lf 123709085556881) (lf 123709085556881)) (lf 3309867)) (node (node (lf 3288604689) (lf 112162266497076) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1117019159881777254) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123710025179345) (lf 7969786161343779700768) (lf 123710025179345) (lf 123710025179345)) (lf 3359103)) (node (node (lf 729121) (lf 1080980471016194102) (lf 729121) (lf 729121)) (node (lf 434217) (lf 137998776467478) (lf 434217) (lf 434217)) (node (lf 66528037642281) (lf 1071975465952804952) (lf 66528037642281) (lf 66528037642281)) (lf 819754098697355316)) (node (node (lf 15235113123) (lf 9150666026733141884986) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 138000521297968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691) (lf 1008905283852206120))) (node (node (node (lf 581639) (lf 116559775858732) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 1117019165116268646) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119311307415701) (lf 7674737322161552801800) (lf 119311307415701) (lf 119311307415701)) (lf 3178821)) (node (node (lf 1812127763) (lf 123157382938676) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 1130512367248523272) (lf 132503030800529) (lf 132503030800529)) (node (lf 15504007331) (lf 1071947978161766438) (lf 15504007331) (lf 15504007331)) (lf 837769590141796359)) (node (node (lf 88521223348365) (lf 1035927976967716918) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 1130493677161185312) (lf 69823350956087) (lf 69823350956087)) (lf 1957999) (lf 1116992773615976502)) (node (node (lf 99517413499013) (lf 123159530963008) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 1130514570432561222) (lf 48933166964745) (lf 48933166964745)) (lf 1693419988264484952) (lf 819747499614322728))) (node (node (node (lf 614411) (lf 1080958476085968940) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1117019165653139558) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 7305586274501646270484) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 117110136348821) (lf 8412553067204515938358) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 1130511268005314572) (lf 12282388643) (lf 12282388643)) (node (lf 61029942616135) (lf 1071953475720249392) (lf 61029942616135) (lf 61029942616135)) (lf 102263641948218)) (node (node (lf 10805829783) (lf 9150449853951027707962) (lf 10805829783) (lf 10805829783)) (node (lf 12953452704) (lf 137999715647524) (lf 12953452704) (lf 12953452704)) (lf 16040902830) (lf 13691486280)) (node (node (lf 127004935774371) (lf 9150611986836148224064) (lf 127004935774371) (lf 127004935774371)) (node (lf 13691871426) (lf 138003205652568) (lf 13691871426) (lf 13691871426)) (lf 3350935) (lf 92367433039912)))) (node (node (node (node (lf 1335431) (lf 92367433318440) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1080981565829988424) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 8781325793804024987656) (lf 5302214727) (lf 5302214727)) (lf 3195163)) (node (node (lf 1302663) (lf 864790091615698996) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8855473108646722584676) (lf 11879702699) (lf 11879702699)) (node (lf 778315) (lf 1071939182068744214) (lf 778315) (lf 778315)) (lf 3457393)) (node (node (lf 270359) (lf 1035927976699035702) (lf 270359) (lf 270359)) (node (lf 100617260679318) (lf 1130491477466808342) (lf 100617260679318) (lf 100617260679318)) (node (lf 62129454243913) (lf 936856481612562500) (lf 62129454243913) (lf 62129454243913)) (lf 810740302372831272)) (node (node (lf 1335331) (lf 123157785428026) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1130517867088445482) (lf 125908377247941) (lf 125908377247941)) (lf 974899) (lf 131951865348208))) (node (node (node (lf 10000343173) (lf 837764093523214380) (lf 10000343173) (lf 10000343173)) (node (lf 96768366002340) (lf 1117024657037197384) (lf 96768366002340) (lf 96768366002340)) (node (lf 123159329734800) (lf 8781397851398063046664) (lf 123159329734800) (lf 123159329734800)) (lf 3522861)) (node (node (lf 10805715085) (lf 116560313008180) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1117024657439916144) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709958062288) (lf 8191327234213792120864) (lf 123709958062288) (lf 123709958062288)) (lf 3473791)) (node (node (lf 3959644179) (lf 8486466144289054965814) (lf 3959644179) (lf 3959644179)) (node (lf 8120705065) (lf 1130494776270176282) (lf 8120705065) (lf 8120705065)) (lf 61030076604459) (lf 963869286773473332)) (node (node (lf 95119098552483) (lf 123158187802688) (lf 95119098552483) (lf 95119098552483)) (node (lf 117661100425350) (lf 138002265882686) (lf 117661100425350) (lf 117661100425350)) (lf 2007253) (lf 8855247895680004816936))) (node (node (node (lf 1630343) (lf 112161729789996) (lf 1630343) (lf 1630343)) (node (lf 102266259726498) (lf 1080981572541087830) (lf 102266259726498) (lf 102266259726498)) (node (lf 1098995421161226388) (lf 7969930263337716285448) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227975)) (node (node (lf 14161191059) (lf 1035926877456089140) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 1130525561388253192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1603338648727339044) (lf 972868785957175334) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 123157517230134)) (node (node (lf 87971467526284) (lf 1116992771199942710) (lf 87971467526284) (lf 87971467526284)) (node (lf 96114251527134608856825886) (lf 137999447212064) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 62129856929839) (lf 112162669559866)) (node (node (lf 6641602578041397330052) (lf 1080980471687282752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 138001997692998) (lf 44535120437257) (lf 44535120437257)) (lf 2056429) (lf 8855274917277769089064))) (node (node (node (lf 9887652990688889487364) (lf 7084369478396991160372) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 14228111466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 999917328870719638) (lf 720658407912374294) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457381)) (node (node (lf 954862087519248530) (lf 9150422830154240180278) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557072917) (lf 1130522263121756172) (lf 3557072917) (lf 3557072917)) (node (lf 108203214782563847118798918) (lf 936857579513495614) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 126452897726536)) (node (node (lf 14966579351) (lf 963872580610621498) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1130496976098770982) (lf 5033746499) (lf 5033746499)) (lf 62129856716849) (lf 136353133330552)) (node (node (lf 127005875298467) (lf 9150620994035402981440) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 138004682096744) (lf 114912724082885) (lf 114912724082885)) (lf 3227913) (lf 1117004869049188392))))) (node (node (node (node (node (lf 548869) (lf 1117009267095699496) (lf 548869) (lf 548869)) (node (lf 8486322024707362447494) (lf 1080969472141819968) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 130306155323533) (lf 7969660047360073564168) (lf 130306155323533) (lf 130306155323533)) (lf 3293453)) (node (node (lf 774704907479523460) (lf 9150404814656219037748) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 1035945569153761366) (lf 1433647) (lf 1433647)) (node (lf 8120901705) (lf 6272640665065582018582) (lf 8120901705) (lf 8120901705)) (lf 3457383)) (node (node (lf 84023517546408279781031942) (lf 7896071254737473241142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 1130491477332590612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 131407143297191) (lf 972891874627551294) (lf 131407143297191) (lf 131407143297191)) (lf 1117010364392734806)) (node (node (lf 123705863954589) (lf 102263037689914) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1130514568285077542) (lf 13624729795) (lf 13624729795)) (lf 1657386792259289136) (lf 1117010365802020950))) (node (node (node (lf 873787397950718084) (lf 810742498040643628) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046766629) (lf 125351439925320) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (lf 3162407)) (node (node (lf 1140957193) (lf 123157382496308) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 9150666049822886068324) (lf 16040452263) (lf 16040452263)) (node (lf 8523604055) (lf 972859989864153110) (lf 8523604055) (lf 8523604055)) (lf 3408249)) (node (node (lf 2214764553) (lf 1035940076695896118) (lf 2214764553) (lf 2214764553)) (node (lf 532535) (lf 137998776123414) (lf 532535) (lf 532535)) (node (lf 66528037642341) (lf 936857581124190278) (lf 66528037642341) (lf 66528037642341)) (lf 1116985077034582056)) (node (node (lf 11476967587) (lf 1035930175990972474) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 138000520953904) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007251) (lf 8855211866882985787432))) (node (node (node (lf 13221601413) (lf 918839888643096620) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 136353670594680) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 972852292208803848) (lf 14295916739) (lf 14295916739)) (lf 3359035)) (node (node (lf 14026940553) (lf 9150548929844295155764) (lf 14026940553) (lf 14026940553)) (node (lf 97318390276241) (lf 1130491476527284232) (lf 97318390276241) (lf 97318390276241)) (node (lf 6913040483) (lf 1071946878650482724) (lf 6913040483) (lf 6913040483)) (lf 1116985075625295912)) (node (node (lf 86871888846994) (lf 1080987068085960758) (lf 86871888846994) (lf 86871888846994)) (node (lf 1414164371814629402) (lf 1130512368456482842) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16175177957) (lf 98966516514868)) (node (node (lf 125906229436579) (lf 1116998268757803072) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 138004682096702) (lf 48933166964805) (lf 48933166964805)) (lf 8121147447) (lf 819747495990444072))) (node (node (node (lf 79174032212100) (lf 1026943871886327852) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 136354475966584) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 999873891047030792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 1116991671688314932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1130488178260787212) (lf 3959857203) (lf 3959857203)) (node (lf 130307497435301) (lf 882798992432857130) (lf 130307497435301) (lf 130307497435301)) (lf 1116992772206690358)) (node (node (lf 2080595991) (lf 864793387868880954) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 1130522264463933472) (lf 4362592289) (lf 4362592289)) (lf 110621361578709332299202606) (lf 102265051398202)) (node (node (lf 8412526040113757855876) (lf 9150548936441364922432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933703852041) (lf 138002266128458) (lf 48933703852041) (lf 48933703852041)) (lf 1720444884563509310) (lf 9150449844055423057960)))) (node (node (node (node (lf 548899) (lf 8486529186987256873000) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 117661971955784) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697804) (lf 675614715057192968) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3244303)) (node (node (lf 253969) (lf 864790089333997620) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1117018066946818148) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 747680008495218710) (lf 136904298930389) (lf 136904298930389)) (lf 3441003)) (node (node (lf 963857191810515078) (lf 864791191127326774) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309015) (lf 1130500273425743892) (lf 4228309015) (lf 4228309015)) (node (lf 130857387475110) (lf 1071975465952673854) (lf 130857387475110) (lf 130857387475110)) (lf 1117018060974129252)) (node (node (lf 123708011454621) (lf 112162669314106) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 137999850209318) (lf 15235375299) (lf 15235375299)) (lf 132507057660081) (lf 1117018062383415396))) (node (node (node (lf 2483101701) (lf 954863188103839788) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 126450951569480) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513271052884099088) (lf 738665112659066888) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3309863)) (node (node (lf 2214731785) (lf 1080962874132201524) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 126452293779558) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034212566) (lf 1071941381092343834) (lf 15034212566) (lf 15034212566)) (lf 3187075)) (node (node (lf 729109) (lf 123159530881078) (lf 729109) (lf 729109)) (node (lf 4362510377) (lf 1130517865746268182) (lf 4362510377) (lf 4362510377)) (node (lf 66527500738601) (lf 972891875701358672) (lf 66527500738601) (lf 66527500738601)) (lf 94568469839916)) (node (node (lf 12013854883) (lf 1080966172667363386) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1130517867491098672) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 810740296735686696))) (node (node (node (lf 73735) (lf 864785693569187884) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 15034056810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963886882651390098) (lf 7674728314962298044424) (lf 963886882651390098) (lf 963886882651390098)) (lf 3277119)) (node (node (lf 1204243) (lf 123157382774836) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1130500272620437512) (lf 132503030833297) (lf 132503030833297)) (node (lf 15369789635) (lf 891803990382592038) (lf 15369789635) (lf 15369789635)) (lf 98965107064884)) (node (node (lf 88521223397525) (lf 1026920777712959542) (lf 88521223397525) (lf 88521223397525)) (node (lf 137451504222362) (lf 1130525562596212762) (lf 137451504222362) (lf 137451504222362)) (lf 15906676909) (lf 112162401124406)) (node (node (lf 99517145063557) (lf 1080976073640771648) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1130522266879852612) (lf 57729796874311) (lf 57729796874311)) (lf 7986798679) (lf 819747498272145448))) (node (node (node (lf 106507) (lf 1035922479409578028) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 125358553677924) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 1071933684510949388) (lf 122610110881943) (lf 122610110881943)) (lf 3490135)) (node (node (lf 117110136283283) (lf 7084387493895012302902) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1130496974353940492) (lf 12148170915) (lf 12148170915)) (node (lf 9003074083391570215076) (lf 972870984980430890) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864793387331960843)) (node (node (lf 6375596055) (lf 8486367067296275890234) (lf 6375596055) (lf 6375596055)) (node (lf 1581232) (lf 1130494776941264932) (lf 1581232) (lf 1581232)) (lf 131957436235950) (lf 105563586117696)) (node (node (lf 88859811120685952419553286) (lf 1117015865776078912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7181295691) (lf 138002668781648) (lf 7181295691) (lf 7181295691)) (lf 3252619) (lf 92366090862632)))) (node (node (node (node (lf 1335429) (lf 9150620980841263448104) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 136353669906504) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (lf 3227927)) (node (node (lf 1187975) (lf 1008911881727377460) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 15033417834) (lf 4228243495) (lf 4228243495)) (node (lf 136354006221012) (lf 909809593067487254) (lf 136354006221012) (lf 136354006221012)) (lf 3375473)) (node (node (lf 1543675913) (lf 116560446947382) (lf 1543675913) (lf 1543675913)) (node (lf 12282380438) (lf 1130525562193559572) (lf 12282380438) (lf 12282380438)) (node (lf 57731273498697) (lf 891820485338775620) (lf 57731273498697) (lf 57731273498697)) (lf 126452293746699)) (node (node (lf 1008911880453079196) (lf 9150548933142830039098) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 1130511270018580522) (lf 117111747289283) (lf 117111747289283)) (lf 132507124760752) (lf 131951865233514))) (node (node (node (lf 4630618117) (lf 8855256905078282829868) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 131948912394312) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178579089) (lf 7453232278088559411208) (lf 132505178579089) (lf 132505178579089)) (lf 3375405)) (node (node (lf 5436088337) (lf 1117004869854494772) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 1117024657037197418) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123710025179297) (lf 972865486348337184) (lf 123710025179297) (lf 123710025179297)) (lf 3383707)) (node (node (lf 729097) (lf 1117009268035223606) (lf 729097) (lf 729097)) (node (lf 8120606761) (lf 1130534358420930582) (lf 8120606761) (lf 8120606761)) (node (lf 62129453998121) (lf 1071978764487688286) (lf 62129453998121) (lf 62129453998121)) (lf 864790094971142196)) (node (node (lf 8338730055520019054755) (lf 1080966173606936634) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 1130534360165761072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1126034062429536434) (lf 8412526037910170271784))) (node (node (node (lf 1122439) (lf 123156845625388) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 126457528434790) (lf 95669055742114) (lf 95669055742114)) (node (lf 1098997070630109380) (lf 7969885227341442498568) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195205)) (node (node (lf 10134659219) (lf 1026919678201331764) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1130514566271811592) (lf 132504104607889) (lf 132504104607889)) (node (lf 1035953273856082082) (lf 909818391173873702) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 864791193073483830)) (node (node (lf 87971467575444) (lf 8855473083357955145782) (lf 87971467575444) (lf 87971467575444)) (node (lf 69823216705591) (lf 1130494776672829472) (lf 69823216705591) (lf 69823216705591)) (lf 62129856929895) (lf 100066028142646)) (node (node (lf 125906229502117) (lf 1026937276158738496) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1130517868967493702) (lf 57729259986953) (lf 57729259986953)) (lf 2040052) (lf 7084387486198430908456))) (node (node (node (lf 1155085) (lf 94566456573996) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 126458065305702) (lf 130304007577765) (lf 130304007577765)) (node (lf 999917878962176198) (lf 7674521155976508391444) (lf 999917878962176198) (lf 999917878962176198)) (lf 3375461)) (node (node (lf 117110136283269) (lf 8486340043499488362550) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 1130512367516958732) (lf 12282388627) (lf 12282388627)) (node (lf 61029942616103) (lf 891820483057057854) (lf 61029942616103) (lf 61029942616103)) (lf 105560230330375)) (node (node (lf 14966595743) (lf 864793391492759610) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1130514568150859812) (lf 1597507) (lf 1597507)) (lf 1974385) (lf 10469851208)) (node (node (lf 100617059377319) (lf 1026926276613275712) (lf 100617059377319) (lf 100617059377319)) (node (lf 1671371) (lf 1130534362850115672) (lf 1671371) (lf 1671371)) (lf 3482023) (lf 116561924128808)))) (node (node (node (node (lf 1597575) (lf 9150666016837537234984) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 131956428636232) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 6493974564656153624584) (lf 6375989323) (lf 6375989323)) (lf 3244315)) (node (node (lf 1433735) (lf 8855301945472603127860) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150621013826612281444) (lf 11879702695) (lf 11879702695)) (node (lf 778267) (lf 7305793441184017317910) (lf 778267) (lf 778267)) (lf 3482023)) (node (node (lf 5972959255) (lf 1116992771199664182) (lf 5972959255) (lf 5972959255)) (node (lf 4362526773) (lf 1130493676490096662) (lf 4362526773) (lf 4362526773)) (node (lf 62129454243881) (lf 972885278631592004) (lf 62129454243881) (lf 62129454243881)) (lf 819747501627588648)) (node (node (lf 2617548835) (lf 1117015865373425722) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1130522265135022122) (lf 117111747289221) (lf 117111747289221)) (lf 811059) (lf 136349911859320))) (node (node (node (lf 11074084997) (lf 918836590108164140) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 131949851967560) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131955422757008) (lf 7969759126551875895304) (lf 131955422757008) (lf 131955422757008)) (lf 3178801)) (node (node (lf 11879456909) (lf 1080980470881976372) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783081) (lf 1130480481410842632) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709958062240) (lf 972865487422292000) (lf 123709958062240) (lf 123709958062240)) (lf 3506559)) (node (node (lf 10404224882845061103626) (lf 963870382929657910) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 991297) (lf 1130496975293464602) (lf 991297) (lf 991297)) (lf 1630363545429098570) (lf 1026919681556774964)) (node (node (lf 99517145063587) (lf 1026926274868215872) (lf 99517145063587) (lf 99517145063587)) (node (lf 126457193447558) (lf 138002668585022) (lf 126457193447558) (lf 126457193447558)) (lf 2007221) (lf 9150395800859894513704))) (node (node (node (lf 1122313) (lf 963886880033259564) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1117010369560117334) (lf 1417261) (lf 1417261)) (node (lf 1098997070629994644) (lf 936823496263729160) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293511)) (node (node (lf 10403111059) (lf 8855473082258443518004) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 137997836943368) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1603336999258325028) (lf 1071947978162110502) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1026920779659116598)) (node (node (lf 1302559) (lf 100064014712886) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 1130511269347491872) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69826572574823) (lf 123157785837626)) (node (node (lf 8412526040113757855906) (lf 1117009268706312256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 1130534361642156102) (lf 57730333745221) (lf 57730333745221)) (lf 16779215084) (lf 864783492264230952))) (node (node (node (lf 112710479126669) (lf 918834391621746740) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 1117024663211278448) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 7231844335302459260950) (lf 1777753) (lf 1777753)) (lf 3539301)) (node (node (lf 954862087049461892) (lf 837769594705231926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387137825643986964) (lf 1130525561656688652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 108203214782563847118798886) (lf 972886377069330494) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 136348502523976)) (node (node (lf 999887088878043286) (lf 1035930175722291258) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13356277955) (lf 1130500274633703462) (lf 13356277955) (lf 13356277955)) (lf 62129454063665) (lf 15034122396)) (node (node (lf 127005875364007) (lf 1080969471202246720) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 5534689829625983565832) (lf 114912724082829) (lf 114912724082829)) (lf 3326217) (lf 123159530766376))))) (node (node (node (node (node (lf 286731) (lf 9150548923247225389096) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 1116998269160849472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 666607518621007880) (lf 130305886822541) (lf 130305886822541)) (lf 3326221)) (node (node (lf 918820095555379332) (lf 7084387492795500675124) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 9150621006130030886998) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 7305658333195195957270) (lf 123709622509781) (lf 123709622509781)) (lf 3342697)) (node (node (lf 118209782145171) (lf 1008911881861595190) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566636692) (lf 1130493676355878932) (lf 134152566636692) (lf 134152566636692)) (node (lf 130857387704518) (lf 114356189265982) (lf 130857387704518) (lf 130857387704518)) (lf 136354475335800)) (node (node (lf 123708011454623) (lf 123158994042938) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 1130517866820010022) (lf 14161600707) (lf 14161600707)) (lf 132507192107217) (lf 15033663594))) (node (node (node (lf 1089541) (lf 9150395803058917769260) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1080989262411497544) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 720650714149552136) (lf 1712209) (lf 1712209)) (lf 3211559)) (node (node (lf 2214731789) (lf 1026919677798449204) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1117018060370149476) (lf 1450033) (lf 1450033)) (node (lf 8523604047) (lf 1071939182069088278) (lf 8523604047) (lf 8523604047)) (lf 3424633)) (node (node (lf 270357) (lf 112162400714806) (lf 270357) (lf 270357)) (node (lf 8120705079) (lf 1130511268676403222) (lf 8120705079) (lf 8120705079)) (node (lf 62129454227529) (lf 972886378143219782) (lf 62129454227529) (lf 62129454227529)) (lf 810742501396086828)) (node (node (lf 12013838499) (lf 8855473085556978401338) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1130511270421233712) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007219) (lf 9150359772062875484200))) (node (node (node (lf 11074183301) (lf 954868685662060588) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 14228750462) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 74773770518536) (lf 14295916691) (lf 14295916691)) (lf 3391803)) (node (node (lf 11879587985) (lf 963869284760207412) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 1130493675550572552) (lf 132503030833321) (lf 132503030833321)) (node (lf 7181475939) (lf 765703200279183398) (lf 7181475939) (lf 7181475939)) (lf 837764092583575559)) (node (node (lf 102265185861787) (lf 1117015865104990262) (lf 102265185861787) (lf 102265185861787)) (node (lf 1414162721943142426) (lf 1130514567479771162) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175177933) (lf 837769596718497846)) (node (node (lf 99517413531813) (lf 116561924325440) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1130512371275055172) (lf 57729259987013) (lf 57729259987013)) (lf 8523800679) (lf 918834390816440360))) (node (node (node (lf 756683911430455428) (lf 1117015864433901612) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510458404) (lf 15034122366) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151126) (lf 1071931485487693832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342673)) (node (node (lf 1220629) (lf 98964503085108) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1130491476795719692) (lf 3959873587) (lf 3959873587)) (node (lf 1099008066820260036) (lf 891806191687614506) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 100064618856502)) (node (node (lf 4228112411) (lf 918839889582620730) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1130525562998865952) (lf 35738356162593) (lf 35738356162593)) (lf 132507192058031) (lf 105563585839168)) (node (node (lf 1368103) (lf 963875881829974080) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1130534361910591562) (lf 57729796874249) (lf 57729796874249)) (lf 3187075) (lf 864783495888109608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855464068462118993960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 15034122312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 7231799291609604079624) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260687)) (node (node (lf 385041) (lf 918839889179967540) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 125359358984292) (lf 3154468903) (lf 3154468903)) (node (lf 1117015867454570708) (lf 8781397859094644441110) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457387)) (node (node (lf 963870385950048390) (lf 8855301946572114755638) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691307031) (lf 137998641905684) (lf 3691307031) (lf 3691307031)) (node (lf 1071983720075411622) (lf 130849266532414) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1080990363466727526)) (node (node (lf 123708011454609) (lf 1080980471284629562) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 1130534359494672422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507124990160) (lf 126454307045478))) (node (node (node (lf 4630585349) (lf 1008906383632285740) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 1080990361923141704) (lf 7046766601) (lf 7046766601)) (node (lf 12396716465226540187664) (lf 6272640657369000624136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195179)) (node (node (lf 3288473609) (lf 1116991671688036404) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 9150666050922397696102) (lf 62125695672337) (lf 62125695672337)) (node (lf 15034212510) (lf 7231916398394055458848) (lf 15034212510) (lf 15034212510)) (lf 3219847)) (node (node (lf 270345) (lf 1026937275487649846) (lf 270345) (lf 270345)) (node (lf 532533) (lf 1130522263792844822) (lf 532533) (lf 532533)) (node (lf 57731139051561) (lf 1071971067906293840) (lf 57731139051561) (lf 57731139051561)) (lf 1080958479038808108)) (node (node (lf 15235080355) (lf 1116994970223198266) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 1130522265537675312) (lf 56630687899719) (lf 56630687899719)) (lf 1859795) (lf 954862088323760168))) (node (node (node (lf 188423) (lf 9150449846254446313516) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 136354475901048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 7969876220142187741192) (lf 119311307530389) (lf 119311307530389)) (lf 3350935)) (node (node (lf 1543675923) (lf 1080987067951743028) (lf 1543675923) (lf 1543675923)) (node (lf 106114751733905) (lf 137997836599304) (lf 106114751733905) (lf 106114751733905)) (node (lf 15369789603) (lf 909818389160509478) (lf 15369789603) (lf 15369789603)) (lf 1116991672695062580)) (node (node (lf 88521223397517) (lf 8855464076158700388406) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 137999044902938) (lf 35738356244535) (lf 35738356244535)) (lf 15906480301) (lf 100066027978806)) (node (node (lf 125906229469349) (lf 1117004870659801152) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 1130525565414785092) (lf 44535120453641) (lf 44535120453641)) (lf 2039929) (lf 8855256902879259574312))) (node (node (node (lf 221195) (lf 8855473077860397006892) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 126458065141862) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (lf 3277151)) (node (node (lf 99516339626117) (lf 918836590779252790) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1130500272888872972) (lf 12148170899) (lf 12148170899)) (node (lf 1099008066820014244) (lf 1071950177185366058) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 123157785034759)) (node (node (lf 6375858207) (lf 864793390150582330) (lf 6375858207) (lf 6375858207)) (node (lf 1581216) (lf 1130496975964553252) (lf 1581216) (lf 1581216)) (lf 16108085422) (lf 1116998271174115392)) (node (node (lf 88859811120685952352403462) (lf 8486529200181396406336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7181262915) (lf 1130534362313244752) (lf 7181262915) (lf 7181262915)) (lf 3293443) (lf 1080956277062434856)))) (node (node (node (node (lf 1597573) (lf 1080956277062713384) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 14228111432) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (lf 3277079)) (node (node (lf 1302673) (lf 8412580087702768582708) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1117024664016584816) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007638) (lf 972859988790198294) (lf 136354476007638) (lf 136354476007638)) (lf 3408241)) (node (node (lf 188437) (lf 123157516714038) (lf 188437) (lf 188437)) (node (lf 100617260679318) (lf 1130534358286712852) (lf 100617260679318) (lf 100617260679318)) (node (lf 57731273498665) (lf 909834883848290372) (lf 57731273498665) (lf 57731273498665)) (lf 9060728938)) (node (node (lf 1008911880453079184) (lf 963872583295090746) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1130512369530224682) (lf 125907840311491) (lf 125907840311491)) (lf 132506990543024) (lf 136349911810154))) (node (node (node (lf 2483200005) (lf 819749698637578284) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 136347495776328) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353681) (lf 8191102041038283653128) (lf 132506252353681) (lf 132506252353681)) (lf 3391789)) (node (node (lf 5436219409) (lf 123159530864692) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 131949851967594) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123710025113761) (lf 8781532972581023940640) (lf 123710025113761) (lf 123710025113761)) (lf 3408255)) (node (node (lf 1269787) (lf 116560447389750) (lf 1269787) (lf 1269787)) (node (lf 991285) (lf 1130491477735243802) (lf 991285) (lf 991285)) (lf 66527500509225) (lf 112162266906676)) (node (node (lf 1351717) (lf 1116994970625966138) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 138001863180350) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2040053) (lf 8486313014205142695976))) (node (node (node (lf 1237127) (lf 1080958476085690412) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 123159665344598) (lf 102266259734699) (lf 102266259734699)) (node (lf 1098997070630109332) (lf 891787499989942280) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162439)) (node (node (lf 10403094675) (lf 8855464075059188760628) (lf 10403094675) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 1130517864806744072) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1876069) (lf 936839988938145830) (lf 1876069) (lf 1876069)) (lf 864791188308672523)) (node (node (lf 87971467575436) (lf 1035927978309894198) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823216705567) (lf 1130496975696117792) (lf 69823216705567) (lf 69823216705567)) (lf 69826572574827) (lf 864793393506025530)) (node (node (lf 125905692565637) (lf 1035944475413495872) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 1130522267014070342) (lf 48933703852101) (lf 48933703852101)) (lf 16712106200) (lf 837761894499958824))) (node (node (node (lf 9887652990688889487364) (lf 9150666019036560490540) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 131955623329898) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962176150) (lf 7969669061156398088212) (lf 999917878962176150) (lf 999917878962176150)) (lf 3391845)) (node (node (lf 810733704834072708) (lf 837769593363054646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 1130514566540247052) (lf 12550824099) (lf 12550824099)) (node (lf 57731273252903) (lf 936856480001851454) (lf 57731273252903) (lf 57731273252903)) (lf 1116998269764829248)) (node (node (lf 10671579287) (lf 112162668871738) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1130525563267301412) (lf 4765294659) (lf 4765294659)) (lf 62129856913489) (lf 136349911810120)) (node (node (lf 127005338443943) (lf 1035933474525855808) (lf 127005338443943) (lf 127005338443943)) (node (lf 13691871426) (lf 138003608305758) (lf 13691871426) (lf 13691871426)) (lf 3178761) (lf 123158993895464)))) (node (node (node (node (lf 1335443) (lf 1080956278002286632) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 136354475212872) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 720650711330979848) (lf 7449731147) (lf 7449731147)) (lf 3293467)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1080989262411546724) (lf 16040468655) (lf 16040468655)) (node (lf 614427) (lf 7674728322658879438870) (lf 614427) (lf 614427)) (lf 3391859)) (node (node (lf 188425) (lf 116561924243510) (lf 188425) (lf 188425)) (node (lf 3691421737) (lf 1130494776001740822) (lf 3691421737) (lf 3691421737)) (node (lf 66527500755017) (lf 1071964470836527172) (lf 66527500755017) (lf 66527500755017)) (lf 864783497901375528)) (node (node (lf 2885984291) (lf 123157785591866) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1130525563669954602) (lf 125907840311429) (lf 125907840311429)) (lf 679987) (lf 7084324435803647606824))) (node (node (node (lf 13221568645) (lf 837764095804915756) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 136347898544200) (lf 92919873962120) (lf 92919873962120)) (node (lf 131956429430928) (lf 765686710423339016) (lf 131956429430928) (lf 131956429430928)) (lf 3211569)) (node (node (lf 14026940557) (lf 1117009267901005876) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 1130484879457419272) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709957996704) (lf 1071944679627227168) (lf 123709957996704) (lf 123709957996704)) (lf 100066028216374)) (node (node (lf 102815008792731) (lf 963870384271835190) (lf 102815008792731) (lf 102815008792731)) (node (lf 991273) (lf 1130500273828397082) (lf 991273) (lf 991273)) (lf 1630363545429098538) (lf 98966516351028)) (node (node (lf 125905424130211) (lf 1035933474257174592) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200121478) (lf 138003205521470) (lf 126458200121478) (lf 126458200121478)) (lf 8523817079) (lf 810740300359565352))) (node (node (node (lf 4899282953) (lf 1080980470345105452) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131685) (lf 125359359688804) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 8781587002582412951560) (lf 1761367) (lf 1761367)) (lf 3342663)) (node (node (lf 12013723795) (lf 9150620987438333214772) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497287824) (lf 1130534357481406472) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1603338648727093284) (lf 972870983906476074) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1035927978913873974)) (node (node (lf 2214846491) (lf 9150666024534118629430) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 1130512368859136032) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69826438324327) (lf 102265051234362)) (node (node (lf 8412490009117514285188) (lf 116561118478400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 1130517869235929162) (lf 48933166948361) (lf 48933166948361)) (lf 69826438225983) (lf 954868685393625128))) (node (node (node (lf 112711552868493) (lf 1008906384169156660) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 131955623444592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882121) (lf 7969714098252183502870) (lf 66526426882121) (lf 66526426882121)) (lf 3359079)) (node (node (lf 954862087519248516) (lf 864791188845625398) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 1130534357749841932) (lf 99517816152213) (lf 99517816152213)) (node (lf 108203214782563847118569510) (lf 108858631045182) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 15034122375)) (node (node (lf 1318945) (lf 102261695512634) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 137999849865254) (lf 13624713411) (lf 13624713411)) (lf 1657386792662138960) (lf 125358553923684)) (node (node (lf 6715398561535624495238) (lf 1116998268758081600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713566560397) (lf 5903624711100845686792) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 1026937274548125736))))))
set_option maxRecDepth 524288 in
private def p27601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d412e85d91cf60794132cb3d04ca066c12c49c183ca168c2d685d9062a2434440836f060619860b883f181ae052a132c25d0bb6176459e825904ae005401181a503560264142829b05460fe459c8b3b167e2d445a3826500a207a4039841f15ca18b404486710c2219841f883791686100c5a48593016e15ec0498357156d20d673e8e831cfe0d4446a825d0b4616b441a89c104620c4c2ea833712b527062d185ad06da243418981f913ee17545a789ff0a3e270241ac5a30b5a20d41b6889b121a073c18989f103f227dc2ea8b4f11b7144c4ff48358b4616b411883130baa2d3c486888112b60b440e788350a4a253246ac25d0b4616b42d485db1672098c57283011d0a0c4c0fc85d5169e13a417d88d511b6144c47242fb84ba06e417d89f1160637841b74e85921a22041b782fb1bc22c0a73fc95d1cfe16b41898231167e0db41b18a009d0739f41aa834f140239fc740c36d04620c2c59d4e7f8b4616b42d485db167235f447381b909d22a8a73ece7d06aa0d3c50085a30b5a17641b781710baa052c55c80d706060cdc4734e7d83ca39ec1a881e50b5a176418a890d06de05c40a3818d128539ee2d6831512b939e66f083729cef097c59c4e75807202e46b24e718bb22d040f28b251ce22d6c0b88e738296035c08a8b0e9ce30794737c119164907960bb81e482a3176406b8151029139b617383550689378605d8de095c3046408a8b051bb22b82735c403011139a659e853b168d399e01e80689ccb084c5c24e6384262cea6a8cd51158539862ed8d4d1cbf165c2b74e5d84562fda72dc03d00c939662d48e578a1615ca72ac03b00d1390e210841d1c85394e05c8e149c8f02cc5734b07960e044c58e4dc78126371c3174e2f9c8e38bc5764e5182322ca2727cb991afe2e5a726c3fd1c9700a403c4e49815e02a455e420b841608545634e4784ca09845b745fb8d4217ea722cad51afe2b4a721cb851afe2e0a6f5c04f012637ac0824e41816e024a322c6b50c8938fe27a84f917b538f625c81969c770dfc2084a8588c62a1271cc30f12a50ff66bf83f515ea0ff45ea4e37816602bc5624e3593ee37c42ae8a009c6706740f54e3191f20ad2717c25f15d138b64ae89590aba254a715cb8509f22f4a6f9cdf300f536be6d782b49c532cec5a384f91afe2d12713c6b30ce938965ea8dfd17d5388e57a8dfd15f9388602180849c3f00e46d2462780e201440d08e05049e189c357862e9bd337a43144e1d831a0dca70dc15f012601e470cc6090d5a17fa70bc0450111385601c80849c2717644d585571349384602b8e0f80ca197e01c803b02b117ce20f842317a517c632f80930be6184a2f3c6250c5a179c2f885f70cba00122f6c0930c1218342f385ed0bee196c002c00500c1383604983b30c1a1a8432d4e0b8c5a19c432e4e0980a2014c5c14e078336096a702c1a103d5380e12389a69c030dec23183b69bff37645ac4dfd88e612c26fdc41f08462eac6bf8ba89bf300ec6b34df79afe2f6240bcb451afe2d1a3edc817048e1f6a6fac0c1007a019a6f9c60111f31abc31f48358bb223e441a824712b137c650289fd0abe27e26f7c0b306d236c26f6c05900cd37ae30a8de98d4218326f3c2291585001600283b29bcb14ec5954de380de01c459e4de182a636aa6efc5d90356096a6eec4f1076d376e6bc82b29bb3053c6e14dd78466019a6eac05500c5374e1418dd1834a096a6e7cd7f07fe0ff45ee8bd117de014c20a83770786372c5fc84b108be356a6e6c6ad0cad372e20a805302d2024c6e4c6090bce198c2144dc78d5e182a6d6c0931b5a18826e2c03900cd370e2ec81469b8303540854dbf807201926dec3fd07e936ee0c684be9b731adc345c6b10d1536de31680930be218420f2c5d91b6507760ee801503c936d60d081e89b6703740a54db1856636be049863d1b5b1ab43044dab808202126d4c421083a369e5ee8d7f17cd1a6e0d181fe80d3015403445f58bea1a6a6d2c0b900c9368e2df85e31a7b34f42e94da1802e008c0ed4d9f807e353a6cec0b900cd366e06080629b33073c6be44898bb2052a0d7c5bb0912175a0d6c1ad035e16d26cbc5bb0bb9190635886409b2b16f417483029b2735cc01245e58b9617926c8c5b70ba9363e0c684c08cd31ad4334434d8bb20d2c1a682f704a936361b88d8b85aa0b040504d89803e008426a4d87854209526c2c54b073610226c1c5b908a936060098021074935fe1c283f89afb16f41804d7b9af6316c1e68c549af735dc62e83d118a535e631286ad0c7935de1f183cb18ad35d617583009ae7069c0d485b49ae3016c1dd4d6f80aa03240324d6d818205cc0c84d6b8b1e165c6b4c29f0141113606d844c885b104c2164d678182359602a80649ac735346a8419981aa03e20cac199012e06526b0c5b70bad357e2ec89b09abb0154061823700cd356e1d884291ab3195c6abc6ad0cc5355614f85709aa710fc04b84ae9aa32b542508ada87e70dfc1f94d4f80aa03140334d4d82ea12dc2574d4b80aa0ef26a4c055018a01921f9c3fb07e51696224844b0b6616941808d4783b207140124d458546095a6a1c1ab04a5350635286778d6219da69fc54f0bb934f635186b38d6a1aca2adc445088e00922acc5590ab6024a69dc2e7069e0d0a69cc1ab0542081a69bc2ad04cd) (q (ReplayFast.packedGroup 6 0x1c5c37086a710362c0c0f2811f1601206e09486e18dc21a9c5618abf03ca045c56046e18d4e1a6c2eb826501821b8410485a30b56018c01f845b12611c5e38b85d69003004c01c815b02911a9e2eb85d90d4e035c0a4814d0e2d1f666d681808f9b1a44307471791aa0dbc55146e18e2e0d5437046a78bae2354551826504121a9c58c811f1586015401d806301861af606083708d4f1a6c2eb805701aa042c04b817302f61a9c54a835512851a9e5a685d711aa2a8c13282090f9a2d4403585df1586017c51c469b8bae235455185d91abe1bcc34d86bd16321a9c06a810b02e605ec5a685df16a2266c3e6c371097e1d7e14f86c38b1615ba35ec5d90ebe079434d85d91abe175c46a8aa30d4e035c0a6848906e2027c0bc8b310bbe2cd44cd856f0b1612fa353c5d90b4616b4353830311111a9e2ec88f7063e099234dc5d911ee0c342eb4627853a1a6a2ebc6270bae09945a083331381189e19482648baf0ce4132c5a30b5a176412782650d4e1f8c31381710296035c2eb87cd063a0c0c3dc45d78bae040473d46a78d4e189e3138b408d4f099412785d902e2051c0c688088c4f175c08085d9049e1f6440d85ad06aa189a339c6a90d4d175e13285d9049e1f6440d86c30b4616b42eb87b906060c04023867306c218fc1aa87cd13820c540b980d51b3604345618135169620240c68487033119ce12785d90fb2206c3f183510c7f2d040f28b248baf093c2d183371032175c400824f091a2022132c5d9049e1f6440d826506a218fa336c66d0ce61af2132c26516b518fe1b787e284cb2d040f282648c4f0c543e6426582362c92127c5d904ca0bec43681e5155a2e94592804f0c7e2d6c0b0824f013e05e45e086271726096c6ef802316fe0fe41448bbb00e610746f74627816601c41438825178a15bc2b9857509e236bc313842116fe14145dc4825884a38c2127c1e5155a2c9431f8b5b02c2013c5d285d90296051c00f80190042035c0ad884d1726093c4128bc51c62107c742c3f9177538c614380711bdd20962ed80a10ade02fc2cb424f974a2e4c143807101660fe45dd8825054a2dfc31381a109e2093c2b4862f0aea38c2412cba517260a1c0388825178921360f28b2502c2013c2ec8e7d04b6020c14282a307ea2f145dd8073104b107c6f7463f955a3a140f28b25009e2e942ec81710296376400f802101ae2bc4587806d015200c403b86010d5e182c31f882504b60a1415183f9056a2f145dd857b083e2ef40498d4d02da2f02412c5a30b5a176c13f884d062a0c0c419831d10493a165d285d906c20dc40b8814b1bb2007c06b8af1161e01b4054803100ee1804357863f05660a141438ab784b62e4a556c1e5156e2ab473dc5ad06292ade2d6831511ab0d842ec88d490db17645a0886d156e0d8446ace7f11aa357a55bcb4110da0bec556c36d15471764551486d90da16b40fa831291b715ec4d648758bb220fc43a8351109921b617d826511b621b459d48db968217646ef8aad03f2236c41f887506a20db442648db967e2d042d185db04fa072c1b685d5169e0d8c4f888db13ed2ab659f8b410bb20db41b18aa39cfe25ba436c2fb03ce0db417d8b3f168217647448b410b5a0c4c73f486980a217646da81e91c0e2cf217dc26505f6168c2d685a90bb639ec5a08869058e0b0c73f886d06a22adc189823103f22d3c2748aad0a222a8a436c2fb1cf62d0443482c31cfe0ae416385ad10da3a060fc831290db15ac71a8b5090d339ec5a082fb0b4616b42d485db10ea0d441aa884d10660b444398313046207e45a784e910da14444344e7f9cfe0d3c1aa8a009cff25741a8890c9cf7079417d85ad0bb20c5473d82c306de21d4419817106aa3a140a54e7b8b5a0c5417d8e7f058e21d4419884d06a239ec5924e7f8b5a0c5417d85a30b52176c73f890d13fa28041aa8b25061e2dfc11885d509d22f0c4ff852513e139fe2d6831505f639fc1a8834f12b939fe2d683150b462c9473d88331cfe072c2ea8bc3129a256c29289589cff168c2d68301065e220273dc5a30b5a0c3c18e832716fe08c41808e7a85f7168c2d685d91abe20fc161896f05f6079418a88f706a62c94187831d16fe22241188300906b15bc28442fb9d1a2d02132c83504ca3a2c17d48d586a623da17dcb410bb209742d185ad1d1a25bc15e8257167a23547408b390602098c73f888905f62b9246ac25d0bb22d04746896f057a095c59e85ad11ee235411883129d1b357c2d185ad0bb20d4c47b831304620c042ea8889066226ba745c5a30b5a17640f2831511ee3a2c4b783270baa26ba745c5d90b5a079418a88f70b460dbc0b8814b01ae0c0c1908888906b0994745825d1cfa07946af85ad0bb20db418a896f11ee0d4c5d28b9306d2098441a8b5a9d1709942ec8b41167e0db4744c36312dd3a1e2ed84310b2539fe2d185a90bb606dc274426584ca2d040f28b251cfe09945a081e51d0b2c9406b8117161d3a0e5dd841f178939f62ec8e7c9cff12240b8811b16b539ee2ea88e4906b05c46ec8af084cb09742ec883504ca0d541a78a011cf62cf412b829b06d939ee12e85d903ca39ec73ec25904ae007c04f84889cf70c345904265906a09742d685d91cf60d4413281e5062a24341b7836d02e20af40a5825701ae2c8408b8b0a84cb09742ec82649cf7) (ReplayFast.packedGroup 6 0x1458c806f164a0a540ba8b1b015a16b418d815d013e01342ac81eb09e215842b98b23166a13e45948d7f1656107c04986090c161ab435785ff0c5e3aac59083410a7609422b0c605000a2c640378b1b015a2c940ae804d054e0dc45518ecb166a158471a4605813e17640cd81a104b62c822acc04d023e05ec592800516322c7c0ba8b1b015a266c03782950b5a0c6c0ae809f0c5a189433886ad0c2218f43028e9d06e20adc55185750ab215bc59a460582f6047c0ba8b1b015a001458c806f163e2c9414a815d009a18b43388611012618a4350864b0c62181404f85a91d562c840d0834106b609442b18b350ae615bc2c5850b165a35fc2098b2a9d5700140bd8b1900de05d458d80ad013e176412b826d04ba3b0c571499b80de0a540ae809f0bb2266c31686250c5219c435686a10c2218f4325809306b20d04590825b04ae008c12e83f905662cac591841f08263aaa766c41f08463a7a6bcc09f0ae615bc27885751af207b271ac297009a02bc04986090c1a1ab4350863d0c520adc0f585750aaa13c471a4ecb8512027c2b9856f09e215d40f58d799af20ada764c25b16ad1a7e0ba8b5a8b431ac434f85a090db01dc436862c8fa717643e983510f813b1e5a68175166d3b161a08358956f027c2ec819b03422ada761c02900ed3b0627885729d7f2e8c7458b789d7b15cc5da4005823e001275dc291050e2e9275ccae702a22c1275bc09f0836107c5ec8bf91d6b14142b94eb397f23ac629d8be29d530a645d14ea786ce0ada750c30d1775377604f809b177635fc1fc8bb900460dd42318ddd040d1bb623189968dd30c345e2405d82322daa002c05d026e1c5c0b8817903ca05740268b1f16362c945988aad015a3a8c59080710522024c304860d0d5a1a842fb865b0dd20c247508b2b0a762cd40028b330dda08b45914ea1813e026c0268d7f07f22ca4011837506fe081c59384f11c0f0f241d946e983ca05e45988ea3164a017458f8aad16420a440b88b1b015a057402680710126183c348864d0c1a1a8432d86090d5a17dc3748005166a177c1b2835c952b13c41004005813e01342b9850509e22ca459983d500091ba60f286e9164608b459946e9841207940bc8b311d462c9402e8b1f155a2c841488171163602b40ae804d00e2024c30886710d26183c348864d0c121ab4331809f01361ba458e81a3040213c454a8b350ade141459985750b162ca459683d5085d2a560ae8097013e177c2b2835d0aea0d8416f46e983ca1ba2376c20903ca017458f809b0c4e2c74374c2271665017609b871702e205e40f2815d013e01342d685d903ce0c6c376805d16362c9459880ad052a3a8c3748ea71d52024c57186090c1a00a435686a10bfe18a44cd820f163a3a2c59081a103de13c42b98077166a091c2ef88fc9337027c2ec8db503d2381c59046e983ca0174592829502e22c6c05686ed0b5a079c18d81370e2e01341b88b23042a0d9c36b869a80bb05c402e86e9133602b471b8b5893371ba40b8899b042a04645ac499b8dda05c40bc81e502ba01347508295133604645828b6702a22b9c0368ead0c5a19c454a4ead813e17646da81e91c0e2d5a374c17102f23ab4374811916cd3abe7038b9e9d5b05c405680a515ce054408a8b049c9710946d446e99c963a8414a86ed03ca16b40f3831b026e1c5c0b8815d013e013408c8ead0fa61ba475782c70ade25845b585550ab237a66f481ec9d5f176447e8e7d106e091c5ab4ead8dda07942d681e7063605c40bc809f0bbe2dac2b7858b16d22d8c25f83e7122d3a7e5b08d7f16bd392e10e817102322da2376ce9f026e1c5c0b881e5009a176458d8b25015a0a5472583711d3a08541b3869b0dda0d5437c469b83ca05c458d8b2506ce05e45988ea302ba027c2ec80931b62182412e86ad1cfa18f459082b7048e15d434d89749c9707940bc8b311d462c9414a8171163602b40ae809f009a3a9c04986090d5a17fc7548e4b15c53aae59686c316693aa60f28171163605440928b009d4f01c40368b211d4b09b45714ea3883a10845958d7f16513a7e0b883111d3d3a860b88e9f82322d6a74ecba506222c8a74dc8d512dd18ce308824d0ce218ca74cc5d916e237445c84e97853e15ca749ce9316a13a2e0d28e8a9d2b196c1d84e9386822e8a748c3f9175509b62ec826d04ad386670c80929d1f024c2178d570c113a365c8834117493a2e2ec826b04b1266e08a899a9d13011c0d181da906b16a441a4e7b868204f2718c09705ad38862fd86029bcf0d041264ddf80b2189a6d6c07104991f363e680929abf176414e82d7012e02f40a3848901ae056a570c12b02422c02556c5d910352a5630886050126105c20e84211c9a2d82323c6b10c8d27062ec81470912035c0ad807503ca2b84580899b824a2c6a38bc26503ca39ec18f426584ca266c59f8de70e2e2c0c13282091ca9266e38b8b0304ca08244cd80550076030c033499b958609941178b4e911316b418946078cce193c303486d8ce21812426c0bd04e60b5a412c0bd04e6388240dc1ab0542096a38bc0e70e2e0994199826504121b34094812715862cdc060806a8e2f168c2d683028dc318cc00786a78ce217ba34dc1e502f215bc59885df1669175e14e81fe863f1b8434d85d706aa1a9c13285a30b5a0c0c18f88e68dc3))) (q (q (ReplayFast.packedGroup 6 0x89c55680050bb2108420d8ec7173e2fdc5f1834107aa36f457e827f1b513776374828b013e0d742b785db044e165c2b9850509e204bc0028aad1bc605742ec8b3716ae2da45af8341045a0f542f6841b16c236f413f8ae71b53098441d45ed809a17b2374c12f16b604bc34f835d044e027c2b9850509e200145568de302ba01340b98b250c0a2f0c5dc8bc107aa118c21085f107690d760978005044e2ab46f1804d0c0a377476c8227155a181409780051bc6057402685d90dd21094049835d0c1a2cdc5ab83710d420d044ba896f0cb614ec7664425883e10921aec17502e604bc1138aad0c0a3b6437480051bc6057402680930c1e1a44326835d0bbe3b1c5cf8b3106820c341ac435d800a089c5568de30c0a057402680930c1e1a4432681731db20d6c1ae8b2106822c621aec005044e2ab46f1860502ba0134049860f0d22193476c830d06b91ba60028227155a378c0ae804d16d63a4c0b98175166a2fe46d480930c1e1a4432686e906b13b660268005044e04bc556860506c63b62766c425009a177c2af8e0702ea2d846bf83f916be0dd41bf83b307922d72703c04d17c635fc1fc8bd906ea0dfc70344259d9a109421181751bed3b6e6bf8be29db32ab46f18ddd8d3e2d6c5a08bc102e62c9406984a102ba1c8c049860d0d42196c5dd8ddd1afe0c245dc84631bd53abe0bd8ea382322c8274fc1191c8517ce2f98bdd08362f9a721cbc102f62c9240bcdbd17751be61b383411071181675d828b172515660498daf0c121ab431e8ea71726097c5b94227800a057404f804d0ab218140b986f90ade15d4113881716762d545bf8b8b1c8601bc05680930c121ab431e8e9f16fa3a9c1168b8c9d3f18140b9881716aa02b40028b3b00de089c0ae804d0ab22e2c72180930c121ab4331809f0df215bc2ba858b171a2e1c5b6c3e7085d205e113809f0df215cc278860502e61564002804d0bb22db440b8b4d16ce01bc0568eaf1d463b5c5d883671d96066c0d08e9e9daf027c2b785730b52162c2858beb1afe104c5f14eaf902e156410e8bf69d470574049860d0d4218a404f85d91b6e38147574e9f84b62e7a40bc227013e1be42b984f10c0a05cc002815d009a17647518e9f166e02b440b8ed304b6008c0cd83f91b6e01cc5a34ed39bc62cf40d08db6902f107421088169d3f3a8c113809f0df215cc278856f0c0a05cc0ae804d00de3b4c7648ed51b6e10742108e9e9dab02bc0588b590b162d8a764c09f0bb2066c0d08ec89da701bc7518b6d044e027c37c857309e215bc0ae804d0b521764056850b075a35fc769819b0342096c2508e4e9da715d46db81eb082e10743128bdf0d5a162c31e8ea717553a8e37c8005043a2d3c04f85730b52142c6bf84a117c92db6113809f0df215cc278860502e6156408f815d009a18fc5ad8ab7178201bc05687231b6e08745e14723883a10845dd8d7f1771089e04f86f90ade18140b98559000a1764113829505120a3c5c98ba504ae09b42c582c71786055c25f821d0e45089e04f86f90ade18140b98559000a17645bf829105162dec5be825704da3a2c2c582c7171a055c5b684bf044e1c8a37cc6f91d333a6414b829916fd3a665c7829517891be630281730df204bc5b54e3585a20dc237ccea30ab2001437c8b8b17822d3471a8b9f06823a6420f84231bef37dc5f14e999c6a2e7c0d08005169a01bc0ae804d0126182c30686af0d4218bc32d82510a762f8c6bf83f917b20dd41bf84f91c0f381c5e74e35800a2d34037815d013e026c02685d904b6008c0cd81a507f22ddc5f1820f083e36dc27884f9077a2f6237ccea30c0a057402684251db23b6c37c806f01261834350865b1da63b5c04f8ed51c6a08541078e989dab027c2ec819b04b63b5271ac15d02e60dc4752899b1c6a0d9c76e4e3580de109471a8edd89422eaa37cc60502e60dc4212800502ba027c2ec8b3b16822cdc59f8b3d0bbe08541b3825b0df2066c71a4edb8c0a05cc76c8371084a00140ae8071093a2cec5a08b37167e068410a83671c693b662128ea3000a0574026849d0e2e2cec76c8de3167a39a4049853b1afe0fe43068e29168a0dd41bf86a11686196c7034ed9800a057404f809b009a176412d826d1d16008c0cd8ae5167201b41078db709e213e41de8b449daf12845c24ae99d862ba276ac4a117313b4e04f804d0bb20fac1fc802306ea0dfc12d8b9516f6393c27c8e069d570f3c2144ea589422eea751c60502e6156400280ad014a02c459b8b6715ce2d8c6de899b89422d82302c559023e00140ae809f009a176458c8b1f166201bc3028ea313362c8412d8023034a2c741078eab166a0a5c7698db7015e02947528b229da7026c27884f9077a2ca2755c11f000a2c642ac8b310bb2027c4cd8b2104b62c7c0d28b1d041e3a8c302806f02ba01342b9856f09e23b446db8295164936de6db81ea9337047c2ac8b311d462c7c3028005163201bc0ae809f009a0a3c7558b350ae615bc278899b03d618b4338861101263b4605780b11646162c5964eab823e2c7c147855916623a8c0028b191d563b3e2508b2a9d5718140268d7f07f22ca41ba837f09f22c9c1e483b30cba19c4316821903d5156608f817b163e15644cdc21d1665156608f817b164a05d458d83650ab1158620980928ab3047c0bd8b1f0c0a) (ReplayFast.packedGroup 6 0x34c1288de51669392e0008b6d09460d0474f8b5a96db089c5568ea916ad1a4e5948b971772034c73d4425884a2daa2b2c6a10bd50d6e7288b5e86b33a8c5ab4001844e0d740058dfb155a009c0028de302ba013434f83410522024c304860b0d5a1abc331861b0c5e2db409e800100120934128825d06b22f645fc8d7f1d610d660028227155a378c0ae804d0126184433886930c1e1a4432686090d5a17dc005835d012e027c2d185a90bb617642508da70bbe0d6c1b082d705ba082411883590aea018427485650a2a268a6fdc09f17b6392c5ec8eb71db52f6e2b78eb50b162f6420b8bd496db002c1ae8227013e2a562b78eb50aea162c5ed8b6d17a91a7e5dc8bc11afe3a92013cb271c9d002e0028227155a378c0ae804d1bf63af40058b51167a009c1498092801739ac0058a951cde1a7a54aceb3001605fc54a8da89d6739ac002817c9cd7002c0808e43152b3a940028227155a378c75e815d009a002c6fd8bc517260a4c049809f01360fe454a837f176d002e75e8dfb000a089c5568de302ba013457980930016009a102c231062a189a013cebd1bf6089c002809f01363b341fc8a9506fe2d0a005ce6b004e00141138aad1bc63af40ae804d1bf62bcc049860b0d5e18bc30d8341027a002c004824d04ba08141ea83cf17d939ae0138005044e2ab46f18ebd02ba01346fd8af30126182435686631d562e6a703c04501091bb61bf83f8804f089c5568dfb0dda3b347038dfb0dda3b340028227155a378c75e815d009a2bcc049860b0d5e18bc30d8341004e093412e8e6b1d5f002c09e4027804e37ec0028227155a378c75e815d009a2bcc04986090d5a17dc1d6809f0136066c0018eaf04120d641ea80609d5f16a428382009cd7009c6fd86ed1d9a0d041028b7987aa0d660978b68840b00141138aad1bc63af40ae804d1bf62bcc049860f0d22193430686a10cb6182c357861b0c121ab42fb835d012e027c04d83b309e208141048061000204f2102c20505ae0c241b08358804f37ec3768ecd068200141138aad1bc63af40ae804d15e6024c30686a10cb6182c357861b02e605d40138ee5009a3b642ef8bd117ce2cd41e4837908c60ec2013c17502e637ec3768ecd068200141138aad1bc63af40ae804d15e6024c30586af0c3617a4735802700963b9476c85df17ce2cd45bc837b01a6067c0074e6b82ea37ec3768ecd068200141138aad1bc63af40ae804d15e6024c30586af0c5e186c757819b04a239ac7594eaf9bf61bb4766834102ba00141138aad1bc63af40268af30126182c357861b01363abc01280cd02793abe6fd86ed1d9a00141138aad1bc63af40ae804d15e6024c30586af0c5e186c1d685a90b56005c1c78eaf1cd63b82772cedf16613b86770817b1dc7127c5f14ee19dc2127c5954ee1868200141138aad1bc6057402680930c161abc30d8edf81a604f2735c3411cd605cc76c85df09422f9a76cc5ab09460eb423d85d9132e12842318b2a9d9b089c55680051d8f1c5c7348b509cd7057404b83410bb204f4250800917ce09342ef825d0eca39ac0ab4eaf8dda00141138aad167a381e5cc8e0716ae2c9c754c227155a3aba703c175164f12845cf4af385223aa2376cebd1bf600141138aad1bc6057404f809b009a0fac1fa83f907f636f43768ba3172a0a6454a80928ddb0dd40118ebd1bf600141138aad1bc6057404f809b009a0a440498e07152a2f445a18af30bbe0d0401486ed1c3605cc5ae46ed89460eb42ec85ab08f61bb45934a958c1a1a8432d86090d5a17dc1ba8023009a00bc1e480610766082454a4e07800a089c5568de31d7a0574026829101261834350865b0c121ab42fb809f01363b1c0ba8bcf1c0e00bc1e484f100c208241004ec7800a089c5568de31d7a057402682910126182435686531d8e2d7401783c907253b1e1488ebd000a089c5568de3009a3b340bd8b4d179e3b1c57e4ecd85223af40028227155a378c0268119164e2b8c58c8ec7805e386a75ecdfb084610845fc817502f62dac08c8b349bf70d7404f856f0b1637ec210841517d605d40bd8ecd16c537ee1ae809f0ade162c2ba857309e2089c0028aad1bc605740268dfb1d8e2fb41e78ebd08553b3608c8b2c9d8f01340ae8227155a00146f1809f0ae613c46fd83d51d7a0d742b7858b0aea10bc5cd8291045e17b275ec6650cce1a84327865b0c260ecc049837506f60a44749c3f9173137ee0978b5b02e6047c5924da98d3e2f021aec35d174a089c556835d1722001459f809f0bb617641a08da91bf62ed42b78eb50b2e2ecc5d483d50842106c5d88bab02ea36f4748c1570eb136a61ae8005167e36a45d48d7f093e2eaa6eec291068200341f782509b5300141138aad1bc60d745c8829102ba0134049860d0d42196c5d983d51b520ecc1ba837b1d2136a604f84f109e63af2374c4630bbe265a1aec005044e2ab46f1815d013e01342ed812f06ba15cc2b784f10a0a15d42cb84270dd20a2c6ee817302ea36a4049860d0d42196c749822d17ee2ccc700846317ca0edc1ba83f8845b08b41ea85ec9d2700141138aad1bc60a2c0ae804d168a2f645cb8bdb045a36bc250826107fa2f4a6d4c5db0b2e109c1138aad000a17646d48b4517b22e5c5ed841d06822f4c1fe8dbd07e6098413f8bc707c220ea6d4c5db0b2e)) (q (ReplayFast.packedGroup 6 0x2f64728c50f1c3313e44d2426d853609b26fdc2611d85372e2aa8a3897e30dfc5f6c0bd0821092e065824b07f12db62ab855d0f1d2bde0268b8f17ba2ed45e88215005e0f2403049858bb2261254ac0010bb2028c05280b106f2096c00d80a093572f9c2d485d90a1e38ac4d5407986162e12002c06f0002013403c849d0eea35fc4bf83f917b22e7c1ba837f179e00bc1e4800517d636f457e80a5132e0a1414f82a517622e2c13081a1042a093403085fb0c61265e1fc801d049309242b7400580de01340588415132e0a1414f82a517622e2c5e0821502ce00124cbc415016215bc2b9857509e210ac6ac8722902f02bc20d822c8eeb127477146c3882601341bd86c28e470134361c3cf0765002e02685d9155a096c5c581a5052a002c5bb45eb815e02945774421815e108427b822c800b00140494461842a36da113c5d904b6006c113435f95ee09fc1acc2610df109265b683f4844f176c2ec825704b602840d2899682770ec422f810c80f304e403c813b013a092209dcbc10bb20d0409d8b9f0036096a03cc13900de01341138079084e0d64142829f0546205c5c98723174a0294014826106bb386403b435980f200042b7835d07ea0fe421a824b803a028203cc22700de176c1ae83f507f20dfc208807500f20a1440b84610d3d01e62ed835d07ea0fe41bf8411003a25fc11380790002028405d807d06b2092c34f435d9d4a089e25085d90682089c00d801d013a096c74940798272015c03c8249978204ee03780010bb617641a08b9f155a0a8c12b897f04b62e2c5f1819b034a0a545bb820f02762a545f5413b809a02c4209835c80f3015c113869f00ae089c250813b027201bc026842106be1b0c21388171776029401483f906ea01e430186010d421abc2f5860b001e092404946c38942015c113835f0bb62eec1fa83f906fe104403a8775050a1b0c40b47758bb612845dd83f507f20dfc20880570002028403e824b977a0f3c361824b0ee92db621a80a086bf2eec4bf8b92844f128409c806f0002176c2ec8341044e009c55682a304ae096c0cd81a512fe0d7c54ac56f0142162c4cbc0bf050525fe2ec82a304b6008c1fc435f809a2f7c5c28b750162105c14a820f06bb15cc2788db6844f0d0409c806f000201341d6842106ba089c21380c90dd20de40528029014201e41428e18844f1084250806f0002176c11383f507f2008c1bf841106be02ec36180a105462e6a113c04d0bb22e645ef8aad054602c4113435d88420eb4037804d06ba109c3748b5706f202b40148e1b050a0a2c102856e8dd316a455682a31cad0d7621084a100de00042ed85d906ba0fd41fc802306fe104403a835f0d860de4370c2a304b51b0e037846181620f3c6e5435f8bb20a1414580a104b602f45c8435d809a17645b08b9917be02b455682a3044f096c1e78b85034a0a545ba800b8126083c01680058c1a17ec0304001813e001400080af014a02c40058b3f15ca2d246de86c31d99023e2b78eb51752162c5ea400b80020294058808f07fa002c0ba8173015e089c556809f0bb216ac34f80270dc20d041ae842506be2f8c2ef86e908ee2f8423089968dd3023c0058175013e089c00080af014a02c41ae84250d3e0ff41af8be30bbe2bdc5ef8aad004e0d0404b85d90972261421d840317920f845f2435f811e002c0ba809f044e000405780a501620d742128aad004e1a7c1a081730dc2128429d835f02422fc21afc001016205d45f580a515fa025c2ec84b912fe10ec2018bcf07c22fda1aec56f1d6a0d7c5ea435b97f2118c59a408f86ba16ac005817502e60eb423d8001016202940578227155a0de4370881706821ba41ad84a1011e2ec2374c97b0dd2266e57e8dbd17d51ba62ec86e892f72bfc6de8bee86b72f9c5f185df1db1023e1138aad00020294058800b02ea0de440b834102e61b84069835d011e00146f1809f06f612845fc8afd0a760d6c5bb8231104a060c426481797822ef457884a1102d1b863498ae31b7a2cb21bccb9f15da2e6c2508dbd17310d761138aad000202bc058809f0ade08140058175014a0d7c5de834106b90d7e2c58aef176236f476e435d801605cc000809f0ade3b442d58175075a11ec05885d917d62fb423183d512f508165c8858b1735002e00080ad014a2b9c0588b631b7a2d841138aad16ae002c5b5853b0bb22d6c102834106f22d74201898a840b000405680a515ce02c45b18dbd16c2089c5568b5700162dac29d80af16b2023c0028de3013616b45ad899b06822d9c0bd8b1b01a60d6c1028b5286b70134016819f0dc20942005c001015a027c76a856e8003089c002809f001600045a28d7f1d6a3b32000c00b06ba00141138aad1bc6057404f804d000205cc0ba869f16da009c6fd83410126182c30786af0d22186c326835b06be35fc76f86939d9e2cc2212cbf90942369a1afcaad004e0d045ee8bd91652177c186835e86b700141138aad1bc6027c005800116da0574026835d02ea37ec04986090d5a198c54a40018016089c04f800102f62db4349835b1afe3ad472581190849392e59a841f16550d6e0bd800b06b52db65b6829105262ee475a8bc496db2ab45c98b971d6a2bca349c00102f6002c0028227155a378c0ae809f009a024c30586af0c3618bc3498d7f1d6a2db4725813d0012) (ReplayFast.packedGroup 6 0x20ec15689648eb30f4c1e48bcc8de704dc0ab85d9174e0f243ac405d852201345c38bad1796085401783c900c217dc356862500b91ba600283f906fe00041fa806f026e17645e88dcf17de0f246a68e90840b00140008111095e12c422f83f906fe0dd46bf800d0522059c037804d0126182430686ad0d4217fc331865b040a2f1c01786e9136a1bc45d486f307fa098403d46f387b610a2378c3f906fe00741fa85db053a092c5f680a08dd3044400283f906fe35fc00084af06ea12c422f800d052201bc0b3804d0126182435686630c1a1a8432d82050bfe002c594846d1c9a2f5c1f28428840b013475583b107a60f245e684b3179504460028001022212c4378820517a637f423586e9165517b61528eb4840b001400681110de2000425783410bb2107c20983ed131608142f6808f854a023c1538ae8840b17643798001096216b446a87670be608145c78dfd06220c6c47b48d5894600042d685d915e637f4235831b11aa25bc1b88d4d053204845f44af38bb22f545d48d4d16be0dc41b3896e95d3176c2b78a958862165a3b3c5a9053e15cc4cd850a8de30004257841b082a2f7c6a684b316c204c45f04111800a0004088849f17a637f459584b108d61ba60908be08bdb00042588bdd040a11ac0908bf485333894596422d809a13c46db8215043a2eca102cbdd1bfa2cd2005c16700de002a088c00d052201bc0b3804d01261834350865b0c161abc1a080050002127c25884af08be046408883b082330f4c1e78be109662f7a088c61b00de3aba02ec30b1b6900b614f8e56801b059c002806f0bb200341f58d7f07f2008c1bf802d00ba2ab44bf825b04b20a6c12e81191b4e2e0c5d48bc70832085401783fd1be6044208ccd7f084610545e8897b15ee00bc710807a80bb0fe41bf800107d604dc7278b95084610541e48ba3173636f44cb8d4d02ae0a7c5ab837117220d9c3b3402d800212c422f83f906fe0dd400e80231afe01342ec802d155a25fc12d8e990536024c304860d0d5a1a842fb865b15ee01741168b8280bb01341d883b7079213e45c0402d80020fe41bf837507d601347278b95005a0f2432b865b0d5a1a84331860d0852024c5cd8285132e2bca006c0050002081402e800d0be6106420f8dfd17be392c6a6811916c1003602e829902ce00140378001009a024c30686a10cb600345568b990bda2e5c6fe8b21096211ac0908b9c8bdb2ab41bd802d8002013425884af08be0ec41e983cf0de1003602e829900de059c00280010bda00b400689b5093e2f4c6fe86e9165526d60008b831bfa2c7c258846b02422e22116c60d0d4218a430486ad0c7a0a64000804d0bb22ea410a811104ba096400f819b03d20c24188810b1651044614c82b3056a0d9c2bd8b5f1a9a2f52006c29900de059c02680930c1a1a84314865b000217641d6822d170a38ac5d5821503d607b40cd800d06120c4412d83b71656027422f8110845b01bc02680930c1a1a8432d800106f608b425884af08be0ec41e983cf0e472e242598b86845b0dec02680930c1a1a8432d8001045900b6037804d0126001400085d905363a2c136825704b6097400d819b005a1c8c4cdc4b1095e028423580cb018e1302391c6090d5a17fc0378ec315e900b6037804d0126182435685ff0e4600b44cd807715d5266e02684f9041e36da391c6090d5a17fc0378ae88bdb0a640378167009a024c30686a10cb600045cc8b7b0bda2e5c6fe86e9164117b6000804d06f608b627c822d076d0176002820500022f9c2f685f3082637f45f78b351a9a01722f6cba3155a2e3c74c816700de000402680930c1a1a8432d85ed17ba37f459a86e98962034c188845f1bd517b6000837b0bda0f4c1e78bf517de12cc25745ed800201341d8822d88be12c2102c16700de01341168aad054a3ad42b78b9707e615d42f68ba10cae196c1ea86ad0d42198c306842f01260a2c102422d800212c411689850e460fcc6fe846b044e2e740908b2087e70fcc3748b9687e70eb420d83f2930b0a2c14a8b7c8e470004116816700de0134049860d0d42196c31485ed0eea2e5c39182a31d811dd6258845f02ce01bc6fe822716f6002c59042278bb60a8c2b782270b2d1c8e02685d917062e5c5d482a304b608540cd81ea8bdb0004258845f095e01342f6837b076e0ec427883d3079e15cc15186f1973612cc5ce45ed875a0fce3748b98845b12c425785a9053e15bc2b9858b0a16016c23584c1018e0282005c0d3062237aa002c005093a1dd40058bc107e601bc0b3834104590fce05280b1133508b65fc82931afe2f64211804d0126182435685ff07e62ec4116842b17d636f46fd8afc8857176c2ec84270af6164c4da855f135908b61168bf687e735fc1f98bf917b2108c149804d01261824356860d0d42196c31485ed0c161abc317866300020a741258beb08561c8c2798bf688570a4c0068251130a155c21545ed97f20a4c5ec8423000201342d485d91716143c0d084f903de1bc41da83090622117c0888b308017001424e8bf90eea35fc5ec842300de2e7c5568b8b052e13e42f68bc102ce002a2f6c49d173e02bc54a829b1761002e5568b8b07e635fc5ec800b0bda08545d843f39afe2f641e483cf179e0fcc5f5400b9afe2f64000829b0016092c1e78bea9cd72e2c5fc85a90bb2)))) (q (q (ReplayFast.packedGroup 6 0x83c338862d03d5017608885a9075a143c74c8005000201340b7805d07d60fe4010837506fe12245a18b51169a38a41e484230bbe0ecc38a865b0d42183404980a5134e36f4572405d822216a41d6850f1d32001438b80010b5a16ac2f9805d0be20794146831b08f60a6c4c5807106b614ec7158be31656177c544435b8bb200040a580cd03ca00140b78b3506b62e3c1888deb015a029457945f18b520eb4287800500022d245a88b3b169a2c5c06585df09f20a6c38980a080bb04441d685f3000a05bc74c8717000201342d685d9016217c40f2814b051a0c6c06b829b13162ba403880930c1a1a8432d805d15ee118c6f245f181620eb42f9800516a22cec5a384f90be10a362ec828c962f0014763424b800a1c5c0008b4916a2092c7344a8988c62a224c5c5a9075a143c5cf89b5131526364c68b2896230c542eb4aff8a762c8257bcb3515eb045458b498993122caa579cb6b1bb22bfa574cb31022a2c524dacba309f22dea4c5cba316f62c842ef831112ad1d9e46a8b20885b0a545bd43b589ee2d3a088c111000a39c2088c75f053e001400085d902222d24146cdc30296006406b898b0141044600280010bb20a3408885ed168a370c0a586e901ae262a088c75f134e00b46bf805b051a0a7c2b7857309e204441488071000a0004026876702de0ff404986090d5a198c2168b8517ca0f9c1da442d8aea1d7c4d3842c851b0a7c3af89a70ade15d4088829100e2001402683ad082a0f3c016828d02de3a3a4d3c005000202b405280b116c62be46ec8b48932f2d140f2814b1652035c4c6c1151621262608a8b1282231d7c0888aad1311262e05e80c702b526260028b3d12f7079459085d90002052c06b88d5822a2c2a41dc3b11b9a17da088c111053e0014000802d0ae615bc02d83ad09e204647278b9b16f62e840398413052a0f9c4cd816f0769044605280b1022105be0b5816f166207945a646c397323a2c5ba45f1809a01cc2f886c28e47008c12c46f384b209746d746f1844e2e4a32ac5db0ca9199e5d884631645184e06580a0851b0f3c000804d0962117c146416982ce05a45e045f99bd2024a2c5c2cb04ad10ae14d80a080bb01341e7805c87fb105c2098df6876b0864166c04d0126182435685f700c2000c6db41198bb2095c16680a080bb0eb41d883b506ea0dec1fc8e2b17cd003602e8af0800b00140068119015a02c44bd42938bda2ee208cc119000a0004258800d177237f42358b2502422efa08cc005000212bc0068119050a04c44bd4285977a12cc5df41198232001400084b108be0034037804d082a0f3c1428aad051a2f145c98ba5052615ec21786650cce1a84327865b0c260ed4049813908550a361528296850b0f3c20a8119000a0004258845f001a01bc0268285178a0a341fe81390de6024a1fec3ad0b52143c1fe88d4850b0f3c20a804d052e0a141518b9316fe2e940d08215040a0ec41ba837b1d09081632b865d0d5a19c4331862d085e07ac2ba84f10ad104661d68005000212c4006806f009a046437885f90e46162c5e285f3040a0a4c4c4809310762eea4c4c15f16b520ee1bd845f009a1834350865b16f20ec22c5c29d0ade162c5de45f982320004378800d1776013400280010962117c1e784150bf10a5e20a856f0ae615d4278883a82330eb4006800500de01340168bc508460a5c74c81190cb61a84306809302be25ee5ad87239a9a2ef208cc423075a0004258845f095e0134391837506f60fe4715811907691c8e21180010962117c257804d07620edc1e984f90e450a5e00683ad005a2f1414b84f916fd0a5e0268005000212c422f800d075a00b45e283cf0de6108c2d4850f00de0a5c46ac4231c2620ee1da872b9ab210ba379c4231b9117e61bd8d5a852f04e4049829716fd0ffe2bd842e87fb13e42158b7c8533176470989a6851b0a3414b8b7c840b2ab45c940a38bb601d420685d9131626342af898880bb09b45c9400d800a00042d685d9001a028c05680af014a02c420c82050682017437483fd053235345b08b5f16aa016c6fe876706362c6c5b583110a7623da14cc4a30b5a17645ea8bdf1c4a0a645c3805b06360c443b388f70a762fba02ec005001a02b405280b10bf202bc20c82050682028c00085a90bb20eb425786e9005a01744bd850f1b7a0fd45b18b8707fe12d427c875912f91ba602c829d014117e657c8d4d15cd01761d685a90bb200b4287805d1a9a2d845b58b550a76386202ecbdf17de14ec02e441996b235345d64205822235345ab826d15cd044657c826d1735023e5d1826d15fd00b62d4802c80bb0eb42d485d91ca22e1a006c0050002176c2ec800d048a0d0408883eb1afe0fd4257820500ba17e43788ba908320ff40478af300ea09846d3856304fe210a20cc5db084e10646d38655854a397a2fcc00507f20dfc6bf8bc7000212bc1ba801d048a04dc2ed85d917061ba43b38ba90bf20ff45ea807504c2353413f81570e5517e610a802f009a0f6c03085f90d5e19541c946e987ea35fc1f581370b5217646d3850f08320ff45ea80751a9a10c40ab876116da1d9202ec205000a0004088800d06820a442ed8423082a1ba402e82a50de2265c72f405d87f20dfc00e8001095e0fd41a082450bb617643b3805d1b7a3534259843104fe0dc437987591302) (q (ReplayFast.packedGroup 6 0x1641a856a800300140008e708007106c149400180ba0014000804d000635fc0038059155a044401780ad011a02440b1816f096212bc1fc842108be0dd41bf81e508da2cfc5a28b51166e1d6425b83b11692195c6ab8118815b35fc00280010bb2207c00085d9022a02b40574119879e0ffa057c0050002013459f8b191bc62d44057842301261834350865b07f20dd41bf8b4307920ec422f846309622d3208ac005000201340f28b3f1bc62d44057842301261834350865b07f200841ba837f16860f2409d402f80b20a941248654800f000c6bf805d000a00040268007011a02440b784b107f2108422f837506fe07942368b43167e2d1459d8759005e085441d8060800f000c6bf8005000217644cb805d000600042ec8007015b052c015c02107f1001e4c2802b07d600140268b51167e2cec7148423015e08541fc837f16860f2416685e7000e07aa015cd7f000a0004026897f07f200841bf848916862cfc5a28b3b167a00bc1e480af042a01842fb86ad0c4a0ed470240038232000c5568b170bb200040a580d703ca262408c8003155a2c5c2ec80010296035c0f280050e2e2ab41ad40038056046402e80050002176474c812503ca052c06b800302d605bc2358b288007017408c802b1d3204942ec80010296035c0f2898902323a6402e802b024a001438b812b07da39f42ec80010296035c05681e515ee04541258073009a024c30686a10c521824356863d0bfe09740028717042a0ad42aa8db703da000c0ce831100f62c741388ae282571764000814b01ae07942f88af6824b00140008b51162e2cfc5a38b45167601cc20f812502d605bc6fe8b18824b085405780050e2e01342ec80930c12183430786ad0d421a4431e86290cde049458c83110bf207a42aa819b0de5049610a80af000a00042ec8dfd169a177c1c9801f01aa096412d8b0304ba026415a82b3024a04ac2bd8361166e2d2c71e8b48872700140008dfd169a016c086845f095100ae08c802b155a194c58b435b845a235429d8af4845b2bfc59a412197562e4429d8bb480570eb408c805d1d3204840f2842100ba046474c8121000207941d685ab005612c438984ae8057046474c805d024207942ec80010296035c125811900ba3a6409081e507261764000814b019a16b418d80ad075a17cc015822d1cfa09741ad43938b560eb423d85a90a1e01cc5f38b2b17c638ac231870286b708541d685a90a1e01341ad8db11b5e13e4709834f0bf108b65d58e9d1646199c0398dea805704840f280ad075a17cc026802b13160e4c5d58071034238ac2304121875a16a428785f3000a176c5a88b3f168e2cec27c812102c605bc59b8d4d0b262d2414c857b06ae2ac2090c4f900e6001459f8215015e013418585f88233017400280010bb2046409080590caa0a942f68b451b86052c05080d70bd5048608c80050002176409081e50296035c116816b02de1084235c4b108d62b84597422d823204840f280010bb2052c06b824b0002046409081e50bb2052c00c80d7004208b41de898c845b000430284b108be017408c812103ca370c05685d90296006406b8473054603344c2804d09e2205c10a87671c0a01c40d0862d045a19c430c897b16560c44082497b800a0fb438b481780ba045659181151619181608c812103ca00042ec814b01ae092c02e8119024207940008dc3015a17640a5801901ae11cc1518021130a1d9c4c683bd13120684038822d083a2ba2239c0010bb615bc05085eb0b2d04860028001168e2d1430284b108e611ac58c812116951816002813189362d3208cc05d000217640988dc30296006406b81190caa0a9405085eb819202fc0ad4119875a04c40f2842100ba02b42ec80010296035c08c82a300562622210c005000216ac0b5816302de2c6c25884af051b12d423c40ad800202b40578dff0bd500ae1bd841b00e626142ec80010296035c0f2804d0126182c30686af0d4217a4314897b0056092e58f8115161100ae2ec80010296035c06681e5009a0684007802b161a2c0410a83111b6904c602e8005167e2d1c145807302621954152857309e22d3c40b816302de353459b413186f6106c02e8005167e0a2c05780010b5a2cec10a811905462cf40d0824b096212bc0988b4b08da12cc25a8b1906362d241b88b3706220f3c1b388fe82630004258845f000a01341e983b1040a2d246a68131166d092e0028b3b00e60a2c0b78b4d08422d3a08cc3ad1cb1044675d86051721017600280010bb201745a08e730c7d017608880010bb60174556829d051a092c58b842707ea0fe45f886e880bb001400085d900ba04646bf881f87f22d1438ac0210295046602e81111d32000408c828d0536194e2ec80010296035c0f28393131217c62ec80010296035c0f280050e2e14ec3b343938bb200040a580d703ca2bda08cc0050e2e000402685d9168a2d4459d8b47162e016c039841f1d1609b414d82570232266c59c8ae5014205bc5a6819d041e029416285df1b6e155440f405d82220014000804d00ba12c422f85f107d60fe4010837506fe12245a18b511c5200bc1e48423076e195c3568653072517c6000805d0962117c25783ad02223a642d585f103ca1c4e23c84b5138117c61d685f3000a01345a88b3b168e2c5c27c837b1d160edc59c865d033a) (ReplayFast.packedGroup 6 0x55c03c836f02c904562ec807911f9034e29d8e9a811f14246a54027805a01bc017815d013e16b43af85730ade13c42ba8027170a2f940288295011e0c6c59580d3062204541a081a103de18b4338861f027904562ec8b990d86095c10882cb058e1f4c3e140ad8622034c14a80510bb20d040d088fd03de1294149862c811f2f7c1d6815d013605cc0bd809107fa024c30486ad0cc610bc1ec83e317922f841be846f0775009e017809f0ade1d7c2d685db0bb2023c18d80271d1609b412b840d05960b1c08a817502ae0594124831116662c740568211069e1c7a08ac4a1013e15cc278875f00de05745bb869315fa09c476b8b8b17d62fdc108804f052a02ac2fc40278b5a023c18d802f013e15cc278875f00de0574003802702ea02bc08a8341024a2c7c5c38b55009e034c20980b50126182c357861b027904960ba830b0342014404f857309e21d7c0ae80970136176c2ec80a311ee07bc20483ed0c5a011433886110126019402e411582ea01bc0ae8097013600045658b9b16ae2dec5908039082602d40288311053217e2057c5db081a055c0578105868202b2057cb7b16420c443a640278b5a023c18d875f005a0eb4017800102fa009c0958d50804f176c349840d004e0d0418680a2811f00bc04f856f0ebe025c04d85d902e605ec0578e8b04da095c12d82c7002a019c037800115922af456d8ac500ba2b1c0288295083a023a057c02f02f600b41d6806f000e009c2508b8b034201440bd8173013e15cc278875f02ba3b5c5b38beb024a2fda056c5d90eb5028e2ec88ee805b01bc017815d1c1200b42f98e9901462eec5bf8bc517722adc1bd84f9015a2c9406980af0a762e4c0068e8b16e600cc00785e90d5e182c32c80931c02029c6d440af815a2c942d6831b16fe00b45e28bb909f216a42878e38815b04042508e42814700bc01685a90a1e027c2d685d9093e2e145f38e2b014600b45f38e2b0b52143c0b9817b17c6177c4d5834117321e4c136815681470c6c595831111ea254c4ab834106a2155c5cc890b0b162552047c0331c3500be00085d9005e0a6c12d801b015a1764017829b04b6006c00080af022a1764017829b04b6006c13685ad0bb6023c1d6899b0c26041418d80a30b1e04e45f28b8517ce2f7c6fb857709ea177c55841398bb6163c206842504e22494716855f0aaa2582051c5a90a11023e08a85d9005e0a6c12d801b04da16b42d485db0a1e041418d8613081a023c5c28b2b17ce38ac1888924811f176c136840d0536176412b825d04b616a42878e090336091404781390492176c206831115c62ca405184f906aa295209cc925124e157c494408f80de2cd45f7808f1d7e2f74069813883d712845c541658bb21d543a383510e9104162ec802f0536041412d413986f600cc055807b001e15943014105803e006c2d68313021500be2d485d9005e0414763816702ca05a45dd8b7f17262f145928dfd0a76143c5dc84f902722692082c1eb168205ac0b78105163107ae0b3816502d22c94082cdfd005900be0038de3000216b4017831b022a3b1c0f581ed04962b3c5dd8b7f178a2c94061853b061e034c0288001159e0eb402d869f0e9e12c432f845f020a185c348862b1b6a0a661048066849716b418d80070bb20d041258b8516562f9c02881a101a60c4447e88f70bbe157c5f181ef096218b422f82938ce21864082424b8b5a0c6c125828f86160922138c4a10d260c445c5424b8682176436988f7094208b429d80d317f212c422f81050c2a1a8430e813c83db07ac08a85ad005e0c6c2d4850f03da2eec5bf8bb9178a2c9427c853b1c7107b608a85a90a1e07ac76385ad005e0c6c2ec834103da2e145958be71c560c4447a41ed83d6045476385ad005e0c6c0f642158e8e0d4c3ab41ed868207b42d4850f042a09261868b1e842b17641888b29166a08b470c41ed8b52143c2ec88f711ea14ec5c781ed17b907ae08a8ec7093e2e6208ac29f005a016c4cd829f022904660008d50805f00bc08c8ec703d637f41d68ec7093e12746fb41eb8b52143c0f580c304922eec5bf8bb9178a13e429d8214849316a428780c300ae0d041248b8517a62f9c27c829901420afc0354249868216a428785d9049212c4236824b0a76269471f8b8309e62e32125c5a90a1e17645c78bdd17ea2fec1e884f712f909261a085d9049214ec4d885df1cd509262508bf8842b38443c741ed89ee2fea0f5c0010b5217645648acf15aa2b7c1a0853b1aa237f42878e1915a504ee7088d6c825700e46b340ad815a2b0a08cc1190059049610d80b51b6d04666fe829f00ae045600080ad1aa102be56780ad81860282048cbdf016a2d82046cbbd016a2d6a02ec001158a02d456b402f80ae001c6f1800115962e645bd8051005e2e8c20f808d00ba024c0488dfd1a9a12c45cb8b9b08be0dec4da80ab076e2bb432e80391b3a19c46ae82090c5a38cc5b74091967a2c9c5cc405d97322e8c20f8b7b00a21834350865b012201745cf40919732128459e408d973200bc5d1841f16f601440008acb01862cf402b80071bc62d5c0468093014e2bb405080390186015c708806705723852046cba3083e2dec028860d0d42196c593805d9bfa12c45cb845f06f626d41db402f80022b2c06180571ad1001e0038291051e2dfa003c42d1725))) (q (q (ReplayFast.packedGroup 6 0x28141aa890e83d72a8c2ab81658616244a051c0a306a224a2069c5d90682034a08ac9550abe38b203cc0010bb22b2c56b83410a76236a005c00b004e16b408a849f17562f9c5f185df062601e41b18912822b009c1b641058bb204847468e9a815b17644b784a10a762fe2047c02706e2002c4c281670002127c56a8b8517562f9c5b0805106ce39d45d58b61016601bc0ab87710eda158c3ec402d805a00e405c808e805f176c2ec8dd304ad002e01385db0bb2002c151825704b6006c0d28283005e02ec05085db004e002c15185d904b600bc00a856f015a35bc2cb40ad82ea0462017c02700160a8c2ec825b034a066c00d8015044e025c01780ad0476019a056c00115922b1471b820b00a20d9c765402f8036005400080651599002e0b380270b5a002c04f857309e200bc5c28b99020a05cc0ba831b165602b45f14105973206840288bab16c20d9c0598ecb042e2f92017c00b012e026c0178175020a36fc08c4105804e2c9c08a8165020900be005809f0ade025c04d80270b5a0dc4017817b063609240f583411b7e00042ec8ac9159a2b145608367062223b20f5c17b03d5092601383710016027c2b9856f005e05ec278898502ce01bc2ed85d904fe055c0f583410492092c5aa835915d5092e02881a1049638140f7821706222cca125c1a100a218b431486710d4218443188251049a0fb41308e47012509262d6831b0bb22df474e874683d726145c88b7b16ae2c845d0805106ce02cc18882171af100be01385db0b2e00bc0f5400b804e16b42ec800b17562e641a0831306da01e4108c36311d907b605b84170125023e0008d6515a900b65cc8bab0bb617641af400b804e00b40058d4d011e059408a81ed007235ba0f6cd4d023104561a08027130a059c03785db0bb209fc08a826101521b1c41f84a107da2e2c04981a10c6505966a680d0811f3534593400b804e26140b3806f0bb20dc40058b7b16fa2d541a0836701661bac4b783ed0fb1002e0138371005a26140b3806f00a200bc25784b10966117c04780bf02ca0d040d081ed001600e41088b6506c617644b3840316ba25941ee8b688423015402885d906ce02cc4b783ed12ce10c42b4806709e208246db400b896600042ec8ac515b238dc1b3896f07da259c005840315822b444b28dfd078a2b4a0f6c027005a0144017898506e212bc0478165068212cc5ac8baf06ca17644b38403174e25941ee8bb282cb12bc2598371130a17645c88b57173a0d9c059816512de0fb44b3877508062e5c5ca83c512c905960b3806f0b5a060431186910c1e024c1f683f31cfe37f418d408f80a2059c03785db0bb209fc0ab808f068206840b281ed15ce0984054883f049a0fb46e341ed83da176437c8e2f007a35220f6c0010bb22b141ac8abc82cb0d042ec8b5906ca1d5a047c16700de2e445768b5701520d9c0c0876d0c460fb43e6402f80a2009c1b8898502ce01bc2ec802f011e0d0406884a116ce0d9c059896f07da024c30786910c9a0842047c075084e0de2017c5db0bb209fc59380d109422d9c1ac8afc805b009c016802f16f60d04047812b16fa2dec2ed85d904fe10340f68aea805f009c016808f005e04ac0b2421186163b120bec4131c810596258845f095e12d42518051130a176c2ec827f081a05f41a08165175a2be40f6c26110790596028816700de104c0f68aef15f602dc049800b0c1a2b8c35081651c4507b61a080c100aa176441e826104c6396c5b8417d8962117c4c2816700de2e445768b9b173a02a420980930eea18345cb86a102cb0dec1e58e94805f01444c28167020a2c9c1a081a109422fac209806f176202dc049860b0d5e186c317824d04ba37840178b14820b176c13f840d164e0d040828114827312845f5411589422bf2082c5d9107a0984068c4a11761023e013802d00aa387c04740af8826024c05b80b516b1023e01383710b5a176c2068157011e12bc25884c108da0c6c057408f820a12fc5c88b5706ce2722016c98502ce01bc0008ac915ae2b2c5668051016e104c1a081a10126182c30786af0d22186c317864d049a09741308abd005a378455f802f81a204f2016c16700022b1408c8367095e12c476284c1062211b4560402780021764017809f02ba009c5a08b4715862cec0398051052a00b47638b511d1609b412b825b083e2ce4572825d002a00cc1ae80ab014e2d246b78b36805b2cec14a8051168e01cc0ae809f0bb21d7c2b98b4f169213c4209802d1d1609b412d8b3915ca066c1088164805b2d1c3af8b490826027c2b984f1169e2cec0008ac302ba025c04d802d015636fc572402d852a014410d8ed2804f00bc04f80010b5217640168027159e045409c808f172505960558db68273009c08a8bc5005e2dfc5dd802d0b5a16a429d813906362c942848bc309ea38e209cc3ad02f61a7a08ac02700022b3c0178097013e026c2ec856f022a095c12d82c7024b00540334115800e009c017809f0ae613c45e1875f177a2dfc5dd8001159e025c04d81151b7e2bc208ac413156e0144037815d0156086c6db4027805a00bc04f80010b5a16a42ec8027093e2b545c2811506362cac18881251732023e12d8023011d04965f385a90bb20d0447e88f70abe142447a4115804e127c5f3802f02e605ec4448be30bbe04541a08b9904da) (ReplayFast.packedGroup 6 0x2e4c04880d109422f0408c8bc50a7602ba068c079001600240488ba5155a2e4c5dd8001159e01642d685db06da057c18a80d1178a14ec0698b7304fa097c10f87a281a7000408e8ace81a3000456780c100b20a9409281fe8123000409d8ace80f300240bf800b155a168c2d685db012204ac1a080d300f208cc1b6827d060204140688d4d0b2e046409c85a30baa17641b18973066e221a09cc5d9176604845da84190aee26b208cc2a51cc104162ec8bab020a2dd2068c34101a212842ec8b77020b0d8c12f883881a704ac1a080910012002c55680590b5a176403c811902be0c5409c810502ca034c09e8b2a82cb176459a8363061a23b20afcd6d0cbe366a09cc2a50b5a176418a8e610d2604e45d5813d9d42084209cc5d9094204e45d88e5d0f810466048836c80f30244004800b155a01e40008d630ca901e60008acd15aa176c56f81191a9a164c03c412b80162ab4048811102ce00246f180010bb62b2c5c88b99027a0824119836d04fa0d8c0958aed1c5e02a443a86c907da36c209ec0090002002c5568acb018201646e2800b155a02445c8800906c60db45cc85db027a2e8c2508b9f1a9a164c5cd840d0af6273209ec09100160164556800906da000456585ad054a04f400a865f03fe35b418a413d80022ab456580c11bd904ee11a80c700b201aa048c00b001200b40484139861a1a4a016c235018e0a7402c85ad005a00542eb831502e6028208ec0591be902b6350865b1d820eca048c001018e35440ba86e8805b08d40638dec8013002c5568de300b200042ed8009005a2b3c5dd8ba5172602445e2853b015a03140578067007a00e432f827d1c5e1cb2057cbc5155a2e4c5d28001159e176c119859117862dcc13e857904be21ca056c02d1776002c5568b931bc600240488bc50a762d6c5d283710bb6164c5de857b06d227f2048cba516b602cc0af8001159e2ab408882a50bda000c5dc805306f6024c30686a10cb619542b785730aea13c45e183b3078e2edc01f8d4f041208cc2ac402d80120dc40058aad0002127c56a802d16c1023e0d181de804f02cc0538aee80130024013800b053a016400085a9093e2b5411a808f0122141c10080151a9d023e24f800115aa002c004808e8123030c2ed8067002e00e401f899b0776103c255843a811f176c2c780c3046a0a741b782de8013002c14e875f0bda15bc2b9857509e200245dd8003177a02345dc80af17850026005829d0ade15d42f6875f155a378c0b3800917322f7c0488bd317ca0a440298415079a3a3a004c16700160a74013857309e215bc2ba85ed0ebe2ab46f18063046a030c047836f05ae097408e8291027200240568b6316be2da4055837b079a2b9c1d9884d0cb22d4c357819f0c5e379a056c75f018608d402c8dc50159002612e8008827317b40278053165205ec374400986820a4404781670126182c357861b0c5e379c004813c823b023c5568b5717362e845cb80b5015f0f34029837b0e560eca056c0b5014e2be2047c41b08262f52031c0011596017456b8ad315ba0a44209805306f60f347064027823a002c55685d9004e2d845f18b990682018c5f385df06de0d944ba406380022b54061823500b217643af84bf00c6197c3ae402780162ab4013836f09422d9c5cf834106ca02b2013c16900162ab46f1875f023217b4013808f015e08d41b78139027602d42508b668277024c30686a10cb6182c357862f0b4617542ec84a116ce2e7c5fb8bd9068237741e6836512e60ecc29087d4815f0a44593408f853a106c5ed4027897e17640298b9706821bba005c5ad0bb6009c0058b41168e2cfc047813b1a9a02bc5a8859306260db40f540af967e35345a480b7082605d40008ac301822cec028805500e62d044c284af096212d422f8b4b06da02bc0be816b163237f46b68b450cbe0dec1e58063052e0ec410482a3040a068459e413b811e002c59d8b4700e6009c5a08b3f0b5a2d3409d8b510bbe0db4189836302c904ee5a680011586030459f8b3b168216b42d5816f06da0c4c1b1830b122612944828907097204ec23b416f969a2d040b78b3b00a2261459f8b4903da02be30686a10c522cec0288b411cc60c2c4348db505462cf2047c00b167601445a38073004e2d044c28b3f04ca176459b816306ce02cc0578ec716a2107c04986090d5a18f40478db11d4e09742aa8259033636da057cb41167609941f680b302c601cc1058575011e02ba105c0b302c6014404986090d5a18f40478ea6815f01442b78569054613c4769408f842e2d3a005c0270002002c5678bbb011e02bc0ba820a830300fc6a4408f80162dfc0138ba5051201445dd806f16b6057c059808f178a3a0c04986090d5a18f408e836904260adc2ba857b177a354c0998284823b2eec057c4a11781023e5d28b5b0166057c5bf828900a201bc1b4821309422f04057808f0126106c5dc811d03422adc378411d81660144765811c811f02cc14486090d5a18f415b8575011e15bc1518b92815f2e945ad80b3015e1824356863d04920ada08ec4af050a37f408e8b24811f183435086290c121ab431080b302be023c0c042498afa2f0a047c28900a215d4158856909e23812005c0270002023c0058175093e2b54105c36d01820154707819083d70d8c105857b03d62e1a105c5d912e2)) (q (ReplayFast.packedGroup 6 0x10142ee402f8616001a016c8f90c5d009e01e8d66801f006401083bc801b05d425a81928017016c1e0400982ea12c2003c29500a2059c7628db50c521a84325400586160c346444003800216b42ed85d9001204dc0f2800506da0c5418f800315aa2eec5d58b2b1d4201541b188ed000e2ab45cc8247005a09fc13e80390172375a003c00903ca000c595800716c205c46e1814d022e2c4a003c003000a2eac7328b8506da16b400481e5062a2cac7508bbb06c6244c2ec88ed0dae05ac027828b026e0c7c0598007173239f412e8def094e158c5f18be702f2089a003cdb5048e376a001c009026e16b40f28315063e00042ec800302e2052c00c8007159e03040058aad172614ec0068bc48017002400181711bb2001c5788dc3029a2c3c01881370c7e013c0028ba50bb2052c00f80730b5a079418a85a90bb62dfc187821300162e4c12d82a3178a16442848bc30af204544b0400b851202a46da826110d9001e001800902e2370c0a68dd9026e16b40f28315063e00141b685db00c60fb40038aad022209fc005800f004e08cc717830d005b1764415882906a220da013c00903ca00141b6800302e237646e1814d026e16b418a831f07da001c55681110016018c2ec814b002600b4051400f80120794002800302e204dc2d68315063e001c5568063018217640a580190242003615280a08017176c556827f00e617645918b0115c62c841b1803101520984005885110720d5c1ae4007801216b40f28315000a0db4001806302e237642ed828f00ee0242001c073001204dc2d681e5062a0c7c002836d000e003c104800d0c7e2d6c5d2804f02c2009c5bf8aad046604445c98b730a76097c5e280031bdd009e1b481370c7e05840278073063e1764187828911da0fb46f7825d048e39f45c9400d801e08240048005000e01cc09b85ad03ca0c5418f836d0bb60fb40068aad0466044413e802f0066122404f805d004e2d4c5ab8363061a097c415402782d6013c08881370b5a079418a831f06da009c0a8803680bb17645ac8b91061a02b2019c111026e16b40f28315063e0db406b8033014e00de0b5804f061a024a019c117161900be03981e516362c8c03283670015003600481370b5a079418a831f000a0db41f6800f0412001c03985d900660a3c4c2805d001a00bc04f815d02f200dc033808d014e374404940a7822e2c12049c5d901660d9c6d888ed048e044c585408d8012176c0a88077881a0604207406789362ec201bc1e516362c8c059869a805f02bc02a85d91b86052c06b8da502b5003e0048007001202bc02a800f012e019a016c5db1a9e1032007c009015e01542ec8dc30296035c6ce815a801b07940198073041204dc127898507da0fbc032816b001e027c0168b5916aa2d4c1888ec91d5a18b433886110bde024c0548eb9019e0032016c16b130a0794019802702a201da013c027005e00b41b38e2f1b6100b65778b711722098c016400f83ca00cc4c280650bb2052c06680d7011a2d545a98b050622067401b81e9001e1a9c316408d8bb2052c06b816b130a0794019807780ee02cc1b38db104ba39f40898b0704be2c2a03bc113161901960f28b1b16462c740b180b306ce36c412e825f1cfa2c82031c07302e2370c0a68dd903ca00045668ac11c922af455f828b009e05ac018806300ee1804357860b02fa024c56b841d1a9a2b6a031c00104ba098473e8aca80172ab402986f5165217b4116400783ca00045608ac5000e044c55f40078002035c244817909362b6a002c00903ca04dc000800500c6082417d8235159e2b0400581711b8605340034063800a016400481e50b5a176403181710296007c5884063800a0164004800100c62b3c06180af00cd018e0028aad00b200240f281370b5a176c1b783151abe0c7c31385d70502002c00a80bd00cd002e0028aad00022b54565800b0a762b7a006c037001d002e0008ac502c601cc14e8aad0bda1d7c7608062800b002400281e502e217640a58dc3029a002c0098019018e0192005c0011582001e08b8abe800b00240f28033026e16b418d831f0002002c31f8acf17762dfc5ad816100e602d4104823716e62f0c187819d000e091473e829b001a0b1c05380051d322f1474184f51b6d001e0398b7f000e2e4c6da853b0c5a2f14338875f0c222ef40468560816b000405a8ace801700240f285ad0636002c06180af1ac902d605780c31ba902be01d85d9100102b61b288ed048e20aa02ec05d01470c34048c0a3120101e601e8d5c80bb2c7c58d836506162402019c04f00a22c7a005c137063e07940008ac915aa2b145608051052a01cc0b1831100162b7c20f853b159639f4745826d04ba2b1c55e80a7005b00cc1ae400b80e6014400085d9053e1d7c56b805d0826024c30686a10c52002c0f7819b0342096c565400b853e3b02004c00b155a00245a38ec7054a17b45a2841b005a01e4730813080f32cfc2f68b4500a62d045568b3d052200045618de3166e058c059836700f208241198e771b6101e65a08b37167e0d9c1b880011586399c59f8aad167a176c59c827d04be1e7c1108b4e805b00245a3800b155a3b1c2f68b4506f6106c1528b41167a0a440008ac31bc61d7c5a48b4f079a01e40168b3680f3014c0b180b5012602b4306400980162ab400480791776) (ReplayFast.packedGroup 6 0x18b20aec29d02b917be1ea85ee87a70f4c2fd4543867a150a278c5bb09e1106e289841a8c9f05cc086464d8a220eea1fec2a507f917961a985e4829317640a480210c970fe400142a18542350a324c2f1062518fe153836c8c7b068c09e463b8b62142a31cc5b3062d18de17581388c6708c46ef457d8afa305408b8c048c6317342e185c9156504b60968bfc8c43149c310462f8a4e146c2988a9c8c5b0f3c309462b8c52372c51946298aba155c51646278996141a28ec51d0a3214cc3f5451d8fe2147451846258be235ea2fcc33d066e22320f4c5f118ba07a463145f18bf217c2311c621145214cc3f446218a6a14c440844198a22149c2928a30852b28a420c8a22833b129c2c04051833a0a54028461f834a077a30ec5b50406186e26980248c3316fc69e85e0835706ac6c340ff898a0eec2ae80fe8c2f301408f8c768c2b120c53246138c260f6c1f08d248c2734441f38d148c230494307c5af0209183624c860b892e182622181048bdf0f342f74605848e34ea301c55d09f518062d9847a8bff0f441ee8c4a8bf717ec68983e91a2917ee1ef83e11a4d0f4e1e483d507a634722fcc3d3079e0f5469645d7812a10042eb843c8bef315c1e28c50803b015400e83f90be7030404845f18be20f941f38d268be3348c1f48d248bdf0f1c62645ed899605822f5c5af08f1167e26284d88b37167c2cd846486ef110c1bb45e98b7e17822f3c54f010610422ebc01d0022151c2a283a68bab06e426f412780ae015409345b780ae0154185830f181907b62fb8dcd03d9078625481e08b47016c02b844308f1162e0918c08824f15f42c5812702362ff22c5c0570afa0154604811717fd15f60978129023e31ba2bdc54d03aa0e4e1c98d7c8aef152c1a5456b8996142a11ac05900ae0c620aec2351baa00540ae456584b6158e1788138840f10a4103866480d300fc0344561835a05722acc0d9002a0bb407b454386720cbc3de45418b7a34fa27cc18f09f10fc60ab83f102b51406148840c89f310cc25f44f78bb2177227ac5c10ba513c622185b489df131c26c44ed8b7e174a275c557076b131c1da853c89d30bbc076815e89cf1554264853c84ff153c041827e89bb19dc25bc69706da0a9c2c044a98a9a1772253c1a10d3112860e3827a8917326c1858c8e891312346b0447389163582235c6b30bc50f061aa83c088c316c46be445d82d6190a22dc48706b1116626384da88af131c22ac2470a7d10be12383470a7e05f4324442d80f20dca212c0c70462068c14e81df05b6108e2a285dc83670a740d18231027506c60d881b30b6910862e385e2883f031c0ba80a084a70a6c13581a504a5107601082b30ab603e2114c2291882086466542298456084c1148c38883714ac2928a2e8833146428f8513144d1016243829788860a5a201c4c709b90ffe2c085f50d550ff6282815081c7038c0a543f380960092159c4d10b6900b614382b3005a36b21f7c53f07db0914067427784ee0b8605e808885b30b8404c82d88783091c2ab8ce2877f0bc406743bd861a322a1ddc4c509b503fe27e81670ce903ee07f801301f50ede1c2812a876b13641d9c1a10d190ec60db8d7c875715142cb43a38746005c1d543938b6204621bdc1d502bd0de617580d286ef0e6c082436784760a942b9435f8886044a1aec1cf01a10d6e2d78161024a012c1c083a486b3110c0984357873604621a5c5bd0bb90d262ab8540863f06341b74311899e0092183c1c704c50c161c884d8860703c40824301899e1334012418b897e06160c5818501410bee079815e85bf120c2e942d785960dc2166c2eb019d0ade0d28254856b03cc06842a38ce61a32145c2c306d900161458005061e333a14cc4c70a850a5e07981308527004c0ed429187ea38ec1fc428f8b7a16e40f0428b800a3252144c54f081d0a160ee81df05da034a13cc5010b69093e6f08153008209dc1398d97049d09c61c483870b6909b606181ee84cb110c088426385d235f20bdc17b021509762c685dc84a309d42ee424f81f203fc06c8d7c849b030c6b2424b86ee07b2124c5470bb908b610183a8844f008c1d342219ae6077a10bc5b70bb908461be800a841735cc0f142078bf60182102c01f01be034c0f1420387060e042da4201808609e4203808883ff032421d403d807a35920f7c03b1ac907a61f28d7680c30134030405180a207a203dc06d00f507b602983b083d71aa434141e58d5219aa0d0c6a90cf1066e358863682ff194431d417d8d3a1a3a0b7c69d0d0905ae34e867a82d31ad434441678d6a19fa0b2c64f0d0d058e02c85d682c316e4274415f8b7a0c120aec05903fd054602c8206827b0164101413b80b2080209cc5d9069504c62dd84568257016c1de410b80ae042a035c05500d5043e02b810e821b015c08641258b72139a090c5b909dd04762dc84ea823316e427641158b761172089c5bb08b104462dd8454820b16ec22d40d38b7a0c0a068c5bd060d033e2ec8348819b016c1df40c187d6000a000c0011c8902d62de8d7481670e146b840af807e359a056c0591a7102a60008ade814f000456d40a380022b62049c00115ad02460008ad4811b0004569407780022b42039c0011599019e0008aca80cb000455e406380022b3a02ec00115b900de0b980571b8100ce34e86388063))))) (q (q (q (ReplayFast.packedGroup 6 0x149c1a485810afe1bfc3ad885d0b9212942f086b70d7219dc2d081e509de0f0c2cd46ff8dfe0ab44e843498aae0fb424d83488dff149c2ab85c9094a11042f083ed0d6e25942c0868b1459199e4dc8a0d10a617242528943036e06e46be88a28ca719244ef8325126d117633386f68807110452e43ef88060fbc6c88a8d08ba100c1f78d91151a194c32bc3371191194e47a840307de297a22ec2eb05e2195c46442f785ee0412201cd910dfe0bac17884030ca62332201c6ff05c616cc22e888d0e2e11f4098811101ce0e443c98403090a21523c9c6ff0e2e223417588a48e2f24a4446845d0dfe0bc438b81b90646252449085bf0f26160c29289449253223437f82eb125122366c886ff05d62a7c468445d94661bfc178845d064624b222ec6ff05d622da201c1b908ba100a3fec527115d1bfe3fe8d910dfe192444649bb8b6a186e268861a92cb1adc35c867703ca116455e84029287155c15680750bc11ff619b86fe83e7134c0f9850a8dff1bfc3fe48898fc6009237fc8f5157e1bfc324832b12851ff64948abe8dff22dc55f8acb028217644dd89651afa06dc19f87fd14ae116433a816911121bfa52bc9650a261bfe2de86ff14c229d455b496592ca295a4ddcabf159616fc4dd86491afa034c0db81390b06053429685250f9238d419589448f930cac3e449bb957e2b2c2df8d7d036e160c295833d13752b2e55f8a6711ea24a6324892895930e540824abf9b222afc4684ac780960e9c562c02303bd2b0e2e481030bca2b063368466957f23d451947bf867e1efa3b3c33d0ecd242e46a890a957b0f1c2324ab7837a07340124ab1827205340694aa38656240a54fc2f111192a262a3841094eb11241594a558aae266c6dc853e946736445324a2d84be289234ac32713b11a363468a248b07174c6a0845888d70cf4481426988d61a520cec5290562067422c4075898e1adc35d867703361a2c2fa840304d214f403a8582940b0cbc45c407580ea0e441f58a0493fb26b44fe8d368cb31964512c4c70a7d0bde181839505ed2816213840a93fb06dc05a49e784060e9a4e6c5510bb9272615285609383049402581da936b11246a349b1865624ca4d6c245059926ae0e7811c934f11242da49a587d60e442044875931201140ac4819855a16021f7c875103229021f6c6970d2a1a2c35985e10b320fba1a4c6970d160fb41a4499b8aae172c2f049978d5605bc27e498d899604724c5c5450bd926260aa8159017602224c2c01500460e924bfc03f047925f62dc84cb0b6925ee26781bf023125c62fc88af065e271230ac61514ad259623f8a0e914b1214452495781d60412494c32b10fd249626485550a7d242e4428325113d24162858507120307dc2b7487590ea23e617588f581e6034a43ac81910ea22c2477c8ef0a6214cc3d648ef8f7614dc45648ed8a6222a246dc8e30a6222aa0a0c14102710be62b1814105f11f06241848514310be62b187c1027e043217bc2f705f2009246ac32f066e0c8448848c782aa056405d8196881f0fe42074899853609523e0c2f106371f0418d44238b72108a373c3230dcd225e19086e4911b0c844a348898992157c1f74887829a04e21b8c18906e121ee0fc84cb0a1121d619b88191b22293a439c4a50bd121b62ae85190afd21a60fd883f9ae2142a1a6c09f069920f612f8580903316e440c461d8bb2009417b861c90770ebc301483586fe0fda417c82f0a4a14c4512482f953e14ac51a481f8b7e17144ae48198a9613da3cfc5d90f3d205e14e85909003167417e47e389a616d23ecc0410fab02f404247d3894a2a0a3e6c33d11311f060d580ce810302041ce84108f4735042e9479f85e213c23c9c5bb0f1f151c27b43d187c60f741e88d108eeb151426581248edb0cf444b4767865621ea3afc39101ce0412374c5450dd11d6e220885c8eb3151c10b47578a9213da3a3c33d11351cb619e88a08e57157c2e385e08e2f0c8c4174713817602120aec0c302b90e7e264855f0cc50c460908161073e0c42381c2d106d91be674b85968deb07d418c46498c920efa379c431097d1bc621884ba8ddf10c42c746eb85a60afc05046c98d922282324c1ab0c91022e021808a8dd30e341bf8124863b0c744ee445d88ba0bf236bc2c70da7072c13e46c98abe2262363c5c313cd1b0e1c684d4866b0cc419a46b58bb20bc4159431d863a24d2358c0cb06e10fee1fd8111088a0fe2357c5370a3e2032273c55b022204c41bf80eb00490a8e27382a30d211ab6292852b11590cb619689fe8d530cbc4ff46a78a4a149c51b4303873a0c0a346c68d034213ba350c32f140d1a7e16182828d3b1124012469b82d21a52349c20d09f91a4628c84f48d1f16bc23a46898aba14646d14687862a05dc06e81448d0b032421f46838a4a160233fc1cb024119ee16181cb050519e62e3855d0bc119ce53b855d14dd19c62ab855f145d19be2ab855f14e1189622585b483d318940f4466b81aa0c5a196c32d06622062215c42b06d9199e18e86e48ccb155453a4663875e13ea32fc4ed0ba6170c46346298c5228d232ec47d1ac1196e2ab8da28cb305f435d85e288431574210465786462502329ca930646250a19ac3350fc51946165836c840f02c4103420581aa081207fc51101fd180e2e386028c5b03140f745fb884e) (q (ReplayFast.packedGroup 6 0x1b2e02589b4828705c40a141ad835a04f211acaed15de08d43654aef95da0cac6c886ce95db08d419b83211b221b92575c3190d952ba61868ccc95cf0f2468d47079b221b6e383805900ae0cac18c86da95cb1534307811895c7141442e40ff8b8e03fa570c083051119fe2a6867e86af152c1ab4a598a9a296256fc0d50c9d2b766bf8002883b008c20e40518616014256dc2c90576028256cc54d09ed2b5e0248d8101f10b7e2e182de896712cc6b04ad5838e35f2569c04907492b4617780d2959f06dc26f4acd867a2432565c1c701692b0e14f841e8df31be42c747af866e0cfc3d74ac1813215ba55fc09f0add244e1e98c4f1226318a55ec1f91563041c18b47cd866e1f324cdc10713352a7e44686248acf0afc2b38594950f132c530c1f9107d02e605c8088921713341cc812491ab359c0ad46e7831a38d21b4c6e719e20da465a4767921623543b34a5f8b620c52333c5bf0ccd29760c6815a8ffb0e843fe4a59899e070c0b04a578ace096a4a1c17102951eae17a814a8a87250c503438f88920e3a107ccc318c6083c66d43b18762150c3d548a183b2228252ac33f06561f0a159c2e90565099e1238266948f0e642228104945b15cc2ca482986a60d444144a0d86a20d1214dc29b04ad276e0bb810c91ff0cac47f49d1813e38c2374c5b90a8a177400186e907f127060d28258834f16c40d389c0910b0ca419988848c2f185c09481171829271e0bb80dd02150a4e00f8292936b0dfc01247bf866e1efa4d7c3f7099a0dfc08c499b825611e24bac0f312cb04144b0c5b301a5252608285b30ab6068c18949218b7224842dc86251369251604b84b08ccf18c433347ab866e0cfc3d548a3914621e24a1c9b7069e258a494c2e90625248617485b492270f1c62a49118a8a16e42ee83f50005240e2a285b911f716b42ee48a19a8e22644504855911a16d2115c22b10a905a60b4853e91eb0df444c48eb92ea091c50048bd81c216d2451cab9048e26da450c0e901a511862308160913f03a4012489985da0bbc01247fd87321ff2446c2f3111915ce04c8572911b0bd401244639832118c62b485d854a04ea3fec0f30ff921564b98355122120f62f985dc8ffb13a40af82ed00491b26364889a8f2726bc2af89a888bb11744ee478f88960bd42da472d8ab6009407581308e2f020c20646a18e5a1c5c350472d940e0cdc450471786621cb2373c36306ca32ca07ec049074a03f4174820287630ec42a183330fc91b46368832506721f42368c91106521f9232ec96906aa240a2f2c33d122508ae1a9835111f508a6114822f0456086c61840d981b2036c2da450185ea0c4a1a4c3510841053e252889280fb1b9c36840758bca192403e847d07de01d42a384310f1e13042d38139029e140203ac34900ea23e40a0407580ea0d2403e8337090a228a03ac075108e0c944164075869201f403a8485142101d6175848500e911fe2428483141911764dc847f13a10d261a4865d12150d2603e82eb11f21c5c22e83488e2f11f438b83ef05d604e425e813f096101d64dc8a13122a01d450b475b94ba120450a465d8cba01f238bc2eb1561187615b82cc8b97327c60783cf193901f62f2807c82f711e40bd84748b47243408189e280fb01f419b807d0b9619243b342f989da174c19886c685ef16fc2e2896082830cdc3b3407d85ee01f42dd83ef0bb21c5c178814105f2116c22184f101e204442d182030c3a13540d880ce8eb30cbc4fd46a98d52239217cc2f90e2f172c4858d6105ef172c03e85bb07de123417b878f116a1c0619789ce8ccf171c54343b18a86227a17bc07d0b7617644e6870100fa0fbc24685cb0cce0bc41d882f68ccf0fbc03e8487028204e4067813f0356043418c86668e0301f41f7848d0b961c041f7807d091a04e424380eb027e043406781ab0b960c64485470185e2242a37fc8710372237a196c32d11c91a8635088ea8ccf01f41f7848d0b96242a331c7fd11d114f6263853c85ef16cc17b45e3848200f411d45cb91f201f2236c515155d100e295852d0a4a1fba1ffc899019d0fb62df858280fb179403e833d0c922a8a1a6cab71af90c762ab83ff09d901f603e8d910bca0bc4175831d117d0c6e2aa866280fb01f418d845d14890c6e03e845d14f20d241f78a810636109c2188a7d142a155c201431b8e020fbc0c68dbb098211b41a6831b1b1a2184540893514fa155c1f68427142a100e293840287db155c2638dbb094629544cd83ed142a1adc2938677107a11621a4ca810692277203ac5cb06a601d21a4ca7910c2176450a834914fa151c1a5859b865e22fa1a4c527055a155c1a4858088bb11cc1f74403869215fa1d8c45d0d9d01f603e85e50c92291c1d889d1064a24aa1d8c441094a247c56189c680fb0fbc2cd807d031a0ec421884bf09620d3609f834c876329e4540840314ba12943248a7d126a155c08185c91582178203eca7907de0ec43298547086201f43808139027e35aa1d8c667150101d62ab82ad0bc60ec403a466794ba21844ee8a7d0b9212944a181b7037235f445f46538a8e10c4280459b8b36179618f83ee8b37166c4ec8a7b14b212942208a5915861924498459b8bb21d64329859b13b6217c52d85c9094a110450985e512ca06dc0dc8d7d117917962f286491265166e26385570cce) (ReplayFast.packedGroup 6 0x1b843a3c3370ed91cfe414882a8dc327cc19788d88c07169c2d685b3141d06c62d885ad0b6606c440d86e10a110d9e2e285bf127d092e2888602841b0f34594419f8a8a0d9a03ac4d700e9054e20a824a80df06a40cf4051841a0142020c153008101b6036806e8df3110c584417782ee36ca36bc5a90ad22b74285420595ba2ee207ecd8101f9004e009820488ff11fc3ad46d38a9a1b5a366c2f30fc51abe29586ae8d0f0df41c381048b1f011c6c9458581e203ac30d44b3854a15ba0dac1fb03690796466858511ca0794259858f0982161436988e48b1f079425a86cd0b0b16143a345638ac60bc43434585863e1cfa25ec4cb06ad109e1e18ac283cb109c0f288e311ce163c25e847d0df2239427686ab0bea161415387b91136387439f458f83ca1be42c747b98df20cf447246f9897a1b4e24688ba897b1b4c44d84bd0e7d1b4e19e86cd9ac223922c7c8db11c9109e21388bb097612fc24688e50b1e1cfa35cc54f09ed07966c888e50e8e1cfc0f2818d0de622ca2c7c18d0e8d0cee2dd8248865b11145a28ac883cb079421888b283cb1b4c2c78d9111ca1b4c25186cd0aa622ac23e88e70b7e17a430c86b903ca165c37c832d0956230c2208465075a0cec3dc82d111360c9c5908880865b165c1968d6a91571b4c36688aa865b362c169832c9587131428a84fa91572b0c26046d38a8e22ca19dc53711550cd62a682c30da502b605680ce865b0cb419a87b90676226a557cb57155e157c55a4b578aae15745554ab995662aec2aa8ab88c07131433c86bb0c052bce2ae8af295872b0c2cb492188f203540bd42e585ca0bf2400c2e9124119060dc86770c82200426d422384462d5a5adc5270a4a28fa2c4c5890bb92d665a284d51b12005407b48f580b623d254dc2711ae1007e00a801f01f1222607780e90c351f4e024822c83db155c512406180c210540f6469d848e249206dc0db0d39021e17482b31111010605d8041010d18be2de88990c9616d2236c7d31531088e10d8222852b0a54317846d0a56147c54d446d8c5e11b45524b57844608641068c2c88db135c317846c8f47137c29587a296ab007c00981de96a70c0408e4b51888611145304b4f823a16c40af4b4d873a041257ecafd04c52d2e1748d7d062a074c0838024969313441dc8506968f153c14144258b7a0ba41318d9506da0dbc189804708492d16010801701ed2d0e5a18c750252304a5a1c117023e300a3d5c2f10f552d065a08c81023e30925a0c12f0236305a254c5b9095113fe1d784fe967f027c09d4af38a2213145794b3580b22cd22a1c0cb087d04ce0998542967b110c18d437b85de03a41bd4b3b8aaa146c2bf4b398a9a04621a1c24706852b3e1c88ace966f125c09844df8a56137a38bc1d301ea057a30bc0250ab62b2220dc54f0e2d05a62aa84c902d110662a681cb0bd904b630b8123026a04b214ac2950836106451d4b3583460fca58bcd3f087901861e7806084d7140c2da40dd85ea037409c41a5834a09ac12a424b8786092a507c1b104b522f604b843e81bf037c45e43f384060fca058cd91092d01860588060851b0a3423d49a394ca23ce2428a0e911f35f46ca8843808e03e2380c843066e1c02421c88f067a22d241cc549058e2c5a415c95113ea0d3c4d14829905224241aa896a90530d4c1a888f288d311a42da458b8b1620ac41c835510a1162e4148837069e210a2a1c5431846047c63f4543826a162a115c22b0a852cce19389509663223418a4b2f825e047c63e4b2d82120c52571cae30a0a008c0054225807e3752111c223198208bc61542238446089461c4b2b926e264c1a789de96530f3c1e18c50964f0f646914b2585a2090a33dc56f0c4d18d62a6867a816f02dc01645fd80060d2a0f1c2c703c514e62d8850682d3099c12381690c6905960fc8240814b00a429c80a502ca17f2309c3d50c252c8e617853b18752c860fc850b163f16c418943118a960c4258ec54b0249183e1cd860f06ad2c6e3d184ee963302f404341c3899e070c1ab4ad98b722b6258bc1c704f92c5673a815a96270fac29e4b119a82193225ec18d09792c3e15f81f504812b0e561858e858b0b141414b0d85d23a02113c015044d2a7e2a681d50bd925b60e5884b8a9a058218dc39b022102e654f802480a7146c18d404f909627dc123896c809b01340278053182100e601c80b89617192c1bf80029613116c2438b07809204421a1c35505ce0d0a29fc5570a7d2c162a5812083e707cc57b802492ef091c4bb40a5814a0182580c1f9047520365808b05160e203c28c880c960f144c2928812960b1484296853315352c0658087f11022149c40e4b01960228ec581c52f15492c0629a851c8267046c097813318292be61e78c7289c7004c5804071809600941cc8af880df01c40378c68833f138c57c402d833e097c0164b0180420e9a574ccc70a76334a463c30f15d10556463817302a9276e06e89da95ff07740478afd85d2011c0694afb9cea08e2215c0d5021d0b3621582cc95f3012c0f14af789a20ee42854af581e63652159c5bd056513762ae84dc95e715fc25384d895e307e418c44dd89ba0eea577c55b02211aee0b786ba8c7f18fc18e4591839e098a1b3c2d113160d9c2c84aed8842389c3264645815a08ea20bc0b7082e36c21a2c6450689))) (q (q (ReplayFast.packedGroup 6 0x7b244bc32b112d22663828130912f016c18f8916911b0c7412f81ec8d3f0b0c57d869e9113285442ac32b122920a65158b5b1479200619088ae8ffb012c14047b58a42288a396c32b067e1f1238cc32912391c4622186dc8e1f0cf4514470d80aa0c6224ec441093a119a152c099054a359411e4117823e045c603470b8262111c06fc0df02b11c26631811f1949038e0bc80e2849b08fc126823a807f08fc11d803f04991c1e0aa847b092d05564e381548e0b03cc4b046fd8b5e2d42057c0af16290e2e29685130fd50036006838a8563003415840b9801a02e22c7c00d0b1d1bee00688c28def003441446eb801a2cc22c2c00d0b091b9600686ea8dc700345a946df801a2d2a06dc00d01b5062e006818a8c37003430d46dd801a26ea36dc00d111118be006862e810f003404343f3801a0fca365c00d0d95185e00686168db3003442a4301801a0c02038c00d00e11b560068aee83e700340f946cf801a2b6a166c00d05991b1600689b48d8300344a446bf801a228235cc00d10011806006872c8baf003444c45cb801a1ff22d2c00d1119156e0068ab68623003418844e7801a139a20ec00d0839107e006841e830b00340c244dd801a362a1a6c00d1a8d0b7e00685a4814300340504025801a0092140c00d0ab5099e35c8074846b16f41748a9a824f049c22c415b8a9e020c140412784ce19f2081c00d0699037e4a1815a8137152c2084095872a044203ec00d01de227a037c1fb0a11016e02d88ff1389016e19e83251239016640883370f69015e06a810c80ab037c08640538a221372006cd91001900762648052803730640978c828033046c60d400d801a1b6c18f86d4802309dc0ad400d80ae015400c801100360074006805901f204cc243870680b3006c00c8011003a003407c84430136025402d8057051a064a006c09500ae0154069812d024e0034300401d82060cdc02c805706562baa00dc01d05be015c02c86d5046a0c6400d82d10bad00762e586d5003a004400c80f700aa08d402c801b058601f42d7810500de08fa2e5c0570022006400e80f700aa027624a812c80fb0b7c02b80590022006400e80f706320154096847d00fa08d436a801b05a20a9c04e805b00b215bc2db850f063a14c428c86fa8b6f0cdc0f242df803a040e367805900ae0c6444b401d846a1b5400d82d100b6016402b801d1b2a0d74069863b05be1c6438286e50e1a040c3888a0f19310b7e11a801b0daa0074068805900b6034c31d81b706ba365416886d90b6e283c37186dd0dbe2c4416f45b780aa311c0948c78803b016402b83190039078608f811b184d007600e832b0d7d007600c801101f2007402d805900ae1c1437281030dfa0784240834b0b6e1b041858c8b0b96321a360c5b700ae231c2e58c968b6f016402b80550b6e302a00dc01b0d8a016402b832b06321b02230c1d50a9a118236cc1cf0daa0b4437b86d90e121bde28985250e1d1b6636a82d1039e1c2a16fc32b05be1b6211ac36d0da9078604d809500ae015411a80f303261bda00dc05900aa08a4104801d013a025402c80550022006c0f0834b144e088a0f0c20900b201540f08222957303cc55c82fa8bf703cc2fd82fa944f09d451382da8c03016c02b860083c3004400d81e103b50a3e2a3834a83c30074008801b051e0782513c42303bd175e19586e28b97015c1e483cf0252172c22985d718e9172e02d805700aa289c25c85ca95cf03cc0824ab98b660412557c0f302291c2628c87088e23149428887109463020c5a346d580b2015c18c8d910daa0cf419286e4918f016c02c8057118e324a513c05700aa2cbc607811b1841287e2a4834a941f016402b830d0616323237bc49702651b5602c805706321bdc19586d48def364437b49c9898a144426c45239392148c54e852f1461148e2918517145127263f888110a2a2052106c20d18ba2b9c69249a7919a343a417ccc9043230fa407c2751b2d1a9e2d885ad0b66142c4e485388bf716cc098420d8bf6083462b46118a960e6c30846239a1e340c29d8ce08c43133c0d181608c0f20bc55086a71569099e0bf82668807181c2018623144e14dc40746078c0e28ec581881c8c0f188431185290fe117ae2a585ec88530f1c59344139a3a349c1e18d2c846708cc73342b188f217ac2d585b301710aa615482b110ed0d9e2e1836680f7104c214860700f50e2e2ad81048173269c05c42b387160aca3d3c5571a1912ee40e87a7055a1f920bac4c102ea12ea4e8c45108990b9646882e5133924fe231889d867a0cdc44e4935886e164a231ca03065e23a220bc46318c905b60b684169257047c08b8c008ecb31c40948c0c869f071c06842a185420c4a10ac215069e1d92460c8d3094a2302473cd1f19ca14ec68b487190d621dc43c8aed10e1239649584831269238e0b9836f13a1236e3e08a1e919b2abc55c45978862165c20680bd1165230e2d98445088e2adc17d48bb8b621422459c40d1c0e1022455c31b0b5e0d5a44dc68b1625039608380e48f730cf43dc488b8a5a14dc4de48818fc214ac3ee482b825617aa10ac34f042920a60dd81c900490d3e1a7877106aa1d223f1cd4d08ef110c23b47b9865e222a356c32f11a1198e3568662869f0d441a787548e6b1ee43a1833d0e691ee619b832f0edd1db619e89ee8eb7) (ReplayFast.packedGroup 6 0x20fa070c3990af901be1cd8b1c80ab0cdc07080550a0a11942c881bf00de2a1c1cc8164837f06fc28c88ec83b7073c0ed41658b72132c0fc887b0dfa298436b8ac1157e1b3400b80a1001a0a7c0b241ef888e01c20b2c1ef02c903862328055066e038414985190a6207ea149c50501c229c428f8a1281c3038402a850508ca16e426581f910f61b5c55f870c81c3119402a850500de0cdc07085310a32015423281fb8b2222a20dfc8dd0a3e22b2070c46500aa141419b806f01c2147c2c888ac81c3164446e409d85863872037c5b9099607e443d8af70dae1e3c038806f0add01c60e881bf004901be14f898d0cda0a9202ac50500de11942828055013a03840fd85db06620ba44be8445088e0d3403841fb88ca132c2f6890b024a1db441f81fb0afa0d6c54f829281c311942dc8443090e116c37c806f0222132c1cc86d91caa174204ec50500de0cc42828465013a176c54f84cb04c61ae421f409d88ca0cc42f681c50b720ba42658125153e14143b6835b12fa1ae410183f3089a03842e7809c86b717644e0806706b614c429987a10fda091c3eb435b86b614dc51a8981048e215a1adc7db0f490cc62828293866e23ba02ac50500aa01ba0edc11d169e069e26684cf135903f658e80a70c21025e04f809705b5029e2d8831501aa043404f8a1480df01bc2e7851d0fde1484517406f8a6e14c428f881280ab119426580550a9a296454f884b024a01bc07e890b107e15f411984ad0f5a029a07ec465099601542a681250a0a03f41cb867a81fb173c037848f0c2a119402a854d0eda028c265884b03ae29642dc80250db20364070812c80df015423284cb1096075c2a681250b7211d402a84650996212c0eb854d024a29642dc85cf0eda12644d1835b01460e5c4a4405580aa119403785cf04c61f0424b8e670146141421f406f80aa1f042e7849708ca132c03780711cce3684051883f03f63a242be811480e3132c0b0898d0bb60e841cc8869137501be282805508ca132c0378da1107e07ec0ed804b163a19ea037c0550b9e125c2328505131a132c0b0854b1b0216e42ed80fd00d201bc3138abf00e101be4c6837d00dd01c6086812c80ab119426585cf00aa0ba403884f10bb6242c4154071899612644d182631cce028c35c405588ca132c28285b910060a4c6d080550886069c272804b00e21b643108662834f16e409285db105101564018e670a0a23bc02a84650b9e12640d386270ad607a40fe8ac105b60cc41b687dc834f200c73385cf0932268c0518da10526119426585b91386139402581a70db22cd42388638938711942658b1d0a0a19ea401c465099605844c685db10060e6427882f30af9200e2828465099605842a5867b8cf628223eec7dd0a66270a21fc06f1b4208d611a843e8cf714dc29888028afb132c1d089ba887f189c2b580c983fa15ba037c4cb107e35c40fe867a80ab119426585050b9e01bc2a681251b3e132c42581d70a9a049452c85b9117a10e421f839b072e03242d280250932268c05180b901b201542be406f88ca14142e784cb0b7210e42a58b1d0bda0e6c1cb8d9f00de0d3424c89a3014603646ca406f8872152c2f684cb163a012c0ed806f158210fa448c3371121286e0fa80a094332c3c0504891867a224242ec1070629205e09d885d102d2856267813b163d27be0428825145920ae1318d9501da0d322e8c5d101451c7e19f871e8edb399c03481208e1f0d3426686b88a5b06cc1b64513899a20aa21ac43501411416374846488eb242c2218b0b0db10d6e1d2835b09322bdc5a483b90a0a11d2232c51308ca14b44f785cf0eda147c38745138a56144c232852d067a26fa4f7c9ef0a3e26f2470cd890f1d1f8619f87e09103008c00b81de8f6f276c18c47b5866e2382357c3370f6d19ae221847a88cb11941b682d10a5a0e2e357838b0d5e1ed43f4452d8cd6119444086510a5a283e174826315fe0c4a460c18306dd1eb619b88c08a5b0164295852d066e1eb202cc5cf067e01624e2c03b020926ee2dd82810db1107600b841c935b03d44d648818cd60cf444046ef8a8e1bba4dac07d1b2908f637c823c8a0b141423c897f821212ba445cb0702612206445888091af1be4243823d874e09920c0c595030208f2453c5af08e2142a414c58f020919b6025897e8cd711943368b0d0cd519b61688b0102ca009c71a466b8b9e25c4295874688cb173c23282948cc71b5c03744658b9e100c23288a70b9e07e457b866b066e198a232c5cf052a173c23284028bd3023c1894465914e14942958a1b03f2229c29585cf1052120c2208313094a16c42df850b0a120eb42a984650cda17a2158c88f003e041c15848a78b9e0a5445385cf080607e419b892911ad26b60768024914f26b42e784030a6207e419b8929114d1f8619e87e087e309cc1f8466b85d236543358942935b173c14a49498b4a02e24a1c55b04c51b6e1bc82eb1afa06f40e685bd0bb2036c4a186dd0db603b406b494381b616d248ec4490db9245e0c788ff859e0dca463c6a50d1626b40f640d785d635f40e6813906f2035c07c48c3816e15fa450c547152922662438264912f129450c480181e622623a5c74b10021dda444c2470cb120063a5891d11122004079897501a6034417782ed0096185c505474b8656225c3a5489f848e)) (q (ReplayFast.packedGroup 6 0x1a94345851f064e23f44ae8457106d0c9e0ed82f706ce174c35286470c090b9e2e7847f05cd0bde2e7845c82e70bdc21885471142159c37284ab0de6062c0b9859707f235fc224847a85ef173c3a5848505cf1ca448f4215805a08542ec828f11f20b86195874c855f121429942998b7a110c22d86f901da1b7210ac145005a16f40ed85cf05320d9c3a584850ba61a9433b8647042a03cc3828105072202bc02e824910ea04dc157843f163613644ae88f7121a167450642af8722076c1b385d30d4a191c15783271cda119458d896e855f076c1b3851f16360c94500421583b60d9c24285d30d4a1a2c157874d0a8e1bbc2cb855307d60b8410a8da285c3147c29e895c855f076c1b384850ba61a943458647055e151c37785970aa60fac19382e11b4611941aa853d12dd0b8633d851e855f076c1b384850ba61a9432383270ee2188442242998b7a110c22d8487124235fc1dc8003049208f20a2c1450cd9066e06782bf089905160cd85cf028a1da20cdc19b0bb21ea20cdc1db0b9e1d2c242819b08861da4079810507220ad43a480d3036e1a1c5648b4905c61c1c43a8553094604dc30c842f0a3d097e269856a8337110c5f983590222222c07685991241035e5678974805b2c3401681db05ee066c15787cb0ba61a94323835b04be035c18f8298855f066c01682f703b6173c36d874b090a174c352864704bd0a661f7878084bf0b84499419b853200b417b81db04be174c3528647033603cc157419b888e034c06885ad05de0d2c0cd855a855f1d843ca87510e5e0d0c3cd425f8b9e12143a5419b959215420a2c0f30e0a2cda016cb0d0059038e17481f9062e16f40838a750ab500b607185cf0e96097c01682eb090a0abc0cd831f1afa034c06b813908e205120cdc1db06ce174c19586a503360b9c48689fd10650b9e35585f50aae231c484881910610abe173829985d635f4069813908e203cc0a2c0ed028900b62e7874b0412076c242829905ce0d1c0ed8485005a2b340ed8485005a1a5214cc1db090a082414c82af068f0c7c31f832b0e9d0abe0ed802d159a0d9c3ae81db0ba61a8c33486a50c8e0c9c73689e30b46127214cc36703b61214195895d12a22c6c1c889750ea9097e07185cf0f82125c12f83ef01ae173c3a580e30f82125c12f82eb03b60d9c2e986a50cee111c6be80d3022206dc0de8391135a137c1ca8a4884bf076c1b385d30d4a1a2c14c82e7065624c4497831d03da160c12f882c8533082414c82af06c2111c09880f30a7d0abe0ed802d159a0c9c4f54299888e0444445813101da29441ca87ce805b13b4352868b0b7e196c2ab831d0e7e162c51282af0b060ab4123802c81c7038c2e7874b0e221b6c14c42e7865624da14cc1db090a179414c84ed063e1a9433b868b06561d3c416892f111a116214cc93703b617142e986a50c8e1a2c5368a7b1326218c17382470532127c1a345e588d6076c2f2863909d91d76193896e8bcb1794394c1db0b8a174c31cc6a50c8e18e2388c4870886116c37c811101da248458585998b7a23d436e40e38b9e038c24c87110efa038e36d84430e5203cc4ba874901a62b241dc8875138e038c23d442f90b6267c3d18599085e207a394c5cf0e961214104876906c214fe0ed87870eba1f6c3c584ed0a7e1a94394868b113d1ea617584f109a2134c3d448038e920e544ba47ed935a156c06847118e9200841dc87108fbb0bb44d68b4d0bad1da619e87688c730c9c31c453f8b8a174c35585f50d4a1a2c2c184c70cb6155c18e853f06aa230a25bc557096d117622e832711c91f6e1958940888f16cc2238445020509f62a7827c8c0b29ec4c989df0c0a218a29bc33d13ed0b8653b8a7f10be0d0c4c741d981e62ae408281d90a6d09ce13982e084fb16f40e382c315962b540d8827c8faf0cac48747cf8bae040a31cc63913bd1f2e2418a5a8f8b16cc2b088ba8d4f169c353418386da0dbc0c184dc8bdf17042f747ad8b5e255c18047a9935a0de23d2c04313dd1c2e08a8e170e151e86195846a8f1f23ac42847498dae07340de86b88e2311240bd470d8b660bbc0bd46d79afa034407785d68d73175c03e80d28cf714f4500466d93a60c9c49646638656191619e87488c73211c4b4834313b118864b383431395033e17580cf016918766be80d316aa210a309c839038e0b1c32245ef8b86171449d4537838a0a02298c0f3148e17ec09884470699076e02a81db0a310d6e195833d121d0cc64a284be854b132c03741db854a14c4198835b0a6e01542f781db06561f3a0edc1db06ba3664308c39905da26b22f7c531054a0154195833711050cc615283308bd716ec38845d18c2617bc62583d918a514ae195852a8afb175c2b5c9ad01a50a9637482a4819f0adc067452b866e1ea2232c84913e20d0c4b542a5854a14ac232435b86b6015442a435b86b614c402a89b08a67173c02d4521839e17aa238c09f0c390d6e374835a866314c4295805506610d6e02a85cf08e21d2c295835a8a3f2ccc4fa447188e21194152c703054914662e7874a8a0b0a0c23ace75048511c602a85cf0a561d2a232c055065610fa226c09903ee178a21fc33d12110d6e29883318656253a152c33f065601543e2852b0f950a4e0d1813a83f70cf44eb41bf872e2c7206cc0d901f10596265856b06fa) (ReplayFast.packedGroup 6 0x134059840b0aa213dc1a589c100ba01dc049806500ce0244303803507b202ac4bb807a809b0834494820906c208c40d581f906e60efc14a856908ca12d432786611a5e31b46778cf31a6a0134653806d050e09840b641a995fe24a20b9c53f0161044e4128e788163165c2de811304c635f406885ad05da03d42be8173067602c4229837d1ac21d2c0f4825d03fd05ce2cb81131afa0bb406880f5008215f42d680b10c220e5429e40b1822635f42d98597016204420a1c51f1cf1044e0d487030352165c6c884970972028c19d80410226108c56341138352165c6c884970082044c0b980f50eea050a0ffc1ff06e506a62cb81a90162155425c858d039e136414a856718c617dc10885f08b1b02c42cb8555035201040b9804b042209ec25c834716aa17dc0f488bd021a1c220b9c1130bde03d40b9455581623582274c6030a3d06a62cb80b11ac206a401681030ef512e62aa88da835301042cb81a90096050c13dc1c504df0e642be41a98b2e0104058811301ea050c0b9c1c50502360a0a1c08f035104f60258453050901062cb85bd02e6163427482631afa02d40688651033616b41768041027a09ec2ee85410952364411183470e9612041b6870908a60d8415d826f0ada0dbc0a184b9041a02cc3fc88e70c4614cc1ed8cd7195200bc675427b9afa0bb406880f504c615f40588d6108c217bc3a58211072a10e40f440418b2e16340688d7d05da16b432880b504c605cc2a081b10b4e0dcc020827a8b4f0aec0b185a68c0702cc1064481890a1202029c7e90fe61fac02987ee8bef236c2b4849f9a66119624f84648bdf35841a385678ace15542e8456791b6159c2568d308b1b0db40ea859702e60b2c13a8d91080601741a545558f82137a089c961022514be106874a87cf37e4068420f9a3a34641f38c4e80bf083c29781db13422a84435824700be30f220bc4310b1a17741fa85f2861f14cc60c8417061e24f2279cc39186e30cc61d8c0b0aaa13cc542453b808e35cc2da858f099a077a245c5f306950ef6574830d091614ec64241e183c20c3c1858c9683c30ef4668401b83c2006a2f3cac50751172e319836c8b2f16f42d185cf03b6125423f85cb0b2e179c6be80d10b5a16c401d80d88bcf009c2f2ccbd023632922e8c0cd12250e961d2843906fa07a22e6c021002e03e22e5c5a30b9e11fc24a81db0b2e1c222e2c099013e064a1c9c54b072e0e4a2e1c42f08711396272834a8a1f14cc47383c90a1d169e2b788ba8b4736443c1459d8a3a28ea216c027085916666b889128b2f066c1748470845f13440c541a983be008c0d4883e8437125423f80a284330864299821b0aa908661178219105e337429d8cd48b17086466e456b89720dca2b3c8971441156e13a834a8ab30a44001449f8c56127a2aacb23186908362e8820c8a7f12e41b7453d8aa20d2a094c129023e2be2024c04900960342299cc59187e14ec63344b7947628a42a88a3f0816155c44d84b68a470f4c2fb44818902201a065c0cb0879147e2a887d50815144e1e78d2e8a1f34ac690853b19cd0236049807707860232281c03d1aca03d406844ef88a60abe1ca82ae89bf120454144d98872040e223811102620e54076835b0205134e72a8e6701a112ae31981631afa1564068425f8b62134412f44a39c0621ba250c91b0a22246224fc67114791276123886088eb150c342837288e335f40698047033111ae281831688cb18a451c41c38602169427840bf87361eb2006c60f0736152c523840f008600340e18085017e0fe46c2445d8de210c40ba84b088b319dc34584ef134a14f222bc5c10b86278221fc3630b0110ce6f0808508661302217c1bf069a0c42157c35b01a50076157801c81af035c15a401d867a0cac00e833f0f85109e24c817a871725d41cc82e086cf03c407583008283179c362841a803b0cac322832b003a05041b3840508d50d9e195833d120d0d5e19b8822803b0cf400e42c5853a054200ecaa30b9e016c0a0832b0cc60b142f781db0ba61aac0b786a50cee16ec37d80f303b204141c88211015e0d5c1b384ef127200741d7808d0676248a1b3c6ab02de24f44a683af06ce0234124892686af252c277895283b3073c0ec41a786ae069c307401d929e252c4a6801d12710d9e4a98959127a131441d895c86bb15542138b3a86b716cc3ee43558996144a1a3c38b0a4506c62d381b0862306fc18841d98b9607621a1c43115110c9e1c089d0837f13340df42f7888a2b22043c5bd010d0b9e174888e80c30f3c030401d8b9a0072170c6bf0dad0b160168140833710ac568810e82e70d3c07a8acb0586066c40d8172830312144dc402d805a071c05a818084fb153c03f82c4842b056c51882b904b5066e56a81c7047239d46b284a10132180a0c5c56f0a1d060601681c70b7a06041a78d7d058609f40d884a100820dca0c0c02d060e1e8401685bd0302153c47d8ad4830300b40e3818115720c1c1704181805a071c20c8227031620e4163881b14ae06020c5c02d0832089c0e384e915aa1fb42d8837d120905ce0e38475094105162de871713cd00b601681cf1316132c4d5835d1b32012447a803f1202189a016cb0d005a1c0c016819b042a00b40a281db02e60b9c21886ef0ace0bdc2a983270c32128c0c58662864f076c1b382f70ba6)))) (q (q (ReplayFast.packedGroup 6 0xba42de8499056105c617485bd088603b429d405f8ef20db4168800108860b5416582c10142017c0698061020a02ae02488f480c3238c1b7841f08f5017e1b682d105960b0416a80a111c612ac000844300c216f407a80ed06de05c420f863707ea095c23b80c1084616243a5805f01220d1c3e38809009a0c34311406186da16f40554029805201820bdc03715a2042a0b9c40300b9028e14b89a3014505b60b6807b893201ea0b6c44315cd04f66bf802b02f503062298ad681630a742b040ab84ba10e203dc07b00ee0fa41ee83e31899029e48983d30bfe148a026c04d1831024e0e284cb0125012e21c83a30095024e312891d0049021e21c820d015501ee03b807b07be0f5c62e407b98a20f9468d405f95ee186c317404b80ee02aa008c02707cd00060008011085a0342000c011000203bc6fc8e5511fe3592008c0010096004404984ef12e90046000831f0002012c24880f312ea0ad41c588f901a6138c2d6834b0022062410080de802303cc06985ad069625d4024801106e5012e6b0800100f6029c025839705c1012e000807b014e02cc18f84b9014602c4025805f075200841c080c11b2a021c14a811198c604bc3848adf197903060cd812d01620bfc03d85bd0002029c059831f0972028c3e940b381e60aba058c001014e0344074831100f6012400085fb04c611fc05180a707521d2c1be81e908020d2a053c00100f6029c29880b108fe028c27240b180f600040538531130a017c131831f00920e94505872d005a00fc1628242814f0e8c11380f30bf61ff4098407b8002017c557807b08fe02c46ca859101d20c7c2e18077014e2c7450440a78996029a058c07b00022abc23f805f063e0b840588021037e073c2e180770e5a282a058c11d169e133c266807c81571464505407b80020c7c0008aaf08fe017c05580770e9602c41318b0d00f502c614a85f680f7000403d8aaf08fe028c2a088810b3206a43a540ab80be11d203dc00100be01ec0c68d8f0d6210f203dc001155e11fc02f8439141201de107807707b20f6c631407798b60f84696405f80be01dc6c88001092a125c277818d0dd21b9c03d82d7158d01ee0798a5d008a063417d85ad05ae365c03d8e1680ef358402f80010dd202ac07985fb00ee04c2055c6e900be11fc1d180a3051d017e02f800112ea024e18f849080f709dc1b8405f8dd2194402f807b012606a458680cc8127017c0008d6112ea11fc32886e90e961c0c440859880f700046b0897508fe028c1a585471226282202fc0011ac225d423f80a30696151c32885bd063e0fbc37482631afa1d2c176891300f62c9423f87f50446017c0b1859480f709741218547019a10ec2c380990f89017e6a28ae300bd01de2d5844500960cec1d3406d969e03d4371404d99460f6c65040018b2e000428184d3059e1af2020c04906fe15f2004c18706dd00160c383728003165c02080011afa03442d682ed01ea0d2c2be8005072a18442a887030002098c06885971afa001430884531ac21d2c07a82ed0afa0df40cd804d04461a9c24083470e1100160008009047e0db40048597016200046be85b3022212342d6804105da02d412c8263033616f429f806d0492108c16085890e961f14111820d068e02cc3fc87c70c46001418583bc80db0104058800104c6165c6be85b3022214fc24685b10b5a03441b7824f023a01ea004c597016200046be85b3022212342d6834b01a203d42d8826300820024026836d05a20474274874a809b12ac1b640098b2e02c40008d7d0b6614fc088400180121c0c02080090b2e02c4000804b009a09ec0258ac7050a10cc329404d88a604f448180d2800301b42e580090b2e16f400081110b5616bc2228d61107e002c3a585d1041a120412e82288003002405880410b2e2594036819b0b7a12340ff811306da01340558881084601dc04980c107860002055c34307ee0b0415b85cb091a0d0c2f9858901221fe43e380050ff60ef40ed830b0c4501b60048597016201046ca80ed022601b432980ab0e062b1a036c2e9001201b43ba852d062501b6004870300d9013620b856a8013165c004804b04f601042cb80b10012012c026816d037a040c2be855106fe17f20b6c04b0b7a0a140ef84510912100c02e8d7281570e641a6406d808206a2026c45301a616b42eb84ef06960e642a840098b2e01044b280ed022601340888445088e0d3408884450b5e35842d5834b00da172c41f800b0336259407a84030c3e01ec2a883fb06de1d2c2b4800907a60c3c279406d822216ac212404d808202c42cb8965022603d4246804d02e602ac0e7816d052a0db402e834b00da147a0b6c597015606f44b280f50afa073c0b9804102da090415e822f0166147c245416d84620db2055c1730b2e01340588965089e1234020811305fe02ac0b681ff83fe081e39687f083ff1cb438c416d819a0832055c04100f616f426581250bb616d2052c25504b2026404f82cc81230864194892680f7100c02e834b0aa2102c036c0b3041a146425b8a36809b165c0588965089e1234020811305fe05cc02684d7039e019429680cd006b15a4106846500da01ec6958d1f18da319c20a80350b16081a03dc1db0b3901b662f8d2f18d6336410e81db0a3a0292032c4cb12fa176c092404d891a259407685bd0352) (q (ReplayFast.packedGroup 6 0x8400b802d162e0502016c4490b7a012c07980d3042206b411487f6805700a400785bd1a7e012c40782b4805300a4007857707162902014c36d001e060c015802d001e000401480d301de00bc2f385431b2205b40ff402f801e034c07780e900020d842de82090e920af448e8d910c66268c24c81a5052a336c3848ced138e32ac0178d0a805300ac0168028806f245450b8a11078225e201ac94113322a2c43283c1151d00a61778028805b003c079897511f2034c02480b305de09cc06f402b801e060c0078d7d01a203a415a8029800236442d9874b134612642138543015601da007c001005211cc00785ad1afa00d40158307006d00ae01a800f0b5a35f4069804700520004239805306da00b40e2802b15ba16ac1b78199051900b60168172806f07543288172806b003c2d680d30b5600a400080031afe0dbc01b828c801f0db4000800f05d2098c014836f030e00d421288990a8207540a2403585d22bf46ca82630b7a03642388317046206cc26586cf010d003e1b68029001e0dbc0c384dc801f00a40008473009a003c2a081c703aa172c01a83730452061c103817b0fea121c3f1808b03d100d6026855b001f003c1b6402b84de2262007c00f0056034c2d885b3009a0de412980290002116c319836f018e061c16d817b053e0a346bf80350aee02443fa40358a120862007c02b009a011c17f88250c6600a4000836f006e017c26b857700fe032c2728473113200d400780f880bf11cc440861d0e96121c14c87e3047a086402f404d86da018425480291afa0dbc2d9800101a200dc14680610a82013403687f50117121c44c837d047901861b680d11afa16f402685b3016216c4014800106de00dc063828d05b602ac14f889901b2005c284812a809b0db4015c2bd0052245c1b78187014100a600080290b5a00ac02681af03510136015802900020134328805386da1c0c2d68d7d062a0c4c5078003020e068c0d986cb0ee9013601485ad1afa034c026817303aa044c23a85db0ab1013601580290b5a35f42c8836d005b16a411885f31afe01742858294805700a42d680d31afa011c00085f3005a06bc01580f8805b00a4000802d0e0616ac0018d7f00c20db2016c0290b5a034c2d580010e96000c09e8d7f0932114c23a808c805300a400081af0ef900a60168651009a0ba40d4804d04c600b4183802900020ba46ca85bd088613c4076825f00a61a14060402d8002013457e8d9504c6022c381802c81170ba42de8170805b00b402680010b7a164404588e105cd022e016804d0b220a5413181bd00020ba457e8d95005213c436184d5072a0e2404580a50d0a1e1c2b4850f01c614ca043c2e90c3900b602682e915fa098c000807f05d22bf413180010b7a00b404781df062e229c366407f8b7a024a030c2c10596018426e404d809a1df203dcd2b0a26319a026c02900020a3c026807b010e0edc081807f01a602ac304407f8002021c1db828f0b7a03d4076842f02560e54440808b051201fc58b410381a235f40d380f5015611d4045c4090816153c0a140878772097c1ad84f080f701340148001088616f408184ef0c1a03b403d80870b1e0bfc1384087810e0db203dc3b9022d0136014828f009a07fc23a805f83d213bc10640539ae614ec1f985b50b1e153c1c68408809b00a4147810309de1d2c1b68543041900b601687888053364402682e90b7a00a4138812b000201341318d9515fa00a402982e90b7a0364238846a80a70ba42de8271088603b42c74029809a2bf46ca80010336017c21c804d0052098c000808b1b2a01ec17485bd088603b418a8d7302121c3c13181b702a217140c9813b018e08a4029415184c60ba4060c31303660daa045c001009a2bf46ca819b05d2097c2784029809a164402f80c1052a2bf46ca80010336017c21c804d1b2a01ec1318307011603b40a885c50ae20824000845f12860dd42328c6d1a5634bc0148c6682a30134131815104620dca0a8c9290099038e232812f197d030613180e3000101360268001035e1de2043c2bd010d01ee10680c103d10136026836d057a01ec02f8087039e0b0c29e40879afa08fc176815080f7013402f84390002021c1dc811702c6073c1d1807a82c70344569807b80f61d2a08bc25f09e20bbc17687ec810f013402f8439010e058c0e781170001058e1d1852e822f35f42d982ef084d021e026836d0002097c27882ef05da1fb400b80870c6607ca043c00104be13c4386805f08720344229852e809b01343bc404b8932268c025406d9afa088c1768162809b0db402f84ab009a01b4068837901a6094c177820f010e0edc10c82bb0ada0244390408780da034402f80d305de083c043406d80be01341b6800101ea03b458c81170602080417f861100d9080623084430b7a35f41a683991b0611a4100411786da12ac08b82ff04461fda08bc04d0b7a35f408b827102550866440812a822f017c043c36d0b7a0944043404d80be000410c80d101a60bbc353820f01a610e4201874b01560d7c23781170099086600080f501da086417f85ea843300046be82ed135a08461dc86a6841f291c1a642018c7a10e404384d7069a0e6401a4087958e021a0d4c4710629017e6c880010b7a0db416882cb00be098c6ca8afd05d205c60b8849908e218741aa80d88337) (ReplayFast.packedGroup 6 0x35f40db800100aa00c419e89d4806300c42e081fa8063174c2c186a50cee0eec537402f867a115a015c4c509f9008e000801c803715cc49a40198dda22cc20680bb0661005e23e82650971004e0ba819109810046729862d002210341ca83f88023394c3168410801f16f400880130eae033c17582bf0132003c03f4013805e008c2de80110032004c12485ad1b22034c079849508b9004e000802f002e073c0e380190026364400e822b148a03cc4ba80af0061006600080230b7a004400e8473045600642a382490862000c0318e7505210066000802308e600bc00e84051489005e01780111afa16b415a8d91000216f400e824914890046008801705d602d40de8379005e00ec0008023110e073c56a85d90b7a04e4067813f0132003c00d8473042e03342588551097e099c2008b41009a0ffc2b4801908ca26f41b1802a8033006401a85df13e900d61b18365183a32c41e48cae803300d40978018806b32dc65c83c9185100b60168cbe802f00bc00b8748806324ac3b240179b2200442b4802f00020074115809303b2073c1c98a44802300bc01a8d9100220bac47c80b506f22b542158887019e026424a803d026500460178749005e004406980f3006a2b546be8d99002600046c885bd003a08ac00b83ad070e081423f849504f209ac01b401780023644017801d045600446be8ad501a603cc01a8d990026016c23f8495015618b403b4011805e1d241778035021e3644000801701a2073c018868708fe12540968237002200e2018c01701a2364401a85390c7608cc0184017802e0bbc01a810f05da16c40118d91005e000407982ff00920df44d5847f092a09341fe81f7030a00e40528132809314e4259863a80730da42f2806d04561cfc29287d6806f078400e822b12b6257c3d3896280632afc000802f003a08ac1a782ef021e005c02d85ad0b7a052c06f89890062018201ac02f0e922d242598af6804700bc01182eb15aa0fba016c11b194d008e0178749006a008c56a88390362184a011c001005e00d46c886e900b600b400e822b002e008c12c804b06fa0e041c18507006e021c029403781e604c427780d310ea0b8c09b80390116012401b851514a5022e6878d0107aa312201cc03911a9012e0118259000200744ba804b0456014c0458b49010d022e30a848f014e337a025c04b1ac1021e53c8a730abe2a02029c0a719c501265538a9d0abe2a8201bc03701ae0d1433a40378f2626da01ac023005a00040178053010e022c39181bf009202cc04680911a1e338c01a80b1006d01260168053005e021c05681bf0046022c4ba8723006a25d404880488163145429384a31551012600081bf1a1e012450e851109420c944df40ad805e25d4000808c814f29e424e8990806b00d45344037806e284a048c0ad0cde19ca01bc03710a5022e0e38214810f00b45a480530a4200bc000801d1b22016c115808706fa25d430a848f14fa2a342938d0a810f143429c8d7d01a608c426f849701e633c46868d0b0af229f2029c02f010e0df4029408780020244001802f003a00b4058808703b2364411588cd0115021e01780910006021c2de80a6816316f429c8d9915aa2732043c02f000225d421c808d010e2822053c3a301e60d3c4e6408b8932268c68640878116021c67a83d919f5022e67f808b1a0d02461bf802f00a725d4520402d805e00b40298003014e1d241be8975051e000400e8569077236441158090814f00bc3a4802f005a0df44ba8d91000200745224053870a1d22016c02d00a6000c14780a6815733f468283cd1a15029e6c8800100a6000c016834b003a15a45608abf0456029c203802f0002065c3a4871502ad029e01789750002065c3a4802109a20e3c08584930c2a01b664b811b1969014e6c8802f0e92000400e837f12ea2992016cd91000200bc016806d10021ba402d83a3014e014c0554079853e0b72036c001005e00b440089a30872016c0368ac1001d01b6000807900d900b60178749005a071c15a8498805b0004010802f0932125c07989750df621d40aa847b02f200b2056ca7f0cca29ea055c0ad07a202ac68d83cb1a2902b620984291a320f3468940ab87ae0f1469240a582ba22ea049c295134d02462478615095a11b4684408d965619741a8835311e1004e009810e81170f0c67c4087879a0f1c67b407f848211340564079803a08aa017cd91000200ba03bc077192e047c6224077824604d4606406d9a0a31141e78cfc80c324ac5a181291819017e6c8877a80a70314007401b852a006a026c04d025e046c606404d98f6047c60f404b9b221262024c5270a2a255419289f88077271c09c402f8cc61d4c192876e805b042c257866a8057310c08f8c90801f00f46b2803b01a10006007800100f200441b9402984e211e2007c00101a237e41b9800104da0342000c00f063e0004014800f15ea00ac007802915ea00b41478a40805b00a457e82e90002003c57a85bd04c601240ea822d005e29d41388d91005901262128028805b15a44d18499052a029c24f4029801e0c7c0078001005216b406980f30057364424c80a28053003c0008029143e00ac1c581d506f615342bd82df0dae0df410b8426805736440078029005e0a2c015802d06e500be36b81c103a61ae2016c00f031200a400085bd0046))) (q (q (ReplayFast.packedGroup 6 0x173c05580170d4216fc44c839100260cf41ab8055005d005e44885cf014e0cf4009835700aa02d435280351126173c35186690d66005c35083b1029e1104439846702020c640fc86c8806b19dc2e783b100aa06e401a83bb0b663a043e640358cee19043af85d4805f174c3528677163617540f240178b7e1b1a009c0130002005c0098263038206dc6ca804705d216f402a8061010e017401780b90986136c0b586ab006a13b2017c5cf092a11fc08840178026000457a800f0149004e0098017063e02cc009802f002e015404680cf06d902362dd85dd00ba0dbc0c7806a802f004c05e82c30f5e004c05e82c30f7e194403482a700aa173c2db84c70aae0c743418017011a1a5a067c54f04ea0262062c55d0f7d02f61b68012804f07240dd8027018a033c05e86f6819f0bdc0a68564818f112c0724051867e1aba017c28b0027173c1d8802f0156004c06386f91121004e055802f0b9e0ec402a87cd0bf2004c44e88910b82117c2e788990d420e442ae80510b3e2bcc33a83cb02ce2b0a063c1f915ee09342d28ab10ded00be44885cf076200bc0fc86fd018e00fe01f823f138a0932063c0550bf212142e780c6805f02ac01785cf07620b1c4508700805f17e424287cd005e227434886a50d5619dc0b785f513920d742db40c78d4216dc0db83ec818b07d415c82408083152413181c11132365c02080028187086c2ee404d85d235f40e0804d1b290306074814080d30cfc19b87ba80270b1c2a4800f00aa1f3426285c100d210c43778553018209f41418a31002639d423e82390ba6079c4cb40c1801e03044484069801e01a2060c1c90376003c04284871b2e139c00140bd8b4a217205dc5a5156102de18e85b6816b0be432f40b3866e1ce2055c33d0155012e179804a80a313b435585f502de1a9433b85bf098a0eec2cf886d0d12157427e84fb00a2382c0a940b1842603fa057c4ed0d5617d4352868b0b7e160c2ab831d03da15fc10f80b6815b154c22c40ab866e2252053c48512e1029619e871e814713140d081eb0d260eea04bc33711a5025619f84830f61023633b830481131acc33c4087801e134a03cc445012901d61cd80fc806300c4105403793162c040fc887b047e030c03c400b801600dc034c5cf0e0100ee24d82a2803b12142fc40158b5e0d9c082400b801611f41b680150b9e1ba4034801d11e61f0400b8359074203ac01d83010bb60582034c0cb1b1d00ee1d083990385005601d800b86da002c161854d02420b24051400b8b9e026437480a7014a0db400e803703b60fbc005808d00ea1a943458a51149a292c4c3855f0992115442c400b87de1ba421c83f5001602f470b8089002a03c4305808680171ba404b83ef001605dc3d5831480171ba41f7829b0b72056400180f101d61774180811d001601a407040a7863e0262052c0990dd20db415381db063e298c521831d14cd028e112854d0b7226bc41e4099806e024619b8736811b21ec045c2bd0add021e38580f10da901a617981b48017176c2b4806907320e8427085a509e2125c0058d3303d21192042c45b0df2110c2438b45133603da03bc2f1077e06ac01c407589da13d43da401d806e007419b887c803b007401b8074803b01dc18f801c80ff2ce41b38ae480fb0cfc2954077806e1d34191873680eb0c8c4584061801e0cf419f87e680b703a417485bd038201f41f982b315c1014e07785e88047008c25d404d8b9a1b7a024c2e910ba1c3a018c00f0b7a0882014c6d1067a2952011c2a914060aa4155884e80331c5c6be81c10af9004619f87c8801f003c5868d910032003c2c883070062008c0088af500ea29aa00cc5bd00220064026800f05d2365413180ef037a012402989b501b6126403680a3017209c4014897f0d1d014e0298030809300040118019001e098c0db83070b220122026c0190062008c000800f060e164413181b7009a2994029c26305d2021c189404d919a013455d8a03136621dc5528ab50cce0d44444404d809a213c4f98a0713f625cc4ff864d048e0ecc0f6404d919a0134029805b00c22acc555866706a21962030c64d0cea19f4359817f069234dc43c405b919a013402988a306a221c457682471555014e4d4884100ee14442538818809b268454e886b15420ab40b44049932229cc03f89dc803300c4401801180a60214008800f003207d401882e9060e01345968434803324a4007401180b601840e6800f060e02140188547002210c40248019082100460078307004600040ca84b9092e0044256846d197604bc630408784622282042c0230f0601840188085004623342b48001001e0ba414a876f062608c46798363012502160e781a680ff21845358a7d14f20ab4288812680ef26a44d0864d136500c66c8803080db08cc1894031801e01b457a803080db3644011877a80c3098c007405b9b2a003a029c0230f0500c6522802380621644011404d9b2a03b457a8943072a2a243d28262809707c4189401b85a6006a024c085017a006a01cc7b7027100c601b81cd037a00c4011803915ea11f41408d95135a025401dc4850ee500e60008031006b0cf40c0403180460ba47408001004600c457a8055006e06dc19e87710ed616fc01a403784c6008a018c02305d23a0401840358ba6160c3528677077614da018c02305d2) (ReplayFast.packedGroup 6 0x8424486e0800b008400b802b005a0b440218545033e001400d803d143100b618f802d010a11cc3c1402b8042005c18f8473000e1e3200bc021002e0b44002803f075610dc015401780420c7c01f8d910f0636443bd8077005a36442a5839b065a25ec09588cd0ad209643bb87970f221d8c3c280170e6100fe010831f004200fc003877e807f001c244878c802f0ebc00b4035807e202a018c0311021008601a808d006a02ac381803500420cdc4674043931607440fc8af70b4a2af403840418b921cac35d839e8077010c3894035800e36440108a970dd22a32010c021067e00846c8803e80630ccc46c40219b22008440583370f65008601880ab006202940188061006200d42ba802d012e01042ae8055004211f430c803b0b6d010619b88ca806b001c32b40319b2202b46c88007151a00c45328575005a1924548899d0886219c3c48a4f0606152c1cd8377017e046407381b705ca2a4c321817d0d3900c66c88007151a125c5328021149d00b643d808b06d9008603c88ab03de0c6a00cc0071519005e1238ce88027232419789e8800f005c04f803505d23644003801309ae006457a82631b2a03bc01081c1062608cc52280c100b610c40b94019806a0ba40d48035005a098c17480171b2a0c4c11981fd00ae3644009809f0b7a001c26b8019083a05cc3bd839508620d0c42686551d0d00b601a82e9000e135c30e803505d2001c26b8d9504c60c4c07a808e802f00d41748d91000e004c000802d15ea098c6ca80ef036e00c40e088050142005c2a48817062500c601a82e9000e135c2f4402d800e00d401682e909ae00c4026861c8063001c01a809f005a00046c8801309ae00c40208263101a06dc00b4031813e00b437c8007006a0ba426b85e904c500b6044803505d2001c0188046802f024c4668017014606740168a06808f00d4174800709ae098c02385e8802f1f9441080171029028628b80a0813f015c04f40a3867227fa050c33913f5027e6c880070026202c19c89ec8127280c19c881c805b00b44fd40899b2a00d202bc001006b015c01a80131b22001c1d88087863e1d0a01ac333000e36441d88013006a0c7c39240579b22004c01f803480a70ccc474404b866622ba01fc33311a100d66c880070026202a00fc2e9003e3654018c0090382098a016c5290b8e157405186990b02087c0584017802e0eea00fc2e90042007c0af8b55004f0c4c1498315013e0432010c2e904c6014c6ca401f803e002618a8313167e015a003c03f000e36440098a33063e1e0a003c03f004e1224009831f00120a2c0034009801e020422d86f9006a03da003c31f0ef6002400382d10862151c00d800511660fe40108086800f002426b831f0c920a543ce86670f3223342b4836104120c240498031030e00140038cad13b600b2018c00909ae0c7c2b480930c920a543ce86670f3223341b082090612051c656836d000f0a9c14d858119de1a641a0800703d626a44c184ff132900260fc8af10a020024086402b9436178a013cd91007e004c0448789009600ac161827f1462009c1b5402b8e0619243c48a990096110c18185bb001e135c54b80a10ad2233414a8bfb0062093466281e70dfe171c01586810d162a4c4ce869d10cd02861b681f908860c0c16782bd1aca02842d485f31afe062a050c443060616ec36680a10b0a1b641dc818a8143110c18182f70176185a025c497009602ba044c013149d021e08684b109f21bd40504081863e021201fcd910026003c04a80a7001e004c26b85bb0102116c44c86a9010e00fc04480cf0bb20bc43cf820316b2099c46b4089801e1a8400980b50abe22641c88971010a145434683b50e02091c1f584310836026201fc45b088616ec0fc803515ee00fc325858e810f004c0078081014e1aa4350889907221be422d848708c6034405a8087139213ac33a849b01110346009800f08c6110c2dd803512e203dc29384eb0e020fac05780030d990206009800f017a029c3508081016a1aa42af80d1094a1cac38086b70862151c4b8851508b10346009800f016a1a8405e8463094a092c1d789708103003c26b81f90096034439a8701086222842a386fd007e02040f140d18026003c35484c703f202f435085c908c6155c25284410bc21adc2d082e30625033e3dc8972817b231419789e4816b27ec19788de810f118c04385110eb102be03c8601073a03c408a40ad8d5a27b2053c013001e2344009832f13d90266413832f109d02562cd89dc806b0bd406a8034802f19d433b86b30d2e005a043c8e90a22237a017c2691031005e2ae843f0841004e00b8001002602cc00b831f010d004e00b80870026135c053847d063e00bc0ee809900f2025437c845b01ee03543754095866e0252017c087002e029c18f802f066e120c39d40a7814e005c043831f066e0cfc38d40a7802e021c19b8013063e1c9c00b8087066e0c7c01780a700aa197c352868b06c21cdc0f280af0e820b442188547015a164a057c89f015d029e19b8744810f005c0008086814b0cdc45b4087810e0cdc4524087810e023619b833f0f65021e04b833700aa005c38188cf0c7e0792030c337116100d60fc8316802f005c00780a5002e003c57a833d067e1f7a017c6f908b603dc17a8107062e07e4042401d8b9e1cd200bc891003a)) (q (ReplayFast.packedGroup 5 0x36440068017000a15343b685b90186000e2a684cb024a16e42ee82a50005005e00280190a9a16e4005876d1b220ec432885dd002e15a405440198016001c6c8800c802736440058012802f233403480c500a100562d28025017205240174013811a00d2006c0590061002e00586e9002d002e00680050026005404e8019002e072c005802b112100660028013002a02740068473127e00140098015013a00342398701001a004c2398005002e106400a809d00361a842ae81cb1462056c4b886a9054e091428d85810d36249200ac015001a004c23987348027001400e80130396002c00c80830c6a02aa00cc01d000a004c00c80aa803b0014009801d1b2202b200ec1cb066a153434f81f103ea2b6412d40198a9a072c34f81f503e20cd42b1825a802700540038012801b00140068549058e00640e58504803300640038747001a19440024019801a1ba400c800d1b220014003875b058e36440038e1d0f19006600c800d000a25b4267867f0a920b1c0e58283008a1334012823b0da6206c06e8a5e8033364400c400d800a005c6c8801d001a1c0200ec0171b22001420c81cb001a25c400d893f0a3600740668a310d420a9c2ae802108fe12542b48d29075e02dc05e4021873601fa00ec0171b220014006801d11221e0a00ec00503960e6c582401b8f9a02d2006c54d0019005e00380151b221d6a00ac28b000900362dc81cb066a1a7c55685dc800b001400685cf0e0200140068891000a001c0068747002e0e6c00a806e802f003400e8004801b008418f80050122008418f8017000a02cc2a5839b065a103c00687d91cf1005e0028021063e001c19b873c800b005c0028d910761005e010831f002d000e41a8002802f00146c8802d002e006c02f854b097a0e6c1968033104a103a019c36b0076103a00dc021003602042d1402f85ea031a00dc0051b22006c016c805066622fa00dc36f0042005c00d8911031e10c41cd809b1b56003200dc021002e36440028725031e014c035804b00ea14d41b68d55019a2334065807a802f001400380310042001c24487ff066622e2002c021002e3644002801b0e020254015c4871679006e0028d91012a005c37480210912005c015801b099601bc45a402b800a008424480170b72006c0fc80370996059403786fd107e06dc0e880650d821ad417180e7019e0bf423180990d52190c12380331a6e273a00dc0210912001405e89710d42118c04c80b50c62157428d801b103200bc34c835103d6033c27f82f103ce00e200dc0050042122405a897108c61a8405e851b091227fc2528040802f001400b8007140a275200bc007000a) (ReplayFast.packedGroup 4 0x60c841958d91000a001c0008008800f003c468800f010e0012001c0070006002c6c889468017000c19b8011001e21fa004c00300fa2214001807d0011001e0038d9100160c8419583290e86003c392400b80061d4c19b833f0e66003c38e40079b220c7c002c005001e001a004c7d106421ef2003c003005100163b3800380120014003800316161dd2001c003001e0ba4002826300da001c0008d9100160b6400a4009800e000c007800b000a0ba42ec82a10002098c03686e905b215a40338073015200241b18062801317643c7804f0aba37c2002c003000e00140248262800b002400280070eea2c2c004800700060ba4002877512fa0c9c06940058006004c002800f000e002c16c8e551b22003400ac05d00e60154011400d8012001c11a8002800f000c0078007000a3644006400b83aa098a004c00b00060ba40078d950012071413140139b2a000a005c00b000500363f08811067227ca005c2e9001e007c6ca80ed004e098a002c0010007004c0058005000e005c00c8473001a0ec42dc854d0bda000c70e818d118213dc1f84003800e002c009801908e60034002854d002e17b40eb83b10ca229642dc84cb000603ec00a8af701922d2200cc0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27601 : (runProg 6 (evenMask 217) (s27601,get4 s27601 0) p27601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h64 h69 h76 h94 h95 h100 h103 h109 h116 h117 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s27601 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5153 u42 42) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R Z5649 u117 117) u127 127),Z966,Z966⟩,⟨Z1962,(R Z6739 u95 95),Z1962,Z1962⟩,Z3373⟩,⟨⟨Z291,(R Z5323 u117 117),Z291,Z291⟩,⟨(R Z1127 u94 94),(R (R Z5788 u42 42) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2251 12),Z7199,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3786⟩,⟨⟨Z493,(R Z5432 u38 38),Z493,Z493⟩,⟨(R (R Z1336 u92 92) u94 94),Z6104,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2651,(R Z7781 u95 95),Z2651,Z2651⟩,(R Z4582 u42 42)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5529 u100 100),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1694 65),Z6420,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z5018 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5192 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R (R (R Z5692 u48 48) u100 100) u127 127),Z983,Z983⟩,⟨(R u7 Z1995 7),Z6785,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3469⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z5351 u127 127),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u71 Z1167 71),(R Z5858 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u45 Z2310 45),(R Z7270 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3854⟩,⟨⟨(R u12 Z555 12),(R (R Z5457 u38 38) u48 48),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6188,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2675,(R Z7821 u116 116),Z2675,Z2675⟩,(R (R Z4910 u14 14) u38 38)⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z6488 u116 116),Z1758,Z1758⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5061 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5233,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5710 u38 38) u42 42) u48 48),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6837 u116 116),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3564⟩,⟨⟨(R u71 Z365 71),(R Z5383 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,Z5964,Z1217,Z1217⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7499 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z4130⟩,⟨⟨Z631,(R Z5488 u48 48),Z631,Z631⟩,⟨Z1461,(R Z6260 u95 95),Z1461,Z1461⟩,(R (R Z2743 u54 54) u61 61),(R Z4949 u14 14)⟩,⟨⟨Z895,(R (R Z5594 u100 100) u117 117),Z895,Z895⟩,⟨(R Z1817 u103 103),(R Z6592 u95 95),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z3020 57),Z5088⟩⟩,⟨⟨⟨Z164,(R Z5275 u42 42),Z164,Z164⟩,⟨Z1079,(R (R Z5769 u42 42) u48 48),Z1079,Z1079⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,Z3668⟩,⟨⟨(R u65 Z428 65),(R Z5411 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1234,Z6032,Z1234,Z1234⟩,⟨Z2592,(R (R Z7658 u95 95) u116 116),Z2592,Z2592⟩,(R Z4354 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5507 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z6328,Z1606,Z1606⟩,Z2837,(R Z4976 u14 14)⟩,⟨⟨Z914,Z5620,Z914,Z914⟩,⟨Z1834,Z6660,Z1834,Z1834⟩,(R (R Z3232 u61 61) u64 64),Z5121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5174 u48 48) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5653 u38 38) u42 42) u100 100),Z970,Z970⟩,⟨(R Z1971 u110 110),Z6749,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3382⟩,⟨⟨(R Z296 u69 69),(R Z5336 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),(R Z5810 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2271,Z7221,Z2271,Z2271⟩,Z3801⟩,⟨⟨Z538,Z5437,Z538,Z538⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7791 u95 95),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4674⟩,⟨⟨Z798,(R Z5537 u38 38),Z798,Z798⟩,⟨(R u65 Z1701 65),Z6436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2908,(R (R Z5040 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z987 28),(R Z5696 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6792,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3501⟩,⟨⟨(R u7 Z337 7),(R Z5358 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5863 u117 117),Z1193,Z1193⟩,⟨(R Z2426 u48 48),(R Z7390 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3861⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5463 u38 38) u127 127),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6208,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2679,Z7829,Z2679,Z2679⟩,(R Z4922 u14 14)⟩,⟨⟨(R u65 Z847 65),Z5579,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z6508,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2958 121),Z5073⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5241,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R (R Z5732 u38 38) u48 48),Z1034,Z1034⟩,⟨(R u121 Z2123 121),(R Z6855 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3594⟩,⟨⟨(R u71 Z369 71),(R Z5397 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5980,Z1222,Z1222⟩,⟨(R u57 Z2518 57),(R Z7576 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4201⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5493 u48 48) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6276,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u126 Z2813 126),(R Z4953 u14 14)⟩,⟨⟨Z902,(R (R Z5601 u38 38) u48 48),Z902,Z902⟩,⟨Z1822,Z6608,Z1822,Z1822⟩,(R u57 Z3030 57),(R Z5095 u48 48)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5299 u117 117),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5776 u42 42),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2217,Z6920,Z2217,Z2217⟩,Z3716⟩,⟨⟨Z472,Z5415,Z472,Z472⟩,⟨(R u121 Z1265 121),Z6048,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2608 u116 116),Z7672,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5511 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1623 28),(R Z6344 u116 116),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z4984 u14 14) u48 48)⟩,⟨⟨Z938,(R Z5632 u48 48),Z938,Z938⟩,⟨Z1838,Z6676,Z1838,Z1838⟩,Z3319,(R Z5132 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5181,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R (R (R Z5668 u42 42) u100 100) u117 117),Z974,Z974⟩,⟨(R Z1976 u110 110),Z6757,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3388⟩,⟨⟨(R u7 Z315 7),(R Z5342 u42 42),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5845 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7247,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3823⟩,⟨⟨(R Z544 u76 76),Z5441,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1358,Z6144,Z1358,Z1358⟩,⟨Z2667,Z7798,Z2667,Z2667⟩,Z4702⟩,⟨⟨(R Z805 u76 76),(R Z5549 u42 42),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1712,Z6452,Z1712,Z1712⟩,(R (R Z2926 u116 116) u128 128),(R Z5049 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R Z5700 u100 100),Z997,Z997⟩,⟨Z2070,Z6807,Z2070,Z2070⟩,Z3521⟩,⟨⟨(R u7 Z341 7),(R (R Z5366 u38 38) u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1200,(R Z5867 u127 127),Z1200,Z1200⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7437,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3875⟩,⟨⟨(R u12 Z564 12),(R (R Z5469 u42 42) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 Z1407 28),Z6224,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2683,(R Z7849 u116 116),Z2683,Z2683⟩,(R Z4935 u14 14)⟩,⟨⟨(R u65 Z854 65),(R (R Z5583 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6524,Z1787,Z1787⟩,(R u121 Z2962 121),Z5079⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5246 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1049,Z1049⟩,⟨Z2171,(R Z6861 u116 116),Z2171,Z2171⟩,Z3620⟩,⟨⟨(R u1 Z392 1),(R Z5401 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1226,Z6000,Z1226,Z1226⟩,⟨(R u121 Z2547 121),(R Z7601 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4310 u127 127)⟩,⟨⟨Z683,(R Z5498 u127 127),Z683,Z683⟩,⟨Z1557,Z6292,Z1557,Z1557⟩,(R Z2821 u117 117),(R Z4963 u14 14)⟩,⟨⟨Z906,(R Z5608 u42 42),Z906,Z906⟩,⟨Z1826,Z6628,Z1826,Z1826⟩,(R u28 Z3091 28),Z5100⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5305,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5780 u42 42),Z1108,Z1108⟩,⟨Z2230,(R Z7044 u95 95),Z2230,Z2230⟩,Z3756⟩,⟨⟨Z484,(R Z5421 u42 42),Z484,Z484⟩,⟨(R u121 Z1274 121),(R Z6068 u95 95),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2613,(R Z7701 u95 95),Z2613,Z2613⟩,Z4402⟩,⟨⟨(R u71 Z733 71),Z5518,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6360,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R (R Z2876 u103 103) u127 127),(R (R Z4990 u14 14) u127 127)⟩,⟨⟨Z945,(R Z5639 u117 117),Z945,Z945⟩,⟨(R Z1894 u38 38),Z6692,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3326,(R Z5136 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5188 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z978 28),(R (R Z5673 u48 48) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),(R Z6762 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3428⟩,⟨⟨(R u71 Z321 71),Z5347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5852 u48 48) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7263 u95 95) u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3828⟩,⟨⟨(R u12 Z551 12),(R Z5448 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z6172,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2671,Z7808,Z2671,Z2671⟩,Z4722⟩,⟨⟨(R Z810 u76 76),(R Z5566 u48 48),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,Z6472,Z1746,Z1746⟩,(R u57 Z2939 57),(R Z5054 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5222,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6816 u116 116),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3531⟩,⟨⟨(R u71 Z361 71),(R Z5376 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1209,(R (R Z5871 u117 117) u127 127),Z1209,Z1209⟩,⟨Z2498,Z7473,Z2498,Z2498⟩,Z3883⟩,⟨⟨(R u45 Z615 45),Z5475,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6240,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2692,(R (R Z4942 u14 14) u42 42)⟩,⟨⟨Z882,(R (R Z5588 u42 42) u100 100),Z882,Z882⟩,⟨Z1805,(R Z6576 u95 95),Z1805,Z1805⟩,(R u126 (R u121 Z2996 121) 126),(R Z5084 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5261 u38 38) u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5757 u42 42) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2186,(R Z6872 u116 116),Z2186,Z2186⟩,Z3644⟩,⟨⟨(R u65 Z421 65),Z5406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1230,Z6016,Z1230,Z1230⟩,⟨(R (R Z2581 u54 54) u58 58),Z7626,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4334⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5503 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1574,Z6308,Z1574,Z1574⟩,Z2828,(R (R Z4967 u14 14) u100 100)⟩,⟨⟨Z910,(R (R Z5613 u42 42) u117 117),Z910,Z910⟩,⟨Z1830,Z6644,Z1830,Z1830⟩,(R u126 (R u121 Z3157 121) 126),(R Z5111 u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5312 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1121,(R (R Z5784 u42 42) u117 117),Z1121,Z1121⟩,⟨(R Z2239 u123 123),(R (R Z7143 u95 95) u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3778⟩,⟨⟨(R Z488 u76 76),Z5428,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),Z6084,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2632,(R (R Z7774 u95 95) u116 116),Z2632,Z2632⟩,(R Z4467 u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5522 u42 42) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6400,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2885,(R (R (R Z5002 u14 14) u38 38) u42 42)⟩,⟨⟨Z952,Z5644,Z952,Z952⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6708,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,Z3352,(R (R Z5144 u38 38) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5154 u42 42),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,Z5650,Z967,Z967⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,Z3375⟩,⟨⟨Z293,Z5324,Z293,Z293⟩,⟨(R Z1128 u94 94),(R Z5800 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2252 12),(R Z7200 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3787⟩,⟨⟨(R u12 Z503 12),(R Z5433 u42 42),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6108,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2655,(R (R Z7785 u95 95) u116 116),Z2655,Z2655⟩,Z4603⟩,⟨⟨Z787,(R Z5530 u100 100),Z787,Z787⟩,⟨(R u65 Z1695 65),Z6424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z5019 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5195,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R Z5693 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3472⟩,⟨⟨Z334,(R (R Z5353 u42 42) u100 100),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R Z7285 u116 116),Z2401,Z2401⟩,Z3858⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5458 u38 38),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1398 28),Z6192,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2676,Z7823,Z2676,Z2676⟩,(R (R Z4914 u14 14) u48 48)⟩,⟨⟨(R u65 Z840 65),(R Z5576 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z6492,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2950 121),(R Z5069 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5234 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5713 u38 38) u42 42) u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),Z6838,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3568⟩,⟨⟨(R u71 Z366 71),(R Z5386 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1219,Z5968,Z1219,Z1219⟩,⟨Z2507,(R Z7562 u116 116),Z2507,Z2507⟩,(R Z4174 u117 117)⟩,⟨⟨(R Z646 u69 69),(R (R Z5490 u48 48) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6264,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),(R Z4950 u14 14)⟩,⟨⟨Z897,(R Z5595 u100 100),Z897,Z897⟩,⟨Z1819,(R (R Z6596 u95 95) u116 116),Z1819,Z1819⟩,(R u57 Z3021 57),Z5089⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5276 u42 42) u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,(R (R Z5771 u42 42) u48 48),Z1082,Z1082⟩,⟨Z2207,(R Z6879 u116 116),Z2207,Z2207⟩,Z3689⟩,⟨⟨(R u65 Z430 65),(R Z5412 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z6036,Z1235,Z1235⟩,⟨Z2596,(R Z7659 u95 95),Z2596,Z2596⟩,Z4358⟩,⟨⟨(R u7 Z713 7),(R Z5508 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1611 28),Z6332,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2839,(R Z4977 u14 14)⟩,⟨⟨Z915,(R Z5621 u117 117),Z915,Z915⟩,⟨Z1835,Z6664,Z1835,Z1835⟩,(R (R Z3233 u61 61) u64 64),(R Z5123 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5176 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5661 u38 38) u100 100),Z971,Z971⟩,⟨(R Z1972 u110 110),Z6751,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3384⟩,⟨⟨(R Z298 u69 69),Z5338,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5839 u48 48) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2274,Z7223,Z2274,Z2274⟩,Z3803⟩,⟨⟨(R Z540 u76 76),Z5438,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1346 28),Z6124,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7792 u95 95) u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4682⟩,⟨⟨Z799,(R (R Z5538 u38 38) u117 117),Z799,Z799⟩,⟨(R u65 Z1703 65),Z6440,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2914,(R (R (R Z5041 u14 14) u48 48) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5209,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z988 28),(R (R Z5697 u100 100) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2053 u38 38),Z6793,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3503⟩,⟨⟨(R u7 Z338 7),(R (R Z5359 u100 100) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,(R Z5864 u117 117),Z1195,Z1195⟩,⟨Z2434,(R Z7393 u116 116),Z2434,Z2434⟩,Z3862⟩,⟨⟨(R u12 Z561 12),(R Z5464 u42 42),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6212,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2680,(R Z7832 u116 116),Z2680,Z2680⟩,(R Z4923 u14 14)⟩,⟨⟨(R u65 Z849 65),(R Z5580 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z6512,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2959 121),Z5075⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5733 u38 38) u48 48),Z1038,Z1038⟩,⟨(R u121 Z2125 121),Z6856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3609⟩,⟨⟨(R u71 Z370 71),(R Z5398 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5984,Z1223,Z1223⟩,⟨(R u121 Z2535 121),(R Z7586 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4254⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5494,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6280,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u126 Z2815 126),(R (R Z4954 u14 14) u100 100)⟩,⟨⟨Z903,(R (R Z5604 u38 38) u117 117),Z903,Z903⟩,⟨Z1823,Z6612,Z1823,Z1823⟩,(R u57 Z3031 57),Z5096⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5301,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1103,(R Z5777 u42 42),Z1103,Z1103⟩,⟨Z2220,Z7030,Z2220,Z2220⟩,Z3719⟩,⟨⟨Z473,(R Z5417 u127 127),Z473,Z473⟩,⟨(R u121 Z1268 121),Z6052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2610 u116 116),(R Z7680 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4369⟩,⟨⟨(R u7 Z722 7),Z5515,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6348,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R (R Z2873 u117 117) u127 127),(R Z4985 u14 14)⟩,⟨⟨Z940,(R (R Z5634 u48 48) u117 117),Z940,Z940⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,Z3321,(R Z5133 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R (R Z5669 u42 42) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3390⟩,⟨⟨(R u7 Z317 7),Z5343,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5848 u48 48) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2291 u76 76),(R Z7258 u95 95),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3824⟩,⟨⟨(R u12 Z547 12),(R Z5442 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z6148,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2668,Z7799,Z2668,Z2668⟩,(R Z4706 u127 127)⟩,⟨⟨(R Z806 u76 76),(R (R Z5550 u42 42) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6460 u95 95),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2928 u128 128),(R (R Z5050 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5218 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R (R Z5701 u100 100) u127 127),Z999,Z999⟩,⟨Z2071,Z6811,Z2071,Z2071⟩,Z3524⟩,⟨⟨(R u7 Z342 7),(R (R Z5369 u38 38) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R Z5868 u127 127),Z1203,Z1203⟩,⟨Z2485,Z7440,Z2485,Z2485⟩,Z3880⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5470 u42 42),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z6228 u116 116),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2684,(R Z7851 u116 116),Z2684,Z2684⟩,(R Z4937 u14 14)⟩,⟨⟨(R u65 Z856 65),Z5584,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z6528 u116 116),Z1788,Z1788⟩,(R u121 Z2963 121),(R Z5081 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5248 u42 42) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5745 u38 38),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,Z3632⟩,⟨⟨(R u1 Z398 1),(R (R Z5402 u48 48) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1227,Z6004,Z1227,Z1227⟩,⟨(R u121 Z2548 121),(R Z7604 u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4313⟩,⟨⟨Z689,(R Z5499 u117 117),Z689,Z689⟩,⟨Z1560,Z6296,Z1560,Z1560⟩,Z2825,(R Z4964 u14 14)⟩,⟨⟨Z907,(R (R Z5610 u42 42) u48 48),Z907,Z907⟩,⟨Z1827,Z6632,Z1827,Z1827⟩,(R (R Z3092 u58 58) u64 64),(R Z5101 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5307 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5781 u42 42),Z1114,Z1114⟩,⟨Z2233,Z7046,Z2233,Z2233⟩,Z3763⟩,⟨⟨Z485,Z5425,Z485,Z485⟩,⟨(R u121 Z1276 121),Z6072,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2619,(R Z7732 u116 116),Z2619,Z2619⟩,(R Z4406 u117 117)⟩,⟨⟨(R u71 Z736 71),Z5519,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z6368 u95 95),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z4991 u14 14) u38 38) u100 100)⟩,⟨⟨Z947,Z5641,Z947,Z947⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6696 u116 116),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,Z3328,(R (R Z5137 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5189 u117 117) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z979 28),(R Z5677 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1990 7),Z6763,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R Z5348 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5854,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 (R u45 Z2297 45) 46),(R Z7264 u95 95),(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,Z3829⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5449 u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6176,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2672,(R Z7810 u116 116),Z2672,Z2672⟩,(R Z4905 u14 14)⟩,⟨⟨Z811,(R (R Z5568 u48 48) u117 117),Z811,Z811⟩,⟨Z1755,Z6476,Z1755,Z1755⟩,(R u57 Z2941 57),(R (R Z5055 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5223 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5705 u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6817,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3534⟩,⟨⟨(R u71 Z362 71),(R (R Z5378 u42 42) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5872 u127 127),Z1210,Z1210⟩,⟨(R (R Z2501 u110 110) u128 128),Z7483,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3884⟩,⟨⟨(R u45 Z618 45),Z5476,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u28 Z1412 28),Z6244,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2735,(R Z4943 u14 14)⟩,⟨⟨Z891,(R (R Z5591 u48 48) u100 100),Z891,Z891⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6580 u95 95),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u126 (R u121 Z2997 121) 126),Z5085⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5267 u38 38) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5758 u42 42),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2187 u110 110),Z6874,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3645⟩,⟨⟨(R u65 Z422 65),(R Z5408 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,Z6020,Z1231,Z1231⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7628 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4342 u48 48)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5504 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1577,(R Z6316 u95 95),Z1577,Z1577⟩,Z2829,(R (R Z4968 u14 14) u38 38)⟩,⟨⟨Z911,(R Z5614 u42 42),Z911,Z911⟩,⟨Z1831,(R Z6648 u116 116),Z1831,Z1831⟩,(R u126 Z3197 126),Z5112⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5314,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1123 u94 94),(R (R (R Z5785 u42 42) u117 117) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2241 u123 123),(R Z7193 u95 95),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3780⟩,⟨⟨(R Z489 u76 76),Z5429,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1302 28),Z6088,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2634,(R Z7777 u95 95),Z2634,Z2634⟩,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5523 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6404,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2888,(R (R Z5010 u14 14) u38 38)⟩,⟨⟨Z958,Z5645,Z958,Z958⟩,⟨Z1951,(R Z6712 u116 116),Z1951,Z1951⟩,Z3353,(R Z5146 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5155 u42 42),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R Z5651 u127 127),Z968,Z968⟩,⟨Z1966,Z6744,Z1966,Z1966⟩,Z3378⟩,⟨⟨(R Z294 u69 69),Z5325,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,(R Z5807 u117 117),Z1129,Z1129⟩,⟨(R u12 Z2262 12),Z7215,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3789⟩,⟨⟨Z519,Z5434,Z519,Z519⟩,⟨(R Z1339 u94 94),Z6112,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2658,(R Z7787 u95 95),Z2658,Z2658⟩,Z4614⟩,⟨⟨Z788,(R (R Z5531 u100 100) u127 127),Z788,Z788⟩,⟨(R u65 Z1698 65),Z6428,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2904 u54 54) u64 64),(R Z5027 u14 14)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5204 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z985 28),(R (R Z5694 u100 100) u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3498⟩,⟨⟨(R u7 Z335 7),(R (R Z5356 u48 48) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5860,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u45 Z2413 45),(R Z7288 u116 116),(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3859⟩,⟨⟨(R u12 Z557 12),(R Z5459 u38 38),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z6200 u95 95),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2677,(R Z7825 u116 116),Z2677,Z2677⟩,(R Z4919 u14 14)⟩,⟨⟨(R u65 Z843 65),(R Z5577 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z6500 u95 95),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2952 121),Z5070⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5236 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5715 u38 38) u42 42),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z6852 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3589⟩,⟨⟨(R u71 Z367 71),Z5388,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1220,Z5972,Z1220,Z1220⟩,⟨(R u57 Z2509 57),(R Z7566 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4182⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5491 u48 48),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6268,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2809 126),(R (R Z4951 u14 14) u127 127)⟩,⟨⟨Z899,(R Z5596 u100 100),Z899,Z899⟩,⟨Z1820,(R Z6600 u95 95),Z1820,Z1820⟩,(R u57 Z3022 57),(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5292 u48 48),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,(R (R Z5772 u42 42) u48 48),Z1088,Z1088⟩,⟨Z2210,(R Z6881 u116 116),Z2210,Z2210⟩,Z3691⟩,⟨⟨Z436,(R Z5413 u117 117),Z436,Z436⟩,⟨(R u57 Z1242 57),Z6040,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2605,(R Z7665 u116 116),Z2605,Z2605⟩,Z4362⟩,⟨⟨(R u7 Z716 7),(R Z5509 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1612 28),Z6336,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2850,(R (R Z4978 u14 14) u127 127)⟩,⟨⟨Z916,Z5623,Z916,Z916⟩,⟨Z1836,(R Z6668 u116 116),Z1836,Z1836⟩,(R (R Z3234 u61 61) u64 64),Z5125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5178,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R (R Z5663 u42 42) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1974 u110 110),(R Z6755 u95 95),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3385⟩,⟨⟨(R u7 Z304 7),(R Z5340 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5841 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R Z7225 u116 116),Z2280,Z2280⟩,Z3805⟩,⟨⟨(R Z541 u76 76),(R Z5439 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1347 28),Z6128,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7793 u95 95),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4686⟩,⟨⟨Z800,(R (R Z5541 u38 38) u127 127),Z800,Z800⟩,⟨(R u65 Z1704 65),(R Z6444 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2920,(R Z5045 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5212 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R (R Z5698 u100 100) u117 117),Z989,Z989⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6804 u116 116),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3505⟩,⟨⟨(R u7 Z339 7),(R Z5360 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5865 u117 117) u127 127),Z1197,Z1197⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z7397 u116 116),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3866⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5466 u42 42) u48 48),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1405 28),Z6216,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2681,(R Z7844 u116 116),Z2681,Z2681⟩,(R (R Z4933 u14 14) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5581 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6516,Z1765,Z1765⟩,(R u121 Z2960 121),(R Z5076 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R (R Z5734 u38 38) u48 48) u117 117),Z1044,Z1044⟩,⟨(R Z2131 u109 109),Z6858,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3610⟩,⟨⟨Z387,(R (R Z5399 u48 48) u117 117),Z387,Z387⟩,⟨Z1224,Z5988,Z1224,Z1224⟩,⟨(R u121 Z2541 121),(R Z7598 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4298 u117 117)⟩,⟨⟨Z679,(R Z5495 u117 117),Z679,Z679⟩,⟨(R (R Z1497 u94 94) u95 95),Z6284,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u126 Z2816 126),(R (R Z4955 u14 14) u38 38)⟩,⟨⟨Z904,(R Z5605 u38 38),Z904,Z904⟩,⟨Z1824,Z6616,Z1824,Z1824⟩,(R u57 Z3032 57),(R Z5098 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5303 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5778 u42 42) u127 127),Z1105,Z1105⟩,⟨Z2222,(R Z7036 u116 116),Z2222,Z2222⟩,Z3722⟩,⟨⟨Z476,Z5418,Z476,Z476⟩,⟨(R u121 Z1270 121),Z6056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2611,(R Z7683 u116 116),Z2611,Z2611⟩,Z4371⟩,⟨⟨(R u7 Z723 7),Z5516,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6352,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,(R (R Z2874 u103 103) u117 117),(R (R Z4987 u14 14) u117 117)⟩,⟨⟨Z942,(R Z5636 u48 48),Z942,Z942⟩,⟨(R u45 Z1885 45),(R Z6684 u116 116),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z3322,(R (R Z5134 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5185,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R Z5670 u42 42) u100 100),Z976,Z976⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3425⟩,⟨⟨(R u71 Z319 71),(R Z5345 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7259 u95 95),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3826⟩,⟨⟨(R u12 Z548 12),(R (R Z5444 u42 42) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z6160,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2669,(R Z7801 u116 116),Z2669,Z2669⟩,(R Z4707 u127 127)⟩,⟨⟨(R Z807 u76 76),Z5557,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1743,Z6464,Z1743,Z1743⟩,(R (R Z2929 u116 116) u128 128),(R (R Z5051 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,(R (R Z5702 u100 100) u117 117),Z1002,Z1002⟩,⟨Z2072,Z6812,Z2072,Z2072⟩,Z3527⟩,⟨⟨(R u7 Z343 7),(R Z5371 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,(R Z5869 u117 117),Z1205,Z1205⟩,⟨Z2487,(R Z7457 u95 95),Z2487,Z2487⟩,Z3881⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5471 u42 42),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1409 28),Z6232,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2685,(R Z7852 u116 116),Z2685,Z2685⟩,(R Z4939 u14 14)⟩,⟨⟨Z859,(R Z5585 u127 127),Z859,Z859⟩,⟨Z1790,Z6532,Z1790,Z1790⟩,(R (R u121 Z2964 121) u123 123),Z5082⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5251 u48 48) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5746 u38 38) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2183 u110 110),Z6865,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3633⟩,⟨⟨(R u65 Z415 65),(R Z5404 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z6008,Z1228,Z1228⟩,⟨(R Z2556 u117 117),(R Z7621 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4318⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5500,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1566,Z6300,Z1566,Z1566⟩,Z2826,(R (R Z4965 u14 14) u127 127)⟩,⟨⟨Z908,(R Z5611 u42 42),Z908,Z908⟩,⟨Z1828,Z6636,Z1828,Z1828⟩,(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),Z5102⟩⟩,⟨⟨⟨Z247,(R (R Z5309 u117 117) u127 127),Z247,Z247⟩,⟨Z1115,(R (R Z5782 u42 42) u127 127),Z1115,Z1115⟩,⟨(R Z2236 u123 123),Z7048,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3775⟩,⟨⟨Z486,Z5426,Z486,Z486⟩,⟨(R u121 Z1277 121),Z6076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2620,(R Z7769 u95 95),Z2620,Z2620⟩,(R Z4453 u117 117)⟩,⟨⟨(R u71 Z740 71),(R Z5520 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6380,Z1659,Z1659⟩,Z2878,(R (R (R Z4998 u14 14) u100 100) u117 117)⟩,⟨⟨Z948,(R Z5642 u127 127),Z948,Z948⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6700,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,Z3335,(R (R Z5138 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5190,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5690 u48 48) u100 100),Z980,Z980⟩,⟨(R u7 Z1992 7),Z6782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445⟩,⟨⟨(R u71 Z328 71),Z5349,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5855,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 (R u45 Z2299 45) 46),Z7265,(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,Z3830⟩,⟨⟨(R u12 Z553 12),(R Z5452 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1395 28),Z6180,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2673,(R Z7813 u116 116),Z2673,Z2673⟩,(R Z4906 u14 14)⟩,⟨⟨(R u1 Z814 1),(R Z5570 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6480,Z1756,Z1756⟩,(R u57 Z2946 57),(R (R Z5056 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5224 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1019 u116 116),(R (R Z5706 u100 100) u127 127),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6825,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5379 u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1213,Z5956,Z1213,Z1213⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7484 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3885⟩,⟨⟨(R Z620 u14 14),(R Z5477 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6248,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R (R Z2740 u54 54) u61 61),(R Z4946 u14 14)⟩,⟨⟨Z892,(R Z5592 u100 100),Z892,Z892⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6584 u95 95),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u126 (R u121 Z2998 121) 126),Z5086⟩⟩,⟨⟨⟨Z141,(R Z5268 u42 42),Z141,Z141⟩,⟨Z1076,(R Z5759 u42 42),Z1076,Z1076⟩,⟨(R Z2188 u110 110),(R Z6876 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3649⟩,⟨⟨(R u65 Z424 65),Z5409,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z6024 u116 116),Z1232,Z1232⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7632 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4346⟩,⟨⟨Z705,(R (R Z5505 u117 117) u127 127),Z705,Z705⟩,⟨Z1578,Z6320,Z1578,Z1578⟩,Z2830,(R (R Z4972 u14 14) u48 48)⟩,⟨⟨Z912,(R Z5615 u42 42),Z912,Z912⟩,⟨Z1832,Z6652,Z1832,Z1832⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5115 u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5316 u38 38),Z288,Z288⟩,⟨(R Z1124 u94 94),(R Z5786 u42 42),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,Z7194,Z2242,Z2242⟩,Z3783⟩,⟨⟨(R Z490 u76 76),(R Z5430 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6092,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2635,(R Z7778 u95 95),Z2635,Z2635⟩,(R Z4506 u100 100)⟩,⟨⟨(R Z754 u95 95),(R Z5527 u100 100),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1689 65),Z6408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2897,(R (R (R Z5014 u14 14) u42 42) u48 48)⟩,⟨⟨Z961,(R Z5647 u117 117),Z961,Z961⟩,⟨Z1954,Z6731,Z1954,Z1954⟩,Z3359,(R (R Z5150 u42 42) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5163,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z5652 u127 127),Z969,Z969⟩,⟨Z1969,(R Z6746 u116 116),Z1969,Z1969⟩,Z3380⟩,⟨⟨(R Z295 u69 69),Z5327,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),Z5809,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,Z7220,Z2269,Z2269⟩,Z3800⟩,⟨⟨Z535,(R Z5436 u48 48),Z535,Z535⟩,⟨(R (R Z1340 u92 92) u94 94),Z6116,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7789 u95 95) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R Z4666 u48 48)⟩,⟨⟨Z794,(R (R Z5535 u38 38) u48 48),Z794,Z794⟩,⟨(R u65 Z1700 65),Z6432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2907,(R (R (R Z5038 u14 14) u48 48) u117 117)⟩⟩,⟨⟨⟨Z35,Z5206,Z35,Z35⟩,⟨Z986,(R Z5695 u100 100),Z986,Z986⟩,⟨Z2030,(R Z6791 u116 116),Z2030,Z2030⟩,Z3500⟩,⟨⟨(R u7 Z336 7),(R Z5357 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5862 u127 127),Z1182,Z1182⟩,⟨(R u45 Z2415 45),(R Z7292 u116 116),(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3860⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5460 u38 38) u117 117),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1401 28),Z6204,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2678,(R Z7828 u116 116),Z2678,Z2678⟩,(R Z4921 u14 14)⟩,⟨⟨(R u65 Z845 65),Z5578,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),Z6504,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2953 121),Z5071⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5237 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R (R Z6854 u95 95) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3591⟩,⟨⟨(R u71 Z368 71),(R Z5389 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,Z5976,Z1221,Z1221⟩,⟨(R u57 Z2512 57),(R Z7569 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4197⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5492 u48 48),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6272,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2812 126),(R Z4952 u14 14)⟩,⟨⟨Z901,(R (R Z5598 u38 38) u42 42),Z901,Z901⟩,⟨Z1821,Z6604,Z1821,Z1821⟩,(R u57 Z3029 57),(R Z5091 u38 38)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5296 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5773 u42 42) u48 48) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2212,(R Z6883 u116 116),Z2212,Z2212⟩,Z3696⟩,⟨⟨Z440,(R (R Z5414 u117 117) u127 127),Z440,Z440⟩,⟨(R u57 Z1248 57),Z6044,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2607 u116 116),(R Z7671 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z5510 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z6340,Z1614,Z1614⟩,Z2858,(R (R Z4979 u14 14) u100 100)⟩,⟨⟨Z917,(R Z5624 u127 127),Z917,Z917⟩,⟨Z1837,Z6672,Z1837,Z1837⟩,Z3318,(R Z5126 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5180,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R (R (R Z5665 u42 42) u48 48) u100 100),Z973,Z973⟩,⟨(R Z1975 u110 110),Z6756,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3386⟩,⟨⟨(R u7 Z305 7),(R Z5341 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5842 u48 48) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2289 u100 100),Z7226,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3806⟩,⟨⟨(R Z543 u76 76),Z5440,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1349 28),(R Z6136 u95 95),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2665 u123 123),(R (R Z7796 u95 95) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4698⟩,⟨⟨Z804,(R Z5548 u42 42),Z804,Z804⟩,⟨Z1706,Z6448,Z1706,Z1706⟩,(R (R Z2925 u116 116) u128 128),(R (R Z5047 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5215 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z990 28),(R Z5699 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2055 u48 48),Z6806,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),(R Z5361 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,Z5866,Z1198,Z1198⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7436,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3868⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5467 u42 42),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6220,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2682,(R Z7848 u116 116),Z2682,Z2682⟩,(R Z4934 u14 14)⟩,⟨⟨(R u65 Z853 65),(R Z5582 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z6520,Z1773,Z1773⟩,(R u121 Z2961 121),(R Z5078 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5736 u38 38) u48 48),Z1046,Z1046⟩,⟨Z2166,Z6859,Z2166,Z2166⟩,Z3613⟩,⟨⟨(R u1 Z389 1),(R Z5400 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1225,(R Z5996 u95 95),Z1225,Z1225⟩,⟨(R u121 Z2542 121),(R Z7599 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4306⟩,⟨⟨Z680,Z5496,Z680,Z680⟩,⟨Z1554,(R Z6288 u116 116),Z1554,Z1554⟩,(R u126 Z2818 126),(R (R Z4962 u14 14) u117 117)⟩,⟨⟨Z905,(R Z5606 u38 38),Z905,Z905⟩,⟨Z1825,Z6620,Z1825,Z1825⟩,Z3071,Z5099⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5304,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R (R Z5779 u42 42) u117 117),Z1106,Z1106⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,Z3754⟩,⟨⟨Z483,(R Z5420 u38 38),Z483,Z483⟩,⟨(R u121 Z1271 121),Z6060,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2612 u116 116),(R Z7687 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4393 u48 48)⟩,⟨⟨(R u7 Z725 7),(R Z5517 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6356,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z4989 u14 14)⟩,⟨⟨Z943,Z5638,Z943,Z943⟩,⟨(R u45 Z1888 45),Z6688,(R u45 Z1888 45),(R u45 Z1888 45)⟩,Z3325,(R Z5135 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5187 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R (R (R Z5671 u42 42) u100 100) u127 127),Z977,Z977⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3427⟩,⟨⟨(R u71 Z320 71),Z5346,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5850 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7261 u95 95),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3827⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5447 u48 48) u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6168,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2670,(R Z7806 u116 116),Z2670,Z2670⟩,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R Z809 u76 76),(R Z5558 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,Z6468,Z1744,Z1744⟩,(R (R Z2930 u116 116) u128 128),(R (R Z5052 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5221 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z5703 u100 100) u117 117),Z1008,Z1008⟩,⟨Z2076,Z6815,Z2076,Z2076⟩,Z3528⟩,⟨⟨(R u7 Z344 7),(R (R Z5375 u42 42) u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1207,(R (R Z5870 u117 117) u127 127),Z1207,Z1207⟩,⟨Z2489,Z7467,Z2489,Z2489⟩,Z3882⟩,⟨⟨Z599,(R (R Z5472 u42 42) u127 127),Z599,Z599⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6236,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2686,(R (R Z4941 u14 14) u38 38)⟩,⟨⟨Z864,(R Z5586 u127 127),Z864,Z864⟩,⟨Z1791,(R Z6572 u95 95),Z1791,Z1791⟩,(R u126 (R u121 Z2992 121) 126),Z5083⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5255 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5754 u42 42) u48 48),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2185 u110 110),(R Z6867 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3642⟩,⟨⟨(R u65 Z418 65),Z5405,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1229,Z6012,Z1229,Z1229⟩,⟨Z2560,(R Z7625 u116 116),Z2560,Z2560⟩,Z4319⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5502 u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1569,Z6304,Z1569,Z1569⟩,Z2827,(R Z4966 u14 14)⟩,⟨⟨Z909,(R Z5612 u42 42),Z909,Z909⟩,⟨Z1829,Z6640,Z1829,Z1829⟩,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z5103 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5310,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1118,(R (R Z5783 u42 42) u117 117),Z1118,Z1118⟩,⟨(R Z2238 u123 123),Z7049,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3776⟩,⟨⟨(R Z487 u76 76),(R Z5427 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),Z6080,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2623,(R Z7771 u95 95),Z2623,Z2623⟩,Z4462⟩,⟨⟨(R u71 Z742 71),(R (R Z5521 u38 38) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2884,(R (R Z5000 u14 14) u100 100)⟩,⟨⟨Z950,(R Z5643 u117 117),Z950,Z950⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6704 u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z3351,(R (R Z5141 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5191 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z981 28),(R (R Z5691 u48 48) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),(R Z6784 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3447⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5857 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 (R u45 Z2304 45) 46),Z7267,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,Z3835⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5454 u38 38) u42 42),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1396 28),Z6184,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2674,(R Z7817 u116 116),Z2674,Z2674⟩,(R Z4908 u14 14)⟩,⟨⟨(R u1 Z817 1),(R (R Z5571 u48 48) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6484,Z1757,Z1757⟩,(R u57 Z2947 57),Z5060⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5231 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5707 u100 100) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6827 u116 116),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3546⟩,⟨⟨(R u71 Z364 71),(R Z5380 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1215,Z5960,Z1215,Z1215⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7488 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4062 u14 14)⟩,⟨⟨Z628,(R Z5480 u127 127),Z628,Z628⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6252,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4948 u14 14) u117 117)⟩,⟨⟨Z894,(R Z5593 u100 100),Z894,Z894⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6588 u95 95),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u57 Z3019 57),(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5274 u42 42),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1077,(R (R Z5768 u42 42) u48 48),Z1077,Z1077⟩,⟨Z2189,Z6877,Z2189,Z2189⟩,Z3651⟩,⟨⟨(R u65 Z427 65),Z5410,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1233,Z6028,Z1233,Z1233⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7656 u95 95),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4350⟩,⟨⟨(R u7 Z707 7),Z5506,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,Z6324,Z1579,Z1579⟩,Z2836,(R (R Z4975 u14 14) u117 117)⟩,⟨⟨Z913,(R (R Z5616 u42 42) u127 127),Z913,Z913⟩,⟨Z1833,Z6656,Z1833,Z1833⟩,Z3231,(R Z5117 u42 42)⟩⟩,⟨⟨⟨Z289,(R Z5320 u48 48),Z289,Z289⟩,⟨(R Z1126 u94 94),(R (R Z5787 u42 42) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2250,Z7198,Z2250,Z2250⟩,Z3784⟩,⟨⟨(R Z492 u76 76),(R Z5431 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,Z6100,Z1322,Z1322⟩,⟨Z2638,(R (R Z7780 u95 95) u116 116),Z2638,Z2638⟩,(R (R Z4562 u42 42) u48 48)⟩,⟨⟨Z758,(R (R Z5528 u100 100) u117 117),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z6416 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z5015 u14 14) u42 42)⟩,⟨⟨Z964,(R Z5648 u117 117),Z964,Z964⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,Z3372,(R Z5151 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27601 ok27601)
