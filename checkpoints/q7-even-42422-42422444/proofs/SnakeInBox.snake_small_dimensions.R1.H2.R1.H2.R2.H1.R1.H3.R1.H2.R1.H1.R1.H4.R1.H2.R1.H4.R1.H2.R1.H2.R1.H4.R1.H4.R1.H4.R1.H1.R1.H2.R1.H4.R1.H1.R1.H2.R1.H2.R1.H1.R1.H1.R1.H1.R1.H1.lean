import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102261695397899) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 837768490630168628) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 138000118644778) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 24740152582149) (lf 112160655638556) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062944631225090188) (lf 1026937269984591926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 1071941383104970764) (lf 119311307415701) (lf 119311307415701)) (lf 17249018081)) (node (node (lf 1220629) (lf 1035951070067343388) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 1117009263874359380) (lf 8120623157) (lf 8120623157)) (lf 12765561280206010400794) (lf 3309867)) (node (node (lf 50031738740763) (lf 136353669906516) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931077) (lf 1130514566540247052) (lf 13758931077) (lf 13758931077)) (lf 1108016365720846534) (lf 3309929))) (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 1008918478797242420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16040730831) (lf 1130512371275055172) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 385041) (lf 810733698457960476) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 126450951569462) (lf 12819226791) (lf 12819226791)) (lf 122609976631495) (lf 3449251)) (node (node (lf 117108257235077) (lf 15033794604) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 131948912394330) (lf 105015911276715) (lf 105015911276715)) (lf 6376087639) (lf 3244351)) (node (node (lf 15944730714125) (lf 15435907174) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 1130488178931875862) (lf 14430036163) (lf 14430036163)) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 9463472261) (lf 7822230218754297856024) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 8855401024664405458996) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 138002668781648) (lf 123709085573325) (lf 123709085573325)) (lf 974935)) (node (node (lf 927837191354318982) (lf 123155771736092) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030833297) (lf 1008922878454431820) (lf 132503030833297) (lf 132503030833297)) (lf 66526426882073) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 131953475846196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309039) (lf 1117024657037197418) (lf 4228309039) (lf 4228309039)) (lf 15101272273) (lf 3293515)) (node (node (lf 6375596055) (lf 94564040228908) (lf 6375596055) (lf 6375596055)) (node (lf 118761216065732) (lf 1130507970409906202) (lf 118761216065732) (lf 118761216065732)) (lf 16175177901) (lf 3539325))) (node (node (node (lf 1368199) (lf 837753100688637976) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 918836583665713206) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (lf 2056379)) (node (node (lf 1204243) (lf 8412634117704157593628) (lf 1204243) (lf 1204243)) (node (lf 4094074917) (lf 8855473095452583051340) (lf 4094074917) (lf 4094074917)) (lf 14564368537) (lf 3326235)) (node (node (lf 48929945329673) (lf 12483117114) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 1130507969201946632) (lf 13624713411) (lf 13624713411)) (lf 130307497435301) (lf 3342681)) (node (node (lf 1286297) (lf 9150539918246993887276) (lf 1286297) (lf 1286297)) (node (lf 13826097355) (lf 1130500274633703462) (lf 13826097355) (lf 13826097355)) (lf 1657386792527724592) (lf 12483354682)))) (node (node (node (node (lf 548871) (lf 131948912263179) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 123157382348852) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 1130514568956166192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267)) (node (node (lf 81000834017446539126980612) (lf 125354795368476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 123159664312374) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1071975467965939724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105569)) (node (node (lf 46732801155093) (lf 1026906484061798428) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 123159664476246) (lf 1531963) (lf 1531963)) (lf 6241869901) (lf 3211569)) (node (node (lf 85232590957989897477251082) (lf 15301640282) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377247941) (lf 138004682342412) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720617126) (lf 3441003))) (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 8855355988668131672116) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14966972615) (lf 138004682801220) (lf 14966972615) (lf 14966972615)) (lf 958565)) (node (node (lf 647215) (lf 810733700873879580) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 954865382698156090) (lf 62125695672337) (lf 62125695672337)) (lf 122609976533143) (lf 3178761)) (node (node (lf 117110136348821) (lf 131952938975276) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998013082) (lf 1117018066946818148) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 12913148743045081579550) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 16643981418) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503909063) (lf 1130507970141470742) (lf 15503909063) (lf 15503909063)) (lf 7584194667) (lf 3424633))) (node (node (node (lf 10000375941) (lf 8486313005409049673752) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 98963160776756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206733) (lf 138003608305758) (lf 15101206733) (lf 15101206733)) (lf 16712130775)) (node (node (lf 3288473609) (lf 1080949679992520732) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 8412679180088710447180) (lf 3691421747) (lf 3691421747)) (lf 14564384981) (lf 3178773)) (node (node (lf 711652314142883974) (lf 14227767350) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819325087) (lf 138001997799494) (lf 12819325087) (lf 12819325087)) (lf 7181475939) (lf 3490125)) (node (node (lf 1564831) (lf 94565113970732) (lf 1564831) (lf 1564831)) (node (lf 118761216065672) (lf 1130517866014703642) (lf 118761216065672) (lf 118761216065672)) (lf 1080994217999302828) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 954846691000483864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350181) (lf 1026922976333217846) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (lf 1711431637323710524)) (node (node (lf 3422773267) (lf 8412670146501176623132) (lf 3422773267) (lf 3422773267)) (node (lf 134152566751396) (lf 1008923978502946900) (lf 134152566751396) (lf 134152566751396)) (lf 16711884953) (lf 3522845)) (node (node (lf 10268893321) (lf 15034056780) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 1130525561388253192) (lf 1613893) (lf 1613893)) (lf 9003074083391570215076) (lf 3473755)) (node (node (lf 1253521) (lf 94565114265644) (lf 1253521) (lf 1253521)) (node (lf 44535388921925) (lf 1130517866820010022) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081) (lf 15435874315)))) (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 7822257255745224917044) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436465223) (lf 1130511271360757822) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 125359358771254) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1071964474460110884) (lf 52232775720983) (lf 52232775720983)) (lf 3219847)) (node (node (lf 99516071190675) (lf 9150666010240467468316) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064422427) (lf 9150611998930776129622) (lf 33539064422427) (lf 33539064422427)) (lf 6241755165) (lf 3424565)) (node (node (lf 102814874558611) (lf 15302656100) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 1130496974890811412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 872488965) (lf 125354526933016) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8486457135990288580660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 138004682817606) (lf 1712209) (lf 1712209)) (lf 2007269)) (node (node (lf 1433745) (lf 810733701947621404) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 123157785296954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8191327264458147414166) (lf 3293449)) (node (node (lf 7822230220957885309074) (lf 112162266251316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124077) (lf 131956428636266) (lf 4094124077) (lf 4094124077)) (lf 123160269340830) (lf 3211591)) (node (node (lf 86322065875085) (lf 810742496966901804) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277897) (lf 1130522263792844822) (lf 13356277897) (lf 13356277897)) (lf 7584194661) (lf 3187075))) (node (node (node (lf 13221666949) (lf 963853888912801816) (lf 13221666949) (lf 13221666949)) (node (lf 95669055742114) (lf 1035951071677956148) (lf 95669055742114) (lf 95669055742114)) (node (lf 132505178579089) (lf 5460866824533992112136) (lf 132505178579089) (lf 132505178579089)) (lf 8121147497)) (node (node (lf 1187981) (lf 1008908581581832220) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 1035951073288568908) (lf 12148170915) (lf 12148170915)) (lf 136904298930391) (lf 3277079)) (node (node (lf 963857191810515078) (lf 15301640246) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2105521) (lf 16846274677) (lf 2105521) (lf 2105521)) (lf 15369789635) (lf 3342673)) (node (node (lf 14966579355) (lf 8412634126500250615852) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 138004682457114) (lf 58829979623499) (lf 58829979623499)) (lf 131957436235950) (lf 810733698323546119))) (node (node (node (lf 10268778629) (lf 83569997987864) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292645) (lf 954875276826345526) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 7305577262904345001996) (lf 46734814781461) (lf 46734814781461)) (lf 2105581)) (node (node (lf 12013707411) (lf 963856089278496796) (lf 12013707411) (lf 12013707411)) (node (lf 4228309043) (lf 1035951073825439828) (lf 4228309043) (lf 4228309043)) (lf 52233044189211) (lf 3227943)) (node (node (lf 14563877013) (lf 131955086458956) (lf 14563877013) (lf 14563877013)) (node (lf 11953940565910645915652) (lf 1130484879725854732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 65427989127207) (lf 3318163)) (node (node (lf 1335331) (lf 123156845903916) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 1130500274902138922) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1085498367919390896) (lf 954862082686615559)))) (node (node (node (node (lf 1106053) (lf 7822122132363240767512) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 837768493851426868) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 1130522266477199422) (lf 6375989319) (lf 6375989319)) (lf 2056403)) (node (node (lf 918828892453732493) (lf 1008900885000323100) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040468655) (lf 136354475212854) (lf 16040468655) (lf 16040468655)) (lf 103367511432038939215151126) (lf 3285391)) (node (node (lf 117110136283283) (lf 112161729380396) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051498) (lf 131956428636250) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832803997) (lf 3391803)) (node (node (lf 102265185861787) (lf 16644833400) (lf 102265185861787) (lf 102265185861787)) (node (lf 12027736546106338197510) (lf 1130514567077117972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 59930564976683) (lf 3359091))) (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 963869282344288308) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716465226540220432) (lf 138002266128458) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147495)) (node (node (lf 1695879) (lf 918820090991263772) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 1026922976736215098) (lf 132503030849709) (lf 132503030849709)) (lf 9076798001593970114710) (lf 3244301)) (node (node (lf 1237015) (lf 15033860148) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1080989262411546724) (lf 4094009373) (lf 4094009373)) (lf 123710025179345) (lf 3342663)) (node (node (lf 2080595991) (lf 810742498040643628) (lf 2080595991) (lf 2080595991)) (node (lf 14564335813) (lf 1130493676758532122) (lf 14564335813) (lf 14564335813)) (lf 7315693613) (lf 3416479))) (node (node (node (lf 319495) (lf 1080947480969265176) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1026919678201331764) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 5682272789415183171592) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140754200477940)) (node (node (lf 11879456905) (lf 8855274910680699322396) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 1026932872340865100) (lf 1482805) (lf 1482805)) (lf 136903762043033) (lf 3195163)) (node (node (lf 1677910025) (lf 16643981366) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 1130488177992351752) (lf 5033730115) (lf 5033730115)) (lf 107598678076773038304280644) (lf 3473749)) (node (node (lf 10671595673) (lf 1008922876306948140) (lf 10671595673) (lf 10671595673)) (node (lf 99740291233317385855918090) (lf 1130514568150859812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1974385) (lf 85769020735499))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 1080976068271767606) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 8191020978444014092300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 25636552798)) (node (node (lf 14161207443) (lf 85769021243420) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 1026937270387376212) (lf 34638307680295) (lf 34638307680295)) (lf 52232909840411) (lf 3162411)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (lf 13208400238713586335782) (lf 3424613)) (node (node (lf 11208532131) (lf 8855464070661142249516) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 1130514568553513002) (lf 121509793849541) (lf 121509793849541)) (lf 974947) (lf 98963160465419))))) (node (node (node (node (node (lf 155653) (lf 123159530078219) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 954862082686631988) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 138004682588202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13651122103079349665842)) (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1035944469373550646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 7231862344203410636812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105593)) (node (node (lf 46731190509587) (lf 123155772162076) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623129) (lf 123159664345174) (lf 8120623129) (lf 8120623129)) (lf 12765570287405265141786) (lf 3457325)) (node (node (lf 50031738707987) (lf 15034138710) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369674949) (lf 1130517865075179532) (lf 15369674949) (lf 15369674949)) (lf 1108016365720846502) (lf 3342697))) (node (node (node (lf 1335431) (lf 10200989720) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 8412634130898297126964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1130514570298343492) (lf 13893198023) (lf 13893198023)) (lf 9224480056518695862450)) (node (node (lf 647185) (lf 6862999529118679597084) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 131948912394294) (lf 16040452263) (lf 16040452263)) (lf 122609976631447) (lf 3482023)) (node (node (lf 117110136316053) (lf 125355869110316) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 136347495776346) (lf 105015911211163) (lf 105015911211163)) (lf 6376087631) (lf 3277119)) (node (node (lf 33537051025429) (lf 131956831289446) (lf 33537051025429) (lf 33537051025429)) (node (lf 15503777987) (lf 1130494776001740822) (lf 15503777987) (lf 15503777987)) (lf 13355929156955920744490) (lf 3252619))) (node (node (node (lf 10000343173) (lf 7896017195049270280216) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 9150548929844295155764) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595533) (lf 138004682899536) (lf 132505178595533) (lf 132505178595533)) (lf 974903)) (node (node (lf 1187857) (lf 1026906483658768412) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8412670172889455689804) (lf 16174686353) (lf 16174686353)) (lf 66526426865689) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 136351522422836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309023) (lf 137997837049864) (lf 4228309023) (lf 4228309023)) (lf 9445746397716005191888) (lf 3342667)) (node (node (lf 6375858207) (lf 123156845477932) (lf 6375858207) (lf 6375858207)) (node (lf 972891882010476680) (lf 1130511268944838682) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906676941) (lf 3359103))) (node (node (node (lf 1630343) (lf 7822338305145354944536) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 963872580610506806) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 5682263784414951669772) (lf 6107586579) (lf 6107586579)) (lf 958525)) (node (node (lf 1543675923) (lf 918820093004709916) (lf 1543675923) (lf 1543675923)) (node (lf 4094074901) (lf 1080976068272013388) (lf 4094074901) (lf 4094074901)) (lf 136903762026649) (lf 3375389)) (node (node (lf 5972893717) (lf 136351925076026) (lf 5972893717) (lf 5972893717)) (node (lf 13624729795) (lf 1130514566271811592) (lf 13624729795) (lf 13624729795)) (lf 1099008066820260036) (lf 3359067)) (node (node (lf 15100780697) (lf 1008923975818592300) (lf 15100780697) (lf 15100780697)) (node (lf 13691871426) (lf 1130507971215212582) (lf 13691871426) (lf 13691871426)) (lf 141303419363537) (lf 1835015)))) (node (node (node (node (lf 155659) (lf 15033253899) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1026919677798301748) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 1130517867491098672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 1035945568885194806) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 7969669061156398088212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162371)) (node (node (lf 46731190509573) (lf 8855464061865049227292) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638710399019) (lf 1117015867252473942) (lf 34638710399019) (lf 34638710399019)) (lf 6241869853) (lf 3244337)) (node (node (lf 85232590957988797898440714) (lf 868442) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 117111747289221) (lf 1130485979774369812) (lf 117111747289221) (lf 117111747289221)) (lf 9076870067985174806694) (lf 3457387))) (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 954862083089530932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (lf 958549)) (node (node (lf 81605370723245044590002182) (lf 1008905283046899740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 9150539925943575281722) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 135804653068439) (lf 3211529)) (node (node (lf 117110136283269) (lf 136350985551916) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126002723126591642) (lf 126458870448230) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123710025162959) (lf 3178821)) (node (node (lf 10478164998020038557708) (lf 136355548954736) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486466157489704943750) (lf 1130512368188047382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315742821) (lf 3449251))) (node (node (node (lf 11074117765) (lf 837753097467379736) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1080962874132348980) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948557) (lf 134706148130910) (lf 16174948557) (lf 16174948557)) (lf 16577781975)) (node (node (lf 5435957257) (lf 7822257242551085383708) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 123158993256524) (lf 3959857203) (lf 3959857203)) (lf 136903762043093) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 14362001462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015844126878) (lf 138002266234954) (lf 105015844126878) (lf 105015844126878)) (lf 7181492323) (lf 3178833)) (node (node (lf 1826975) (lf 9150422824656682041388) (lf 1826975) (lf 1826975)) (node (lf 118761216049288) (lf 1130522264061280282) (lf 118761216049288) (lf 118761216049288)) (lf 132507192058063) (lf 3473791))) (node (node (node (lf 1188959098322862084) (lf 1008923974476415000) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124849165) (lf 1035930175722176566) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 6493920523659648335884) (lf 14430134467) (lf 14430134467)) (lf 2105595)) (node (node (lf 5570256915) (lf 954848890023739420) (lf 5570256915) (lf 5570256915)) (node (lf 134152566751380) (lf 123159530127444) (lf 134152566751380) (lf 134152566751380)) (lf 9150593986187843240088) (lf 3195173)) (node (node (lf 14563877015) (lf 125358016593996) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 138004682309640) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820014244) (lf 3490139)) (node (node (lf 1843353) (lf 1080958476085837868) (lf 1843353) (lf 1843353)) (node (lf 44535388921869) (lf 1130522264866586662) (lf 44535388921869) (lf 44535388921869)) (lf 141303419117745) (lf 1106026)))) (node (node (node (node (lf 548883) (lf 6641530511643681980440) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 837768492777685044) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 1130512370872401982) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 774704907479523460) (lf 6641602571436743295004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702699) (lf 126458870415414) (lf 11879702699) (lf 11879702699)) (lf 48934106488855) (lf 3227907)) (node (node (lf 117108257235091) (lf 98967589650476) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 1117010363385987158) (lf 34638576115755) (lf 34638576115755)) (lf 15101305045) (lf 3473717)) (node (node (lf 102815008776339) (lf 15436873830) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (lf 66528037642341) (lf 3441009))) (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 954862084163272756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843434573) (lf 1130517869235929162) (lf 62127843434573) (lf 62127843434573)) (lf 2007253)) (node (node (lf 1695889) (lf 8855247889082935050268) (lf 1695889) (lf 1695889)) (node (lf 1369155862660497424) (lf 1035930175722438714) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9076798002144061571222) (lf 3326217)) (node (node (lf 7822230218758660702340) (lf 116560312827956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124061) (lf 136354475212906) (lf 4094124061) (lf 4094124061)) (lf 123160269275294) (lf 3227975)) (node (node (lf 10537312397) (lf 1008905284120641580) (lf 10537312397) (lf 10537312397)) (node (lf 14564335815) (lf 1130525562327777302) (lf 14564335815) (lf 14564335815)) (lf 7584194637) (lf 3219847))) (node (node (node (lf 13221798021) (lf 83568923951128) (lf 13221798021) (lf 13221798021)) (node (lf 102266259734699) (lf 123157382774836) (lf 102266259734699) (lf 102266259734699)) (node (lf 16175079633) (lf 5534653800828964536328) (lf 16175079633) (lf 16175079633)) (lf 8121032793)) (node (node (lf 11879456909) (lf 8412553052910864777244) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 123158993387596) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 3293463)) (node (node (lf 1253401) (lf 15435874358) (lf 1253401) (lf 1253401)) (node (lf 17181425840) (lf 1130480481410842632) (lf 17181425840) (lf 17181425840)) (lf 15369789603) (lf 3375445)) (node (node (lf 12819095703) (lf 918828889097732140) (lf 12819095703) (lf 12819095703)) (node (lf 58829979639883) (lf 1130496975964553252) (lf 58829979639883) (lf 58829979639883)) (lf 131957436039342) (lf 837755296490422283))) (node (node (node (lf 10268844169) (lf 1080947480969560088) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292621) (lf 112156226453558) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076869) (lf 7453151215494289850380) (lf 51133264076869) (lf 51133264076869)) (lf 1941725)) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 123159530258516) (lf 4228309031) (lf 4228309031)) (lf 51133398212635) (lf 3260711)) (node (node (lf 14563877001) (lf 136353133035596) (lf 14563877001) (lf 14563877001)) (node (lf 13758931139) (lf 1130485979237498892) (lf 13758931139) (lf 13758931139)) (lf 57731273252903) (lf 3514795)) (node (node (lf 2617548835) (lf 1080987067414872108) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1130507971483648042) (lf 114912724082885) (lf 114912724082885)) (lf 9445818464107209818288) (lf 123157383012404)))) (node (node (node (node (lf 1204357) (lf 8412417942723020161048) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8855274923874838855732) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 1130525565012131902) (lf 14027448523) (lf 14027448523)) (lf 2056371)) (node (node (lf 918828892453707908) (lf 774704904928591900) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745452199) (lf 1035953265466703926) (lf 11745452199) (lf 11745452199)) (lf 103367511405016791359471638) (lf 3318163)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455804051482) (lf 136354475212890) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832738461) (lf 3506491)) (node (node (lf 102265051635858) (lf 126459138850916) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027736550504384708614) (lf 1130517865612050452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 58830516477995) (lf 3391859))) (node (node (node (lf 2483200005) (lf 6641602569237720039448) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504774) (lf 1008923976355463220) (lf 126455515504774) (lf 126455515504774)) (node (lf 12396716465226540220432) (lf 138004682850378) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147479)) (node (node (lf 1433759) (lf 954848888547098652) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 8855464078357723643962) (lf 16174686383) (lf 16174686383)) (lf 1777753) (lf 3326221)) (node (node (lf 47832447000599) (lf 125356405981236) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1117018059967381604) (lf 1564735) (lf 1564735)) (lf 15101321433) (lf 3162443)) (node (node (lf 4228112411) (lf 8855247897879028072492) (lf 4228112411) (lf 4228112411)) (node (lf 14027366537) (lf 1130494776270176282) (lf 14027366537) (lf 14027366537)) (lf 7315497005) (lf 3441021))) (node (node (node (lf 581639) (lf 1116976278525100056) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8855464075059188760628) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 7969669054559328321544) (lf 1728595) (lf 1728595)) (lf 1153058410315284696)) (node (node (lf 1450129) (lf 9150422815860589019164) (lf 1450129) (lf 1450129)) (node (lf 4094074931) (lf 8855464088253328293964) (lf 4094074931) (lf 4094074931)) (lf 15101272277) (lf 3244315)) (node (node (lf 48929945346057) (lf 12482986042) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 1130493675550572552) (lf 5570601027) (lf 5570601027)) (lf 107598678076773038304280612) (lf 3490133)) (node (node (lf 1302685) (lf 8412670155297269645356) (lf 1302685) (lf 1302685)) (node (lf 99740291233317385788735498) (lf 1130525563267301412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454063665) (lf 12080021511))) (node (node (node (lf 352267) (lf 98966515908636) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 963886874261880886) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400632852) (lf 666609717644263436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 25636552766)) (node (node (lf 12013756563) (lf 1080949679992815644) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8855464092651374805076) (lf 34638307581975) (lf 34638307581975)) (lf 50033349713947) (lf 3195179)) (node (node (lf 50029859676187) (lf 126458065109076) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182403) (lf 1130500272888872972) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 3457381)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130517867088445482) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 1080962874132037643))))) (node (node (node (node (node (lf 286725) (lf 116555346771979) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 963869282075590708) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 1130507971886301232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669)) (node (node (lf 80999653353768227677749252) (lf 10469720092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1117009263874179126) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 7969732107153134878732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248952545)) (node (node (lf 29139004497941) (lf 1080987066341130268) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120606745) (lf 117654858448982) (lf 8120606745) (lf 8120606745)) (lf 1810525) (lf 3522861)) (node (node (lf 85231410240267290920763402) (lf 136353804124246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295801989) (lf 1130525561656688652) (lf 14295801989) (lf 14295801989)) (lf 1071983720075411622) (lf 3359083))) (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 8486421107193269551156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972619) (lf 1130517868833275972) (lf 14966972619) (lf 14966972619)) (lf 2007157)) (node (node (lf 253963) (lf 7527082315773431414812) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 918836584605384762) (lf 16040583343) (lf 16040583343)) (lf 118211661586583) (lf 3514795)) (node (node (lf 99516339626117) (lf 126455380754476) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 125359358820452) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6376087583) (lf 3309887)) (node (node (lf 51129237069837) (lf 136354877866086) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430101703) (lf 1130496975025029142) (lf 14430101703) (lf 14430101703)) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 11074084997) (lf 1008905282778464280) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 123157382643764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 1130525566756962392) (lf 15101206735) (lf 15101206735)) (lf 7986667575)) (node (node (lf 1140957193) (lf 1035913683047727132) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 9150539935839179931724) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1549304248486510616) (lf 3293455)) (node (node (lf 118207768879251) (lf 12482723894) (lf 118207768879251) (lf 118207768879251)) (node (lf 11732412989545260630046) (lf 137998105485324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1859683) (lf 3375437)) (node (node (lf 1302683) (lf 1026915279751790636) (lf 1302683) (lf 1302683)) (node (lf 114362498449544) (lf 1130512368456482842) (lf 114362498449544) (lf 114362498449544)) (lf 15906676909) (lf 3383707))) (node (node (node (lf 1122313) (lf 1008918476918194200) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 102260621656118) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (lf 892989)) (node (node (lf 1812111379) (lf 9150503880653881835548) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 1117004865827848268) (lf 3557072917) (lf 3557072917)) (lf 16711950553) (lf 3440925)) (node (node (lf 5972893705) (lf 116561923440716) (lf 5972893705) (lf 5972893705)) (node (lf 14161633475) (lf 1130517864806744072) (lf 14161633475) (lf 14161633475)) (lf 1099008066820260004) (lf 3391835)) (node (node (lf 1286289) (lf 963864885371519020) (lf 1286289) (lf 1286289)) (node (lf 13826089154) (lf 1130512369261789222) (lf 13826089154) (lf 13826089154)) (lf 141303419363505) (lf 1835143)))) (node (node (node (node (lf 286731) (lf 136354475335800) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1035926877187260468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 1130525564072607792) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 112711552868493) (lf 10469851164) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1117010363385823286) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 8191264178321450680342) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 46732801187861) (lf 1080949679992946716) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 1026938369899003990) (lf 34638710399003) (lf 34638710399003)) (lf 6241820749) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 16107044954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 1130488178797658132) (lf 125907840311429) (lf 125907840311429)) (lf 62129454243941) (lf 3506539))) (node (node (node (lf 873787397950718084) (lf 10201284632) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 1008922876843819060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 1130517868967493702) (lf 16040845519) (lf 16040845519)) (lf 958517)) (node (node (lf 1187975) (lf 8412526031313100505116) (lf 1187975) (lf 1187975)) (node (lf 1369155862660497452) (lf 963872580879171642) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 135804116066455) (lf 3227913)) (node (node (lf 6641530511650192507012) (lf 12080037940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227823600260169882) (lf 1080990369439416422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123160269340878) (lf 3195205)) (node (node (lf 10537361557) (lf 810742494550982700) (lf 10537361557) (lf 10537361557)) (node (lf 14027382981) (lf 1130514567211335702) (lf 14027382981) (lf 14027382981)) (lf 7315742797) (lf 3473785))) (node (node (node (lf 13221601413) (lf 918817891968008216) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 1116991671688183860) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353741) (lf 138004683014238) (lf 132506252353741) (lf 132506252353741)) (lf 136356019618006)) (node (node (lf 5436219409) (lf 7896044218846057807900) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1117004865827717196) (lf 3959873587) (lf 3959873587)) (lf 119311441764505) (lf 3211543)) (node (node (lf 963853893275631750) (lf 737334) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564849) (lf 138002668888144) (lf 1564849) (lf 1564849)) (lf 7181459491) (lf 3211601)) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 1188963496369373188) (lf 963853890255241240) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90673421238059478307651620) (lf 102261695397942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 7010429357724455305228) (lf 14430134419) (lf 14430134419)) (lf 2056429)) (node (node (lf 10134659219) (lf 8855392004271011168284) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1117009263874228308) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 52233044189267) (lf 3162407)) (node (node (lf 119307280507017) (lf 126457528238156) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953868503918561476612) (lf 666609718516678668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1892455) (lf 3539291)) (node (node (lf 1843345) (lf 1026943871886327852) (lf 1843345) (lf 1843345)) (node (lf 42336231399437) (lf 1130525563401519142) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837136) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 702645108377616408) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 1008908583192444980) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (lf 2023603)) (node (node (lf 918820095555379332) (lf 774704901438930972) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 15033253942) (lf 11879702695) (lf 11879702695)) (lf 52232641470535) (lf 3252619)) (node (node (lf 99516339626131) (lf 11543167020) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 126458870415450) (lf 34638576050203) (lf 34638576050203)) (lf 15101305037) (lf 3277113)) (node (node (lf 837756402579759250) (lf 1835114) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 56630687883331) (lf 1130507970007253012) (lf 56630687883331) (lf 56630687883331)) (lf 1621357445551800420) (lf 3457393))) (node (node (node (lf 2483101701) (lf 10201415704) (lf 2483101701) (lf 2483101701)) (node (lf 95668720124038) (lf 8855392017465150701620) (lf 95668720124038) (lf 95668720124038)) (node (lf 62127843418129) (lf 1130522267282505802) (lf 62127843418129) (lf 62127843418129)) (lf 2007221)) (node (node (lf 1302663) (lf 9150395794262824747036) (lf 1302663) (lf 1302663)) (node (lf 1369155862660481040) (lf 102261695660090) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 9076770979996205891734) (lf 3178765)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1117024664016584816) (lf 4094074925) (lf 4094074925)) (lf 1008928926440472734) (lf 3260743)) (node (node (lf 990878240020267148) (lf 8412526040109193527340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382921) (lf 137998776467478) (lf 14027382921) (lf 14027382921)) (lf 7584194605) (lf 3375485))) (node (node (node (lf 73735) (lf 123155503300632) (lf 73735) (lf 73735)) (node (lf 102266125508770) (lf 1080987067951743028) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206673) (lf 5534689829625983565832) (lf 15101206673) (lf 15101206673)) (lf 13872496543863466164312)) (node (node (lf 14026940557) (lf 8486340029205837201436) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1080987069562355788) (lf 12550824099) (lf 12550824099)) (lf 16711885015) (lf 3326231)) (node (node (lf 13745439023113) (lf 868406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1130484879457419272) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3391829)) (node (node (lf 14966579351) (lf 8855355984270085161004) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 1130500274499485732) (lf 58829979607107) (lf 58829979607107)) (lf 1080995317645164718) (lf 954848888546885643))) (node (node (node (lf 684626317392527492) (lf 123155503726616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 123158993141814) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 7674512144379207122956) (lf 51133264076821) (lf 51133264076821)) (lf 1153058959936815324)) (node (node (lf 10403111059) (lf 123155772031004) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 1080987070099226708) (lf 4228309015) (lf 4228309015)) (lf 52232909905995) (lf 3309863)) (node (node (lf 972861642219094152) (lf 14227816532) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14295802051) (lf 1130488178260787212) (lf 14295802051) (lf 14295802051)) (lf 56631493189671) (lf 3375461)) (node (node (lf 2885984291) (lf 1117015864433901612) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301387) (lf 1130511270018580522) (lf 121510062301387) (lf 121510062301387)) (lf 1153054011731607728) (lf 123157382332427)))) (node (node (node (node (lf 1335429) (lf 702645111867277336) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 9150422829054728552500) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448519) (lf 138001460822078) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 139271) (lf 8855211860285916020764) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 125351439925302) (lf 12819226795) (lf 12819226795)) (lf 122610110881991) (lf 3326211)) (node (node (lf 117108525703317) (lf 117659287601196) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455803985946) (lf 125351439925338) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1008927826794610844) (lf 3522875)) (node (node (lf 102265185853586) (lf 131956697071716) (lf 102265185853586) (lf 102265185853586)) (node (lf 12027736550504854511622) (lf 1130525562193559572) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 4630683653) (lf 7527046284777389129752) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8412679166894570913844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271052884099088) (lf 1130522267685158992) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8121147447)) (node (node (lf 1695903) (lf 963856087936057372) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 9150611983537613340730) (lf 11879686289) (lf 11879686289)) (lf 66526426882133) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 126455917625396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 9150666049822886068324) (lf 4228341815) (lf 4228341815)) (lf 15101321425) (lf 3195211)) (node (node (lf 6375596059) (lf 837764092583657516) (lf 6375596059) (lf 6375596059)) (node (lf 14564237449) (lf 1130496975293464602) (lf 14564237449) (lf 14564237449)) (lf 16175177957) (lf 3473789))) (node (node (node (lf 1122439) (lf 7527109335172172431384) (lf 1122439) (lf 1122439)) (node (lf 33538393350187) (lf 1080962874132480052) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 675614717875765256) (lf 5839167571) (lf 5839167571)) (lf 136905708437720)) (node (node (lf 1712273) (lf 918820091930968092) (lf 1712273) (lf 1712273)) (node (lf 3557187621) (lf 9150611993433217990732) (lf 3557187621) (lf 3557187621)) (lf 136904298930389) (lf 3277083)) (node (node (lf 5972893719) (lf 15033909306) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (lf 107598678076771388835266596) (lf 3359063)) (node (node (lf 1302681) (lf 954857686116761644) (lf 1302681) (lf 1302681)) (node (lf 113263389532354) (lf 138004682539044) (lf 113263389532354) (lf 113263389532354)) (lf 1657386792527921232) (lf 12080701492))) (node (node (node (lf 614411) (lf 10469425180) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 116554273030198) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726246480931749908) (lf 1071938084570038284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014640521278)) (node (node (lf 14161240211) (lf 1116978477548650524) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 9150611997831264501844) (lf 65425170161703) (lf 65425170161703)) (lf 12765570287955625001034) (lf 3244331)) (node (node (lf 50029725442067) (lf 14227947604) (lf 50029725442067) (lf 50029725442067)) (node (lf 14295867589) (lf 1130507969470382092) (lf 14295867589) (lf 14295867589)) (lf 135805726941383) (lf 3359079)) (node (node (lf 12013838499) (lf 1080958476085968940) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 1130522265135022122) (lf 121509793849485) (lf 121509793849485)) (lf 811091) (lf 1116991671687872523))))) (node (node (node (node (node (lf 548869) (lf 117656804737110) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 98962086740020) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 1130512369932877872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056437)) (node (node (lf 81000833945388945089052676) (lf 15033663516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 117653784674358) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 7453250294686092181516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105585)) (node (node (lf 46731190542357) (lf 1117015863360159772) (lf 46731190542357) (lf 46731190542357)) (node (lf 171531867439128) (lf 1035951073959657558) (lf 171531867439128) (lf 171531867439128)) (lf 6241869909) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 1835098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543813) (lf 134706147459084) (lf 15369543813) (lf 15369543813)) (lf 1108012517094375590) (lf 3391851))) (node (node (node (lf 1335443) (lf 112160387203096) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 918833287144243252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 1130525565414785092) (lf 16040714443) (lf 16040714443)) (lf 991349)) (node (node (lf 647199) (lf 7822230220953321111580) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9150503897146556252218) (lf 1450033) (lf 1450033)) (lf 135804653068487) (lf 3383707)) (node (node (lf 117108525670533) (lf 11543593004) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 1080989269927788644) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6376054863) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 16107044970) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503843527) (lf 1130500273559961622) (lf 15503843527) (lf 15503843527)) (lf 1941613) (lf 3408249))) (node (node (node (lf 13221568645) (lf 8412526029114077249560) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1026919677798596660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174948559) (lf 138004682965080) (lf 16174948559) (lf 16174948559)) (lf 16712130791)) (node (node (lf 5435957261) (lf 85769020948508) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1008923977966075980) (lf 1466419) (lf 1466419)) (lf 123709622509781) (lf 3326223)) (node (node (lf 118208171532435) (lf 13690830902) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325103) (lf 137999045009434) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3457357)) (node (node (lf 1302679) (lf 1035922479140749356) (lf 1302679) (lf 1302679)) (node (lf 118760544960648) (lf 1130514567479771162) (lf 118760544960648) (lf 118760544960648)) (lf 15906480301) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 8412670144302153367576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898317) (lf 123157785034806) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916739) (lf 6124985642184786214924) (lf 14295916739) (lf 14295916739)) (lf 761917)) (node (node (lf 1812127763) (lf 1008922875233206300) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 9150666036628746534988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15101272217) (lf 3490077)) (node (node (lf 10268893333) (lf 13690945612) (lf 10268893333) (lf 10268893333)) (node (lf 15235375299) (lf 1130522262853320712) (lf 15235375299) (lf 15235375299)) (lf 1099004218327990436) (lf 3440987)) (node (node (lf 1843357) (lf 123156845772844) (lf 1843357) (lf 1843357)) (node (lf 1679437) (lf 1130514568285077542) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 1835019)))) (node (node (node (node (lf 548875) (lf 1080989262411497483) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 1116991671687888948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465227) (lf 138004682637360) (lf 5436465227) (lf 5436465227)) (lf 2056439)) (node (node (lf 112710479093893) (lf 131951865233436) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 15033122870) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 972859989864153110) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 1116978477548781596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487963) (lf 8855464093750886432854) (lf 33539064487963) (lf 33539064487963)) (lf 6241820701) (lf 3375413)) (node (node (lf 102815008792731) (lf 16643981402) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 1130494775867523092) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 1089541) (lf 15033630744) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8412670159695316156468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297862) (lf 1130525565549002822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040053)) (node (node (lf 1302673) (lf 8486313007608072929308) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 9150548933142830039098) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798002144061571270) (lf 3260681)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124085) (lf 1117019166458445926) (lf 4094124085) (lf 4094124085)) (lf 1008928926440472734) (lf 3162439)) (node (node (lf 10537361549) (lf 6862999537914772619308) (lf 10537361549) (lf 10537361549)) (node (lf 14564253893) (lf 1130517865746268182) (lf 14564253893) (lf 14564253893)) (lf 7315742765) (lf 3506553))) (node (node (node (lf 11074183301) (lf 954846689523843096) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 1026943872423198772) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 123709085556881) (lf 16846274664) (lf 123709085556881) (lf 123709085556881)) (lf 2039929)) (node (node (lf 9731940489) (lf 837755298638151708) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1026943874033811532) (lf 12550840499) (lf 12550840499)) (lf 15101272279) (lf 3227927)) (node (node (lf 963857191877664902) (lf 1835062) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2105535) (lf 138003608412254) (lf 2105535) (lf 2105535)) (lf 15504023779) (lf 3244369)) (node (node (lf 12819095707) (lf 1008918478260371500) (lf 12819095707) (lf 12819095707)) (node (lf 58829040083011) (lf 137999044902938) (lf 58829040083011) (lf 58829040083011)) (lf 131957436235982) (lf 10201653272))) (node (node (node (lf 1188963496839159814) (lf 123155503595544) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90673421238059478307602444) (lf 1116994970222805046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963886882651390098) (lf 7231790286609372577804) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056413)) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 1026943874570682452) (lf 134152566636692) (lf 134152566636692)) (lf 52233044189259) (lf 3211559)) (node (node (lf 10268876937) (lf 13691076684) (lf 10268876937) (lf 10268876937)) (node (lf 11953940561512599404548) (lf 1103463281961631756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273482279) (lf 3211615)) (node (node (lf 1008893188419813520) (lf 1035951071141085228) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 100344827939109294114947084) (lf 138004682555430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153054011731837104) (lf 123156846141484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7526974227183351070744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8412553066105004310580) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (lf 2056419)) (node (node (lf 918828891648401540) (lf 6862963500321660567580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819243183) (lf 131956428636214) (lf 12819243183) (lf 12819243183)) (lf 52232641372183) (lf 3260675)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 15033253978) (lf 32439015923739) (lf 32439015923739)) (lf 14832804045) (lf 3359035)) (node (node (lf 86871888846994) (lf 16107962480) (lf 86871888846994) (lf 86871888846994)) (node (lf 12027664488512300269574) (lf 1130512368053829652) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1621361843598311524) (lf 3482023))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 9150539922645040398388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513254010252525584) (lf 1130525565817438282) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 991351)) (node (node (lf 1433735) (lf 837755296490635292) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 123157785428026) (lf 11879702701) (lf 11879702701)) (lf 9076798002144061472918) (lf 3195149)) (node (node (lf 7822230220957885309060) (lf 12080332852) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 8855473108646722584676) (lf 4094074909) (lf 4094074909)) (lf 122609909481630) (lf 3293511)) (node (node (lf 1302559) (lf 8486313016404165951532) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 138004682424342) (lf 14564253833) (lf 14564253833)) (lf 7315693645) (lf 3391869))) (node (node (node (lf 188423) (lf 1026904284635512856) (lf 188423) (lf 188423)) (node (lf 102266259726498) (lf 1117015864970772532) (lf 102266259726498) (lf 102266259726498)) (node (lf 132506252353681) (lf 7969660047360073564168) (lf 132506252353681) (lf 132506252353681)) (lf 1153058410315284696)) (node (node (lf 1187977) (lf 837755299711893532) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 1117015866581385292) (lf 12550824083) (lf 12550824083)) (lf 14564384921) (lf 3162395)) (node (node (lf 1677910037) (lf 16107044918) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (lf 57731139018789) (lf 3424597)) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 1130507971080994852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407076245678) (lf 123155771523083))) (node (node (node (lf 106507) (lf 1117015863091724312) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 112157300195382) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 7969660049559096819724) (lf 51132995510293) (lf 51132995510293)) (lf 7986733119)) (node (node (lf 12013723795) (lf 1026906483659063324) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 1117015867118256212) (lf 3691307031) (lf 3691307031)) (lf 52232909905947) (lf 3326247)) (node (node (lf 1269787) (lf 15034122324) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 1130494775330652172) (lf 15369543875) (lf 15369543875)) (lf 65427854647335) (lf 3391845)) (node (node (lf 2886000675) (lf 1026915280154820652) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1130512369530224682) (lf 114912724082829) (lf 114912724082829)) (lf 1153054011597390000) (lf 1026919677798285323)))) (node (node (node (node (lf 1597573) (lf 94568200896536) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 7822338320538517733428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966989007) (lf 138004682752062) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 253969) (lf 9150359765465805717532) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 1117018059967332406) (lf 16040452267) (lf 16040452267)) (lf 119311441649815) (lf 3350935)) (node (node (lf 99516071190661) (lf 11543461932) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584825526706189451290) (lf 1080989262411497562) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1826911) (lf 3211583)) (node (node (lf 1286173) (lf 136354743648356) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 138004682407956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 4630814725) (lf 774702704831594520) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 963869283418030132) (lf 1400875) (lf 1400875)) (node (lf 1513271052884082704) (lf 1130525566220091472) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 974951)) (node (node (lf 1695919) (lf 85767947206684) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 1080966172667363386) (lf 16174686381) (lf 16174686381)) (lf 48934106603545) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 12080463924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341807) (lf 1080990361923174502) (lf 4228341807) (lf 4228341807)) (lf 15101305049) (lf 3260747)) (node (node (lf 4228112407) (lf 954857684640120876) (lf 4228112407) (lf 4228112407)) (node (lf 14564335753) (lf 1130500273828397082) (lf 14564335753) (lf 14564335753)) (lf 16175177933) (lf 3506557))) (node (node (node (lf 1237127) (lf 837753099614896152) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1116991671688314932) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 972852293282758664) (lf 6107603027) (lf 6107603027)) (lf 140754200461528)) (node (node (lf 14027202705) (lf 1008918477186629660) (lf 14027202705) (lf 14027202705)) (node (lf 3557187605) (lf 1035940071595622476) (lf 3557187605) (lf 3557187605)) (lf 16711885013) (lf 3293467)) (node (node (lf 1677893641) (lf 125356808634426) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 1130496974085505032) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304034852) (lf 3277145)) (node (node (lf 1843359) (lf 8855392013067104190508) (lf 1843359) (lf 1843359)) (node (lf 113263389532354) (lf 1130496976098770982) (lf 113263389532354) (lf 113263389532354)) (lf 1657386792527921200) (lf 1105974))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 123159530078262) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400518164) (lf 7969669056758351577100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 1026943870812586012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421721) (lf 1080980466318524500) (lf 3691421721) (lf 3691421721)) (lf 12765570287955625000986) (lf 3260715)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369609413) (lf 1130512367516958732) (lf 15369609413) (lf 15369609413)) (lf 131407143297191) (lf 3211625)) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 1130525563669954602) (lf 114912724033677) (lf 114912724033677)) (lf 811059) (lf 102258474139655))))))
set_option maxRecDepth 524288 in
private def p25808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34e437641798192067c6a38bd1050e01ec439868d0df209140bc82299a3634846218d17045114be348800904ea300c5f781f70e7e067c6a38bd1009614bc13b8c0f050e017403a805902a605a45db8d0905ee06e46a0491f837204f245ec1af1a8d21ce064870705551cfe348800904ee303c39f8b6b0192015413a8c03050e09643308d1306960a845f781f705561c1c385868d0d2a1bb4356822b05ee2edc439814901da2e7c019815f00cd21ce02a887182a6059c0338033173d1cfe348804b0a5e198430c860f0e7e2fbc1a580bf0d3205a40f0817303d62edc623853305ee31342598491117921b60b480748e7f017429786170c1e0a840fc80c1046e0e9c2c046cd8f621bb234cc05d00e91a46004834d0cda198413f8283053a0272297c0090cda198405882bd01a209fc141809d83f6095a004cd2d1806247c1a68c0f04be2e240688d2d18060d34607891f04be2e2412d8bdd0096344c04981b3173e06bc5e8809d033e002204ec04b02a6057c03a8b6a8013247c6968c03069a303c12f8b8904b62f74025809303662e7c04b8287039201ec072809d00122edc02b81b91a9204f436786950d8202ac1e18d1718760ffe62683d9881e34ca004c09d123e34b4601834d181e097c5c4825b17ba012c049809707ce0a1c0e48d1300f600241e18c3b09f2313465e8c4307b212341ff84a918610ffe207835d00b60e5c397868d0e9610e42ed8c4e87b3079c29643c387ce339c1fd83f7186230a4621805b08220d5c0c58c4d084a14dc2468cc286b31ec4397418b8822016c0de80ab0d7a1a343a584368013303c12f8b8903662e7c072828704b62f74025807b001230ec67383fb07ee30c4621805b0822062c62681bd030e0aa605586d90f661afa0c5cce7084a14cc0f1853b07850026607825f171206cc5cf80e507ce0a1c03d82a91886103c0048d25189a0d6439f86990dba062c12081e110e10d6603d866107b20f5c120835d10be30c40f1852e8013061c36c86dd0d221a6435f873f015600241eb42a987ce32f41ff8c4d1852345c0de8358813b0d34607891f0d9a30ec0668c43197a313404e84f9176e19b43358c0f055203245b581690bde21ca366c1c9123e34b4601866106960d3405f8c0f07c2097c0668d34813b147c04f809d0392247c6968c0300f6186430781391a12352409e86cd0d221b640c28187048213e461d8ce7186212e424b88f110da078c5844d498392198417b834b05422fba1acc359030e0f5c36e878f0e7d351e33081989a8b073c6824d4381da05226a0c13d045634fe368878f0de534f609e80671a771b2c69cc7b10d5134de1fb83e09a6b310c1fb8b889a1303840738d089a6732f46214d2f8da607dc1158d018d361bd248fc6190c1e247c6978d0103ae073c6268bd10a4213e448e8c3b19ce12e2695c7c70f0f1ee43c34d019a56198448b891f10f206646804d2f83a6348c6978bd09a631bd4055869b0d89348e3308d229a5f198448b891f02fe34ac43c4d2d8cc20a741294d2b83ce2482114ccbd18990886110801d045134a60fb822a9a4f19840f381989a4b19840e081bd176e2f44691c0f50339348615580ab1a3f1c1c68ec7b10d79346e06682ab0e0e1a3435e80ab081e104468a4d198092024a68bc419082e34566188ce71875344e33080b5016e0d2a688c0610542343e0fc82348f2b177c351c6a30f29343633686170c0e01140238568993f18dc33d8c9f0ca9342e00f802b043d34266828bd09a0f19bc30c86071a0d0f0e22483c301ae01d2683c38309053416330819c9a0710a429b4d0182fe2f4267fc63306fa145c2414cfd8406081431146a58d4a1eba67dc17f034d334e31b867c899b18cc23284cd0a32047424247118cd2334c3884cf98c921354341877c8f3b1e7430146e58dca1d5e3d5875699ef107c67ac0dd018133ce31786470cb133c63b587730e351d8e3e287628efb18bc32b475d8ea61cae3e2875c8d4f1984193832905aa0942350c7ab0e2117ee16182bb018115e6104829f04a1118e09d849886b719a43da87bb0d4e1a843b1877d0ef213f42ac855b0bf60d6c01f857903e6118a345c29b04a1118e22f846306da005c39587b10d1533be31885630ce6120a0fec1fd03f60caa676c327065607ec675c29d04a133a602e80d900e90f761b183dc99cf108c1b183e499cb18d41744ce38dda1ec4383432b8cc20caa297c42903aa12a42974ce1816602f40f74cdf8e6a33763c786d099b70b3c1744cd9817200b266bc6290abe3356334877919a71eac3dd41ff83fa07fc3114cd18bda17dc14c8ccf885a0302666c6110c3a12ca32fc6830cbd1976323865c8877103c21d4ccb82ce03b40974cc98a2a102a663c4e50cbd3316317865e99870e5c21b8cc18e5e12de3d8874a87bb108c1ee44b1896e184c2584cbf96c613e45b44cb9875a12c2298c361197114b629880bd0a5932f60e5853d1977107c2994cb987e6106c1ee4cb7843a08540164cb58a3619d2659c50907a216b427e86690ec632c63e287b4995f16b41e885a0995b1e9c3bbc7b90eed32ae33487030f2e1ef2654c6190c16171c653c5150ce9329628483d10a01328e2bf8c929943111422a80c0993f1e9464ec7c50f85326e07e819699330a8c11a4c9788ce11a40164c958b5e269a649c201053608f232ac6270ca9) (q (ReplayFast.packedGroup 6 0x37b411581f103e6095c04e8bd316f2076c13b4ded836e1bd43b886d3028614840ef8a8e9acf0bec14881b714cf056469e42299c0e382c17d829100aa0324533822919c7072c626422980aa0a4417d80c914ce1ac403c81c5036e02ec09c86610452377412c825294cf02f405d85d70ba615b42ec8ce304611ac614881c5017a02ec5338d670dea1bb43b887b10d8a1ac43838bd10ba617647068ded177d383605e80bb0ba607140db80550bce2f2406584130156000403541398cc204e45324e0b838a383c5e08e070176072c7068e0a99c7338c1594e0f817605e2706c2f71c191e6e3dc879b0c0538366da80e700f206dc02a8e0d04561bd43b886c50da637240a1815b092e30646098ce7182a105c27c80ab0196305c2a08a8e9c1b02f405d866f0cda1984144828d180a2fcc60f825704e6174c0158b7d0bce0f9460b8407182a0fac4a34e0b82f2306a704c1f7062a09641224a6783962f3209cc51f0272183c33086190a42299c53184cf0965381e0e58bed1b1a02ec0bc8be3038a2eec03c81b7017a01543308bef0ba617647038bdf04a6096415f8be101920a2c1584e07838a2eec05d817917c60c5433081dd05ea0564425406780aa019a702c3150689380e6c7870a9987330c0374db5817619840f881f71b69019e01a80669c0315b42eb4dff980609c45ee4dfd8bae303a6fdc05500d137e66f48c2a9bef0a3c1438c049beb02f405d8415185e31346f9c57f0bad066e018803316ee066c5c74df180aa00dc0344def9b7e19ac33685d90bde15fc5fb8c0718260a3c6f6c0c9056537ae17a8c149bd3112c1f04de785ea2fca6f2c2f5183d378e2b682369a7b01546a887710dea08ac00880051a79354602a86b10da635426f0c41708322eb46738baa97ab301417d8ba6813b19845ea809d17e1377e14c85d69bbb37745e8427183f609c26eec3151805376e1f28c089baf06ec03c8dd69bb31c9c39c42738cc209cc1294dd7868a061439287710dbd35ee6bd80aa9bab07ec10f44b7815610f425b86bc9ba70a642f64dd197e20c546024dcf86ee32da138c66104e209526e6c055018a02140348dcb9b1e1ae26e4c0e70279371e18a82448ecb01843b24dc580f609126e1c5cb0c2e183c335866d1b8505860b0815b1715370e2c0841d0bd9370614982569b7f198447547198f721c626bfc73307311aee39386ba84ef034c13b8d7e91d7080414d8256903b2074082810911d52076434810d103936f614a82349a8b19a43d387b90f6d350e25c816b095d1cfe39f80689a1f0d741cb47eb8bce174a352c6a50eb51d9614a8d0e83331ee43b24131826219843f58199178207244aa834b05ee0a845dd41998cc207146dd81988fd719843f589608f531eac3d441318cc2258409884dd0fd70cf44aa4131826224fc30d860705d604043f581c91a8a059e0b38d429b731b1405544dd9782348c5d441318cc204c45d081c5033a066407784dd03c220d226ecb8b0cde181c30c810902c6057c4be8bb116ae0ef4244413185b2181c307866b1a4636e441a83051352196c26e897d02122e3407681311b77079c4ca4db98c0e183c335816b0cb626a46dbc30112a9137626e89949a8b2e846a28b8a8eab1ee43aa4db584ae2fca6b3c0590cc234a41158d6717791c2612486fd0df61e8c3d986f10e1235942b68db3856617642e74db18cc209541298027017634126d7c03700d536b633583529a470734691419b8cc2066a6d5c661006200cc5be8b95033703bc0d8819a86370b3419e831a9a3b034468e4da99b520022436c0d710d932fe65f8b589b5307246a0c2a51a81369e21080c09b4b10b42994da386ba005a6c6c419082e36326a2c0ef1a8936860578d189b3f17dc2e94d9d8ba2175c2ec840d0561366e06780748a7314e425a4d9997f2339c5fb4d9787c2361c1f38031010d36563d186f09b272e945c88b5f1b23055409e4d8f8f461ab26c2c0591b0936365f38ce717c9362e02b80ab1a92050a6c4c48d092e14dc5f647178f8a1c5a6c3cce707c22dfc1fb8c2c9b0b00cc0334cb18c0619a465887988cfb1f0c33e4cd38c4e334c3e1c66919621f0a6c1cc9d0ee936066168d5b187d35fe02580929afb01646b24d5b8852356a6bdc6bd0f621ad26bcc04d012d34de02080929a5b19bc020804303691a7e20d8d368d371ce4055869f0d8d1a3637686f50d1a1a6c35487371a591a5634a8d778d8202aa6bac0ab0d7a1b0434686950d521ccc696cd2d00d535ce05583990d8235c63d187329adf09d41294d6d9802194c5fe4d6b8dea1dc439b4d6980b2016c5f24d6783e2095a6b2c1f70459358e1ae83989ac30d7424b839e9abf009c12b4d5d853a095a6adc4a90a6d35660ac8d089aaf339c6174d55978a339c5e34d5380ae03240ac80ab0d7a1b0434686950d521b3c6a8c067000604f2158c2b10155353e0f080749a9b1ecc3844d4b883603026a4c6cf0f461b026a0c66106950ac636282b11a731a6c3864d35837206f45d94d2d800e0e62692c07900f62ef268ec1b31a31346e3d886ca9a13019c661c0ab0e7f347435446dd8f1e1b72297c2a102f31984297400980120d34607400982f200243368661054e09f4348c29d0a5f07241a54179839219840bc82a1069505e6348800904ee303c2978b6b04ea300c5f781f700b21cfc12c817890e7) (ReplayFast.packedGroup 6 0x38fe21383e49c7b01546158c3317ce10ac0658413052238ee2eb8e378ada34c270dc31509f205fc0c08079013a01541c984190e4210c406e84211ace2fe46e883e1018a00c406083e7010e0a146bd4721883213e403c809d0cde19b42a0842707c20f941f3802b06c2102c39080d10e46030414f8bfa8a8301543308bf9186636fc14f80cb0a81359e21086170c1e36fc14f8bd98b0e175a391c0790317032c0c547218cc20a1414580c104ae034c5f8454184ae2f9c0fd829117b20bf6055803505f9027605d80bd038a1c8c06480cb013a2efc5e487eb1c35027639180cb0192027405e80bb03961c847148c4d1ace198471d80bb017a027439180c901961c8471481c7176e310c71b8aad0922311c2a08ab09c6f02740e380bb017a1c8c06480cb0e4238a46218c31039638da71dce3b017602f404e87230192032c3908e2903920c5460f4e3b817602f404e87230192032c3908e291c7336fc6014e378c1e18641d984b29c53174c6f98c070bce30b26b3c723018a032c05e87210396032404e80bb1c5e174c6f98d6718591c860e581c9038e02746df860f0cc218641c984b90e4238a46018c1f062a2ab4719cc4d092e2eda714c7210e46032c0628e2d1c5230ea716cb890d3e310a714c1cb0e42383e27c8c4c9beb306c60b8b7d09f2383a6e8cbff16f22fec27c869f17f11c8630c81cb0c1e071c1c984b903921c8c06580c9013a36fc05e80bb0cc2174c3908ce31bea38b42f38dd11c523032716c661182e30fc18a8e29892e2ab26fac723019202f405d85d3039603146fa8d678bce2dec606869f1acd37d639180bd03960e4c06580c500ca30fc5c184f918660f841fd83c499c72fc42f38bfa8e4702740e280bd0176338c3918bc51be6386a391cce30e46071404e8dbf1a4a06dc05e80bb00aa38b40e381c9039638a46fa80ab0d7e1ecc36c8e351be6300c5db8e33183d38d65d58bf7182638ce073831503191b1e36380aa9c5b338c0e58e2d1c5d38c65d984f9175938be62684f91a2938b60e2809d1b7e349405d80bd19c6072471481b700aa1c8c0e58df501561af43d8874b0ba637cc2ec85e7185e30b427c84391c4e30aa714ce29051e304c6f98c1e9c5336fc5f98bf71be637f2349c7a30d25385e6fe8c1e9beb02f405d8e291a2e30bc6fa8e169c53174c6f985e7185e104c6164e199826306c67384f91829376e6cc84f917fd338e6718ddb0392307a671cce31bb6071404e8dbf1a4a06dc02a8dfd01561afc3d986d91c52071c70c8ddd9a4a37740c680e7176d38ae05e80af0cde19b40498099003e01341f284009c33077c0e2809d1b7e349467181b700aa376c6fe80ab0d821e8c39980bb016a08ec2b6839d0a423862714cddb1c35389e1f383e09c4b05540344e2382aa04fa710c05501561b043d1873306ae387e1cc856d0475387600e82369c3707145e84dfd851e300a671cddb0832338a6edc3930e4602f405d80650ba6179c6ed8415082230cc1f283610789376e6ed80bd0176175c2b681c5013a36fc02a8dfd1c360e741cc849706aa0d741f281c71759386e69281b70e661cd43d1878f0d821b44055828f177a071c5d280e7092e0d040a14dfd80aa02f40db809d1b7e071469280bb0bae15b46ed8dfd0e46174c2f385d9039610f461f4e1980aa0e741cc848d06ba14b470c4dfd8e9e1d443d187270e661b1c1cc80ab06aa0d741478de987ca2fe26edc1c51bb607245e04ddb817a02ec2eb856d036e01546ed81c9038e2ea40738497073a1cd43c786d102b204fa6edc1cb0392306a391c7231bb607246024ddb813a1c8c05e80bb0cd619b46ed8c0f0ba637cc2fb8c07082a37a46044ddb813a1c8c05e80bb1bb6301c6f98c0e9bf30ce46584de5851e0c540098015031a0f541244ddb838a02746df8d250e462fc414781b700aa02ac36087a30e6602f46f2839906aa0d746ed4de5817a02ec2b68dfc8e47071404e8dbf1a4a06dc05e80bb0cd619b439185d70ba615b42bf85d90bee10c46f2828b038e072c6fc8d75038a02746df8d25051606dc02a80ab0d7e1ecc36c80bd178a30bc5fb8bab062a039c0c682b109f2097c6c38c2a9bf319ac33685f7017a386c61784171bf1386e335866d0bee02f420c84151bd230da6bac0551ae937960e58723013a02f405d85d70afe15b40e28dbf1a4a06dc02a81c703922ea47058c131836125c20c869b07391c8e04e852f183e02746df852f1c16071404e8dbf1a4a06dc02a8ddd038e072c5db8c4d1a2e02ac361878f0e4637941a24e19817a015461b8ce707ca30bc1aa83989c2f339c61b4e15892e362a709cc31082a30ea708c6bd0155383e34f8c149c1b01540374e0b9bee0a2c5f9409d838e0272703cd25177a38160fb8d309aab105c20c8d549a3f02ac68f82b29bdb105c20c8c1519ce304a6f0cbef0522307a6abcd57186d359e27c8c088d6302ac17ec6bd0f621aa4035422985fa0be4658409d813a2edc04e81c51742072c5d980bd01762e8c6f0822900f206dc02a85d70ba615b43908d3105221ac2698cd3104591c8606480cb174e179c5d746b182f22ea2114c0bb0cc207c40fb8257174902767038e0b05f61ac41148d67018a072c04e41398e42381204ec2fb052206dc05d8055013a30345c2815904e637246978bfe813b039c17d8291017601543308139062a))) (q (ReplayFast.packedGroup 6 0x30345f6825f03ee09140358d8f0df90abe21383e5004a09866fa85d2845301e402a80cb082208a414282a5183606ec35842298822032c2e985d70bb215b421c8cc102f5022e0c0808500f2015461b808b084208a4142829905460a9414f8c0d17da306c5ff80c903ee06ec1308c2f055e0f4c38442af80aa02ac35e87b1075a1aa46d78c2684c310546988573189108a60458421030230dc0428079013a174c2f38c0d03162ffc1148d3500be33d2114c2870192175c2b68055030630bc6f98bed03ee359469886f107a61e8c37e82488307032420a8d748117060461b84f309f62d3c042807900aa30fc065840f011602fc142829905460a9414f8c0d17da306c5ff81f7037634c4055856d0d7e1b042e787b30f46176437d86f105620924694826104ba166c114408b830230dc61f840f013a19840c1808b17fe0abc0dd8dec855f175c2b68181186e103c065807900aa0be460d82af05fa30bc6f98bed051a381217ec40f00aa358a17cc5d70ada103c065807900aa0a3c05586bf0d821ecc3d186d90df61ccc3788de502f630bc6f98d6517d905ee02a83988117174c2ec8181187e032c0428079013a015433686611b7e094c12b8bed04b2008c0fd80c10582303414182890562022c0bd887e8307060461b8c3f013a19840c18dec855f30dc20780cb00f2015439987a30d8202ac1438e46830706042158c2f06ba02cc20780cb010a01e402a81bb03062ffc14780ab0d7a1afc36087b10f661e8c3a586fb0e660e642b685d10bb210e41f383d107d20fac1238c27170a09646bc418380aa19846df825717da07ec14882fd17b5060603c81bd03060a1414c82a3054a060470c8c0517c61b1460e4181830210c40c1829f05460a6414280bf09e213dc27c81bd010a01e417c8ce707c21a7c1f283550ade1c3422580550b9e15b42b882af17c915c602a84190d2a15c2386c0c9018a2dea2b8c0551afd15be27c81bd00f201546e88d99018a00c420c86b085f30a7c1518299050a01545a58bf918122f9c06481f718721b1461583ad184600dc03586a90f621bb437c8d65045609142b8856f05f2098412e8cb08d8b032420c85731ae90abe0fb85cf0ada148c698418183060a9414280bf09f2060470c8c15182e0f841f387228303060c1518299050a02fc27884f709f206f4042807900aa06041578ce707c20f941f383610d8a15b42e785d90e1a302c6168c250192106401b86b08e1b06f403c80550196104c05586bd0f621c2e3a584388d8b06f403c86c5181630b40648e1a8d8b06f403c80550196104c3918e0517c90abe02a8b4b186630245f380cb082607dc0558d310d7a1afc360856d0f621ecc3d185cf0e0e1bec37885d9055e092411585af04ba152c114418389f206f403c809d00aa060c21085d30bae17642f3856d031639445fc8c0901920a1c159870b0e1a1e8c3b886f10d8a35940558be7083237cc6154183813a19bc335866d1702174c0c183e107ca00941b080c11c96102a0c1cb810ba6060c27c8c15069a19ac33685f69703060c27c809d0cc2109c1a58c14830702140c187e1813a108433080dd0fc203020c5c66104ae008c68f4183813a19bc3368183084e0f841f280251c9d060e0c0828f170213e40de808500f201547188c3301ce032c20980ab0d7a1afc36087b10f661e8c3a586d90df61ccc0c28de31866104c06580b9016610ac615818b030609120c0c4f9037a01e405b8181084e38f601283e49703027402f8b81084233d26face3d07c1347e336866104a6095c06081fb1c892e0602f81bd010a01e404e80550cde19b40c0828f1702339c21383e107ca03042e983e706c2030c2ec840b01a637d46168c070826347a6fac1bd00f2015420c87231a3e302a5c0c4f9037a01e402a8c330196104c05586bd0f621d2c5c08de38ba617646d1c413019610f25c0c07909f230cc06581bd00aa104c05586c10f461ccc35f87b30df61b6435e87b10e961aa402f809d016610ac615818b048a060c0c280e10026000c1cb80690e4312340a9814a831701540f8801503ee0e646f18be68307067c337866d04b2060c0498099009a10020c1cc3308262e040418436830313e40de8079016e390c3908d98816f30cc2098540810b06040c18085031602dc1528da31835062e04e8661031637b61a58c1a9bd31764159418b8cc20c546d18bff0046095a042c17f030201e402a8de9031610c4724828505320a9414f8df517e637b460280c50062097c6bd80849c93062c210809d0ba63924728c3e107ca1144726c025018139266f484f902f2305270dc4191ae9062e6f480790cde19b470d842707c20f941f38361081601fc7248285054a37d40c58e189c9319b470d842707c219bc1f28361081600947264e1b9bd213e47244de989f2198418a8e1b0046009405b80b904ae37a2723c34d1819368e03c809d0cda198418a8bff1b7e0a7c1298e4304ae2fb461b81f103f60a445ed80351b4630fc2108e469b470154065840f1a6202ac2b686bf0bae1ecc215868f1b4630ba727c0c106c203442054e4d813a19ac2e980c11c97034c2fb4e49813a198460a82a5069538f622880c09c3713e40c08079013a19b433083151c36376c6df829f04a6095c0f881fb1c8630ac71e841d1c8f174c06085e71c8b03541414e438cc2390614f82570056) (q (ReplayFast.packedGroup 6 0x1c8e0428425013a14cc1f08449188505f6042809d048e10942998537091a0f941b0835507c20f9c6738255051e06ec03c805501561af436087b10f461ad43a587330d9e2dec610803702fa1c8c4308c07086e361c12f808890c30f941b0802507c219b414a856f0182034c664417d848e021421283e506c2339c04e83e107ce0d5429b848d04aa0a3c03c81bb00aa02ac35e87b10e961b043d1873316f6308401b86bf0f661a3c35a81f7002e05f421b8d96848f09540dd8085013a091c2068537169e21846158d5b093a2eb461a815b170230ec60fc2a31be52e065d6828f0dfa2f9a430c08504aa091c5a78315081e0f4c04e840d0a6614dc28f809d0cc22f7424e81eb197a21845c0815b18792f7665e8c2c970b185c30782990bae13cc2c34b4f882a10445a74247848e095414780790376015405586c10f461b3c35e87b10e961c1c19d8085013a0f0c29b848d0d8a2f743918b85011630ac6ad8bac97bb0a8c2e985d717ba37ba362c09d078614dc246805518621b1424e80e7027e056c6234bdd852a0a9c71485d317b7176421e4b85810a02741e185330a6e123412a828f00f206ec02a80ab0d821e8c36786bf0f661bec35e87b10e960c5428f872303ee09241e8808b0d8a1f842e785d90876114c5c0cd81175d1f8602a8e368d8b30c46ad8bb6811706ec03c808a87b3015471d43c3885210b4618424784aa0c54042866b0cda0f0c1ec8247187610b415185d30fc217da123c255051e01e40dd805501561b043d187330d7e1ecc37d86d9010a02746f286c5048d0f6612a828f00f206ec02a80ab0d821e8c37883d917ce2d2e1798d288787095414780790376015405586bd0f621d2c18a808516960a541238c3b085a174c3f085d9087a30ca123c06104aa0a3c03c81bb00aa02ac36087a30e661afc3d986fb0db21af43d8874b062a021404e8de507860bf421b83970ada0f9c1e883eb091a3874123853704b202cc216809717112d2e1c980850c2e183c1ec8c3b085a1a7e14c8bd887b3095414780790376015405586c10f461ccc35f87b30df61b6435e87b10e960c540428de50786027402a8437072e0f4424682490a6e07dc2168bee8787027402a869f05f3107c2168c4284ab06ec04280790cc20f641e6842507c20f941f3802b06c20f0c5a58e4304aa096468a8411185238b417c80371b9602225a5c425013a14cc1f083cd1b3210442248bfa878710941f28361067601545a58dbf1c8637841e14b7b80aa0e5a5a5c09d084a0f941aa83e107ce0f3402a8d9916961cbc39987b10f461d2c360843701562fec14282af1bf92d3e65e8c329697027402a869e8e47027402a8be51ab610a45d1853701ce123424e813f02b62faa362c0bf0d3f14dc246839689e710a413943d9810a13cc61d83d9180636fc5f7833b1bc206ec03c809d00aa02ac35e86c10f621e8c35487330d3e30c46ad8429176e14dc07382fb091a362a34fc35d013a0154330839700d6123401880350a6e2e245ee80bf1add1a5636087a30de21af43d886a9180636fc5f7833b1bc2027402a86611bfe0a4c0f9806704ae08ac0a98023004e0bec0a48bb689e706ec03c8055085a13cc6df82a31be6174c5fb86c50bb21a5439787330f621e8c3a586c1087a02ac1458ce289e702742168537037613cc358869f0d8a356c24e818b17be2ff45d2870982b61bf617d8d3c8d8b1b146158bf7081e359c61646c5872610542088bf91ace30ca358c28b05222f8234fc09d09e610b40dd807900aa02ac36087a30e661bc434a86b117ee1a7c14f8e008d6310b429b848d037601e46ad818b17be022c5d2418b8cd619b414f85d3031617da34fc0550cc22f945fb829f04ae07c41164695813a10b429b848d00aa343c2a0c39317f2359c2a044f3885a185c30782990bae161c031827381b60302045c0e705f6362a042c085011631320c0c29304e5022e0c0808501161a5427982b089ef0d3460b44f3837a01e434f829509e61a7c14a84f68d3f1a7c14786b109ef345c147805501561b043d187330d7a1ec43a586b519ce30c460784f71c5a310c12f841b1c4e08a2358c09d0ade345c02a80ab0d821e8c39986bd0f621d2c6738c3109ee310a34ac08501161a5405f83e506aa0a146738d17037a01e402a86b10d3e02aa358c6c10f461ccc68b8055186214841cb4695810a0ac4042808b030206f403c83150d2a1a7e06280cb1c591a565f781f7051e345c02a80ab0d7a1afc36087b10f661e8c354874b0df61ccc1228695181e0be412f836117120fec1f1469599ce30c468b809d09ee15c6621856f8836037c27dce4d07c913de02a852109e30e5c21b835507ce0f8a0c0c08503020ac60048c1e8303022c0c080bf050a0ac414984f109e70324065870d0d3e302a278c08501160f941b08d17037a01e402a83c381561af43d886a905f301546d78c28856302146014181811602141588e3903010ac604e86610186032406280cb1ba2095c01180c10836302c1398b828303021419d8de10116345c0de807900aa02ac35e87b10d6a0602114c0310111060603c809d0cc2300c129825704b200ac0fd83e317ba0f9c1e1803501122e22045c4f91876021603c809d00aa02140c0808b19ce109c1f08e4307ca30bc1f38bff06aa0d846138037045230fc34f8b85018a0abc14282990546) (ReplayFast.packedGroup 6 0x1afc3d9873d0df61b640428c430d2a345406f831503ee37941eb8189048a0f9c041819f04b202645c440e59bc2185c307858b18621afc3d986fb0db206ec04280790cc231345a88695062a07dc55a8189031a0914559867701ca03ac0748259067216bc2ba8cb1173e069468e8b8887b3027412a82990ba6018c2f3873917d22fec14881f707b11b1611486c51bc21c825bbcc31083a310a390cbef037601e402a80ab0d7e1ecc39e86fb0db202143308c4d16a2310c34a841b18760c540fb8de5156a06240c682450df30f5c2cc859b0cee144407580e91bf11b160dd822900f201542138421085630cc5f48c2d06ba0a4405586c10f461ccc21b83988a8305ac0a744378ae63102114c541045210dc61282b08a8308a404e8541081a10442078c071a2915060dd822900f2027402a854106ab14dc2468c071bc202ac36087a30e661b3c1aa86c48d6b0a4c060435580aa0d522a0c229085a37845f780790376015405586bf0f661cf437d86bd0f621aa42168429084a02e404286b518561be42a083d68d6b01e40dd805501561b043d187330d7e1ecc36c86bd0f621aa4042809d0d6a0c540c680e10026000c073839700d21c845db46b580f206ec02a8695015508a603c82290d6a2ed45bb8c1b17c6304c0de80630562027414c85d30bae1ce42b68bf3051a21c25dac413081e355a5bbc6b516ee378403c81bb00aa02ac35f87b30db21af43d886a90376021403c80550d2a0c540c6800300d52dde0dd8079013a015412a82990ba6175c03185d90ada1ce45bb8bdf051e12da5bfc74b08792dde0dd8079052221c602a80ab0d7a1ec4354806b000a34c239cc66104a60b0616080c08d6b08a435a8c1308560ac235ac40d0452021403c805503761ad46f080ab0e471c8c35f87b30e7a1b640dd840d0166021403c8d150d2a0f5c18a83e707d20fac0c48c291712067c02680948e471af43d886a90a811ad60dd840d017e01e43308427085630ac5f2829101561af435f87b10f661ad436c86fb0e7a1be41eb80071bca2fdc0c0825316fe096404446f9852202cc03c83e707d20fac6108b7f030201345fb8e09012d150602a8c2684530e4c114825505620e4c11482551bc21044042807902ee027402a81bb01561afc36087b30f461b643998355091a036c2a083e5004a00a4060829302a237722a0c6c10f461ccc208854102f62fbc35dc573189d15061ae8c3a86ab0e5c1aa835d07ca30ea114c22918362f8c0de82b10822021403c8055084e30541ae854105fa15cc60e45418e621ccc3d987a30e7a1b041eb80ab07d60a34278cb7d03022fca114c411072610c403c809d00aa06ec1148de1085e02ac35e87b10d5213c42468e3310e21502278c6c10f461ccc35e87b10e96104402a84f0845306ec05f80b9082201e404e80550cc208a424686bb01560a3c1488bed17be125c247825717462fac013816b02951aee114848d084e10441c98431013a019435f86c10f661e8c36c873302fa05ec297854102d60f222a0c0b9029d08a621381bb017e104403c80550cc21be4055828f052215045ef835d0302094c1cb8b7704b21ce41f586bb04511be602a86bf0d821ecc3d186d90e6605f41cb452f8a5e15cc5f68497174514be6248497176905f60dd808500f2004c1ae818d062a1502042c08502fa14bc06480cb18460d3437c452f8a5e0214391817d056213dc6608cbd19853306042817d184614be297872302fa3304158809d0cc20a8c60f834b1825344e26784b4998305f466082b09a1f02ac6a4813e998310c439180850cd619b46128cc1050a367a660c08502fa1c8c61284310a5e330c6098cc119ce103c60a4cc38cd619b41528d9e998314bc042809d0e4614dc0be807900aa304c6ad849d175230640dc815b1985309604e8c078a6e095414c83a90bad14be042817d180e30942978c22984b05f461282b0988f11241f04c3d86aa0d741f28c32984b301c1c987231849309e003806a984b05f40428bd9054a308e65e8c1697b3185c3078bd8980f021404e87230a6e12340be8055180e0ac45a7c2a3169d301e042809d0e4614dc246817d0562104402a8b4f050a0a9414f8bf317c607dc5ee839706aa0d741f28c1497bb1cbc39b87b10ee21d2c37a843d045a17642b685ce9703036c5a54b4f8822174c2eb85d90ada2d3a27bccbd09ed2dee68980c0969f0e74660843c8e4705f40428437885a0ac2123c03107d6021c35b87b30e9a10da0bec085013a05f406180c901961be41238723169632f43918c2d00c62e146214723883e10a46164247810a05f406580c90df2030c04e82470e462d2e030829501811c8e1c982551a651be665e8c0a8d3f2e0c0c08bfa855f300c0c08b8884ab185c307869e848f05f406582f9010905f6042809d04aa0a3c18a8247079a339c212853302fa0abc4308bdd06db19ac33684311a2a0d6e1518d9e855f021421283e506c2339c6108b49013a0d5401283e107ce0f3428f807917ca0abc5c28c0717ba07dc01b805500d61aa435586ad0f621ecc3d186ed0df21cb43a7822d049209141b6836f087e152c2d7825d0a0e16341ad42af879a34520bec17d010a027412384250a660954335866d08221c8c5a582a310c20abc6cf4b4b884a0f941b0809d0a660f84224828f00aa2fa4612803700d61aa43d886ed1695)))) (q (q (ReplayFast.packedGroup 6 0x67401382570a5e0a3c385c29117bd14be1ae807d0d8a2acc02a808501561b043d187330a5e0e5a21cc031085a1a6c20686c515662eec1488085086f15cc5e740b78d8a2acc14c8031013a198405b8bc1033a0084139803109ba2f04330809d033a03bc5ca81551b5604c402a840d084e10b42158c151836218460940b78d8a2acc14c8031013a198421b80b717920d560ce802104e502de3628ab3086e02745c086c5156610dc12a8ce700c60d5414c85d30bae15b405b828f00f600c404e8055170a1a6c5da80ab0d7a1ec43a5843910e22f9a21cc5d90d8a2acc018813107a210e21aac2990d8a2acc21b85d30bb202dc147807b006201541c9841104aa0d5434d80ab0e161af43d8874b1b4610e47138c36956700c404e80c501962e0c45e8bc8886f00c4216869b0856109c20680b9016e0a3c03d86c50532027402a866101561b043d186cf086e2d345598bc90d2a348c0ce8baf01c203bc24b8e2317352d36018809d0cc22f145a4c19d004e36f2559c031013a0154330870b178e30dc691819d175a038407784971c462e6221bc0b700f60a3c018842d0d36103402a80ab0d7e1ecc347842b084e1b1414c8ab30e762fa421b8c32956701ec0188131013a01543308bc517ca30ac0ce81f707aa0384077801700662e5a39dc031085a1a6c213840d013a19843858bc7186e2f9c34fcd23033a2eb407082fb1c2902de3628299013a1a7c39d8dbf17f602dc5c08031177a348c5d28661013a06740778b9102aa00cc0988055084e10b4215872f17fe1c8c430c3d500d3125c03483970fd70d6435446c588421b1239dc69f053200c404e873b04aa175c2e98063072615b439c8d9917f62f7c03e840f052213cc34d88708e771a7c14c8031084e10b4215873b0e461cbc34d8291086d1a7e06280cb0d3d10de03e840d053200c402a80ab0d821e8c399870b17921a5421b8d231ac22eba391c031013a19845e2872317ed1cee018809d0cc22eec3918bde8e5f00c404e8661178e2fe4391cd5f03391c2e018813107a2039234dc1bf03862ecc6918bcc81cb01f402a8085015615b435e85d10f621764385408580aa01f434d82fc8063027401880c30192032c04280e518160024152842116f503961a680858e460ac4330808501ca00c40648723181e00c406282af0e471c8c21086c51b591c8e01880cb018a032404286611816305c072869e8daf305c3308be905e62992018c03100121b5c01846e180aa02ac35e87b10e0e1f846d94031806236b236bc09d1a8115be18a82fb14c913de02a8d2086b719ac336835a87b3303424b8ba681cb0c544ad4031813a0a9c0728061052a00c420680b709ee38a468b809d189a13cc1ec44f7816e103414a8393082a106427b856f0d8a384a27bcc3f1866218429940b7881a10442078bb51a2a14cc60f8861185500c601880b703760d3427b806e816f02dc01880e5052a0184153809d0dae38a437046d796ee10842158c2c816f0d3403c80e51b7e0a5401880b70dae018404e86e18182037c62146d7854e01542e985d70d8a338c2b68c17187a0a3c6b940b7816e00c434a82f918991a562168421187d02de01880e51b7e021402a80b71c2e0ac403c805501561afc3d9873d0df61b6401880e5052a018404286610d2a0c5455a8e21031a062433b8c290026004407580e916a2310c298824518760ce42d7859b0e420f5a05bc0790cc2109c2108c33182e2d345fd835d051e0c540558ab50d7e16642cd86770f661b6437d873d031a02dc0c446ad8a6e344c2994355813a015429b848d169d00c607282950062018404e827280630d3401842438cc22ac20bdc2bf012d00c60bd8031037601bc2148c12806300c415880e51b7e00c470b807900aa02ac391817b806205ec0bec1bb056105ee01882b101ca36fc0188e1700f2015405586c10f461ccc35f87b30db20a5403080850d2a0c540c680131c3d00c60728dbf010a01e402a8661085a109c215806f0062304c5a48bf7185e30ac18a828f156a02ac2cc859b0cee1afc3d986d90df61cf40c4818d1bca02de1eb8511002203ac0748df9048901be0dd81bd183500c621680e51b7e01e402a817b015605f403c805502f602ac21380e5052a0184042809d00620a3c60a835d00de17442ec8b7f0f621cbc36b873b072e0f6c2468497091e090c5d48c19031a05ac070814a80df0d74042807900aa15b417e872f0e621ec43d986a90db21cf403583db0006090c0c6403181ca36fc03c805502f602ac042842708620a545f980b7006217442ec807900aa10f43a787510f461c9c35686e100d6000c19f818c806336fc02a856d05fa1cbc3d886a900de01ac0ac816502be00bc0188037174a2ff45c88b7917ea06cc2408cca82f7109c07282950d7a05ec3d8856d0e962f6c2e8417d98360a3c5ff417b8d821e8c39986bf0f661b6417e817b02fa3052072c34d01c908a61468d2881cb08a40728c1706aa1b1415847218a2232c2362c2990fd50d5611480e5182e108415840e584520274072840d06aa301c69943d9881a02742998e13188e30b21aac3551a2e31321aac40d04aa0a642e98ce70bce30fc20b8c3281cb06ec1148079013a015407282f906a9069615f825281cb06ec11480790d8a0f645f781bb00f2015411486c507b2378405580e5072606ec03c80550156) (q (ReplayFast.packedGroup 6 0x3bc0708d230726384c02a80a500fa02ac36087a30d9e2edc7198e23173d029602a8bf9175a2e6461b807b02aa125c68740858726019401880b71a46021434d87070d2a0be2042c06900ca378405b8661013a067407780e1004e183c69183550726186404286ad00ca378403480b71a460d54330809d033a009c07080ef010a0e4c709805502c202ac36087a30d9e15c403280691bc202dc69181610cc202740ce80e106aa0e4c70980a5018a36c40c5c25909ed058603e8c3a818b30245ea8ba707b201f46c540a5818a02da042c661017e095c297406580d20274032808500c208f2042c08500ca01a4018809d0cc2062c6918d47033a067c01080ef0e1a0a7c0cd80a5037e1a6c3838ba717162e9429b849d006622f45d88b7302c2097c6e6419b80ca02740cd853300d20214693818a833701a403280850316348c04e83550cc2067401080ef0e1a0a7c358805509de2f7c0cd8ba3171e2fb403d81551b1a3422277c06900ca02140c58d23013a0d54330819d004203bc386829f00521ac427786e10e761bd4397473b8b9e183c335866d0c320eac25983b30bed1bd60fb807b00aa15b43f08d65082e1bd45d98b9d0ee20bec0aa8d508e1b0274335866d0ba60304384c0dd0bed1b865d5870d172d13be5c8870d1749062e3588031013a2efc5e38bc5177603240c58537095212745d08bcb037e1c220c5c031013a062c5de81f700fa2efc064869b179a3554370418389ea13bc658408580ca01a404e8661030606740108085047b0d6c1518cf4810b01941c981831a461c1c03483550cc202740ce80ef0d62021414f823d0e672f9c397cbad17321c3617d81551a791c1e018809d0c1e1864356869a86ab027445e870c847b0d7420a807d0d62198404e819d01de0384691805501561af435f86c10f621ecc3d186a90d1e1b3c378823d06aa15c65d18b8f1b12388a1aac661013a067407780e11a4601540fb801700662e2c17d8d28847b198404e819d01de348c5c88ba506aa2f7a0c1c06500d200c45df8bc7051601f411e835b0546175c2b68183197a1a6a11ec35d082a01a40188bbf051603245dd8085053e2ef40fb823d013a14dc246803100aa0e5c5ee8cbd179108f60188bbb010a0a7c5de81f7082a01f414580c900aa1a6c0558d310d7a15b43d885cf0e0e37a2042c39317b101960348031013a015433080b9017e1034210842d08562acc34d80851a46067401380ef04ae1c8c0328c2b17562e5c03e815501561af43d886a91b0a08d45f2406580d2198405f809d010a067401382570e4603bc6918031085a1a6c21080b900ca08f42b685708e4737dc7058bf08ae32d3c5fd8c33181601ec0c140e580663892032c661017e02740348085033a009c12b80ef01c2348c018842d0d361084559840d00aa1ac4032807b01561af43d886a90ae203945f38bad06aa2e622b8cab317d22ebc5cd835582aa3612072c35d081a01a43588031085a1a6c2108ab300aa198405f809d010a067401382571a460384077806500f602ac36087a30e66351c0988b4f0e760e5c2b683d91b3a09040f38242810b00c4216869b08422acc215840d016602fc02a8bbf178e2f245e2828b00fa039404283e707d20fac2b68bc316ea013404b82591b3901a603482b100d202742b88723052a0d5405b472380d237842b8809d0cc202dc691819d06aa03840778293087301545db8c0317de06fc17d8d2f08710316018869b0cc202740ce80ef01c2348c02a8c03189a10e403d8d170da21e3c36180c501550d5633083548ae315c405c80690e4602da2b8c74b05f201a43a580bf013a15c4018869b00d2378405f809d0cc202dc691819d004e038407782570a5e0316062817a8a5f103402a852f00cb103405f805500ca1cbc5ef8ba500fa0bec0558d491b252d3e065840d017e0154042872f169b2eb45cc886180f600cc0aa8d088e9701a405b869501721c8e330809d16911a5633080bf013a0674013825701de038469186950d3f06fc5db46959bfa032c2068055180614be03d80ab0d821e8c367843997de01545db8b9f067f0bec6c8417b917a2e2205bc03117a101a6018809d0cc20a643628ab3016e2f040ce802104e600c426e8bc10cc202740ce80ef172a05546d58055081a109c216842b182a306c609835d00d102de05b833f053205ec2e9433f853202dc2e9809d04aa018c2fd417b80c202742fd40b7816e1b145598031013a183c3308619081a109c216842b0d3614bc0bd8bc90d2a30cc691819d00fa2ebc25c80e1092e2ab419f84388a5f00c4216869b0856103405c86c515660a6404e80550cc21c8c5e2807b051e348c0ce80ab1756038407786c1172e1e8c0aa86cf027a2d3417d8be482f700c4216869b0856109c20680b70d8a2acc14c809d0c1e198430c817b0e5e2f1c61b807b051e348c0ce8bad0972038424b8aad08730cf46c5417b887236fc018842d0d36103405c86c515660a6404e80550cc205ec691819d004e0384077823d0ada0bf40428735051e1e3c5ff8ba517221b4424b8e2282f710e46df8031085a1a6c20680b30d8a2acc14c8bbd051e039404283e707d20fac2b68bc316ea1744026817a887300c4216869b084e10343628ab305320274330843917ce1cbc5e38c37052201ec34f4439806210b434d840d0532027433084391a46) (ReplayFast.packedGroup 6 0x21415880850cc200c414982570046060411f8033072613cc0378069007230ec045c66d0cde101c0408bef05f6310c1578e2f07d629ca037c0df083a030201cc0310cc20a4c12b8023004e0312019c1bb00f2021433080310526095c011803300de022461d82930cc2094c12c82571ad207c411f8079176e310c1578dff1862039c01c406f810a30ec33080310526095c011808500f206ec03480d9018210bc019806f0116328419e824280df186430784b91c1e2a1c7198c30806702147098d690cc200c41498257004e008c1298259030209c40378089006603160b481488113037c20f80c080df021433080310526095c0378068810b00c4044842b01090226330829304ae008c39c85d2810b00c430786610526094c30b82bf0b0e174201cc35d00720fac0638089002e1a4c35c40818cda19bc20386611c622ebc5b983eb154a0cf45394033801200cc5b1406f804e008c3078619029205440b684ae806700245ae8b6516b62d4c148803907d6031c6bd8088806300cc018817d17a100c60378bc1037e1a6c0188ba080df06ec0dc806f175200c66ad803080673494019808517a2031407582b1187601941c9806901b202041798154811713e471882fb17d9020618a86610ffe299453683d309f22edc1ea80e717de31341e181f70a6e123404581430da21b3c3c787a30d2e1bfc36d8017048a0614017808104b2067c0498b8881d7021415880c5010a2f44019831501d6053c0aac2f51745053e17d8bb681d7183c30b858b0cc229ac5f786bb1861039618a860f0c3212e470780e4818b021460140b787621002042c03300120a640428bc1178e2d645de805d01b202945dd8ba105f604c42cd8599168e183c330861900622f1425c8bcd092e298c543867706160c4c0c14085853200cc04280c500c610ac2eb80b7075214da05bc299016e03a606c80c0818b183c30c8031097202dc0628c1517c6304c60d8ba9092e13e417b8a86818b1864307803109721b14330831501ca38c40628be7185630dc17d849714c503963308a65155a090c0f5885f02760bcc5d140c58c32183c25c866f0cda198471884f917da30bc17d8a6d14c60f442498a61188a0ef420040b7801219845ae8b5716c232fc2b74085853200245af8bf317f22f7c5d2805d01b20bec04280a588560302042cba50c1e18640188bf709722ffc24b84f9150d00ce019806902d2017c042409d85e62fba034c00916d500ce02f829901b6030402f80090066021c5ac4033885a01a402f80650012181c30d8661013a00cc60d8bed16d20c540b4814905e60384076884b1bae2e7417581051401027602f800916c6021e0b480858292006c4364033881a01a40328d2509f200cc3d9876f010a021c2468528810f05a402f814e810b13e4216840d0d8a017c004866f0cd619845b08315156214a42a1848d0a8100ce27c842b085a1034362805f0e7a021c0b48033182e304c1ae83d707d602145be4033881a10b4043873d0df61b6427c80db0d8a198418a8de50dae00cc55a818d03120f5c12c85af0cee166c07580e9033e144419c83eb1a6e2d1465840878e7a1bec36c84f900122d745b08b4303ee0c546f282490066063437c818880d3300c0048b5f01b2017c14c816901822fe43628bfb081e2f7c02c800916be0194692842d085601a405580c716f202160208d9a80d32fe45fb835d177a2ffc27c840f00122d7c69286bf0f661cf41eb83e907d62fd45bc80471b350196032828f051a2f8a032c70b17e500ce122801103ee06345f384f917d900c62168254801300c401982a5001100ce0bc8031806202743308033178206740148065182a0f9421382b080cb00c40198bc10cc202740ce8021004e01945f18c990561019603e8031006613745e08661013a06740778b9502aa351c0cf806906aa36ac6c286ab0f661adc03281c11836308c45e8b7d07d6021a032c0690066301401884dd1782198404e819d01de2e540aa83551b0a1aa43d886cb0d7a0a2403e80e100aa02ac09f840d082e123429b8c1a806701a4018809d0066339c0328dbf0e46021405b869b084a029438340b7813a198406280b7033a0d5401480ef07ca103402a8c03176e21845cf40c5806202966918bd0810b018421382a304c20d6a032c06900661ac4032809d0cc202140ce802907ca1a5420d8c42810b1ac405b806599ce00c404e8055084e390c1f2802906c234145e18bbf178a2eec5de8037019201ac35487b10dda10dc6b2403380ca02dc691869f00ca02946df80b70cc202740ce80ef00d20d546918dfd010a01540628bad17322fe4019815500f60394055840d06da345c6198cbd186d039602a873e818b01940528dbf016e198404e819d01de01a41aa8d231bfa015403e80c502c202aa062cbb70d7a1ec4354805501ca2e7a052c065016e348c34f806900ca378405b8661013a067407783551a461ccc0328de100d202dc05280c502c3105c1ff40c59b6201f4330809d033a03bc07083551a46015405586c10f461b3c062807d0315031602a8ba717260cfc5f040a58cc202740ce80ef01c2348c21c408580ca01a40428dbf016e348c1aa869f016e198404e819d01de348c6fe83931c26015405280c5169a2fe2062c09d1a460e4c30786190d5a01f404e8d47033e0be4123817a814b02dc330809d033a))) (q (q (ReplayFast.packedGroup 6 0x18b4173447f8c5611fa23ec62b08f911ee315847a87b701f41ed44798c5611e226ec6290abd122e3148558891318a42ad40eb8c5e03aa243c7ab0f3912163d5877885f31ee417c44838f62384221cc7290e3910de3948704885f1ca437443ff8ee61daa1f6c7730eb50fae3b9874887b31dcc37343d58f2e1e2a1e9c7970e8d0f0e3cb877a858b1f1416243ab8f8a1e121b6c7270f050d6e393876086ab1c9c3a8433f8ee21e02196c78f0ebd0ca63c78714855f1ecc15743278f661cb2192c7b30dd50c4e3e0866886171efc33442f98f6e19a2177c7b50cd10bb63de866885d71eec33442e98f42180a172c79f0c050b163cc8602802f1a7400b42af8d1e005a147c31503760a3c1a2422980b208a2149c0e700ae247a138c0611b79098602e886c84bf18bc32e42558c5e197a129c6310ac9092631a82ec848f0184651423580c208d211cc061047108de03082368477018411d42458cc20c9a121c6330909052602f814882a3017c0a8414d80be05320a5c05f029508f63188562846718c42b541a58c62159a0d0c6310ad1066e319848a831718cc24341898c66120a0c2c6330911060e31a82ea830318d4177417d8c5e19620bdc661065905e6330832882db19841924075879a01d20b3c63519b505860308c92801300245b3415580122d8a0a7c2a51b4d04e60e3805f02cd04c63cb8702821f1a2465340c580be071c06240eb89aa192432b408780be071c04340e59a9a1bea01dc05d0075031e0dd805905f6372205bc04100ba366a05ac063075502ae0e5853681171dc439240858192299a040c2f71a7901d61a6802280d31c9c3a14065808a33a201dc15300e900e62258400804719ac1a9803900c2008c33081c5169100e63308023038a067400d80211a8e036c00480391a9e2d8201cc661038a067400d80211a8e06b406d88bd02ee04c46918d4f001219bc3368b5d16c62d5c5aa82fb03c2055c5b588530d8a0f44203884c804736b401c802317a200245ac80610c0e186c307866b01b22f3c3b280b51772010403a817302de2f2c32d82e9171a194c1728942807300e40118dad00122d843b28bd700c2035c3368dbf00ca0a04020807502de2e5417282950c36183c436823b0c0e0ba40b98c19175218640ee8b4b074e304c25a8493126900e66d680231b7e349401c8e17037600ec034806504b201843b2866d050201044368dbd03e2371c37d87b30e3e0c5404083451bd62eb2040c02300c200e46df81bb007601a43b2866d00ca0a04020886d01b601d46de81f1052a08ec0f081dd012a2d2c1f3840d074e02da032c0db052a018416280ab00c900ee06d80231b7e018400486070c3619845af876517a60204020886d00ea2e940a9816f00ae039c6f38dc905d22e44365803b05ca1ec45008a070d9205fc0874081804636fc5bc800916be2fe406d82950cde181c30d866d0eca2f4c14082e9058a01940218d2d008e2e445fa840903420b941f688a480cb036c14a806100ea077411d8dc3169500e606d80231b7e018400486070c1e19ac330803918722d8c5fc80b5062a01044368075175a05cc61a865b1bd6194c5374039804600e436280db00c201940428081016a0104436807501160f9c6de81f1016f183c30c8173096a0c5414781bb004636fc69281eb03c214b469b82591b8e1bec38087b30ee21c7c36f8741068a02dc71a835d07ad02de17a8e30816b1b14337866d080e018404580ab803a36f204ec1c70181022e30b86070cda1d942b280390d8a036c030866f0c3201d40b9816f1b7a12141e0802b0721020618a808b062a002406d866101022d2c2168cbf12b5022e00486c516ca036c337866d0cc22d4c20383eb154a32fc0e5842d1695021636280231b7e0024337866d16be2fec0428043008a01046968d0d008e2e445e9840716f22fd41f581a11802155c4704085801236fc5af803917ee036c03086070c1e19ac30c886d00ea2e940b98de717fa196c25a84931ada2a32032c415081e30b201cc42b183d00ce14f85d680631b0c05540239b5a008c0188bc117a22eec1488059178e01f40db80bd0176198436285d7179215b420780330302095c5ba81f1007100ce5e386c51792103c05d80bd0bae15b412a8bbb00122d640db8033018e02145ba403385220164703403180620ac40188c1500122d84019866f0c0e185c33686c5182e3074032823f04e206042788bd70aca101c1f5896b0762155c608406580ca00c401180bb017a175c2b686c5182e2f8c60a800916c200cc0458b7d010b010404281d919d1021602086c5015e19bc33680848117103c6da805900f206dc01cc0c71a6100c601c8c3b0046072c018803900660e4c04e823f0302022c1da806881170e4c045409d98060c5404e86611c5e299201cc023036e02f405d85d70ba615b401c8be700b20a440e38bad05f602d40fb82330de21e8c09c40b58cc206945fc4039804602f405d85d30cc2069401181cb0071021605b8094807300c436280330726008c01c8081817a02ec2e986c503b60afc71540398cde19b40408407010a0c5417a8038810b2fec5ef8b791bb60fac17d8a72807319845368a6507a22982019c023017a09541588023017a095461d8023039600c401180bd04aa02bc05d80b50cc203940348c0304ae00740ee80748063071c011c08517a2) (ReplayFast.packedGroup 6 0x2a9224dc63b0935206e1998a6a8e870a5440d418d837a0632248c1c109211c8e2d48722852f0a5c3a1449988ba12623a5c1cb0e9518660df86188abb1a142ae455b8b7e156a36cc5130db129960e88a6490bf146c42f473b8b561cea5a6c5a90f6d1cf62c6873c89e31a042784b47865e2d1a5a2c5c10b7e2d340598b45012d2d362df83e096930d840c24b4780f201ec34e4b45803e0f8a1e9c2ed07a60fba5a1c2e109112b6e3208678956b13240c44ab389ae12c2558c1f904712ab606485288cd30b3c12240d586ae0e6a04cc0d5013114a63348528826b013c09a48dd8a0e2372552c36b0e752a1e5438aa50b6616c456c4aa5950e2ce42db8ae2950f16a42d685ab15b527764ee85b515fd126e25e845d09352376287850d11b929be289824282c7058c62a4a6d8942340a3c9c5b109ba1e4c2ef4659819e1962535c50b19f5299e34385f28d170804345436f807e155c1b74a65884a14ca2e8c8791112083443d45cf8b9e02fc2e844b7851603342ed84b6809b01340494a6398ae05646454a618b6e122a503c1c1092e04fa4adc23d0c3a061248fc1f304552386031805f0c3a184425c428d83ee14ba0aac28d1af901d603a8154917b15242d5848890db153c12948678c3a184425a45898d0e1f0a2c2c5890c221612430c6370cf1217e2e38091081519a600a80050cd121362de823c8fbb117423c46f98df233922cbc7df0f9e0bfc3ee43258b8a08ca117c54f0b0d083e0f987310e6e0c94680833f041e08bc180859690371a643ffc01d046902060ac80808a5314a411645f5816602c42eb448199fa08d20c6c4f903190e46028839109020f222f8c5f10ce217d23f5c2ed07aa16723b4c3d50ed11f861e6859c820b1f84082881b021223a2082c105021a219a3f0c847115a041c51747cd80be03023e2c06101811f0e33086748f8318e432a47bf8a92122a3dec1c901cd11c62fe847109dd1eee2a7823c8f730b4c08c82488f6f152c2ce47b58b8e024413f47b386ee0e1c016409b809a026a3c9c4850f251ec632387ab8d0605f23d1c68309c61df2303c60700d51e8628781070eb91e7e27481ee8de31344378479d8302040423e42e985d20fb423c479988f60fb417447978b7a19d23cac2f90f4e1e3e31b86548f17187c672471387861c4a36dc513098e1b6a0d4c313085e06a23c2c54909111e0e1e884fc8ebb117425f847a8933143c322813b097e041c24c875d08f51e0617686a30bb91dee3ca82ec8ef31364378477387aa167a3b8c54b0b5e090435f859e8edf1f0c33d46a58d4a11ea3b5c4870f911d8636582ea8ebf1bd423c46ab8c4e1aaa3a6c2950e991d6e17787170631081e10382090c451d46311820906551d360fc82368e9714ec29a474980fa105c24147478522070c6bb4195839e0c8c0ca47458c7e19ea3a1c0db0e830724060473f81b6072c060455981ae156239ec5b10e211cee2a484ee8e73177c35187ac82b731dc0ad8c608e6703740688c748e5f013c09940e7853a0302071c0e301ce318a396c0571a1d1ca605980b10ba5039614382ab01ca3712393c1cd01ea0542392c59f067608fc0b6472387fe1f343b483d50b3a17e433c45238a4619e238fc9411286164c49d471d993a19e238ac4e904a91c462a384888237046c0c1470d86ea00b2385c12303051c1e28981888e0b187411e470387aa0b02380c6830ce91bfe24287888df716f42fb46d18da20fc237cc61f03411bd61f6830a8de319243be46ef8eaa1ddc24585fd08f11bb616782488dd70b3c0c146e98b5e1b9e17783ab0b411b8e1c1819a8dc31a242a146df85da0f542d146db88ca090a36cc4db03111b5e31a86748da30eac3a246cf870633ba365c75708f51b26193874c8d8b1a1c33a46c3824e0612360c5530aa200b235fc3ab05dd1af603e807b058316a42d042b985720b02347c5070d1d1aee09482488d7304340d446b789b6150a358c7170dc51ab617782cb0e2e0c7a355cd450ca91a7e167816c8d3b0b2c18f469b83f6094234bc6550d2b1ea43c446938a92168a347c45f0a011a3602c87371ae234046bb800d045919de00d821e8cdf0f841f28361199119a61cc87eb00d5197e0e58cf689ef015c24b84f719be050a32ec0370cb7032403546598082025232bc0f50189186617a813c8afb088411182d10305124624881428af715ec2be86228c0f21cc11640c785f6031c69f822a8c071d9c27e45eb8e220b9a2f4c6a90d9a15c22cdc1d502910d461a886748ae30bcc114409d80be02722b7c5eb0bd219d22b5c349018115a614b81d70111159e0eb8566826f04bc09b80f119c9074e264846519fd053e0e9805f029d159e1528cce8acb0bdc149437187fe13f213cc2790ce90db611686ef0dee0c9c6ec836d06e20e6c25e85968ac7125c0a141fd83fa087a2afc35f0169157622985f68ab7112c2fb416f81ae05bc02186988ab3011434c454182a63832183c653060d14be02c8d308a53016c34644f7882e3582279c66119d901be031806e89e318bc663406b80aa01aa036c05500d913be314855c84570164115418780f2061a0c6c07903190e6e02d839a8733016c1cc439780b60e5a1cfc05b073d0e7602d839c845f0164117422d80b208b2118c0590461050e02b8142827f015c09f414180ae050209ec05702790f5e03e83d685cf)) (q (ReplayFast.packedGroup 6 0x2bfa403c62d157e2aa455c845f021a16c4175875708f612ec55b87af8a2a1124370476d8a9618fc3d747559c82112c5ae443982fe1a3c678869c863f039c18e82098412095c05f83e506ce0d8411e4209841207ec129431d847e0f34508862b063e0c745ad8a17148e22b40bf868f0eda10e418d8a0a863b2a9450c8a4911621d540bf876d08720c7419d8b62863f18ac17787630eaa2d6c18f8a17148e05fc456475594322924458817f0d1d1b9e21385ec8347095c01583e481cf08fc1e68661034618c407386e7021e2e7451646e78c6219843738755021e0cdc33188f5100e1fc44804755866e043c48146e78cc218c4373810f0cc61fc4522880714a11b9e31886e681cf02340d18661047e0f343aa862d01ce207435f897c903b18c40878af481cf1d54316808d01ce068c11f83cd103a22d435f86310cc2043c5ba48b58c6219841e688b5021e18b43f8898d100e2cb245ac661021e2cc240ec62d0cc208fc1e6881d0d7e18c40878b3290d3187430884ae903b18c4330810f1669201e31f85a50f2a0f5419d8b828f2b117c2a5863f0b4a1e243c6848707fe0b1c5ca868e8eab0f3411f808d01ce068c5be86310cc21d5408787948fe30dfc3dd47958d7e29523acc36904791d5631886610dcf043c52946df839a03d40cb46cb86d21eea34bc45f0f121e343ab83ff1731068e073808d0496339c11f83cd0e061494344823f0e0614543308ca90cea189430686050c12068c220844f0b52148c5c2833711de23a416085490b261e242428b428a4716a430286250dce148c35f86cb0d2e117c47b82c08d97145451f4523866e043429186df0d960baa373c6050c4a2e2419b88fd1896148447984cf095d113e11f844f0dce2e1419b88ec8dcf08fc3738b5f121623ec31b854908be168c3c4848705922322373c337021a2d6c2918b1f08be11ec3ac83d50b4a160459b4525884e174a291c4bb097a12bc587444f92220cdc5c4444188822c0418281eb10d1110665485230a4a110447c890908be164c227878f0f4e1d5423d81eb1039113e25d84bd095e23c2220cca90a2a0cdc08686e708be1e5417582ef0eae1d8c23d868f097612f40bb8543095e201c122844f08821ef23cac63708be16c43ca847b0ea632743b18a428fa30cec33d4795897612f42578b0c8dcf2c742d88795097612f42578b048a4b2d5c591890f08be0cdc08682eb05de1d5c3b1847b09fa12ec29084af1625148e5a083011545068e3818ca904b22a9451986e7034628ac3f88a35146e28bc16086370b260f543c387cb0f222184291867b0bba177c2928a38834732a412c8a41034622a43e888b5115a2d4c22f85930c6e1e341ea878707fe1f2c3c8868f09fa148c33d85dd0bbe06f451cc0cd051634820d1cca9034628e416086370f1a0f541ff87cb14871a3c5cb867a947f12ec22485429473291c5ac84bb097a12bc51c41a3949a117c16087890f1a1d5c1ff868f09fa068c290847b147e290a520ca4b1166296c22f85490b461e243c6875707fe1a3c27e81a30a4211ec5208a3f897612ba519ca5f14b2297452488b1146618dc2c9845f147e2e2c32a87a70eaa06645cc4a3f897612f42578a3e8e072e6c3168b770e062e145cec33711cd1c0e3168703066e241c47f890511ea0b0431b854908be1e2416d848691ef1e243ab82e308f51a5e47b82c10c6e164c34b46cb8bfa1b2a3cac79516392e6e5be8a53145a293c52b8a55148a1524160863708be1e241ea84870f9619ec1788a0897331a3c0d1847a81cf1a0c0734b9786762e560bb824481cf039c20d80bd01660af25c9c7910bb91e7e31f867887f30cdc5c242bd8cc218bc33a83f90a2a339c3cf83c081cf1a0c31786610cea0fd41f2801f06c2339c07382bd09d313a41e040e787ca0d840128ce706a60d2407380d7078913a61e284e90d312e46226866e811b092c34382bf14ce0f94012802906c22dfc0468b8f07ea17da5b1c68716c52e3e33086c508161834228856b0489023615f8a670cc202341fe80c10d8a2e361a4860d04892dfe0e2819694cf110c2138a6696c30c1441a47018c5e1c02486c68706a51ebe5bf85a58a961692373caa50dcd1d6e1f687af0f1d0b2e46b890d05962d843ad4b8b94ba2a9452c82f90b262da25c4cb5b0d7e2cf25c2cb5b0d7e2bea587cb5b0d7e2c3a5c1c7cb0cf52be6225837f07891ab63168af90d5a2aa25bfc4870f112df6313862b146d2d7615f8a66964f18b435f470396ba2d6c1768703164d2dee1bf81a091a30cbc19b88d096f30c045484b7796662dd61808a9496e70cbc19b88d68f2b164c3ca4b598a92164c5ac85a28f8322cc1998a1a863f0c4c176843907aa0c7a34ac6950f812dae37f84888d7f0b042d486be96d31e9c32a4b6786022d96182882296c70afc1a94b6196be16c448446ad8b621ab25afc5a90b56242a5aec5a90b562c9a50aca15149e22ac5ae8a5291970cbc19b88ca942328bc4538a1114662d7631485ab0a920ccc36f4b5b8b56152436f4b598d2a1e3a0d4c62b066e04340d44b57968216c459d4b55853e174a5a9c2c111650c7e2d185ff0a920c7c50b4b51942e0ccc4564b4f94320ccc4584a1d916a0ccc50e47a98f521e3a552caa514b216a452d4aa58b6216ac52e474780b21d1a27bc1c109ed031e14880c6810b0a240424a6b8b56) (ReplayFast.packedGroup 6 0x20042d7850f0c560cdc17783ab05f21f1c17586a10d0e043438982c90c860b9c374867b047e099419d81a902ee05e2400c3370a1e18ac1e688009007067c3fb86870fea200a3fbc5150fee162405f80bd14ce18341a686a702da065c013825090070cdc086850f0c560f3440185af05d61a843ab83010c122a422b7c0250cc217b42f783f508360aec2fd856f07ca0d24306802b04a205b2401c3370a1e18ac400c0e713d91ff6106810e8ff70f84213841b16b91fde1f2801f172207b404946978f2a0762082c50f033e0f3434387eb039e1fdc08285490ff6167419c89b10a1e1a5c25d89b30e07145438147fb8c56039a3fcc177058e0caa082c50f033e1fac0e78687020a0ce43fa89b4820b1fac287819f039e1fdc343862b079a0bac17787570ec61fd408247f78d0e1f543fac63107f616241f283f50dcd1fae343819f07c20f8c05f80bd0836109c158802b00522d7412884d3832e0d340bc41058a1e067c523845f09fa293c2908515089a1a1451e85430976134c082847a8e87125c63c47118f121214388469d81b21d0a33ac337021a143c33a869c8883143c22047e9867e1cda3c6c60105cd09ae1b5850d0f121e3424283eb14d609ac1f847d98a1a0bb23ebc50d0a491f562d585af13691f4e67985d68f5f0c0453f47959ba617da3afcddf0bed1d5630f84f28e5f18ac3af471b89761df20d3c177034d1c4e54f87b719e62a6a381c44d0a851bd622685ec8d8b192c1d484ae8d87112c2f646b989760f02358c5ad0cc514961b585ad0c560c2c1758b5b07d612141f8826514d50ff634385ec87df148c08683370c560f741e6869d0a4a020c1fe8b3b0cfe0c2c1f583ed07e20fbc1b4843101d60f0458684bb08ba11ea1fec62b06d60ff234ec5230c56274c4fb89ff06d60c2c1f6847f08fa12ec22d845d0d5a2792349c52501060c2c1f5830107e20dac54e45258a46149456c467586022722331c2ed07aa1eda312c67f0bd9183e43685850eca17c2304c62b041a043c17386010be7194c23d444f8b56113a1fdc02b003e0fea2f5c4530bd9178e2428a6a8b470cd418088948a4b274c53b820d059217aa217c313085e06aa291c5230b7216dc4e9452393ee16ec56c444f8b5e16b44e8444193720ce431589b914b2289c2dd836b0873020c1fec30b07d60fc21fdc36706c20fe610f81a087ef0fdc473851115810fde286850f11bd012e0258094863f23bc2888ac4863b1c4c17342bd8b5a16ac511421b80521ecc11e823306ce086c01642b18836109c2f942798f6608f213ac6f508fd0826325858083b70f0402383c883b3109c2eb41cf8172068e3308687057e09f413f8a6707fa09e41f2860d00520cac0b681cf032d043e2a485ab19aa1222073c5490b561faa05cc0e70346043c05c80e6821f039c0ed82cb01cf043c104810f01ce09d411f83cd057a0764158831c857b043c3aa427580f201dc18f87f90fb2201440086b90d622d1a0ecc62d03b22d6c35f880e83b30cdc19787d2821f039c12581d9057a09d41fb844d0a4a198403b8b87021d0af60ec86610c62043a13ac1d919ce092c07383cd011a1494330810f0c16183428a8661087208fc08786890c4a18143048543097609d415e844f0a460fe43ea42bd8ffa2a943fd8b590fed09d622087f883b30af412580e700f201dc04685251902076413a83fb04650af60ec80e7079a02343fa880b10060c8c11f82bd0fe21fa215ec62d00f201dc15e85a903521f5a15ec795101107660ec83f50cc2112c380823f079a1c0a0ecc24b0cc2039c03c8077047e0f3404685250e061c041fe8c81057a02bc0ec42bd879a08fc04687030d062dfc0c982bc89a3325c0c4824306c2045c016446b8602255a1c5c3e50836102a187c02d025a2d220ecc197016600a41f241338a2e0e2c36140e781ce146c04881d90265068e048851b0267068c187819d036a07843978133050600746e0430f804e00a412b80bf07c9068e05d80bd0345076e048851b057e299c14183e5005207840ed872f033a06d20ecc0e7061e02e66dd824b047e079c4bb81e7079a261c0ec82c1132d009601280b8887318bc340867487e711ac016430f81ce0b2e12582ca861b16ac34942cb861a0afc1658a671c79076622f80910a360f343c4878d0eae0ffc3478177036a040423e836910be106c1f280250052007c0da813301ba0764060430d8cc2146c21383e5004a0d8442f84510bc6030433a818f17190b9628d86610c621b1205cc0b907c90b2e048851b057e2d7453383f308a22e3c0c780c081cf339c11f83cd01ce23ac72082cb063e0ac44658337065e233c17285450a96152446a88d30b1618c4307810f11a10b9622f832f066e199433185a30f121e341ff84fd0a42234446686891952134446d8637090e0b2445b42b1841210e418f86650cc6390411f83cd14222d4422f85490b461e341ea83ff0d1e1a74451830d061e0b9431b82b1142a287428a87008d3b0f3421c823f063e19945a885490b461a5c25d87af142910e6509833311510c7e5b98b4e8597039c11f83cd063e1d54165869d041218b45ad86bf15f6242c21c8aba8d3b08fc1e68b2713190b2e073831f0eaa08fc4c5869d0412235c31682cb067a231a34ec755047e0f34104869c89a31344356c649095d1a76403817f0d3a1c6c1ff868f0d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x89e26586ac812302340128091033f182c1f1802b0052007c1b2830e812302440cf8a5683c72c6c2848ad6833f162c1f084270836089c2c5808d033e0f8c1b283610a32061408e801f07c2106c0598ce70d320f120cfc58b01221a541f1802907c202f40cb81e300560d9c2138ce7079a067c1fd4695866e0cd444f43fb8c5a0fea15ec2b1165d09c62908b0a83c72c6c2858906835328842848a448123162c1f1836106ca007c014802b07c2109c20d8091004a339c04683cd04ca0c3c15e851909a2061425d811d0352078c49e85f104e216120d4c1a914150af61f080bf07c600ac213841b044e099415e8367005202f467383cd032e1a9c0cf833b056229422c5c60b0119067e33786150b16067c34582a102f119d628b8133005a0d8420581b1030919be1958ceb04891896455850b14890246012808d0c160f8c0158029003e0d94048830f8a26079c0f5830e8123182c1f1836106ca024428c8185023a2d9a170c301060a215a048c60b04ca0f8420d8427044e0f8c01580bf04a20d9c01480bd19ce0f340cb832b0c2a067c048841b084e089c305844f079a13bc170856f8602254a277c30112a10246227809109de15ba305c6330b7e145c2c446058c2a0912300ccad0ca913be28586ee88870bac172c6a1090a0b9c17284ee85c3189c22182e101cd169618288148adf2264480820d088511461808a748887163c38887b687f72b5c3588b2e87eb16f43dd42e586d204040c242cb920e144456b4091959e144447f408d812202344be41058b7a0fea046c2cb020a16fc046867f004a339c330870107ea110c2f68795084e0f94015836705c9110e33085bf0e020fd433f8625084e175c1f280290add0b2e08285bf011a19fc31785a50f8504160468ce707c204141f142b18f6e34ac3a2408d8122023431885bd0b12099428a8a2d0f5e2bda132c5bd07c20f8c20d842716ba0fea046c2650b7e1a1c046802519ce0b2c21383e5005600a41b3856f088611441fa82b10c1a16222b7c0bb068e0a7c0b681790c1a17cc0cb44438b7e175c172c6870bee0b0c13882b10c2a161a165c5bf0d0e02342b742b18182099e12881a3869205b2046c5bf04ce02340d14267857e16fc16542658122339c1e683e107c602fc20d8427005600a41b3822704a224cc1328aed15fa2b14284822713c20cd431680e684cb106c2138227017e24cc05e826503ce065c1958615033e0c043168a8114e229f44df8a830a12163c2ff42658f5e24ca113c5c116b9086e575850b11cd078e2d587b70b1e1a520e7c7b71a561e7a05cc50f0e25024604885c10b7e0f8421383e3017e106c05c8029017a079c0cb86a7069a17c20d4c303108d02e604885bf07c60f8467380b9020b007c1b0841b016613a205cc0910b7e0fbc1f1836107c2106c2de85c10b4e339c05c8b1708be294c4f88ad3164a0cd41b586b90e5d02e61e680910b4e17045a285bd0b7e0f8c1b0801f0056089c05c83ef020a06a44fa83350a4a2b5a0d4c54907de18ac31b81a908be1ed419a852519620b2453a41a98dce0cd43eb830114e5067e11a858a820b2de459440b992760fbc4d98a2106d61494135830d04c6099c6414091817206a40488265088502460d48091020a067c15881e707c20f8c458889b1212238c213802b003e0d84106836b044e32420d4c091017219fc3178105120617cc300419f8cde02e605c821b020a024405c819f0352079c48741a98a0e18140d481cf03c62d820d4c2e5035118160f388b0833f079c47c40b98122041405c819f09a6339c1e686750d0e2c5c49f8b3308be18ac1828903164a27c443a85f3066a16e4305860506160ffc27e85211a862c22269c507162d0246269809088870fec1f283e30886109c31244d38c5e134c37483f50b111c4e28388f48dd319fc2f68795084e1f4a2f9c6611969066622f862b0a9618fc3db81990f121f1c24385f30cf519be33f862f0f86134c2d2c5050a36073a269c67f0c01099631882e50d0a1f0c28a81a984ca0f82048c1a90122086a172c41b0e25086e10d82b183ce1fda10dc68507c20f8c05f80bd056200ac014825103ce134a048c1a9020a1fec2268b5d084e19bc04881cf0a0e22120d4c6e90436067a0ccc54b08be18ac0cc87870f361a3c0d485a485bf0c2c65883ed05be11ea10dc6e9020a086c28383ef05ca23d210dc02504360b940e7421b87c600ac10d46e98c560f3405c89390fd62ca458d85070dd227d23f5c62b0c6e2de42d585490dde141c22f87b5066a32c4164894e8f6b0c044e146ef86022a3a374c33501cd1b9e18089c08d270dac37746758d0e18061f0841b0dcd17fe19a87fc8173041434382bf05620f8405c850711ea0b2e16587b48173073c05c87b48be70cec163816c8883141c52243ef8a0e143456541058dd204140cfc3fb07ca0f8c221842707f9041637481050a1e067c3158441021a0cdc2f9864f07de1fdc59289f10b72083417586a105ce0b2454a43ef8a1e0fba2f9c441066e0434287819f0c56339c1e685f30fee148c33a869307dd17ce5928b330c5627c42dc820d05d61a84242875705ce17fc30085f3091111060cf83cd08821fdc5294713889a0f82374c19f0a1e073c3fd4265884e2d720d4c23f0ff10416082850f033e1fac0e786870fee200c3fa83370a1e18ac1e680e7079a) (q (ReplayFast.packedGroup 6 0x2440bb8683044e063c0d783fb0a0212e419a89cf13ce270c1e882c903321ec44f744b982ee042425c8a8e821318b418583ff05d61d5c341845f194a13fc2908ac70c921de438d81088a0306bc31689d9066a0be418582ef0f8e0ffc1d5850087f71a0c3168af3162e27c422f833506160ffc27f852116121de41fd410988be329423d810910c914065758371158113b63218678899710941ef438b8a9e0e2a047c08f12710fbe2de81a10a020b5416b87b2811f023c26983ef131d082610482a304690fbe1f7833513e910261d483c887df02440d7862d09da0c2c17783ab193a0ffc599837115ad0e362a781a487170ea4104419988be066411f876c869f16f443641fd8a3e21820dac5bd046506be1f78ac10a122baa0d0c40909e6094a0c7c18f0b5a16bc4e7418f95a616ec4f8416d8aa61544353411793ba16a42d789de811f045c204851b0b860dfc0d081fd011e013c0da4117822e146c2e1801f011e0e341c54117835e045c1a7837f0b8606846ea821f05aa05b208bc191031e154c2a88cd9022e1a9a1a7c34f044d11be09c8cb88813187c2a9866e835f0dfc0d743f9881205b20bac05f00ba05d20d7c51b0b86024415e83f9071611bc047864d0d1e087c0d0861f035e19ba1fcc02b003e15441fc446f8c3a188423781a1032213ca048c38301210b063f986a68363152c2cf40918a3219d404841178a662382048c091022e06c426581290353291451d8a2114a606a452a83d10581132e0d88519030a1884265817703061ac2265c66f036a007426546b18122045c28c818508b606c45228a3b1442294c52a86b107a2148439146b1948a28846528a52836314642e186b1047a08cc30f855109e606c41c546b18b8614644ad4117812214642de823d0c3a154c2a88185022e049c09487f300591ab620482448d4f102401681910cdd102616a82d700590e2e1c584088af305b42bc86228d2b0bfc54c445186021142347c6310cc20b542a986228ceb119455a4443888616b42d785a913a917e62a587250e89140e2818b210b5e27aa281c5a90b6a27a2276c4ed0b5a16bc4eb44ed93fe16ec57241ad835a13ca268c519023a13840cd44cb83ca025a048c091130d12e617f81e110dd0e2617f886e81230e0c26884d30972024428c84ed0a06199c19a89f313ea273c26583d10711140e274862d0a32140c17682ef07aa32743b1837115ae132c563858b8a422b6a1b8c3d1195e0dc42ce823f067617f40bc81771949140e31685190a12078c2658ac70a42190423086790f9229d416484870a961ec456844ed8b8614642048501036213b2280c23d0eaa08ca276c5c312b513a62d485af13e5135622d818889a70c044a744d189722cc458b8b7516660e0c4f885b5066a18b428c84cb161214843208683044e2b4c284871d05dd132e23284cb031112e628c86310b7a16221f0c38307e90246048842514ca14cc05d81d70d4d024616c8090857b170c3f842278c62170c2f9409199ce1464113808d079a02444e189e713e60af418089f50b160e264f182c188c2148439184fc857b279c3308509139e170c180870113e90246046822719ce18b41e683350b5e024417682ef07aa32743b182c10b161ec43db82bd162a2c1c32185210cf10b0631682ef0ec6327417683d5079a0b0415e436785fe21da160c30113310af654b82c1151d024601285190cc2024438085c307c600ac00f84df09a10ac6547850914e9024604684d305620d9c2668465044e16bc673862d079a142404883e107c6078c53a80bd005218dc1648149057a12e43258ad08123133423285af0c6218b433083cd0b860e24048813303421354164864306020af4597864b09b307fc10f44d595321146182885485630ac41b3c6ef16350ac6113808d09a60f3428482b106760d9c1f08ac7017e118429086a70e4605dc28143678b860e241b342bd969a152c0e7878909da121a158c509056211440f142b18b861fc42d782b1057a0c0454944d38a32198458c850915aa170c3808b3506022a5a048c61d01210b0616083710b3a08fc19d85fd02f205dc28043718b3a17e433d4227811a13640cf822715e62c945ba8b3313e2083419a8b310c5a0f3458b84d306e20bac584848509aa1cf412f8b2a89b313641b0837f07c50f4e04183d289b302341138ce70c5a0f345798b17166227c4269845f066a16d41b882eb05de2c243ab87630d1e05dc2748b751666192425784bb09b211ec084887489d31874310836509e60f8c2e181a0888719d457185bb13f9089e04683cd19ce36dc221822707c60d940cf862d162e27c45998ad3066a13a2113c37d011a36dc221819f19ce18b41e68b1713e22ccc19a8695044e2c2435683710a16240a356c6950a2e061408e83fa8d2b36dc59986130f460fea221c44307120d841f146758b6616d44e9458b88ca089a221cce70c5a0f3458b8b3113e22ccc2da833508860f8c569836509d314241138b0906e31184185852106e1110e2e183678e0a024411e419f833e16d42d889f6833f2ce42dc89fc8123145c1c481850b86009430f855306ce19bc1f280ef017a106c33a8196811b0234012819f0886024449f44438b160f8c1b0801f07c2106c0598ce70122110c2748b32888702445ba43fb952a0bfc43a430f866a08342214091811a024433f84df1989) (ReplayFast.packedGroup 6 0x67e31b819e861f0d1c2b5430d8d361a7a174c2ff10710b9625a859b095d0b8e2a4859c85b7109c27d42d79b6e24fa16ac955060620d212ec52104b90b261808932858318dc3e3867a8563133c1c442638e721e3a12ec46108c5089e3bb8b9283c70fec177419f8c82190c546417d83ce0092059c0b30a6d05b60b685070a122b120b6caed0a1a2b32099c76919490096012817c824f0c0449d402582da0094167812716ee294a093c02505ae0b54163862104ba146409984bb04860624080812706d2067c11387ef0e19067e12e80250c42146409984bb0486049c0c482cf05aa0dd4160413384c604cc12e8519004a0b1c31087b50a9216ac106819f06020ac431b860b05ca164c54b413382da00941678a570c42097428c85ab13ea0b1c2a48a99101a0b5c16a819f03c604cc0168379030a04741b3425d84c609741868025058e0b24274830114fe11cc23a82268593098c3da830c84c70094167893884bb0c3401282c704ba1ed4131830114fe141c54742638a9216ac314820d066a0c042ff830b05da0bbc1758a7f0ca20fb41e182c50d4211c4304425d861a152401282cf0c1a0b1c31489b3141228b431e8a450882117c08782e904ba0dac1318a20844f083419a831d0e75067e314830e804b146c012816d16ed0096012851b03c21142012c16d05b6146c01284cd0d2a21da012c51b02da27d419a82db163600943198519033e2c2c2308a990c8a152431482c91962078c17f8226807316fc1be8038844f089c43b42db8a360c3416d830503c221d216dc2db061a146c3d786ef0a0e13a43da42db861a146c31b85490b5618a44bb82db130e141c22f82de85b70b6433382db05c613fc22f87988a3724e4186811b0a0320bc181894e89ab0da426a44e98c5213a227ec92d09eb0c0c41044e98ca617fa268c303107d12e61808914833f169c2c4819e890f16ac172447792920c0c41443ff8b7e1b0a1c4c3a907810c360b6899884d713b4695859e84c71a1c135425d952e0c0452a410f8b2616e4314825d05f20bbc08787910756177c12d83ee84bb09743c887770f0e1e1413183ee85cf163c4c941ad8c5206b2172c655195a1e12135c5bf0be505b60b6817d804a26420b6c99519f215242d58629004a14b4173816d071211dc046817d04d6278c5448a3b158e083432182c90a120f441758cb10a4a116c574851905c909ae2a485ab0c52190423085211966288453a82c9196206bc1ff82ff10c905f60be89e3066a28ea0bec5490c521184290830d144209ac1e883ff09a205f2186c4610cce0cd44e789c307a2121c301426b8cce16ac4d98a21145a0f441b584fd04d61d9c186848504c61cea23bc6830c5e172425c87c30a0a11da1c4c5490b5618a452289e716062a3c27f820d0c820b2427a84e9071206ba27ac5050a32140465842e78a3605b425c82e708ee141c27a8a8914762ba41ff82ff10d513d628d816d0a9212e417386290c82118429084f50cf21f24243894e89eb05b449c44778a9216ac31482ef193a11dc5448a3b0c860b242768cb109ea039a23bc2ef193a162a173c5490b5629144f38b03151e083432082c909d20b9c575838987fe0e22173c5490c52117416287750e1e1cec23b82e689d30b2431482eb196213a4280c45d15d512e62a4862909fe24e419a89e30972270a27fca45066a279a25cc64108c2148425c44e9859218a4243845b05c90ffe28c83fe890f0b24322848689730b2425c44e38d6a0d4a268c727029a009c16b866e89731dac27643ff8f46184c1ff444f87a21492134c20b19c909762a485df04ba09a45b583ee833f067c2d485af0b5627e21ffc11d09c6090a1f7c5490b3d0dc633087510cdd099617685490ee5089e1be84d0814b018c05241ad8bc60baa0d4c44f0a450686314810e831f12cc25a84290a6505f65048a3b108a04ec2908c8c81d70a8c24040918cc215e2047c5c316f50096075864f011e05f428d837f0b8600940be85c30fe203ac327808f059e024408d81a1162e2bac58c8503162a21bc0c7859109861ea20d0c995012213a44bb850708be0b3c08d81a1031f1e243e485f9132505f64c38995012225dc075818f012206bc327808f059e117c08d817d03430664261882e82fb1d9c3c487c906e225a2084c2cf023503ae4ca80eb021205b449b40eb81d62664341822681d72664084816d14420f44341871501d628244228a3b035214b4290813b04ca05f43938c8c82db0b3c67281ad030500962258401004a0b3c0d0816d0b7a0fbc42682530322373a0ccc757033211ea1fdc76309fd0686092821d04910666080818282130b640844179870e0692084c08f07f61a0c113818f012212e40848335139e27644e182c913ce1a0c31683d1033233cc4f741098122023c1fd8683044e12e40c7862d0a020be418582ef0f8e0ffc1d5810906e218b417c87c7151e190c33d87ab06761812084c091011e0fec341822709720684316818f0a020be43e38ac114ea190c276867b067605e4565823f021213e435f41a18c5a023c3418227031e140417783ab01220fec0be84b919e60682280c091011e1a0c11381ae8973063c31689f109720cd417c87c70f561854323824516560cec3a241a1831e068225ccaf30a1a2b4a0d0cb1915aa2cb41e887b682fb16f433f81a10c2a05f21fdc62d011e))) (q (q (ReplayFast.packedGroup 6 0x93e15680d70d3205cc63b826118c20a8402e824f0ca631c4249800f18ea197c1dd8ab30bc608ec361838d04be2c4201fc03f001e0f72156c2a10ffd093e02e80d703920a8406081b7885631f2071c3b318e9027621580d700ba1ef414f8c6d0182027414881b7039607146308c7905f6038c1b286d3011634e4680891f18ca07ec1b78c6b04620d142b683090baa093c2ec825905590dbe0ee806486cb12441db8c7686b70a8c63e4097850e096c04b433f891a125c10240cd838206f46308c630cae0334628416186b2091c0b08c71065b15b41ce4327895231e2107c08118cd004e0098015027e34fc11640118e6a1cdc66e8d01027e004411640e980ba03a2066c05b18d6033401a806b0d520d641078c67051231f4216842718f231cc3a4859b038206f42468c610e4e318a107cc6b019a00d403586a906b2083c2b68c7d085a109c63c8c730b36125c247816b98c231dc0b586b4841f0bf4639842718f908160a88c6081b307e463280d9040231ec10283b1034a1b0c0ec8b4b03f2007463280d903ba1a620eccc6918ca31ac13d825b12450366102820118d2082c06c8c6b04f6096c1d88c7b034a1b0c491403f86ae104463e803b0aae31ac06685db041e15cc63382a3007e0e5c0ec842718e60fa4364836e83b3035c02e809d018231840e58742807f155c01f83570e620c9c1b78c731bb21acc39b833f0516314463e803b084e31ac2ed81d90b290a2e065806a83b331f42b98c67054601846ec86b31ae2104402d80cd0cba076462880d7018206dc0e48d77051631b2107c365073100ee0078c77077a31bc1ab81730822019463286c3007e083c34e8c66801f003c1c984bb08620f02007c0d700ba104402d8047087e003c1ae8c7318fa00ec213853d0ae60e5463382a3013a030463081b7039231b425b8c6b065a1b54329815d06b6131229ec411073a124c1308c60887f31f406b841100760e641cb85730926123c6338c6118f20a8c0e3842d0f9900ee20887351ae233743a7803b065a0f9c635432d81ae017414c81d1052e030404e8c7918da071463080e305ea158a01dc735065a035c2168c79091e194c01d84c4884b0d3463643e7819a176c21e43dd98ee0ef463741d98ada01f4639807b18d231f414f81d886cb1fa42ca428d884a0d92057c07b0519003663a856d051200344388411082631c463e80af18f10036000800d0c0d02be0e5842900c60f7406083a9015d02160428c6087bb31ec2bf8c67051215b414f8c6900f607dc0aa852f0dee0d540e58429075214d429e8c750bb6103c21f8c7307ce0f720a5c09f037e3184254814b02a605a4380ce0d18a11bf6630815b0df91bc6027812e887712842538cfc87d30fa421d415f8d5e01b2046c15f01191bbe1d6823c8cff0dfc33f447b88ba12f423d46e987061c1436c4675870619d2373c51309b61b8a072c0cd01c9039e31480e68dcb185430f85808d8731942ab8c6e8d7f170c11e46018c02101235cc82116ce20e235ac149004e08da358c42b07911a9e2e685828d4b07442f642e785ce26422f7c5cd0bdd1a56321833d06661dba347c67b1b0622f2301c60316991a0615383c289f70a846888235040633921b2c36507c903c6078802c83af0cc40eb42b38b8a086443642538b8a094a0e8c42d09f5057e0e8815e855703242ed82b2812f0aac03340418082025a230c4610f0519fe2e18232830b14640c240d5846235ac06a46798a2e066a33bc0dd0a851636328899f135616344d246518ca226742c8899a8ca3163c2c989a289b3011426c412d81e204b2155ce03055507d626d8a6e81cb07d412d80e485670a1c159464d808a089410f85c5047907560ea8cba8537080414d82348c93178c02280b10d31052e07a814a86c7108c1b180b4841f15cc10783988997003c00a852e86c30d8426546478b8209f2322c0ed0299138e18784e30d3d18be34086f08c5b0de401681110305188e22e84bd0eb611ea304c12309c2062a113c22711791816291867a8c070fa42ee45238676148a296c33305f112262b7893c878715241e183d50a5a1222239c05308e5099631482648b1317042c445ff85122ab22fcc5b312dd17ce2d485ad12e1005e6ec80168bc707e411a436f87d20dba2e4c2f70451166e20a835d072d158e0e085628b171abc6fd4579870621322b5ccd514c111fe287847e8a671a9432a452d8436082c11f827c8a4b170434382bf0bdd148e153835287df15fc1b3408585ee0212171c5ab05c5086e2d583ee8073145c01c40b98172086a202c5ab0f7d084e2e282128807101433984028a370b4c0c144ff8a16117c083847b0dca206a27dc2990e7d13a63af85ec871f0e3c5a085b315c90e3e2d485ad15cd0a0e1418281056e095a067c6130c2a03fa04bc0cf012d0dee2a8837b04790c761c7831c8427154c109825284e309c458d44cd8aa607320c8c02d03221ab208ac21d0229075e120826c839b16f4129415f83ae0912082c10507bd052e0e6814a82af298c0af815718b511d6013867688e70d840164471857e0a0a231c6370d5502ce3108182815f02bc05944518c5a2df2220c2a50bad045665b837902290d7e1af8378822b04540c143fb8f16094a1c4c11500590de616882d300590c761bd831c86cf0a8c11b431d82521ee412482d1005903c607880f30c45) (ReplayFast.packedGroup 6 0x202034c68d09960e7a018c03100d1015e2088732806331f40188c6700b231840dc8285018e0a64147805701d20204628405798fa016463081b900f200046388057050a1034213842d0d8e31cc63c8dd906ba125c1cb406980b231840188c6705ee31ac034800118e2008406380af011631aa067cc7918ee10b43a54069849e31f40188c6700b205dc0678c61000231c406380bf054a0a7c6368c6905f601a420c841118f231d429b8da508da14e207cc00118e2016463080e10042031c06180cb018231d420f841b18f213dc63940318062009c07bc36718f900c6013803101eb0a8411a408b80b231840dc8079050a354c06a406980b2318403c81b9050a015c045403198da05dc0008c7100b200840638069054600c4057c40d08220ab2018c059000205dc03482a3051e31840dc807918e2015c14280e100623374017856318f210b40a14069819e1b942c0861d01fd0006034805918c202bc000857f18f9000602c8c6101c200a407b80b5091a03e463a83b3076a31440ad8001014e028c09f8d3b01e9000601480f701f231d41da8c51075a31bc01b83b300b2056c05a848d18c203840008c79038204fc66e815e800303e463a80f700d201646308021018e0004635856901be31b45a582fb18cd000607c8c75076a314402c8c610042093c00081bf18da1ccc06440f9805203dc05a805918c2008407c8c79093a003c628815b01f6029c0df8c6d052e31ac62880cb18f638342ed86b306aa10f207dc02901ee02d407c8c79093a01640078c5102b6032c2468c6101c207cc09f40f98196016463081c108260354000c02901ee02d4246805918c20a1407080f9027e000439640f980b205a207bc06900b2318401380bf046e02be17b8c6680d306dc02c80af19ba1abc0078c5100d231ac07b815b075e197463740f7849e383207ac3b3075a056c0b540058cb6001411540af80b231840148b7116de02bc0e081b918f2318c00780fb01fa314407a805918c20384246849d02b6050207ac0b50af631f2057c05918c203840ec813c80d301a4043c29918f901a601080c704e5000666e80010b1500be0178059850a038401480f518c601e403481bd18fa0a64152829f054631ac6368c6918ce093c18a8059015e03dc638808718f238fc639818d082e0aa207bc06918fa0a8c63382a518da0a7c634857100d231f41518c6700b203d4631829918d6093c0de80bf00f20a140148d95072a35da057c06918fa0a8c633829f18d20a64635824f054a31b405f80f518c603e407b8b7116de15b42bd80af18e106f603480b101ea318c01081bd0376061e63c8c6d0193159c63e406998fa01a412b8c6d01f203dc0148b7116de11042b6857b18e20e4c01080c700d20304061830718ce0a1420a800f0a523142034c069036e31c2034c30718ce03241948c6903ee103402c80f518c601e414280e116da31f4216842718f231cc0de84f906ba00c46bb86c70a5e1b746b880690aea15dc0c681870b360f6c1eb8311062e12542cc87208193095c636800f18a2032412f432981ea318c19481bd18f210b463e4329881a0c1c633805901ea318c03c828500621b7463e80e1004e10b42138c7918e60ca40c6425781ea318c07b80e1004e0cec63e83450dba095c216842706da31e212bcc7d051e03d4631833b060e319c07c80f7004e2dc45b7836f0ada15ec6388257015f06ec1428029015e0e5620a839387ca31ca1b7c5d718f90db6639818d062a095a1b2ce3f18e5021e2548086868b31f414780f518c606ec1838c6700b201e407c80f7050a00840638b7116de00c420680c1068a31e41b28411081e31c463984a90af60d8a1b2cc7d01ea318c0dd8079050a0c1c6338059051e00c401080c7081a0ab21a2c4130e650a3e01080c70186032c060842118e9095e634824504ad022e6dc808b051d0ca618482568287031c2b1814318f2123424985350a7631da156c73301810a161568285060f009c11a42ad98ce0a24635829108490a4e63485e918d9080e14c8da6838f1bdc3668dd90d520e64003806c82f706fc040416b9be231ba065c0cb01a9031e06a817b18ce071c0e281c918c2318c63682fb02d6080c0638cdd000a057a103c20704ad098633985f6849f032406a4203838e0714630829318c505ee0078c5102d605ea0f9ccdd0d5e38320ecc00f02b231420bdc1d9039231b40e28c6304060804634817b062a077441241d9817608d20b5c1c702d3056463040d9892e0e7206ac00f18a102761d68c6e810f10ac05a403f81b631aa01dcc7d017a00d414586a906b20a54213842d18e631e417e859b091e125c2b6816a805f0bd4630400f98f600bc638803f18ee003c1278c6d0ca6021c630849305ea256467c894a805f31f4007842b01b20fba007cc7d18ce31ec01d8c6b007e31dc0078c71013a31a4017855907620ed463286c304f631d412d81d90bb608cc2de8928805f07dc1448c7b02a605a463082f704561bcc1948306801f31ec01f8c770512003c2b98c75077631bc017816918c2124c17b80d4805f31ec01f8c77001e31d41dd8c6f06ae15cc14480d70d3215640178c650d8607cc1b6403f98f605cc1df855918ea0edc632803f18e100ee63d8261077e31d41db803b18e109866338c7718f609541a68c6d05e6194c4ac424f849e31ea12fc34d18d5)) (q (ReplayFast.packedGroup 6 0x3463080c300b10016000828718d231f4144824718cd00060068c610006030c0078c510002029c399820f000a31c42098c7918fa15fc043400580ae000a000c00d18c2003c6288159000600440068c610372318c002800b18ce001c63580c3001e3144000801318d2025c6888c64802707940ca4011800a002c63380110006030c0078c5100aa005468440118002031c03d807918d2318c191819c8017003c628800d18c20564002800b0d521b3468d800d18c2000c00081e50b921594009400b8006030c0078700800b000c01f80030186003c6288055001a318463681bf001635dc6ca84830d52004463382fb000900460078c510022005601a8c6503f2000c0588234802300346308c6d037e003c62880550006030c6ac800b98da00346308003015a003c628800100f601f40058c6918e6004463281fb08e631bc00a86a91a36056430c40158006003c62880310e650046636800f18a200346308159001e3144005800d18c206fc00180c305ea04f469d8066801b000c06d800d002231c42548c79093e003c6288c6b00de1d3c00a8c75082601b200ac0dd00050046635801118ce0a24006848d005e1aa41ac86cd011608b400a839a805f003c62880030186000406385410291004600080c70292003400180b116e22dbc0088c71094a12b4240401182a6000c06180b1001e314400886a900ce178c632401186b20034246801118f2000c058802f0ada08ea017c41906b20e72008c00d091a000c0588b7116de128c2558cfd0e6608dc208832c800f036c001c02f000e31c4031800318c206fc0e081868007000c006c001018e0542001c03718da00bc0038c7100c6000c63081c1019231e2001c01118ea00340038c710006003c628849f00de1d3c0364037805e001c63881bf03860282017c03b18d200340038c7100c6000c0178c670512003c628824f00aa031c01b8d7700fa31cc21180c1053e31f201dc00d000600bc6338289001e3144127805500f635dc01bc00f18a2000c0088c751b1e00c4637800718e20ebc0374031806e0a2a008c00d000e31c40318003005e319c144800f18a2093c02a80c7083a31f4060829f18d201ec0088d771b1e017a008cc7d000e31c4031841d018e03041528c6d053e31a40178c67038606ec01d8c7918c608a4439814a801b018463c8003005e319c144824f001e3144008800d006231b40038c7100c60322030c003005e319c144824f001e3144008800d006231b40038c7100c6031c209841718ea31f463982a51a9500360038c71001a31e420980e2801b001c638849d01c6003c62880a7000e31c4001802f18ce103c639800d06c5004600080c70022052202fc65d013900460038c7100c6003c6288003005e319c1278001018e054c0a884a918f2104c20b8c7518fa31cc6a58e0d029e0a7c14940078002031c02f80a70022001c246815080bf00bc633808b00060a240078c51049e14a2003c01100be018420a800718e50186001802f18ce0a24127808b00d1001e0308c75018e352c001802f18ce003c6288c7d18f60a7c2b98c6902aa1bdc3668dd90d520e6c003865a8023000c0178c67001e0042030c003005e319c144800f18a2093c208808b0a5100ee01782f318cd00be1ad802f18ea018406380c1084231f2017c0610006031c060802f036e31c404f8236805f31ec01783a718e100be2b6800f18a2000c2ed824f18fa109c63982fd0e6e34e415582b518d20964345400398d631ec0078c51018e000c2b6806b18ce0184042874d18ca02246388c7d005e00ea044c295011101ae00180c70ae631f463882990149000e035834d001e31440308c6700be000c6308c6d052205ea035c06b18f900ee01d8c7480d7031c14c80c1018e00bc63a800f18a2109c639842b18e20bf46ec86b31ae201f42168c79081a032c0518c6700d6003c62880350eca3192051c7470849011e023869881430c9c630409f854e31f42138c73085a31e41ae807d00b6032c2068001018e07e41008c6518d20a1c04f8d771ae20cfc1cb409f817e031c0664089836e036c06387c4810f10a45b88b6f010e02d421d8238810f00ac07b4085818e2e02040c001018e1234249820480df093c00080c71b1e38340a9814902b501b61f38c7a801b10c4127800c806331840df86fc802731a40ca8c62802302146284003849e31ac0658c75018e01b40378c710146028463081690006125c63c808900c2319c2b982f7038e08c2001c16918c2093c63580cb18ea031c036806f18e2028c04f80a1000631e4044806118ce15cc00980110731000e0b48c61049e31ac0658c75018e01b40378c710146000c01880d900c215cc63340038e6a376466e86b30006281a036c24f010e31aa001c00300d900c606380c3019631d41278c6b040631f2017c0df04050006014800118e200c4631802f081a106420a841118f231cc63a83df08922992017c00118e20204633802118fa00bc63c81d118d6003c62885ff011715cc63d408186b60c1a02cc1591c1900be013808118ce03d40408c67004e31b40178059049e31ac14a80f90ada08da02ccc6d000231c4070805918c200bc0e08497050a362c0458c7c810331f40408c6b00b231840e0800118e2125c14280e105320a3c0458d8b05f61092045c02900fa0d92040c0d5049e016463082850382) (ReplayFast.packedGroup 6 0x12c13e42e3842a06c20d5c10103550b7e182885885b30a6c166c30109e90ae6114818285372d94496417582ea0a6c19c88b2856b020c0868000855b1cbc040845d021a2812155c0bb06920c32154c7650bde08d2152c339066a228a150c333066221e214fc1e903a10a761818830852f0a5c2c885f3134d0a5e14b8b3f0b5a2b8214dc2d9066a05d214cc45d097a0a6439785450eb10a6631382de852f16a42d98ade852b28a449f83d114950a4e67383c0852325ec2c8897e851f25942888882851724f42c8894083130694119861d031101560d280550aa2154c11442899066164441b4287850e16442d489a0850f32544944285816202fc22c427f899e102213ac69900ea14fc1a840658b7a1574229801b070e076c13a83c509ce0192011cda9004509e60e081e5047909d62de8233099a070200cc38309c2006203ac66b00ea1bea04bc0970c22185c30e844b0cfe0af42de86310d0e015c2f684e909b210ac57c404b809609fa00cc37b047a18742a980188007149402b800316c509ce2df87e101a5010604d8041079509ae2d683d10cc5036e34280db0b7e113434b80d2815f0cdc08680ae84af095c19a832f122d098e486826183ba06ea0dec1bd048d097e34381bb0bde030212ec5ab124d09660ef81ba84af24bc1988912849f172c2c041bd83da0d340de85f0848f1a140bd423b870a0f2c021819a84730e0403c415b82b625da065c453019608de1e481db0d3108a6095822884631444413422f8faa24fa06dc6850b7e1bd2065c68501b6115c1308676812b1a142df844d012a032a116c5cb074e1612115c5bb013908a608c802c844b143c47f41898ce60622077c0ef025d088e0e881e2811311942898088841f131c08940898db6131c04442078b560f0a101c17f0a16080a102c29b0b05080e1778717063508060f984f283f707a406041f98eea0eac10d415998be056464741f780a615f20cec5c70339007600e824883e7065c03480610dd9058e0f680c0803300640b140dd8032037208ec0190239000e00c8002812b006404a405f8032017a035c01900d5079600c86c083c700641fc41d98032138a0ebc0190c59064600c8190822b006408a41d180320c3a0e5c01906f1071e00c831c8387006435641c180321eca0dfc019057106f600c8566837700642fd41b9803233420dbc019196d030600c80c083670064650402d803200b20d8c019192d066622e84bd0331029e0538b68833b1a8c2d886810bbd055e1e88156832b0064092838880431a142f540198032065426f8255032900660ce85970fca06740ca868300420064272877d0c2a079c0978182835b08642e283fa832b1fb43f281eb032906760f587e4832b1f7c18187ce831b04a435d8621030902a619980a8831709243108a6e82f3143c0bc41878b6e151c2b5417b8a261ada0bcc4bd0fb905d644e8337137505861988333113d03ae30f86150c3618842c380eb0dc9057e270812302ea1c2c310815f02c103ee14e80fa82d726f419c88b682c302d4316837502c1057e168870a82af101437f82e28297052c52240e98a4203a203ec511034101ee314862b15f901de03d807700fa321a0aac4db0a26066a02ecab102ae07e4022805d02be05540b781830dca0e8c1bc416982de060a0b1c0dd0315058664b860882bf0114112854f0c99056e25e898282af05543b2816f03f20a6c3248ab107621b940228183043e08942b0837f04fe078432c41558546178a0a8c1cb0a85053e28888868297148451d40f180ba010c0784143865e225a0a0c51110c504fe18f850f0a1a239209ec13d027e216c25e8850827f12fc2618a8c827b213c53d84c11509034e3428515089a17dc20380d3009904d630a861f0b050136203804d080104ce0998add0b7627ea099c5b90b6e275a090c45f0a650476109827881ff32f407f411388ca1c1a07fc46519721c1a07ec3b9075a219a07dc6150c1a186c310820681f31f04197833711b103de180893e81bb044c090802c814f16dc053400381ba000a07ac5a90b3d03ce2d781d681d3142423040b589c202d2071c2bf0c8d03862e0847080cf06cc03340df8a0e113a06cc5b7035903562d4826a81a3190412e40cf8d0e1e52066c4470b7a172c1d3860e81971a1438140c98a32047427086e2818f1a1c16185bd0e11030e3188796816b04841c2818a815f18ac3b040ad86ea0622054c50b02fe078a053c50d0d2502962e387c280071084001408981121c1a051c5a904c50286086847e813f192c25a409d8672020c2888cab04dd025e1bf884c812b1a942fb408b88ea04d2044c46f0a85021e1e881330b39021619c83331395018e031835e810318ac13a401d803a009c097407987ca100a037c6890f8501b6120802e80d703cc1f9406981de065a033c0d100920252030c0270036088a02fc6c1034901662d5826480af1a1c2e082bf0bed01560d2861f049100fe1b58a608077153c0bc4037875208ba01ac67106a500c619c85bb087100be2d481b0802b0df433c40138d0e1b5a008c6110c261b3a007c241059a0cf41988318801b12f4005c45d06d6143423c4007842e04ac124400582ae05740b2816280070a943a040018002000c06d8c6b050e31a463e828918ce02a40068c61000a31c400386a902c212340408497019d001e001800f18a2)))) (q (q (ReplayFast.packedGroup 6 0xfec10e821504f200a40eb86990012147400940098c2e002442683e3077201d2069c3f70c4e01bc069895312aa25143b88914809b0004173401f80021a1c2df844b0ab617b427482c30856109c0268505003e03dc07983c90782076c1b981cb02d103de33f837f04ee100a079cce102e605c40c081f70789039e43f8339122d007e04b801e81b30e141ba81ca81a7034c198832f1359034e4de8335140102760f082d8800300040f3809c819b188416982e4816f33940c08125039502c60ca8248815724541988944813b000404dc1e10a01022e181882e803f007c037c3011271007e4aa8915128a0184037833104ca2542006c14f12d10006000800d0116057c00f8127060608c4408408b801a00dc34383ff0ab6172c0dd81df0171003600680cd057a0fd41bb8387000216f41a7821507c2031c343825f055200c410a80c70c9e194c0eb869903be1a1c27580090a3a030a037c06f138a16ac4e4406f8b5e16e454e4061928a25541208914807333940c180610de10036000800d10fa00e400f808b035221fc150833d0c7a189c3b740398002003443e86870072156c04d81a910fe0a840694039800200340558039054221fa01cc00d10fa189c03782ef0e2e223443c800f10fd0036000800d00720ce4199891701170b3c06c84f3055607ca01cc0390002003400f81a902be1a1c1a980b70116114c0de408b8392189c0f7830b01620f641a582cf0dd613cc08081a680730004006801f00720364153815f0416022c0d4862705da04c404e89170406134204ec627013a09b4073824112dd039e181885c81b318d4672818105a203ac1d18228801b000400683390666245c04d80ab859e022c672409381760944049409b8d0e059c375835300c2013c6888349068e04bc11681fa81170aec3b2869b045a024c0dd400d807201bc006401d85a20072037c1a90d0e0ffc2e5855b058600042d3844b0f2a03040ef809b0d36024c037833d011501be0d486870ab60b0c2d3844b0f2a03040ef82c101161c644ca800f01ed003601c80010c4e0c2c1f6806f0156114c06c855d0be219cc2e585cd03d6039c2678303104e20a4418800d1055039e229868702a2058a06cc0d90eca08b412c40d98c6a339407583a704b102ae01c80ab01a718f431382f90f8e1a1c3e88352816f1a1c1a98ce502ce072430a861f09f61a9c1a540ab80de00e40008627054e026c10580ab12de027449340ab8c4e026c3b2822d03760c0c15d869b0126082c15382ed026202ac40f80f3104902ae04d8765045a098204dc2bb0c6a193c67281810c42186c30a861f05a203ac24083a9074604d40e580f10bce014408f84eb079501be34385bf0896156c1ff87950586172c06081df0d0e112c2df879507fe172c2ad82c301820004313803900de1a6c049869501170c0c045882481270d2434f408b84c60a7c4ae406f8c6a33940c080eb1b420e8c11c81ca807301bc00f8955122a16bc19c89470106189c18583d9129e136c045401f8d0e16fc225855b07fe145c1be80390586172c1f2840b003e024a037c00100de06a44aa8915128e252419c862706160fb404d820b01b2254204dc6350302339408080eb08f60ea44a5406f800218d44aa8915067224542d785bf0c4e0bbc1d5894f0a2a034c03780e6812b0ce419989ae811706ac2298685048e144c0a881f50db602ac53686130c3a093a03bc45303fa091a020c10d066e0bac05786a10f1900062b6804107c20af406683f5069e04141b483870136022c10f8dd503e201dc0008095016e042c18088a6821714441808a1e816f143c28683011149025604a8a710a2222ea04ac50f0a1a22e201bc8dd051d000605b85550bb20002018c64b006d00062ca877f012a189c180893f10f61f6c4988933010600c400083cf0206042c157409590fa24b44a482b5128d010604a804081bf21e428785111236248406f8918841b08945774095824e083404a830110f61444498422192de1444446420d860221ec287893309b624e204ac09500f202e2093c87d0a1e14444a4894f128e037e26d80788083010411780df097103de12e892281bf16bc6db4041808202de48a830112250286050895480f3112c1be82930071010632980b7059a0c1c05b807901be138402083070442189c0938301127e21ec4988083061632141f5855707e20f4449b40df859203dc180893b1262037c49b40b780f2255432980a18536189c18382eb0eae121411080a112921384020887d125a25444a3820d01063212020c0990081028605085d1118629ac45c40a1925a25444a3836b014101e603c82fd059901e64aa86870ab60b0c22583070c9e189c17783ab061a0bf403c84bb027a0ea411b4079860e255431382ef07560c3417e8949011a01e413985fd0a9202bc505408d8b4a228203cc30712aa189c17783ab061a2524175875700f20da4050892c80f30c1c34383ff12aa189c2df82ef07560c3417e89490b96156c161825f054e112c3278079011a100c05b83cb078a0ea4275430d8c1600e4073c3cd01cd0c1e19a833910f50bf634385bf07fe172c2ad82c303ba097a137c33506722282046c3cd011a039e07385a1048229a203cc627062610dc30680eb07520e8c156807900fe09bc2ab895085f7222c288896c85ef18ec31e8a8a85e7249419c888a8097) (q (ReplayFast.packedGroup 6 0xe34035803b042a06c4304808a803b085400e406f80d601bc057803b010201ac045811b0079034e27081230ce61b8a057c0ad0b2201ac4c9409f8b52268415e810480d7034c057806b00ab0e0c37386d900aa046423381b680d7079c0f5800100d600dc15e80170a1e0a42035c62705d60c0c1448829007602040cc8ce5030620ac10a812f00d6133c1d480ed013d036e180871e815b0004056899681a7079c00840ad83d602b2067c129031a061410e82e28197255c18188368187133c1c583a9012e1ca411b40b586fe1afc28a85c30c2e1b5a056c001015a255a057c001015e0a5c14382190cfd02be15e82b3088502b61818001106d02860a6864508d229ba04cc1eb007b0044046803b010200f41c58099006100f6008808d0076020415e80010566110c01e8627030604041758757130611ec4bb40818c6a020204cc2a3046a0854672403b843a00ea046c0db0b262642040c0eb0746072a008c011013213f2008c00101020cdc0088017911e1644445401181020cdc02d80170002028426d8513047602340f58011111102860408335066e199c3328001011a222443c80ad0b8a042a046c593111d020604685910ade02342c9808100b6136c00b851304760264170801189b618cc373854f1a0e0044096408d8602023404cc1eb00b5020604080df0195023600082de8103023415e803701960c0404682bd020a016c00b862710fa252408682eb0eae11ec4a5865305620da404040958a1a205a046c0d30195019604a88930662228a02dc4d3127100f600083f7007a030c15e8593041901062c98950807b030c2c88af10a1e240200bc0cf002e000415e80dc802f005c01e88810a12221201ec5110a16259a00bc0650002110c0678017007a1644020812500ca033c1c1800108aa111426d85130db2062403b825705e6342c05a8222808316441c180010c4e0bbc64e876300820c0402d84c9012e044c528405b90c224d42908936808316441c180010082132404b8113152501064a5894d128e03a44aa403d8002019422184310c4e05d406589bb145222cc14a83d2802f019408e80170082016c01e805b06720c0c0f5883a80b709bc4d64041866e168a00bc11d01ee164403280990002033c0208017099e025c2e78a31115e26dc5128083191207ac2618848802f0194000844301ee010408e8591019e10c40468017007b0c0c0f58812802f005c18181eb1081005e49f86370b22189c1778c9d0cf60eac35e886106060bc417a801703d6210a00bc62706160fb4177872b08ba05e423d8527093632c401e810300b60d5c1cc854d002d023631b862705da1a8c18583ed05de32745028a03141a22840bc867b06d2178419d87bb054e00d2020c3010002033c0468097023a03dc2c88065088610c446280411541025e1c580310546025a020c62705da1a8c2c885e10ca6189c1778c9d10c2147c1d584cf060a049c02080af08b617f436280f504b6271a046c301023a03dc03280010886033c05081eb011902862c88653060a0284093c1eb109d0476032811d024b04944d983391155049619b8886823b04740008285012e03dc2c880650886033c180812507162942092c63d086228b409284bd1475049631382ed0d460c2c1f682ef193a19ec2f0833b054e28ec52887dd006a1b2a08ec0651412047419b826f112904760008285012e03dc2c880650886033c08e838b1525047653f88c10c4e0c2c1f6810d08f62a22050c62706160fb4156810d00820da423d820b071a2a2a032c0cf0142171437484450892115407b8591006e0414032810b015a1222032c5910b8a189c49e887b125a153c08e8695125e0744032410b860218dc43e894b12920cdc14c41058b5217e207bc00101962502079c3330405037614580df08d5028600080cf01420af406e40df8b221222050c001019e0a1404b80a101bb0a2c06d85910add036e000899681431714109854f0141033e06780d30002193c38f40d38b2613ba067c0010c9e1c7c065c00108d5030e57a850f120902d630e861316aa0812056c3a90426153c1048030814308d43778584812f10842e94091870606d203bc385009e066a03ac4e10486138405680dc80cb00a400d81e30386092c0c980c08003000c00040618b1e20cc1818952809b18e417b40398c3e0b44169800f83822132004c83106062542000c00103ce14040f08001800200243428453001e16f401084e90856019434284530df616f401084e9085607ac213842d0bea18c413a80ca801f000400480db03521a14229862703d6013431a80390a26091c26d81bd047605440f68699046e0f2c214855f00c606ec23284a70be201dc04887c70e32018417c812705f6037c110858f001e257a030c2f30542163c4af4039809a000400481eb01b6025c01b8039059e018418188310b1e20ca026c653001201343428453048e07b428984db02a207ac0de8237085206ec1a9404d8002002406d803700ea0c04026858f12750136180893c801301340048383036a15e42a9861f0c3a16f41bd82b9043e02d416c409785e6007c2c7829c80c32554030805912a101d60d480a11229002600486870cc2000417380c30a3a1a1c06385bd0896156c04b867f019e17b407b82ab05b5007e43e83391229004e0b382cf040100263298001003e013406980c70b7a) (ReplayFast.packedGroup 6 0xc01c800b0416010c02080250422085c07d8689041607ac31b85b7019625241b584dd0eee005a001c00b0086082c0208003003d009600980248087144443e40418342255201cc09300b5002e03580390016264201cc04102ce00e400580e680730004035800b008200e403d8a8719ca0b4430a862102ce0604006850102be193c4a7895d08c6020408a40418016016a01ac1dd0181007650083331141004604a81411031002e00081eb0022019c03582d9001233940c0816705a20404015806f021a193c31b80cb0b6200dc005833301ea029a008c09303d63394310816705a2007431b80390302019c035804101960024029802b0b62012402180370506004401a84bb056e0f2c0ef81b280cf026407081eb00ce060416c4099812600e632781670071024e0f582d8811f131c07f40858d1202d203dc0e100ce0602037c4cf019901960328093066e050a036c6270c6e1dba035c06b007e0b640f5894e80d700fc1808303104207ac01f893880c30cdc19788b6807f06b40b3803e809b0934111403f807e01341c6403f809a06d401f8063011e0182031c61f0aa2154c0584061807e02640f3806d022d013601f837700dd00fe0b3864f0072170c1bf86f8807300e40928ce50302188430a82d100f601ac026803700020184080862705d6018c24287570102252401f89468103118c25d862706060cf4669851f0d8a12bc1d081111052209c06c883280f706040af812b0109018e01581eb12b901862db85b912310136035862712be01344a888890406262201cc039024a020403d813f0266067c031830b07da02e406981eb00c1034e03d8133027e0c2c1f68122817304fc55e8aab155e2a9c1b5845d0f390206092803919ca0b44310801d059604cc0318963010218a44cf4081833e018654c833d04e219f201dc33d0edd00e631b8061007200ec0c08101010207ac08a806b00021aac08586230236034a040c1eb07ed013649185bb12d500ee0308ce50c4202e201cc06119ca057c01d803903d60132030c12500c2002408c81810202020401b800b8c4e0bac3ab80ed060603dc4a4813d0016252a076c82908f620aa040c5b70b72044a030cce500c20604095808080c33394092862105a200740048105001a046403080ec823300ac012833301e903b608c80ec820b1884168801d02090496672861f05a60b440e081a4824722444c289810f4220e2090cc9b0dbe12ca08cc1191331047e4488973010624aa088c111023e00b208ec1f91179034e49189191236034c48e406d835e1764221895d13262484313833105da0f540368994822f078406540f586062042073c88706662572012c16b0662009201dc03b010102ae313877a8057251418188248023000432a87ad0d461e9c3c3862705f214b4073888b111e02ac440400789b60044086802b05a2001a06cc36b030d029e09e80d90d56029c19988b8814f029c3558333117503662db85b114f102e606c8608800f001c672821101e901360c08101009a000405c8115023a140c0908116823b000403586aa823716e42dd8ac8801f085400741199306130441740df81be142c2878974822b056c4cc400f83ca003a089c0f71079036e05d8266807f0dac06d803e819b18541d480cc821b04ac07d41038206043459e410b821616dc2dc89cc821b16c42db8ae68217276c2dd8ac2820b16e42db89ce820716cc2d88adc81f706c400e409d89920dd41d083c6810b33940c0809d099204da031c161010a236a028c05100c503de181894681d720e40758958811b05640b2815d18b9004e1558012806b00d4033808d04f503d60e582b881db01343554053826e0602028c05100a60602075c13b130903a64b983d1131d039e446833312c10106020818081bf2214283888281bb23042858a8e81b717f423e40d3897a029a067c5490eee1e6c45e82c704d103262a4848b09aa0b12061c32b034601a2008c155002208440c540b7867a327a057c36b02ad02b628986748157180c300409f8c2a033204ec615019a0e840e540958a1e025204cc1c7019d024e19882a480f7189c03d408d864203ea043c5ad010d022e2d8822680df045405b404180a204da01ec6450a360532012c3331129007600886d8803300642878507117d006653e850b1175005e3c887c70c0a177a008c38506ea08a40d881f48003000401e8017002206b406e4011807a005c159809d0021005e00c8017002205f412b40178032000400e80410672005c0f080cb0002007400c80410672005c0f0859112a60c0c144401d807a00ec0408019003a0784672806b030613cc1558068803b00740f38019003a00940558303103e0cc4412401d803201ac01e803b010201bc02a801d0cde024c034818280df0064045801e80d70a84073404192521644492403d807a000404681eb019500f62c9808d015e010200cc01900de02b42c8803d12a6078404c401980de01ac064801901a60042037c0db007a02b42c88953015a00f403580010b22027c03780df00760af43138949128e020428682eb018606644a540df80aa0a6a06dc03d053501be01e894e80d702b42c98951007b01ac000864f01b600f40af80e8807b037c03780e903c200f2074c0ad0b2601ac14e40df80d602b42c980af860607ac418406f80d60004328406b80d6016c03780af0706))) (q (q (ReplayFast.packedGroup 6 0x1441140078c9e1ae4002c0070c5e001416c8060800b001c267800b030606041698559000a077c0a4400b800e18bc26786350d12079c0058559009e04e404681df03da005c0ec8013011202b4289820f03a60274086808f00ca0e440118036802700640778013060600ac23b865309fe2532009c98f1302004c4b14017817e01ba009c4ff02fe05740b28c58801718bc26781e70c6a33940b380130c36185430f82d1013e033408683a100a2037c00e80f1079610c422984490b1a002c08180170f0226aa003c00709e2079c00f801912b200844c2400789e2079c016803d003e1a2426d802902de00c40f680071a320104075811f005d00c6344815d02ca00a40038d1d18a6010408f402d803e13c401682ff128500be0508c7e805b007c2788042803f0b64016830303ce13c400c801f020e2522016c30303ce000416c805512a1007e27881e70032189c000847712a2143c04281ad128e245400f8076805302cc0fa402193021264290898e803321f41818890802701ac67c8029125600640da80130772015a009ccf90cfe01ac00c8013036a0d3c2de8387004200a449581cd03ca00b41d680fd03aa21a2016c973135216b41e483a509d200b42f881bf028e333428f8052805b1794019827c8043114c2678685004100a633f806b19f2006404889810c5607344d4834f134a00b4014402180421ac4274402d866a0ce44a18063112100a64b9804b131d006633f806b19f218c41c78019135226ac4b9892b005a26942a58029034a08cc30e861f0c2219cc33a8981131e03a422f8087169a05dc1ea837112c60cc4024402999f219fc035802d134a00641c1898112e614341b489a90a9600a408f81e7133100b667c806b0026025c13f8998803333e433f806b064a094c1b4838707060ddc2a2801900fe05b4014c38f135225cc07486d10b3900662e2821304a6153c03589a50c22187c1408283047e26a44d5802f07aa1f2c3cf863f0cf6147c19d8999048a064426781c50241004e01680130cfe01ac67c8031034a08cc192861f0aa619cc672867508a200d44c089730a1a035c34c801b0c3e00a40be8018806b004c01881a50c22187426b807100be05140ee81eb031d00c6009806b19f201ec06b8046805b004c0da81cd07620e1c1de886703ca05140638698802700ec01685bd00f20174018804503ca21341dd83b1077a031c3438013037200d201dc02d0b7a01e402281e5109a0eec1fe402d805a0ddc2ac807919f206dc01d402d8ab201e40228075005a0ed403984d7009a07ac22c404d883e00d606284b0805b18c467c80450ab201cc03c81e5047a19cc33a84d707820e941d081b70ce219cc3368045005a00dc2a18035002a1144022802d00b60134014407999f201e42ac407b83d6266203cc045004e00ee0f5805b133100a64d4894312b226ac4b185a9065e00ea013c029004e075a01dc643007501de04185bb085d01d60f286be80df06cc1d284cf0791019e10c803e80cb0d84298854280c32564174894280b320e4408881f104e189c11540539352269407481ce8097142413540498c561f62021ca0f05fe256201bc4a7094207fa00ec6290c5625e200cc0db032e19ba00bc8910666258a00ac9770a0e261a009c0bb017a175a006c1b100e9000e00081e70136000600080030026057c00b85008007005c0098003001a0c0449f8549003212ec00e860b03a633fc00a814b0c42030c11f80d514a9007600c84bb001a0c0449f80170c4a00dc00980030c52074c0a58079003a043c27689b3033a1f2a00cc00d060224fc00b8625006e004c31b800308c6121c00c820b0086182c52a404381f201945b1869101c5003601b80170026000c00683090c162a5c504801701ba230454a83370091003600b80dd006e000c00985170c6e18a400682eb05de1aac24284bb14122a5431481a105ba032201bc5ab05ad007652588b301e6286a00cc0b70095005e3448013000600dc02040138026016c00c89950b5618a4443898701e6005c4ae40198026253a00bc2cf02ce1bac10580c3047e0472009c0030c52155428a8689002e006418180930c6a07ac16a80f5105a16ac079882502ce0294009401989761a2400185150c9e18a4049844903d61b840a882d5027a25240f6851f0a5616ac26181d9102a214c425845f0151005e31b86290f1e1e9c00b8303012607ac16a8829105a117c06740178f1e1eb43448637000600640f582d50b56010c35580cb003a005a025c78f0f5a1a8c3d387870b6218dc24380a3043603942ee40498c520684055805901ca1e02021c78f0f4a327431b867b0a46028a01bc37d006d0106224837d02f61b640aa828d1a3a100a01bc68919521b6200ec5c7057e081a006c0610039000e2aa800d000625a2006c001000600e4006815f0a01005e00f830301ea0ce440f400d8072002c001800d002e00dc19c8921042218dc10585010082253c4ca87e3132e1f9c4bb808b0d1e0dac219843506860d046908792808318d45b185c1057e07a40258d5d0a3a162200bc00b0416005c0204037910e000e00181eb004b03dc41340038002000c01c800b0606005c012815f0a26136c07a8077067203ec108881e804b07ac41a8829015e20b200bc3030016082c00b815f01ea01f441a40178b6e002c10580370342335c1b5897c8007) (ReplayFast.packedGroup 3 0x7ac00340038072019c000c00100050036282800d002900060f581e100022642007c5bd0026003c1fd40138036009a005c00b132d003e10e800e8017002c0f58836801713c40a980cb1355002638a8008800b054c002899880130024003800b00260c0c4cc40138a0221da005c00900160bfc008c007105d002e00580071271002e003882f0012001c3d5825519f2185425d84df1306060c00a897702021d743a9872b01a2261a004c007129d000e0018008800f001c00284f11071001e00281e70c9e00043448007001202140d6803f004a082c10a821d01f6004400580f5103e016419c85bb054e0d4c19d806c8017)) (q (ReplayFast.packedGroup 1 0x601c8003000200fc10e8215000e1404006894f1242003c00585b5002601b419c8331110e04244ae401386760cf40ee895d0dd604240348668800f) (ReplayFast.packedGroup 0 0x24001801103d600044cc4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25808 : (runProg 6 (evenMask 217) (s25808,get4 s25808 0) p25808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h55 h63 h64 h69 h80 h84 h91 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4407 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5313 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R Z6488 u116 116),Z1971,Z1971⟩,(R u57 Z2947 57)⟩,⟨⟨Z259,(R (R Z4910 u20 20) u84 84),Z259,Z259⟩,⟨(R Z1127 u94 94),(R Z5467 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,(R Z6931 u55 55),Z2177,Z2177⟩,(R u126 Z3302 126)⟩,⟨⟨Z440,(R Z5037 u48 48),Z440,Z440⟩,⟨(R u28 Z1398 28),(R Z5784 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2320 u61 61),Z3524⟩,⟨⟨Z615,(R (R Z5155 u20 20) u84 84),Z615,Z615⟩,⟨(R u100 Z1751 100),Z6080,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2660 u116 116),Z3799⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4752 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u84 84),(R Z5366 u48 48),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2013 71),Z6604,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z305 7),(R Z4937 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z5499 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2226,Z3333⟩,⟨⟨Z481,(R (R (R Z5066 u20 20) u48 48) u84 84),Z481,Z481⟩,⟨Z1484,(R (R Z5832 u109 109) u117 117),Z1484,Z1484⟩,(R u63 Z2413 63),Z3609⟩,⟨⟨Z657,(R (R (R Z5183 u20 20) u84 84) u117 117),Z657,Z657⟩,⟨(R u100 Z1793 100),Z6172,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2743 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5387,Z1032,Z1032⟩,⟨Z2058,(R Z6684 u116 116),Z2058,Z2058⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4959 u48 48) u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1224,(R Z5710 u48 48),Z1224,Z1224⟩,Z2252,Z3385⟩,⟨⟨Z517,(R (R Z5085 u20 20) u84 84),Z517,Z517⟩,⟨(R u63 Z1571 63),(R Z5869 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u80 Z2498 80),Z3668⟩,⟨⟨(R u7 Z723 7),(R (R Z5214 u91 91) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6260,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u126 Z2813 126),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4822 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,(R Z5420 u91 91),Z1080,Z1080⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z387,Z5006,Z387,Z387⟩,⟨(R u28 Z1299 28),Z5744,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u100 Z2283 100),Z3449⟩,⟨⟨Z561,(R (R (R Z5111 u20 20) u84 84) u117 117),Z561,Z561⟩,⟨(R u65 Z1692 65),Z5996,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2605,Z3732⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z5275,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6408,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R (R Z2902 u55 55) u64 64),(R (R Z4134 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4639 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z5320 u48 48) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,(R u121 Z2951 121)⟩,⟨⟨Z270,(R (R Z4915 u20 20) u84 84),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5474 u48 48) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z7033 u55 55),Z2187,Z2187⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z456,(R Z5043 u117 117),Z456,Z456⟩,⟨Z1447,(R (R Z5798 u48 48) u117 117),Z1447,Z1447⟩,(R u62 Z2356 62),Z3546⟩,⟨⟨Z623,(R (R (R Z5166 u20 20) u84 84) u109 109),Z623,Z623⟩,⟨Z1755,(R Z6100 u55 55),Z1755,Z1755⟩,(R Z2664 u116 116),Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4758 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),Z5370,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6628 u55 55),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z316 7),(R Z4944 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,(R Z5547 u117 117),Z1198,Z1198⟩,Z2233,Z3351⟩,⟨⟨Z485,(R (R Z5070 u20 20) u84 84),Z485,Z485⟩,⟨(R Z1497 u94 94),(R Z5841 u48 48),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2423 u48 48),Z3620⟩,⟨⟨Z677,(R (R (R Z5188 u20 20) u84 84) u117 117),Z677,Z677⟩,⟨(R u100 Z1799 100),Z6200,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2774 62),Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z5393 u109 109) u117 117),Z1049,Z1049⟩,⟨(R u100 Z2067 100),(R Z6704 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z340 7),(R Z4963 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2270 100),Z3412⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1582 96),Z5926,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z2512 57),Z3677⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5218 u91 91) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6276,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R Z2821 u117 117),Z3883⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4864 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1087,(R Z5425 u91 91),Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z404 1),Z5015,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5754 u48 48),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u100 Z2288 100),Z3458⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5141 u20 20) u48 48) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,Z2611,Z3738⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R (R Z5288 u109 109) u117 117),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1925,Z6432,Z1925,Z1925⟩,Z2920,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4733 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z5330,Z895,Z895⟩,⟨(R u7 Z1984 7),Z6572,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z293,(R (R Z4919 u20 20) u84 84),Z293,Z293⟩,⟨(R u7 Z1146 7),(R (R Z5488 u48 48) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z7545 u55 55),Z2196,Z2196⟩,Z3320⟩,⟨⟨Z469,Z5054,Z469,Z469⟩,⟨Z1455,Z5805,Z1455,Z1455⟩,(R u62 Z2368 62),Z3566⟩,⟨⟨Z631,(R (R (R Z5172 u20 20) u48 48) u84 84),Z631,Z631⟩,⟨Z1763,Z6124,Z1763,Z1763⟩,Z2671,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4762 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5377,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,(R Z6652 u55 55),Z2030,Z2030⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z321 71),(R Z4948 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u32 32),(R (R Z5559 u48 48) u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2237,Z3357⟩,⟨⟨Z489,(R (R Z5077 u20 20) u84 84),Z489,Z489⟩,⟨(R u62 Z1509 62),(R (R Z5847 u48 48) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2450 u109 109) u127 127),Z3644⟩,⟨⟨Z683,(R Z5200 u109 109),Z683,Z683⟩,⟨(R u100 Z1848 100),Z6220,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u62 Z2783 62),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4804 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5398 u48 48),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2072,Z6713,Z2072,Z2072⟩,(R u28 Z3080 28)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4972 u48 48),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1270 121),(R Z5733 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2274,Z3427⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5950 u55 55),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u121 Z2541 121),Z3696⟩,⟨⟨(R u71 Z746 71),Z5262,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6292 u55 55),Z1879,Z1879⟩,(R (R Z2873 u117 117) u127 127),Z4057⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4879 u109 109) u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1103,(R Z5454 u91 91),Z1103,Z1103⟩,⟨Z2145,Z6894,Z2145,Z2145⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z421 65),(R Z5025 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1342 28),(R Z5769 u48 48),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2299,Z3501⟩,⟨⟨(R u80 Z585 80),(R (R Z5145 u20 20) u84 84),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1736 u36 36),Z6032,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2622,Z3756⟩,⟨⟨Z811,(R (R Z5294 u48 48) u117 117),Z811,Z811⟩,⟨Z1949,Z6452,Z1949,Z1949⟩,(R Z2927 u116 116),Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z5336 u117 117),Z908,Z908⟩,⟨(R u7 Z1995 7),Z6588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z297 u69 69),(R Z4930 u48 48),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1165 71),(R (R Z5492 u48 48) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2212,Z3324⟩,⟨⟨Z476,(R (R Z5062 u20 20) u84 84),Z476,Z476⟩,⟨(R Z1469 u61 61),(R (R Z5820 u48 48) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2393 126),Z3591⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z5176 u20 20) u48 48) u84 84),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1788 u36 36),Z6148,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2729,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4766 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5382 u109 109),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2053 u36 36),(R Z6668 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),(R Z4955 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R Z5573 u117 117),Z1212,Z1212⟩,Z2241,Z3375⟩,⟨⟨Z493,(R (R (R Z5081 u20 20) u48 48) u84 84),Z493,Z493⟩,⟨(R u62 Z1520 62),(R Z5857 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2485,Z3651⟩,⟨⟨(R u7 Z716 7),(R Z5204 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1855 100),Z6240,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u62 Z2790 62),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4810 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5404 u117 117),Z1076,Z1076⟩,⟨Z2080,Z6748,Z2080,Z2080⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z366 71),Z4976,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,(R Z5739 u117 117),Z1288,Z1288⟩,Z2278,Z3443⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1666 1),Z5968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2581,Z3712⟩,⟨⟨(R u80 Z785 80),(R Z5270 u48 48),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1895,Z6380,Z1895,Z1895⟩,Z2878,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4904 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5461 u91 91),Z1121,Z1121⟩,⟨Z2157,Z6898,Z2157,Z2157⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5032 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5775 u117 117),Z1352,Z1352⟩,Z2310,Z3517⟩,⟨⟨Z602,(R (R Z5151 u20 20) u84 84),Z602,Z602⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,(R Z2635 u55 55),Z3778⟩,⟨⟨(R u65 Z840 65),Z5300,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6472,Z1955,Z1955⟩,(R u57 Z2939 57),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4563 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5317 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R Z6492 u55 55),Z1972,Z1972⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z267,(R (R Z4911 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5468 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,Z6951,Z2183,Z2183⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z447,(R (R Z5038 u48 48) u117 117),Z447,Z447⟩,⟨(R u28 Z1404 28),(R (R Z5789 u48 48) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2321 u61 61),Z3531⟩,⟨⟨Z618,(R (R (R Z5158 u20 20) u48 48) u84 84),Z618,Z618⟩,⟨(R u100 Z1752 100),Z6084,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2661 u116 116),Z3800⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5367,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z6608,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z306 7),Z4938,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5503 u91 91) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2228,Z3335⟩,⟨⟨Z482,(R (R Z5067 u20 20) u84 84),Z482,Z482⟩,⟨Z1487,(R (R Z5833 u109 109) u117 117),Z1487,Z1487⟩,(R u63 Z2415 63),Z3610⟩,⟨⟨Z658,(R (R Z5184 u20 20) u84 84),Z658,Z658⟩,⟨(R u100 Z1794 100),Z6184,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2744 u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4790,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5388,Z1038,Z1038⟩,⟨Z2059,(R Z6688 u55 55),Z2059,Z2059⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z334,(R Z4960 u91 91),Z334,Z334⟩,⟨(R u96 Z1228 96),Z5711,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2258,Z3386⟩,⟨⟨Z519,(R (R Z5086 u20 20) u84 84),Z519,Z519⟩,⟨(R u63 Z1572 63),Z5874,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2501,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5215 u48 48) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1866 100),Z6264,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2815 126),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4849,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R Z5422 u91 91),Z1081,Z1081⟩,⟨(R u57 Z2102 57),Z6885,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u1 Z389 1),(R Z5008 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1300 28),(R Z5747 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2284,Z3451⟩,⟨⟨(R u28 Z562 28),(R (R Z5113 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1698 65),Z6008,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2607 u116 116),Z3733⟩,⟨⟨(R u80 Z797 80),(R Z5278 u48 48),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6416,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2912,(R (R (R Z4161 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4659 u48 48) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5321 u91 91),Z864,Z864⟩,⟨Z1976,Z6516,Z1976,Z1976⟩,(R u121 Z2952 121)⟩,⟨⟨Z287,(R (R Z4916 u20 20) u84 84),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5476 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,Z7049,Z2188,Z2188⟩,Z3317⟩,⟨⟨Z458,Z5044,Z458,Z458⟩,⟨Z1449,(R Z5800 u48 48),Z1449,Z1449⟩,(R u62 Z2358 62),Z3547⟩,⟨⟨Z624,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z624,Z624⟩,⟨Z1756,Z6104,Z1756,Z1756⟩,Z2665,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4759 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5374 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z317 7),(R Z4945 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5549,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2234,Z3352⟩,⟨⟨Z486,(R (R Z5071 u20 20) u84 84),Z486,Z486⟩,⟨(R Z1498 u94 94),(R (R Z5843 u48 48) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2432,Z3632⟩,⟨⟨(R Z678 u16 16),(R (R Z5190 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1817,Z6208,Z1817,Z1817⟩,(R u62 Z2777 62),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4799 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R Z5394 u109 109),Z1051,Z1051⟩,⟨(R u100 Z2068 100),(R Z6706 u55 55),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z341 7),Z4969,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5725 u48 48) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2271,Z3422⟩,⟨⟨Z541,(R (R (R Z5093 u20 20) u84 84) u91 91),Z541,Z541⟩,⟨(R (R Z1605 u91 91) u127 127),Z5930,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u57 Z2518 57),Z3689⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5233,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6280,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2857,Z3884⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4869 u48 48),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1093,(R Z5426 u91 91),Z1093,Z1093⟩,⟨(R u121 Z2123 121),Z6890,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z405 1),(R Z5017 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5761 u48 48) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2291,Z3489⟩,⟨⟨(R u80 Z579 80),(R (R Z5142 u20 20) u84 84),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1729,(R Z6028 u55 55),Z1729,Z1729⟩,(R Z2612 u116 116),Z3739⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z5289 u109 109),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1928,Z6436,Z1928,Z1928⟩,Z2924,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5332 u109 109),Z897,Z897⟩,⟨(R u7 Z1986 7),Z6576,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z294 u69 69),Z4921,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1158 71),(R (R Z5489 u48 48) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2198,Z3321⟩,⟨⟨Z470,(R (R Z5057 u20 20) u84 84),Z470,Z470⟩,⟨Z1458,(R Z5812 u117 117),Z1458,Z1458⟩,(R u126 Z2386 126),Z3568⟩,⟨⟨Z637,(R (R (R Z5173 u20 20) u48 48) u84 84),Z637,Z637⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,Z2677,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4763 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5378 u117 117),Z943,Z943⟩,⟨Z2033,Z6656,Z2033,Z2033⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z322 71),Z4949,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5561 u109 109),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2238,Z3359⟩,⟨⟨Z490,(R (R Z5078 u20 20) u84 84),Z490,Z490⟩,⟨(R u62 Z1510 62),(R (R Z5848 u48 48) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2451 u109 109) u127 127),Z3645⟩,⟨⟨(R u80 Z689 80),(R Z5201 u48 48),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1849 100),Z6224,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u62 Z2786 62),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4805 u91 91) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5399 u48 48) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2073 100),Z6714,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z363 71),Z4973,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R (R Z5734 u48 48) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2275,Z3428⟩,⟨⟨Z546,(R (R (R Z5097 u20 20) u84 84) u91 91),Z546,Z546⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5956,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u121 Z2542 121),Z3707⟩,⟨⟨(R u71 Z748 71),(R Z5264 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1885,Z6356,Z1885,Z1885⟩,(R (R Z2875 u117 117) u127 127),Z4067⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4880 u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1105,(R (R Z5456 u91 91) u109 109),Z1105,Z1105⟩,⟨Z2147,Z6895,Z2147,Z2147⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),Z5027,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),(R (R Z5770 u48 48) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2304,Z3503⟩,⟨⟨(R u80 Z590 80),(R (R Z5146 u20 20) u84 84),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u100 Z1739 100),Z6036,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2623,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5295 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z6460,Z1951,Z1951⟩,Z2928,(R Z4286 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5337,Z909,Z909⟩,⟨(R u71 Z2007 71),Z6592,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z298 u69 69),(R Z4933 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1167 71),(R Z5494 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2213,Z3326⟩,⟨⟨Z478,(R (R Z5063 u20 20) u84 84),Z478,Z478⟩,⟨(R Z1470 u61 61),(R (R Z5821 u48 48) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2394 126),Z3595⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5178 u20 20) u84 84),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1789 u36 36),Z6152,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2738,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4768,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5383 u48 48),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2054 u48 48),(R Z6672 u55 55),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R Z4956 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1217 96),Z5574,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2242,Z3380⟩,⟨⟨Z503,(R (R Z5082 u20 20) u84 84),Z503,Z503⟩,⟨Z1553,(R Z5858 u117 117),Z1553,Z1553⟩,(R u80 Z2487 80),Z3661⟩,⟨⟨(R u7 Z719 7),Z5205,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1857 100),Z6244,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 Z2792 62),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4811 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5405,Z1077,Z1077⟩,⟨Z2083,Z6760,Z2083,Z2083⟩,(R Z3120 u92 92)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4977,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 Z1289 28),Z5740,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u100 Z2279 100),Z3445⟩,⟨⟨Z555,(R (R (R Z5107 u20 20) u84 84) u109 109),Z555,Z555⟩,⟨(R u1 Z1668 1),Z5976,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2582,Z3713⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5271,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1897,Z6392,Z1897,Z1897⟩,Z2897,(R (R Z4125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5464 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2159,(R Z6899 u116 116),Z2159,Z2159⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z5033 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5776,Z1358,Z1358⟩,Z2313,Z3519⟩,⟨⟨Z603,(R (R Z5152 u20 20) u84 84),Z603,Z603⟩,⟨Z1746,Z6060,Z1746,Z1746⟩,Z2651,Z3780⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6476,Z1957,Z1957⟩,(R u57 Z2940 57),Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4575 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5318 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,Z6500,Z1973,Z1973⟩,(R u121 Z2949 121)⟩,⟨⟨Z268,(R (R (R Z4913 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨Z1129,(R Z5471 u91 91),Z1129,Z1129⟩,⟨Z2185,Z6955,Z2185,Z2185⟩,(R u126 Z3304 126)⟩,⟨⟨Z452,(R Z5039 u48 48),Z452,Z452⟩,⟨(R u28 Z1410 28),(R (R Z5792 u109 109) u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2348,Z3534⟩,⟨⟨Z620,(R (R Z5163 u20 20) u84 84),Z620,Z620⟩,⟨(R u100 Z1753 100),Z6092,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2662 u116 116),Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4754 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),Z5368,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2018 71),Z6612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2965⟩,⟨⟨(R u7 Z308 7),Z4941,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5534 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2230,Z3337⟩,⟨⟨Z483,(R (R Z5068 u20 20) u84 84),Z483,Z483⟩,⟨(R Z1495 u94 94),(R (R Z5839 u48 48) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2417 63),Z3611⟩,⟨⟨Z661,(R (R Z5185 u20 20) u84 84),Z661,Z661⟩,⟨(R u100 Z1796 100),Z6188,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2745 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4792 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5390 u48 48) u109 109),Z1044,Z1044⟩,⟨(R u100 Z2061 100),Z6692,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),(R Z4961 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),Z5715,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2267 u36 36) u48 48),Z3388⟩,⟨⟨Z523,(R (R (R Z5088 u20 20) u84 84) u91 91),Z523,Z523⟩,⟨(R Z1574 u32 32),Z5878,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2507,Z3671⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5216 u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6268,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u126 Z2816 126),Z3881⟩⟩,⟨⟨⟨Z141,(R Z4852 u48 48),Z141,Z141⟩,⟨Z1082,(R (R Z5423 u91 91) u109 109),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6887,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z392 1),Z5010,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1302 28),(R Z5748 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u100 Z2285 100),Z3454⟩,⟨⟨(R u28 Z566 28),(R (R Z5138 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1703 65),Z6012,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2608 u116 116),Z3735⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5281 u117 117),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6424,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2913,(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4666 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R Z5322 u91 91),Z882,Z882⟩,⟨Z1977,Z6524,Z1977,Z1977⟩,(R u121 Z2953 121)⟩,⟨⟨Z289,(R (R (R Z4917 u20 20) u84 84) u117 117),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5479 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z7280,Z2189,Z2189⟩,Z3318⟩,⟨⟨Z459,(R Z5051 u117 117),Z459,Z459⟩,⟨Z1450,(R Z5803 u117 117),Z1450,Z1450⟩,(R u62 Z2365 62),Z3550⟩,⟨⟨Z625,(R (R (R Z5169 u20 20) u84 84) u109 109),Z625,Z625⟩,⟨Z1757,Z6108,Z1757,Z1757⟩,Z2667,Z3808⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4760 u20 20) u84 84) u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),(R Z5375 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),Z6636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4946,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5551 u109 109),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,Z2235,Z3353⟩,⟨⟨Z487,(R (R (R Z5073 u20 20) u84 84) u91 91),Z487,Z487⟩,⟨Z1499,(R Z5844 u48 48),Z1499,Z1499⟩,(R (R Z2448 u109 109) u127 127),Z3633⟩,⟨⟨(R u80 Z679 80),(R Z5193 u91 91),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1845 100),Z6212,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 Z2780 62),Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4802 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5395 u109 109),Z1060,Z1060⟩,⟨Z2070,(R Z6708 u55 55),Z2070,Z2070⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨(R u7 Z344 7),Z4970,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5730 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2272,Z3424⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5934,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u57 Z2525 57),Z3690⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,Z2858,Z3885⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4872 u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1098,(R (R Z5427 u91 91) u117 117),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6892,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z415 65),Z5018,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5766 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2296,Z3498⟩,⟨⟨Z581,(R (R Z5143 u20 20) u84 84),Z581,Z581⟩,⟨(R Z1734 u36 36),Z6029,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2613,Z3741⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z5292 u48 48),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,(R Z2925 u116 116),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4736 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R Z5333 u48 48),Z899,Z899⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z295 u69 69),(R Z4922 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1161 71),(R (R (R Z5490 u48 48) u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2200,Z3322⟩,⟨⟨Z472,(R (R (R Z5058 u20 20) u84 84) u91 91),Z472,Z472⟩,⟨Z1461,(R (R Z5818 u48 48) u109 109),Z1461,Z1461⟩,(R u126 Z2388 126),Z3585⟩,⟨⟨(R Z646 u69 69),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1779,Z6136,Z1779,Z1779⟩,(R (R Z2689 u20 20) u36 36),Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5379,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2046,Z6660,Z2046,Z2046⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z327 71),Z4950,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5562 u109 109) u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2239,Z3372⟩,⟨⟨Z491,(R (R Z5079 u20 20) u84 84),Z491,Z491⟩,⟨(R u62 Z1518 62),(R Z5850 u48 48),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2452 u127 127),Z3647⟩,⟨⟨(R Z703 u94 94),Z5202,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1851 100),(R Z6228 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u62 Z2787 62),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4806 u48 48) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5400 u48 48),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u100 Z2074 100),Z6731,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z364 71),Z4974,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5735 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 Z2276 100),Z3430⟩,⟨⟨Z548,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z548,Z548⟩,⟨Z1659,Z5960,Z1659,Z1659⟩,Z2560,Z3708⟩,⟨⟨(R u71 Z749 71),Z5265,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z6360,Z1888,Z1888⟩,(R Z2876 u127 127),Z4083⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4885 u48 48) u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R (R Z5457 u48 48) u91 91),Z1108,Z1108⟩,⟨Z2149,Z6896,Z2149,Z2149⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5029 u48 48) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),(R Z5771 u48 48),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2306,Z3505⟩,⟨⟨(R Z596 u92 92),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1740 100),Z6040,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2629,Z3775⟩,⟨⟨(R u1 Z817 1),(R Z5296 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1952,Z6464,Z1952,Z1952⟩,(R Z2929 u116 116),(R Z4287 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4747 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5338,Z910,Z910⟩,⟨(R u71 Z2010 71),(R Z6596 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z303 7),Z4934,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),(R (R Z5495 u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2220,Z3327⟩,⟨⟨Z479,(R (R Z5064 u20 20) u84 84),Z479,Z479⟩,⟨(R Z1471 u61 61),(R (R Z5824 u109 109) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2396 u109 109),Z3596⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5180 u20 20) u84 84),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1790 u36 36),Z6160,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2740 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),Z5384,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6676,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),(R Z4957 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),Z5575,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2245,Z3382⟩,⟨⟨Z514,(R (R Z5083 u20 20) u84 84),Z514,Z514⟩,⟨(R u63 Z1566 63),Z5860,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u80 Z2489 80),Z3663⟩,⟨⟨(R u7 Z720 7),(R Z5208 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1859 100),Z6248,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2809 126),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4815,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1078,(R Z5412 u117 117),Z1078,Z1078⟩,⟨(R u57 Z2086 57),(R Z6762 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5004 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1290 28),Z5741,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2280,Z3446⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5108 u20 20) u48 48) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2585,Z3716⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z5273 u117 117),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6400 u55 55),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z2899 u55 55) u64 64),(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5465 u91 91) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2161,(R Z6900 u55 55),Z2161,Z2161⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5034 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,Z5777,Z1359,Z1359⟩,(R Z2316 u61 61),Z3521⟩,⟨⟨Z606,(R (R (R Z5153 u20 20) u84 84) u117 117),Z606,Z606⟩,⟨(R u100 Z1749 100),Z6068,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2656,Z3784⟩,⟨⟨(R u65 Z845 65),(R Z5307 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6480,Z1959,Z1959⟩,(R u57 Z2945 57),Z4307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4606 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5319 u91 91) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,Z6508,Z1974,Z1974⟩,(R u121 Z2950 121)⟩,⟨⟨Z269,(R (R (R Z4914 u20 20) u48 48) u84 84),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5473 u91 91) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6976,Z2186,Z2186⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z453,(R Z5040 u48 48),Z453,Z453⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5797 u48 48),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u62 Z2354 62),Z3545⟩,⟨⟨Z621,(R (R (R (R Z5165 u20 20) u48 48) u84 84) u109 109),Z621,Z621⟩,⟨(R u100 Z1754 100),(R Z6098 u55 55),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2663 u116 116),Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z5369 u117 117),Z915,Z915⟩,⟨(R u71 Z2019 71),Z6620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z315 7),Z4942,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5540,Z1182,Z1182⟩,Z2232,Z3341⟩,⟨⟨Z484,(R (R (R Z5069 u20 20) u84 84) u117 117),Z484,Z484⟩,⟨(R Z1496 u94 94),(R Z5840 u48 48),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2418 63),Z3613⟩,⟨⟨(R Z675 u16 16),(R (R (R Z5187 u20 20) u84 84) u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1797 100),Z6192,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2772,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R Z5391 u109 109),Z1047,Z1047⟩,⟨(R u100 Z2062 100),(R Z6700 u55 55),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4962 u91 91) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5718 u48 48),Z1235,Z1235⟩,Z2269,Z3390⟩,⟨⟨Z532,(R (R (R Z5091 u20 20) u84 84) u91 91),Z532,Z532⟩,⟨(R u96 Z1581 96),Z5890,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2509 57),Z3675⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5217 u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6272,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 Z2818 126),Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1084,(R (R Z5424 u48 48) u91 91),Z1084,Z1084⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z398 1),(R Z5014 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z5750,Z1313,Z1313⟩,(R u100 Z2286 100),Z3456⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1704 65),Z6016,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2610 u116 116),Z3737⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z5285 u48 48) u109 109),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,Z2914,(R (R (R Z4163 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4683,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),(R Z5325 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6532 u55 55),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2954 121)⟩,⟨⟨Z291,(R (R Z4918 u20 20) u84 84),Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5481 u48 48) u91 91) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R Z7288 u116 116),Z2194,Z2194⟩,Z3319⟩,⟨⟨Z461,(R Z5052 u117 117),Z461,Z461⟩,⟨Z1453,Z5804,Z1453,Z1453⟩,(R u62 Z2367 62),Z3563⟩,⟨⟨Z628,(R (R (R Z5170 u20 20) u84 84) u109 109),Z628,Z628⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,Z2668,Z3823⟩⟩,⟨⟨⟨Z35,(R (R (R Z4761 u20 20) u48 48) u84 84),Z35,Z35⟩,⟨(R Z941 u20 20),Z5376,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2024,Z6644,Z2024,Z2024⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z320 71),Z4947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),Z5557,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2236,Z3355⟩,⟨⟨Z488,(R (R Z5074 u20 20) u84 84),Z488,Z488⟩,⟨(R u62 Z1507 62),(R Z5845 u48 48),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2449 u109 109),Z3642⟩,⟨⟨(R u80 Z680 80),Z5194,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1846 100),Z6216,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u62 Z2781 62),Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4803 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u69 69),(R Z5397 u48 48),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2071,(R (R Z6712 u55 55) u116 116),Z2071,Z2071⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R Z4971 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R Z5732 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2273 100),Z3425⟩,⟨⟨(R Z544 u91 91),(R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5942,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R u121 Z2535 121),Z3691⟩,⟨⟨(R u71 Z745 71),(R Z5261 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1877,(R Z6288 u116 116),Z1877,Z1877⟩,(R (R Z2872 u117 117) u127 127),(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4876 u48 48) u109 109),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1102,(R Z5429 u91 91),Z1102,Z1102⟩,⟨(R Z2131 u109 109),Z6893,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5768 u48 48),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2297,Z3500⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1735 u36 36),Z6030,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2617,Z3752⟩,⟨⟨(R u80 Z806 80),(R Z5293 u48 48),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1948,(R Z6448 u55 55),Z1948,Z1948⟩,(R Z2926 u116 116),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4740,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5334,Z907,Z907⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z296 u69 69),Z4923,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1163 71),(R (R Z5491 u48 48) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2207,Z3323⟩,⟨⟨Z473,(R (R Z5059 u20 20) u84 84),Z473,Z473⟩,⟨Z1464,(R (R (R Z5819 u48 48) u109 109) u117 117),Z1464,Z1464⟩,(R u126 Z2391 126),Z3589⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R (R Z5175 u20 20) u48 48) u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1787 u36 36),Z6144,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2690 u20 20) u36 36),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4765 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5380,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6664,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z328 71),(R Z4952 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1210 96),(R (R Z5568 u48 48) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2240,Z3373⟩,⟨⟨Z492,(R (R (R Z5080 u20 20) u84 84) u109 109),Z492,Z492⟩,⟨(R u62 Z1519 62),Z5854,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2453 u109 109) u127 127),Z3649⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨(R u100 Z1853 100),(R Z6232 u55 55),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 Z2789 62),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4807 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5401 u48 48),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2076,Z6744,Z2076,Z2076⟩,(R Z3118 u116 116)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4975 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5736 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2277 100),Z3441⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576,Z3710⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6368,Z1893,Z1893⟩,(R (R Z2877 u117 117) u127 127),(R Z4095 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4887 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5460 u91 91) u117 117),Z1114,Z1114⟩,⟨Z2154,Z6897,Z2154,Z2154⟩,(R u63 Z3230 63)⟩,⟨⟨(R u65 Z427 65),(R Z5030 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),(R Z5772 u48 48),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2308,Z3506⟩,⟨⟨Z599,(R (R (R Z5150 u20 20) u48 48) u84 84),Z599,Z599⟩,⟨(R u100 Z1741 100),Z6052,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2633,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5299 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6468,Z1954,Z1954⟩,(R Z2930 u116 116),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4751 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z5363,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6600 u55 55),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z304 7),Z4935,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5497 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2224,Z3328⟩,⟨⟨Z480,(R (R (R Z5065 u20 20) u84 84) u109 109),Z480,Z480⟩,⟨(R Z1472 u61 61),(R Z5825 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2401,Z3608⟩,⟨⟨Z652,(R (R Z5181 u20 20) u84 84),Z652,Z652⟩,⟨Z1791,(R Z6168 u55 55),Z1791,Z1791⟩,(R (R Z2741 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4776 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5386 u117 117),Z1023,Z1023⟩,⟨(R (R Z2056 u36 36) u48 48),Z6680,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z4958 u91 91) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1223 96),(R Z5581 u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2246,Z3384⟩,⟨⟨Z515,(R (R (R Z5084 u20 20) u84 84) u117 117),Z515,Z515⟩,⟨(R u63 Z1568 63),(R Z5863 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u80 Z2493 80),Z3666⟩,⟨⟨(R u7 Z722 7),(R Z5212 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1862 100),Z6252,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2812 126),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4818 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5413 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z6879 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z370 71),(R Z5005 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1291 28),(R Z5743 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u100 Z2282 100),Z3447⟩,⟨⟨(R u28 Z560 28),(R (R Z5109 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),Z5984,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2586,Z3729⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5274,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6404,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z2900 u55 55) u64 64),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z4907 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z5466 u48 48) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2162,Z6913,Z2162,Z2162⟩,(R u126 Z3301 126)⟩,⟨⟨Z436,(R Z5036 u48 48),Z436,Z436⟩,⟨(R u28 Z1397 28),(R Z5783 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2318 u61 61),Z3522⟩,⟨⟨Z609,(R (R Z5154 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1750 100),Z6076,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2658,Z3794⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6484,Z1963,Z1963⟩,(R u57 Z2946 57),(R Z4313 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25808 ok25808)
