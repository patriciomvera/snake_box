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
private def s35343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 12080332852) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 9150611997831264501844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 7305586267904576503816) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 102258474139655) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 7896017206044386557996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107586579) (lf 1130522262853320712) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 8191264189316566958122) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 8486313005409049673752) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 7822257255745224917044) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762026649) (lf 1130493676758532122) (lf 136903762026649) (lf 136903762026649)) (lf 3260687)) (node (node (lf 32437673631771) (lf 8412526031313100505116) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1026938369496236086) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 1103496269726875696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293515))) (node (node (node (lf 1204359) (lf 83571943850008) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 112162668904506) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301387) (lf 1117010363385987158) (lf 121510062301387) (lf 121510062301387)) (node (lf 1153054011731837136) (lf 7231790286609372577804) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 139271) (lf 117654858416139) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 7527109346167288709164) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 1130500272888872972) (lf 121510330671253) (lf 121510330671253)) (node (lf 958525) (lf 130856380072024) (lf 958525) (lf 958525))) (node (node (lf 99516339658901) (lf 9150503878454858579992) (lf 99516339658901) (lf 99516339658901)) (node (lf 171531867439128) (lf 954862083089530932) (lf 171531867439128) (lf 171531867439128)) (node (lf 6241869853) (lf 1103486373316771876) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 102265051635858) (lf 8412553052910864777244) (lf 102265051635858) (lf 102265051635858)) (node (lf 125907840311491) (lf 1117024657037197366) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 138004682752062) (lf 135805726941383) (lf 135805726941383)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 12080021515) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 136353133035596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1080990361923174502) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 972854492306014220) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 7822122132363240767512) (lf 1695919) (lf 1695919)) (node (lf 1369121227842879504) (lf 954857686116761644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122609976631495) (lf 1103472078591655956) (lf 122609976631495) (lf 122609976631495)) (lf 25636552798)) (node (node (lf 84022336846697872777953286) (lf 1080947480969691160) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998078618) (lf 1026919678201331764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 1130500274633703462) (lf 778271) (lf 778271)) (lf 3522861)) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 8412670172889455689804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930564976683) (lf 1103496271471706186) (lf 59930564976683) (lf 59930564976683)) (lf 3359079))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (node (lf 95669055742114) (lf 16107044954) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396716465226540220432) (lf 1130488177992351752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991349) (lf 8191327228716233981974) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 6641602569237720039448) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 1035922479409578028) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 138004682407956) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 1677910025) (lf 6641602571436743295004) (lf 1677910025) (lf 1677910025)) (node (lf 12819325103) (lf 1116994970222805046) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 1130511270018580522) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 12819095703) (lf 11543167020) (lf 12819095703) (lf 12819095703)) (node (lf 14564335813) (lf 8855473095452583051340) (lf 14564335813) (lf 14564335813)) (node (lf 7315693613) (lf 138004682899536) (lf 7315693613) (lf 7315693613)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (node (lf 13691871426) (lf 1080980466318524500) (lf 13691871426) (lf 13691871426)) (node (lf 62129722499121) (lf 8191102041038283653128) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 80999653353768227677749252) (lf 117653515976715) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 810742498040643628) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134467) (lf 137997836943368) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 130855037894724) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004497941) (lf 837753097467379736) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405351) (lf 837768493851426868) (lf 3691405351) (lf 3691405351)) (node (lf 51133398212635) (lf 1130507970409906202) (lf 51133398212635) (lf 51133398212635)) (lf 3162391)) (node (node (lf 50031738707987) (lf 9150395794262824747036) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 1117010363385823286) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 1130525564072607792) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178833))) (node (node (node (lf 1597587) (lf 83571944275992) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793849485) (lf 1080989262411497562) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731607728) (lf 7969660049559096819724) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 647199) (lf 9060565082) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 1103492968776024076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711431637323710524)) (node (node (lf 117110136316053) (lf 9150539907251877609496) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399003) (lf 8855392017465150701620) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 1103492970386636836) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 33537051025429) (lf 9150422815860589019164) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758931077) (lf 9150539925943575281722) (lf 13758931077) (lf 13758931077)) (node (lf 1071983720075411622) (lf 1130525565414785092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504774) (lf 126458065109076) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027448523) (lf 137997837049864) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 7674521155976508391444) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 98966247473176) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660497424) (lf 8412679162496524402732) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122609976533143) (lf 1130500273425743892) (lf 122609976533143) (lf 122609976533143)) (lf 17249018097)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 8855473082258443518004) (lf 4094124085) (lf 4094124085)) (node (lf 14967029918) (lf 1130514568285077542) (lf 14967029918) (lf 14967029918)) (lf 3309873)) (node (node (lf 4228112411) (lf 1080949679992815644) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 963882476483821644) (lf 15503777987) (lf 15503777987)) (node (lf 1630362445917274154) (lf 1103503968053215306) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 954857688062918700) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1130496974085505032) (lf 16174948557) (lf 16174948557)) (node (lf 2040053) (lf 1071964474460110884) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 7895981166252251250712) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1116987273641803820) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 1130496975025029142) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 5972893717) (lf 7895981168451274506268) (lf 5972893717) (lf 5972893717)) (node (lf 17248542897) (lf 1035940071326974006) (lf 17248542897) (lf 17248542897)) (node (lf 7181459491) (lf 1103500667370799146) (lf 7181459491) (lf 7181459491)) (lf 3350935)) (node (node (lf 1302685) (lf 117659287601196) (lf 1302685) (lf 1302685)) (node (lf 118761216065732) (lf 9150666036628746534988) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175177901) (lf 134706148081752) (lf 16175177901) (lf 16175177901)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 14227767350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1035945568885227606) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 130851011362824) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 112711552868493) (lf 963886877550231636) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 918828887084285996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1103463281961631756) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032793) (lf 1071978770393186374) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 83568923951128) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 7896125296833490157620) (lf 3691307031) (lf 3691307031)) (node (lf 12765570287955625001034) (lf 1130517866014703642) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293463)) (node (node (lf 85232590957988797898440714) (lf 963856087936057372) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 55531042086981) (lf 131948912263222) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 1130511271360757822) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391829))) (node (node (node (lf 872488965) (lf 963856091224653852) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 136351925076026) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 1117019159478976602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1071941383104970764) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 1080989262411497479) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8486421102795223040044) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (lf 2105589)) (node (node (lf 117110136283269) (lf 963853890255241240) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 963869283418030132) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 1103503965503078436) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 10478164998020038557708) (lf 9150503880653881835548) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377247941) (lf 102261695660090) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 1103496271203270726) (lf 62129454243941) (lf 62129454243941)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 14362402902) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 14362034262) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 138002668888144) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8191093041535610290198) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 116558433779736) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 1026915279752085548) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 1130514567077117972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 9150666023434607001652) (lf 4094074909) (lf 4094074909)) (node (lf 6376071249) (lf 1130522264866586662) (lf 6376071249) (lf 6376071249)) (lf 3522869)) (node (node (lf 6375858207) (lf 9150611967044938924060) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 1035940071327088716) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194667) (lf 134706147967050) (lf 7584194667) (lf 7584194667)) (lf 3441003))) (node (node (node (lf 1188963496839159814) (lf 963869285364187188) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59926672416811) (lf 136354877866086) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080978823360118928) (lf 1130511267736879112) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 855775195645329446) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 8855211858086892765208) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 954862082686631988) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 1130512368188047382) (lf 14564384981) (lf 14564384981)) (lf 3326217)) (node (node (lf 10268893321) (lf 774704904928591900) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 963886874261880886) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 138000118644778) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 1286289) (lf 11543593004) (lf 1286289) (lf 1286289)) (node (lf 118761216065672) (lf 8855401042256591503444) (lf 118761216065672) (lf 118761216065672)) (node (lf 1080994217999302828) (lf 130856782831710) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 10200743943) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 15435874358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947140) (lf 1026938369899003990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363505) (lf 6124985642184786214924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918820095555379332) (lf 1080980466318344203) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693858444) (lf 1026915279751790636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726246480931749908) (lf 1103472078054785036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315284696) (lf 999913473465630800) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108257235091) (lf 7527109335172172431384) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421721) (lf 918833287144243252) (lf 3691421721) (lf 3691421721)) (node (lf 1810525) (lf 138004682457114) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 102815008776339) (lf 1080949679992520732) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758931139) (lf 1117018059967332406) (lf 13758931139) (lf 13758931139)) (node (lf 65427854647335) (lf 1103500668712976446) (lf 65427854647335) (lf 65427854647335)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 125358016593996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898083468) (lf 9150621013826612281444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 7969741114352389636108) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 136347495776267) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 7896161321232462676012) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 134706147459084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007261)) (node (node (lf 7822230218758660702340) (lf 1080947480969560088) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584825526706189451290) (lf 1035926877187555380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 138004682539044) (lf 6376087639) (lf 6376087639)) (lf 3260715)) (node (node (lf 86322065875085) (lf 954848890023739420) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 9150611983537613340730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551800420) (lf 1130525565549002822) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391845))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 1130480481410842632) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8191210135125922136086) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 126454038577176) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 1116987273641672748) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 1130525562193559572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 102260621656118) (lf 4228341807) (lf 4228341807)) (node (lf 193520355475536) (lf 138004682555430) (lf 193520355475536) (lf 193520355475536)) (lf 3391803)) (node (node (lf 1826975) (lf 1080949679992946716) (lf 1826975) (lf 1826975)) (node (lf 13356277897) (lf 1026932872340865100) (lf 13356277897) (lf 13356277897)) (node (lf 7584194661) (lf 1130525566220091472) (lf 7584194661) (lf 7584194661)) (lf 3375473))) (node (node (node (lf 106507) (lf 98965107064884) (lf 106507) (lf 106507)) (node (lf 33538393350181) (lf 810742494550982700) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933443) (lf 1130514566271811592) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 972868785957175334) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 7822230218754297856024) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 1035926877187260468) (lf 3557072917) (lf 3557072917)) (node (lf 14564384921) (lf 1130525562327777302) (lf 14564384921) (lf 14564384921)) (lf 3326221)) (node (node (lf 14563877013) (lf 6862999529118679597084) (lf 14563877013) (lf 14563877013)) (node (lf 5570617411) (lf 116555346772022) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264581) (lf 1103490772168654896) (lf 57731139264581) (lf 57731139264581)) (lf 3342663)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1080980466318393428) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 5460866824533992112136) (lf 131957436235950) (lf 131957436235950)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532354) (lf 1035944469642133588) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 7674521149379438624776) (lf 1974385) (lf 1974385))) (node (node (lf 24740152582149) (lf 116553870131207) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 810742496966901804) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1103503963624030216) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 8191291210914331230250) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 810731502924365848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 837768492777685044) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711884953) (lf 1130494776270176282) (lf 16711884953) (lf 16711884953)) (lf 3293455)) (node (node (lf 50029859676187) (lf 8486313007608072929308) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 1035945568885194806) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1130517867491098672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667))) (node (node (node (lf 1335431) (lf 837753102634795032) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 9150666042126304673878) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011731837104) (lf 7305577262904345001996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253969) (lf 1117010364392734806) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 837764094731173932) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1130507969470382092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 893021) (lf 130856782725214) (lf 893021) (lf 893021))) (node (node (lf 117108525703317) (lf 954846689926742040) (lf 117108525703317) (lf 117108525703317)) (node (lf 171531867422744) (lf 8412670159695316156468) (lf 171531867422744) (lf 171531867422744)) (node (lf 761941) (lf 1130507971080994852) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 102265185853586) (lf 8486340029205837201436) (lf 102265185853586) (lf 102265185853586)) (node (lf 125908377182403) (lf 918836584605384762) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1130512371275055172) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 442375) (lf 9463472261) (lf 9463472261)) (node (lf 95668720124038) (lf 117661971955796) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 1117019159479009382) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1071975467965939724) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318982) (lf 7895909108658213191704) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1369155862660497452) (lf 8855392013067104190508) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122609976631447) (lf 1130494775867523092) (lf 122609976631447) (lf 122609976631447)) (lf 25636552766)) (node (node (lf 84023517438318590189256710) (lf 1116976278525526040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004372998013082) (lf 8855464075059188760628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 1103486373450989606) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 990878240020267148) (lf 1026906483659063324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511622) (lf 8486457149184428113996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 1130517869235929162) (lf 58830516477995) (lf 58830516477995)) (lf 3424615))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (node (lf 102266259734699) (lf 16643981402) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448525) (lf 1103472077786349576) (lf 14027448525) (lf 14027448525)) (node (lf 958565) (lf 999881587628425238) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 774702702415675416) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8855473077860397006892) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 1130488178931875862) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 48929945346057) (lf 774704901438930972) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 954875276826345526) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 1130512369530224682) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 9150621000632472748108) (lf 14027366537) (lf 14027366537)) (node (lf 7315497005) (lf 1103503968992739416) (lf 7315497005) (lf 7315497005)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 136351522422836) (lf 15235080355) (lf 15235080355)) (node (lf 13826089154) (lf 1117009263874359380) (lf 13826089154) (lf 13826089154)) (node (lf 62129454063665) (lf 1071947979906400264) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 126452897726518) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 134706147426312) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1071967775276744774) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 918817891968008216) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405335) (lf 8855274923874838855732) (lf 3691405335) (lf 3691405335)) (node (lf 52232909905995) (lf 1130511268944838682) (lf 52232909905995) (lf 52232909905995)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 837755296490635292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 125351037190198) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 134701986414640) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211601))) (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 126456320278586) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 1117018059967332442) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011597390000) (lf 8191020978444014092300) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647215) (lf 7114276875) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 7896125292435443646508) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 936825696159399948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105595)) (node (node (lf 99516339626117) (lf 963853889181499416) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 9150539922645040398388) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 1130514568150859812) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 51129237069837) (lf 7822338307344378200092) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369674949) (lf 963872580879171642) (lf 15369674949) (lf 15369674949)) (node (lf 1108012517094375590) (lf 134703328591940) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 13691314252) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 14227947604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 137998105485324) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7969669061156398088212) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 10200989720) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862660481040) (lf 963864885371519020) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135804653068439) (lf 1130507970007253012) (lf 135804653068439) (lf 135804653068439)) (lf 2105593)) (node (node (lf 118208171548823) (lf 10469425180) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 9150620987438333214772) (lf 4094124077) (lf 4094124077)) (node (lf 14966964382) (lf 1103496269055787046) (lf 14966964382) (lf 14966964382)) (lf 3391797)) (node (node (lf 6375596059) (lf 1116978477548650524) (lf 6375596059) (lf 6375596059)) (node (lf 14430101703) (lf 8412679180088710447180) (lf 14430101703) (lf 14430101703)) (node (lf 13355929156955920744490) (lf 1130525565817438282) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 1116987274648551468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 1103478674856214536) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 8191264186018032074788) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 774702704831594520) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9150666019036560490540) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 1130500273559961622) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 5972893705) (lf 774704903854850076) (lf 5972893705) (lf 5972893705)) (node (lf 2105535) (lf 112157300195382) (lf 2105535) (lf 2105535)) (node (lf 15504023779) (lf 1130522265135022122) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 1302681) (lf 11543461932) (lf 1302681) (lf 1302681)) (node (lf 972891882010476680) (lf 963886874530332756) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906676941) (lf 138004682965080) (lf 15906676941) (lf 15906676941)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 14362001462) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 117654858448982) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312604388730732592) (lf 5534689831825006821388) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112710479093893) (lf 116554273030155) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 954857684640120876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 1071978770661621834) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83417800140907063963435012) (lf 1026904284635512856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 918833286070501428) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625000986) (lf 1130522264061280282) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 85767947206684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953868503918561476612) (lf 136347495645238) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 1130512370872401982) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 85767946993675) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 116561923440716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 131948912394330) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 7969732107153134878732) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 918828889097732140) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 134699570495500) (lf 48934106488855) (lf 48934106488855)) (lf 2105581)) (node (node (lf 6641530511650192507012) (lf 9150548914451132366872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455804051498) (lf 8855401024664405458996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832738461) (lf 1130525563267301412) (lf 14832738461) (lf 14832738461)) (lf 3162411)) (node (node (lf 10537361557) (lf 954848888949997596) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 1116994970223067194) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 1130517868967493702) (lf 66527500755045) (lf 66527500755045)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 14362001419) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 125358687682646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 138003608412254) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 7969741119849947774998) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 117657945423896) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1035922479141044268) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 1103496267847827476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 963853893275631750) (lf 117658213859356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 918836583665713206) (lf 4094009373) (lf 4094009373)) (node (lf 6241853521) (lf 1130525563401519142) (lf 6241853521) (lf 6241853521)) (lf 3211577)) (node (node (lf 1302683) (lf 1035913683316555804) (lf 1302683) (lf 1302683)) (node (lf 8486466157489704943750) (lf 112157300310092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742821) (lf 138004682850378) (lf 7315742821) (lf 7315742821)) (lf 3457387))) (node (node (node (lf 10268778629) (lf 98965106933812) (lf 10268778629) (lf 10268778629)) (node (lf 33538124898341) (lf 16107044970) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1103490769484300296) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 1071967773129261094) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 9150359763266782461976) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 963869282075590708) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 1130514567211335702) (lf 136903762043093) (lf 136903762043093)) (lf 3178765)) (node (node (lf 14563877015) (lf 8855211860285916020764) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 116554273030198) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 138004682588202) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 1253521) (lf 131952938975276) (lf 1253521) (lf 1253521)) (node (lf 118761216049288) (lf 9150548947436481200212) (lf 118761216049288) (lf 118761216049288)) (node (lf 132507192058063) (lf 138004683014238) (lf 132507192058063) (lf 132507192058063)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 868406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827939109294114947084) (lf 9150611998930776129622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507191877809) (lf 6272559594774731063308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828891648401540) (lf 1117009264881107028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 94565113970732) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 1130494775330652172) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708437720) (lf 1071978771064275024) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339626131) (lf 7896125281440327368728) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 8855355988668131672116) (lf 8120623157) (lf 8120623157)) (node (lf 761947) (lf 1130496975964553252) (lf 761947) (lf 761947)) (lf 3293467)) (node (node (lf 837756402579759250) (lf 1116978477548355612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295802051) (lf 126450951569462) (lf 14295802051) (lf 14295802051)) (node (lf 13208400238713586335814) (lf 1130522266477199422) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 126457528238156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1080989262411546724) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 1117024658043895920) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 954857685043019820) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 138004682342412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 1116976278525394968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 98963160776756) (lf 105015911276715) (lf 105015911276715)) (node (lf 778331) (lf 1103475378334548006) (lf 778331) (lf 778331)) (lf 3309867)) (node (node (lf 121506572230805) (lf 8855392004271011168284) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1080966172667363386) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 134703462809670) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424613))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 15301640282) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 855766399552307222) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 10201415704) (lf 1187977) (lf 1187977)) (node (lf 1080961229026328720) (lf 1026915280154820652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 134700107366420) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 13745439023113) (lf 10469851164) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 1026922976333217846) (lf 4228309039) (lf 4228309039)) (node (lf 193520355442768) (lf 1103478677137915946) (lf 193520355442768) (lf 193520355442768)) (lf 3473723)) (node (node (lf 10671579287) (lf 1116978477548781596) (lf 10671579287) (lf 10671579287)) (node (lf 14564335815) (lf 8855464088253328293964) (lf 14564335815) (lf 14564335815)) (node (lf 7584194637) (lf 134704133898320) (lf 7584194637) (lf 7584194637)) (lf 3408241))) (node (node (node (lf 221195) (lf 98963160465419) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1103496267042521096) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 1071975469710770214) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 7896017195049270280216) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 98963160481844) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 134700241584150) (lf 136903762043033) (lf 136903762043033)) (lf 3162383)) (node (node (lf 14563877001) (lf 7527082315773431414812) (lf 14563877001) (lf 14563877001)) (node (lf 6644359235) (lf 1080980466318344246) (lf 6644359235) (lf 6644359235)) (node (lf 59930430971973) (lf 1130512369932877872) (lf 59930430971973) (lf 59930430971973)) (lf 3162443)) (node (node (lf 2885984291) (lf 112162266251316) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1117009263874228308) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 5534689829625983565832) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 126455917625396) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532354) (lf 8855473099850629562452) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129722695761) (lf 7969669054559328321544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217707533) (lf 116553870131211) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 8412526040109193527340) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130525561388253192) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1071975470381858864) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 8855247886883911794712) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 8412553066105004310580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117012018962530456) (lf 1130496975293464602) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3326223)) (node (node (lf 50031738724379) (lf 810733701947621404) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 117654858416182) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304034852) (lf 1103500667773452336) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457357))) (node (node (node (lf 1597575) (lf 963853892201398296) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849541) (lf 1035953265466703962) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085498367919390896) (lf 7453151215494289850380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 126452897726554) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8486340038001930223660) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1103490769752735756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 892989)) (node (node (lf 99516071190661) (lf 8412670144302153367576) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 8486457135990288580660) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 1103489671851704356) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 1286173) (lf 837755299711893532) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 9150503897146556252218) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846534) (lf 1103496271069052996) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 1105974) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 14227816532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1071978766500872204) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 702645110793535512) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 9150539918246993887276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 1130496974890811412) (lf 118211661586583) (lf 118211661586583)) (lf 210014640521278)) (node (node (lf 84023517546404981246148614) (lf 9150666008041444212760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 9150611980239078457396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967029966) (lf 1130507971215212582) (lf 14967029966) (lf 14967029966)) (lf 3211569)) (node (node (lf 1302559) (lf 1035913683048022044) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 954875278302806092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630362445917470794) (lf 1103500669518282826) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3457383))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 102266125508770) (lf 126459138850916) (lf 102266125508770) (lf 102266125508770)) (node (lf 132505178595533) (lf 1130493675550572552) (lf 132505178595533) (lf 132505178595533)) (node (lf 958549) (lf 130851950886934) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 7527046284777389129752) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9150620983040286703660) (lf 12550840499) (lf 12550840499)) (node (lf 5973401625) (lf 1103473178237517846) (lf 5973401625) (lf 5973401625)) (lf 3514795)) (node (node (lf 5972893719) (lf 6862963500321660567580) (lf 5972893719) (lf 5972893719)) (node (lf 105015844126878) (lf 963882476215304246) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181492323) (lf 1130514568553513002) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 14564237449) (lf 1080976068272013388) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 1130525566756962392) (lf 16175177957) (lf 16175177957)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 12482723894) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 9150666041026793046100) (lf 1679437) (lf 1679437)) (node (lf 1657386792527921232) (lf 8191246156226359771144) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 81000834017446539126980612) (lf 102261695397899) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9150395803058917769260) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 138004682309640) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136356019618006) (lf 8191291226307494019142) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 46732801155093) (lf 954846689523843096) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309031) (lf 9150422829054728552500) (lf 4228309031) (lf 4228309031)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 918820090991263772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 126450683035702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 134706147754032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673))) (node (node (node (lf 873787397950718084) (lf 837755296490422283) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631049378) (lf 12483117114) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510062301325) (lf 126450951569498) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 666609717644263436) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 131948912263179) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 918828888023990316) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1103496267310956556) (lf 1761367) (lf 1761367)) (lf 2056429)) (node (node (lf 117108525670533) (lf 8412679151501408124952) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115755) (lf 963869282344288308) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 1103496268921569316) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 8412634117704157593628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14295801989) (lf 9150548933142830039098) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 138004682801220) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 137999045009434) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 8191264177221939052564) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 8855401020266358947884) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 1103490770289606676) (lf 135804116066455) (lf 135804116066455)) (lf 2105585)) (node (node (lf 118208171532435) (lf 102265050841116) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124061) (lf 1080962874132480052) (lf 4094124061) (lf 4094124061)) (node (lf 122609909481630) (lf 1130517866820010022) (lf 122609909481630) (lf 122609909481630)) (lf 3424565)) (node (node (lf 4228112407) (lf 1026906484061798428) (lf 4228112407) (lf 4228112407)) (node (lf 15503843527) (lf 963882477557563468) (lf 15503843527) (lf 15503843527)) (node (lf 1630361895557480490) (lf 134703731245130) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 1188959098322862084) (lf 918833289090400308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538393350187) (lf 15435907174) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178579089) (lf 1130507969201946632) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 8191291207615796346916) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 8412490000317058220056) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 837768490630168628) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1103486372377247766) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 10268893333) (lf 8412490002516081475612) (lf 10268893333) (lf 10268893333)) (node (lf 2105521) (lf 1080976068271767606) (lf 2105521) (lf 2105521)) (node (lf 15369789635) (lf 1130525563669954602) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 10537345169) (lf 125355869110316) (lf 10537345169) (lf 10537345169)) (node (lf 114362498449544) (lf 8412679184486756958292) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906676909) (lf 134705073422430) (lf 15906676909) (lf 15906676909)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 737334) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162629) (lf 1080981565830021206) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107217) (lf 5682263784414951669772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112711552966797) (lf 1035944471588290644) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 963864884029079596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 1130485979237498892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284696) (lf 130855440547914) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321931657363) (lf 1080947480969265176) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 8412634130898297126964) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955624935450) (lf 1130525562596212762) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195163)) (node (node (lf 102815008792731) (lf 1026906483658768412) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953940561512599404548) (lf 1035953265466703926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 1130514569895690302) (lf 57731273252903) (lf 57731273252903)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 85769020735499) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049348) (lf 117661435084876) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854109071898132620) (lf 136347495776346) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 8191093036038052151308) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 136347495776263) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8855355984270085161004) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 137998105378828) (lf 52232641470535) (lf 52232641470535)) (lf 2105565)) (node (node (lf 7822122132367603810436) (lf 1026904284635807768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455804051482) (lf 9150548929844295155764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510263619740) (lf 134701181108260) (lf 121510263619740) (lf 121510263619740)) (lf 3195179)) (node (node (lf 10537361549) (lf 8412670146501176623132) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 1026922976736215098) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1103500669249847366) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1106010) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 126458199326806) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 16846274677) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 8191102048734865047574) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 10201284632) (lf 1187981) (lf 1187981)) (node (lf 16174686381) (lf 94565114265644) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 1130517865612050452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 963857191877664902) (lf 10469720092) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 954865381221548086) (lf 1564735) (lf 1564735)) (node (lf 1585318752055656528) (lf 134701315325990) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3277113)) (node (node (lf 1302679) (lf 8855473069064303984668) (lf 1302679) (lf 1302679)) (node (lf 14027382981) (lf 1080976068271882316) (lf 14027382981) (lf 14027382981)) (node (lf 7315742797) (lf 1103500669920936016) (lf 7315742797) (lf 7315742797)) (lf 3506539))) (node (node (node (lf 10268844169) (lf 98962086723595) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8191291208715307974694) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 810731499434704920) (lf 12013707411) (lf 12013707411)) (node (lf 4094074917) (lf 98962086740020) (lf 4094074917) (lf 4094074917)) (node (lf 119311441764505) (lf 1130517865746268182) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 119307280507017) (lf 9150359765465805717532) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 1026937269984591926) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 86871888822416) (lf 136350985551916) (lf 86871888822416) (lf 86871888822416)) (node (lf 1663051) (lf 1026937269984641108) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 16443621480) (lf 132507192058031) (lf 132507192058031)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 10200743947) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 16107044918) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939107644646129676) (lf 1035945569153761366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057660081) (lf 6493920523659648335884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828892453732493) (lf 1035945571099918422) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719403) (lf 1080958476085542956) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200461528) (lf 130855843201104) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 117108525670547) (lf 918817892907712536) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623129) (lf 9150503893848021368884) (lf 8120623129) (lf 8120623129)) (node (lf 6241869909) (lf 1103478676735262756) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 86871888846994) (lf 7822257242551085383708) (lf 86871888846994) (lf 86871888846994)) (node (lf 15369543875) (lf 131948912394294) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238713586335782) (lf 1130525565012131902) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 12080021511) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 13691076684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 8191264172823892541452) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1130485979774369812) (lf 122610110881991) (lf 122610110881991)) (lf 1153058959936815324)) (node (node (lf 7822230220957885309060) (lf 9150611964845915668504) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911211163) (lf 1080962874132348980) (lf 105015911211163) (lf 105015911211163)) (node (lf 778327) (lf 1130496976098770982) (lf 778327) (lf 778327)) (lf 3391789)) (node (node (lf 10537312397) (lf 9150539909450900865052) (lf 10537312397) (lf 10537312397)) (node (lf 12027664488512300269574) (lf 1116994970223198266) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 134706147934278) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3457381))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15435874394) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 8191246163922941165590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 131951596797976) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8855464070661142249516) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 137998642249748) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 1677910037) (lf 131951865233436) (lf 1677910037) (lf 1677910037)) (node (lf 4228309023) (lf 1035930175722176566) (lf 4228309023) (lf 4228309023)) (node (lf 193520221225040) (lf 1130500274902138922) (lf 193520221225040) (lf 193520221225040)) (lf 3506491)) (node (node (lf 12819095707) (lf 9150666010240467468316) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 9150611993433217990732) (lf 14027382921) (lf 14027382921)) (node (lf 7584194605) (lf 138002668781648) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 352267) (lf 1080962874132037643) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 1130517864806744072) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 1071978768245702694) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 810731501850624024) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1080962874132054068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885013) (lf 137998776467478) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 972861642219094152) (lf 7822230220953321111580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624713411) (lf 1117009263874179126) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1103492971191943216) (lf 57731139018789) (lf 57731139018789)) (lf 3195211)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1026937270387376212) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 7674512142180183867400) (lf 131957436039342) (lf 131957436039342)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 12080463924) (lf 11476983971) (lf 11476983971)) (node (lf 13826097355) (lf 9150621005030519259220) (lf 13826097355) (lf 13826097355)) (node (lf 62129722695729) (lf 8191029983444245594120) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217805837) (lf 117653515976711) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 134699302060040) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 130853695717424) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 9150395792063801491480) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566636692) (lf 8486340042399976734772) (lf 134152566636692) (lf 134152566636692)) (node (lf 52233044189259) (lf 1130500273828397082) (lf 52233044189259) (lf 52233044189259)) (lf 3178773)) (node (node (lf 50031738740763) (lf 8855247889082935050268) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1080981565829988406) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1103503966308384816) (lf 130307497435301) (lf 130307497435301)) (lf 3490125))) (node (node (node (lf 1335443) (lf 83571944144920) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 12482986042) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 125351439925338) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107209818288) (lf 7674512144379207122956) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647185) (lf 7114276871) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 9150422824656682041388) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1130512367516958732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 761917)) (node (node (lf 117108257235077) (lf 954846691000483864) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399019) (lf 954862084163272756) (lf 34638710399019) (lf 34638710399019)) (node (lf 761885) (lf 1103490771363348516) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 15944730714125) (lf 8855274910680699322396) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 954865382698156090) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846502) (lf 1103503967650562116) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 442379) (lf 11074084997) (lf 11074084997)) (node (lf 126455045701766) (lf 125358553464916) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989319) (lf 1117024657037197418) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 130851279798284) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 963864884297777196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068487) (lf 1103478675661520916) (lf 135804653068487) (lf 135804653068487)) (lf 25636356158)) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 1035926877456089140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609909481630) (lf 1130512369261789222) (lf 122609909481630) (lf 122609909481630)) (lf 3244337)) (node (node (lf 2080595991) (lf 85769021243420) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 9150539935839179931724) (lf 14430036163) (lf 14430036163)) (node (lf 1630362445917470762) (lf 1130522267282505802) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3211625))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 15301689444) (lf 102266259726498) (lf 102266259726498)) (node (lf 16174948559) (lf 1130494775062216712) (lf 16174948559) (lf 16174948559)) (node (lf 958517) (lf 8191237164420267802660) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1080958476085968940) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1130494776001740822) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 1677893641) (lf 7527046286976412385308) (lf 1677893641) (lf 1677893641)) (node (lf 1564849) (lf 112156226453558) (lf 1564849) (lf 1564849)) (node (lf 7181459523) (lf 1130517867088445482) (lf 7181459523) (lf 7181459523)) (lf 3309887)) (node (node (lf 10671595673) (lf 116559775957036) (lf 10671595673) (lf 10671595673)) (node (lf 14564335753) (lf 1117004865827848268) (lf 14564335753) (lf 14564335753)) (node (lf 16175177933) (lf 134704670769240) (lf 16175177933) (lf 16175177933)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 13690830902) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1026938369496268886) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792527921200) (lf 999873891047030792) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 95118293082253) (lf 1117004866834595916) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 837764092583657516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1071971073811677254) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 963853888912801816) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309015) (lf 7822338320538517733428) (lf 4228309015) (lf 4228309015)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 85232590957989897477251082) (lf 954848888547098652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 7114276918) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 138004682637360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 131953878499386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 1080990361923141722) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 1071938084570038284) (lf 958563) (lf 958563))) (node (node (lf 1187975) (lf 136348502523994) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8412634126500250615852) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1130517865075179532) (lf 52232775721031) (lf 52232775721031)) (lf 2056413)) (node (node (lf 117110136348821) (lf 8486466127796380549144) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 8412679166894570913844) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1103500666968145956) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 85837127663780156267462668) (lf 8486421093999130017820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543813) (lf 1035930175722438714) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 1130514570432561222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 138001997799494) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1071978767037743124) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 9150548925446248644652) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 1130512368053829652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 711652314142883974) (lf 112160655638556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074925) (lf 1116991671688314932) (lf 4094074925) (lf 4094074925)) (node (lf 122609909481630) (lf 1103500667102363686) (lf 122609909481630) (lf 122609909481630)) (lf 3473717)) (node (node (lf 6375596055) (lf 8855464061865049227292) (lf 6375596055) (lf 6375596055)) (node (lf 15503909063) (lf 9150548943038434689100) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 138002266128458) (lf 1941613) (lf 1941613)) (lf 3391851))) (node (node (node (lf 1188963496369373188) (lf 954862086109429812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131661) (lf 131956831289446) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 1103489669972656136) (lf 16174948497) (lf 16174948497)) (node (lf 2007221) (lf 8191210143922015158310) (lf 2007221) (lf 2007221))) (node (node (lf 5570256915) (lf 774702705905336344) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 918833285130797108) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 1130507970141470742) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 84122774184073) (lf 8486276978811053899804) (lf 84122774184073) (lf 84122774184073)) (node (lf 17181425840) (lf 1117004865827602486) (lf 17181425840) (lf 17181425840)) (node (lf 15369789603) (lf 134701583761450) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 1286297) (lf 126455380754476) (lf 1286297) (lf 1286297)) (node (lf 118760544960648) (lf 963886875604074580) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 138003608305758) (lf 15906480301) (lf 15906480301)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 15301640246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388872717) (lf 1117010363385856086) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363537) (lf 6051198665889813790732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774704907479523460) (lf 116555346771979) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062944631225090188) (lf 94564040228908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 1130488178260787212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477940) (lf 1071975472529342544) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516071190675) (lf 1116976278525100056) (lf 99516071190675) (lf 99516071190675)) (node (lf 65425170161703) (lf 8486421107193269551156) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765561280206010400794) (lf 137999044902938) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244315)) (node (node (lf 102814874558611) (lf 85769020948508) (lf 102814874558611) (lf 102814874558611)) (node (lf 11953940565910645915652) (lf 125351439925302) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 56631493189671) (lf 1130517868430622782) (lf 56631493189671) (lf 56631493189671)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 13690945612) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 1117024657037197402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 738667311682322444) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 136348502524010) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 130851279904780) (lf 52232641372183) (lf 52232641372183)) (lf 2007277)) (node (node (lf 7822230220957885309074) (lf 83569997987864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455803985946) (lf 1026919677798596660) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1826911) (lf 134706147655716) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 14832345243) (lf 8486457122796149047324) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182341) (lf 8855464078357723643962) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 1103503967784779846) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))) (node (node (node (lf 73735) (lf 737291) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 131955757547606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 747680008495218710) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 125354526933016) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 1080958476085837868) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 1103500665894404116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 963857191810515078) (lf 125354795368476) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341815) (lf 963872580610506806) (lf 4228341815) (lf 4228341815)) (node (lf 193520355475544) (lf 134706147672102) (lf 193520355475544) (lf 193520355475544)) (lf 3359035)) (node (node (lf 1564831) (lf 9150620974244193681436) (lf 1564831) (lf 1564831)) (node (lf 14564253893) (lf 1117004865827717196) (lf 14564253893) (lf 14564253893)) (node (lf 7315742765) (lf 1103503968455868496) (lf 7315742765) (lf 7315742765)) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 1026919680147488820) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538124898317) (lf 136355548954736) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1071971071664193574) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 7527082313574408159256) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 1026919677798301748) (lf 4094074901) (lf 4094074901)) (node (lf 16711885015) (lf 1130522263792844822) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 10268876937) (lf 810733698457960476) (lf 10268876937) (lf 10268876937)) (node (lf 5033746499) (lf 1035944469373550646) (lf 5033746499) (lf 5033746499)) (node (lf 59930430972003) (lf 1103489672657010736) (lf 59930430972003) (lf 59930430972003)) (lf 3293511)) (node (node (lf 1335331) (lf 12080037940) (lf 1335331) (lf 1335331)) (node (lf 58829040083011) (lf 116555346821204) (lf 58829040083011) (lf 58829040083011)) (node (lf 131957436235982) (lf 16846274664) (lf 131957436235982) (lf 131957436235982)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 810731504870522904) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 16643981366) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 1080981565830152278) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419117745) (lf 7010429357724455305228) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 918828892453707908) (lf 117656804737110) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 1116987273641377836) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1103478675124649996) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 1071978771601145944) (lf 2056379) (lf 2056379))) (node (node (lf 117110136283283) (lf 918817893981454360) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606745) (lf 7896161325630509187124) (lf 8120606745) (lf 8120606745)) (node (lf 6241869901) (lf 1130500274499485732) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 102265185861787) (lf 837755298638151708) (lf 102265185861787) (lf 102265185861787)) (node (lf 117111747289283) (lf 136347495776310) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 138001460822078) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 12080701492) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 131955086458956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 9150666049822886068324) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1071971069919363084) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 702645108377616408) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 8486457131592242069548) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1130488178797658132) (lf 119311441649815) (lf 119311441649815)) (lf 7986733119)) (node (node (lf 47832447000599) (lf 9150620972045170425880) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998078634) (lf 1116991671688183860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 1103478676869480486) (lf 778319) (lf 778319)) (lf 3457325)) (node (node (lf 14832345237) (lf 963856088204754972) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 954875277229064268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 138004682817606) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3506533))) (node (node (node (lf 1122439) (lf 1106026) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 868442) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7583965261) (lf 1130485978969063432) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 8191264178321450680342) (lf 2007157) (lf 2007157))) (node (node (lf 1450129) (lf 136349643374616) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 134706147524628) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 48929945346069) (lf 136349911810076) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732412989545260630046) (lf 102261695397942) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 14966579355) (lf 98967589650476) (lf 14966579355) (lf 14966579355)) (node (lf 14564253833) (lf 1035940071595622476) (lf 14564253833) (lf 14564253833)) (node (lf 7315693645) (lf 134706148016208) (lf 7315693645) (lf 7315693645)) (lf 3457393))) (node (node (node (lf 614411) (lf 1116991672695062580) (lf 614411) (lf 614411)) (node (lf 90673421238057828838834188) (lf 7822230229749414133804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839151171) (lf 1103500665089097736) (lf 5839151171) (lf 5839151171)) (node (lf 974903) (lf 130853024628774) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 8412526029114077249560) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1116991671687888948) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 138004682424342) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 1269787) (lf 810733700873879580) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 117653784674358) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1130514568956166192) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260747)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8855464092651374805076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 7969660047360073564168) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p35343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ee641b80090516363c7dc8c8d019a015c1438d73053a09a434f8f8106ca0adc6ac81fd05821d0c3a386cf0dae1c9c3758239062233fc7df814f01e23384019816700d13efe02b8fbd82b205b4034803319c13ee641b804d0da61a7c32986491f7235641b280c11f2205c40f7817b19fe37ac2a583111be6134c25889909f7705c403b4fb980be1b4c3288649056e07fc0618245079a16927dbc7f90e4d3e4602f8076906f00241b3870b8d5a1a7c14a829905660282369c0090d5a1a7c05982d301aa0a5411ac299014308041334009906e35cc11a83671b1e09bc65d80d5106e35cc1b38d8f046a09bc65d826b1a7201347c08097037a33840da8d190142069400440a1809a05640b380771919002611a88371ae60d9c6c7826f197609ac69c804d012e06f4670809b053a075c03e80e90142002467f8059038e3edc0a0870b0e1a1b4c36b87150dfe06340568f911f0a374c7dacdf31f3f10f47ce4009814208d441b8d7306ce363c1378cbb04d634e402680970136103414e81d700fa00247c88dd30a1a37cc76d8de10a8a12b47cf84c91b7d3e7e21e837700ba0ef43b786cf0f1211843058df69f233c2421384231b7e36b46f083730efe06446f94efd8ff21dba3bfc43f00ba072c05686ff0dae1dcc29c83bc8013363c1378cbb037a3384074829d00fa00246e98f09084636fc6f0805d087e06446f981cb031a1b6e05682bf8e2a1fec37e419188a6152a004cd8f04de32ec0de8ce101d2103414e807d057e378421e80091f2237cc77e877f0db61c640c8824f03de24da77ec07d07fe0ddc77e8dbe8013063438a87190da61b6c37e877f015a00241ff42bf881a3b6c2158df31b5a3e140e58fb481430d9c6c782351f3e374c0688de11db637cc050850d19fe1ab43558d8f057e033464681710c4624e27cfc1d7046a20dc6b9869f06ca0d9c0608d8f080e09bc0688f9e8143028c05081d7106e35cc03e8f711f6e050438586d30e2a14ec0c64fb783ae1a7c1888365056e35627dac375031a0ffc38c87d70efd3ece34f819e9f6307747b54faf81e2053a7d6c14104723eae38787d70e593ea60a080691f4f1c247d2c7f90dcd3e8e40687e29f43108c2034f9f9bc2108c65d4f7181ca03ac7b84f9d9db637827cdc71103fa08e47ccc6df0e5d3e5e40787cf90021f3a7c7c72f015a1b7c381483b8d3e3e3a11ac9f10d3e278c41b8d7304a208d241bc69f0566098a11ac837107627ac11a83671b1e3e2429d8de11f273b6c6f942358d3e07147c98364845b08b400e82349f2b07f411c4f93838a03047c8854b1be53e4634f81cf039633fc68c8f8f81f2068a7c6c2c1015a1d0c7c5c7f90df53e2606882c10e861b3c37d80ad087a10fc7c14f878096025a7c2c447088a3e0e6df8f091ba53e0634f80b701720d927bfc69f1efb02c47bdc0b306c93de603182b71eef07fc12147df8c1e1b8e37187de9eeb1ab43288641008e01242c74f738ce61b0c75dcebb0d253dc67b58d189edb1abc32986411ed93dbe22e842e9edb0eac2514f6b8d3e068a7a5c51d1e953da633683a50a5e128a7b3c66d09e61a627b2c209041619727b1c66909fa1a52372c6e50fed3d8629385569ebf19cc362474b90021d2a7a6c0c10a99156635485591e9a1ffa7aecf4f0aad3d6e102802c9eb3155c33284750f621e4c24b4f57809a08ba7aac67f0d893d4e090866905ca0c0a7a8c5551e9f1e447a6c8010f5d3bb6336848309ea14c409184a48e9b1aa4776874c9e9711dc24b4f4988ea3ca27a3c68909ee3d163658f348fcf1f9c31e47938fe61e4a7a1c44d1e8303840614f3f8cd21a1c34b4f3d8f4e1ed43ae4f3b8f1e3ce6406879e9e6f1e7c40687ec9e6b19a434a4f338c7a1e8c3f987e69e631e3c3cbc80d0f2d3cbe34f834106860bac1304f2d8fe61d32795c2d905a2030a794c68509ca3c9e09f84ba9e4b19443218ed09e470ac41304f218a5e17ac1d8842e9e3f1b04306880b101a1f6278ec6931e37155478cc7f10fe61ec278bc66b0b121aec2514f15840608041a24f1386820d141008f1185660982787c05f01ba01da786c6b503ea075c1b74f0b85fe03d409944038706100a784c4510706102a783c66f06013c160b68f0381e204ca780c133004e08c277fc7270ff21d0a1a2c69f06893bf622b81e31df713242a34ef9816a02fc0fa4ef78eea3bd63eb870e9de70b941804ef1817600b22c2c6630b0a3bbe35487bb1ddb1fcc40142058406081432e4eeb8c4218ac1578ee988b6030a773c64b0cae134a34ec6cb0d391a6e343869a9dcb14ec2ac4ee381b607540b881f49dc305b407881349dbf19a434e4edd8ede1fe43c444d7822e0874016440388a2100a268c4d70c9a134276bcc790a1a32122a4c37d1dad15162a480bf0a893b6e0ec8ed9889a152a76bc41f0892100a76ac4890916196c32283011da708a4110802c9da314cc35e4ecf8a3e0fe42ea8ecd8a223b2e354879f1d9320343fe4ec78baa0fe42e44ec58fde1ee640087b89d871aa439f87e110093b0628f83f90a2d3afe2d18eaa9d7b146c2894ebb8fda3ae6406880a9d6f04040ce4eb58cae19342d585a51d670ae41214bf189c613a45f84eb1890a121c0164ead9d5a3abe2eb8a729d5b27cc1128a089d57081c158824a9d53146c29c8ea788fa1442752c5db0a4a1062349c6610d25) (ReplayFast.packedGroup 6 0x1fe438186ef0e8634642fe8603214641fc68350a3817e02f42fe81d3038a015c30d8d11019e1104056800100d9427e34f853b16b142760e990a31a12425c05e81d9213e427277fceff0591428e05e86d2a13f0c4484f47e590021f9431e509fa08603ac0e28057213e08e4850c72f0f561c4429e8146a13f02fc05e86af0d5a1a7c14f82a31aea357c6d08267050a17f40158ca30c36102c6cb84351b2a1044507509d8da6367284dc1fd065e09a4129509983b2345284bc1d91aa6406405e86d31a8a074c681807b038a02fc02b869f1ab217f430190971a7a098c13482d51a82033415082c6a12f074c68180bd0da63514197869f03d60c3c0b0890880d3015c0345095865e0d7a849c6eb0e8d410e05e869f03ee07f48215091895a1512034c03500d1423e6b982651a7142363008d8ea117015c0355089a0f636ba843c2a5053a35d2842c0bf017a110c6dc8df32107168c30041a1806200cc64d81a11985420602b803700d541fe06682c8a0fb0c3c6ca507b88d2101a83cc30f1abd41de1878da09f53015c7eb87ab0e5e08e400880051f513f5e02b86ef0e223f5a83ac445088e33cc7848cf09a3f35d418a8cea81431a7c68f80a11ab941ce1578600a0e341c468c426584020992838c32f1ae541be2058d7ea0d3072403d9068a0db080414a506b8ed21de2142c69f050a098a834c35f03161d9c3d5871a9ffb3ff40565067809a0a1c832c20104550afe19780ad057e062a831c2af0c4141866ae832f1ae9417e1ce8ed284cb1a7c1418264a0bb1bac37b505b81d6050282cc32f04a5415e28d847d0a72144a42fc06310bd415603e8252a0a717cc32886490d561ab42d2844b0c4141461548266a09f1a7c8275001901e1d6640087588df31da437c428b81ae0a2c800504f840e0ac413350498f561b72819c2ab04853f4635487ef10021ffa7c5cf8b00d53ec605880b71fa13dde30d85fc8dcb1b943ca485f85563dda3d0c80f0f3f20043d0415f8f3e1a7c7d8815f1a12075c50d836506220adc681415f9f621e7c52f885f0d3e074c0d1819f003603cc0f781f111b601dc29d851b2066155c0b1815f18b940ce29d87af0f6620043da87a1102a3af431a86c49f631a7c7d88a2c8fe31fcc3f8479f8d3e28b43cf8cf71f630d5c50d479f8f3e281c32a86410606041442f81d71f623ebe0b68fae9e971c0c0564cf79a1220ec677479f8d3e1e7c67181d30346067c0798cf703de236a67bccbd0d5e1904329810d02d2059c5258cf718be0f94254479f94be190432486ab1076412446d831f1e9629d43c78699101a40cc3cf8a4b209b11dc28e904b8a76144a824c6410c921aac0b9869914ea411e18d8a1a9e97199c52f86410c921aac18f8a750d32136c8198a4b021a3d2a819ca5f09e615148194fb199c63ec465e50458f3a1ed440a479190021e42821c2671abd3fae02d869f1f2a08e47f58d048e8b095c39b87350fd61fec39587451fd2164c820c2c90c0617da81fc67d0a7a1b1281cc69f207140f60ee8364a0770aa41b7503984ca098c01380bd1ed540de01b806ca06b1aac1b750338a76345241dc1db1075068634f81a0a0631a7c01880331946332c0d0c0f303720682817c2e306ae0cd27dcc0d51f71202e406880b1ebd3eee06d8fba9daf3b5c6304fcb85763f2a816c44f018540ae22d854aa0530ddc00b5019888e111480c4fb181e63ec27c3c0b11f0d409e31585fca04b17e4300860308760b1a811c0d300ed40866b28f091ac5407e3f5872aa03b33a46628c692037056c0a046eb8fd61baa807c05b201d40666a48f091a8d405e02c80ad1f9a051a80ac4ad096e153c6a94757901a1d5a809c0bf06c940467848407194e108c6d9500f806601a2806c7fb0de93b2631e86a91d921f8a805d0070d8940263308f5f200f1aa4764880aa00b3ae43db50038b023e8e31e8fa30f6d400602680969fff016c7f44efb88ae3bea7fec6fb0ff21bca7fdc04f01353f1e02180969f431abc021804503851b862248fa08dbf1de405686e10e091b3e393872f0d9e1b7c37387771f8d3fe637f80ac8daf02b437d86ff0d9e1b5c37387731f8f3f1c0364ff7815a0efc37f8ff58fd61dca7f9c28704c53fc66b886911ad53fbe39787ab0eed3fb602d805d1a8d3fae0fb82669fd307f411d4fe786ee0efa7f2c377096e0f127f1c02704cd3f8615982669fbf05847d24fdd9e1236e27edcd0d1e12343a7ecc059019a058405686fb0dfe1b3c36b86e70e1a3f5e034800302810b1e16380ac9fab07bc03b4fd38ff61d127e8c04500ed3f3e22480c29f9b1c343f586fe9f971a7c1b242c78e060b1c3a4c6df0e913f260e381cb19f13f1e00383be9f8301ec03e8d049f7306f47c34fad8ff21c227d2c069015a3e2e7c586e68e331f5c38c4f93856e1b4e34f86d29f131f64307418185660d92004c00906ce363a004c18100121ab434f82bd052620de15986d383ae0d920c0c1d70d3e060415b8364830320dc004828b1b1e1b4c64682871ae635640fe805b1f7209a40c047339f4a1c9a0c0c0cd034a3ecc68c829d00fa3f04367873304a606047b8cf891f1a37847c28f928da720dc00482871ae635640fe8fb9034a3ecc68c804d0da60a2c6c7829d00be01dc02d815902e233fc7b88311038e3eb27e2c1c702813f0e0da8fb29f8303347dfc7430581)) (q (ReplayFast.packedGroup 6 0x421420380c70062030c206808b05363ff2695c4470a1a01ec05086af0d5a1d9422a8407081600ac1b8837d087234ac06a8eff01860ad46b3476580ae1a7c6b28dc3209e0ad40678764a11b113c3288649209e0ad4830c5ab0c013bfe03d877f819e1dfa695c69f05360a84061826701ae35723b2c2671a9208041538d2b062f02b401a8316814302f405f81d30eca033406780a11a0e34447bb908c81431d9406780cd014202fc05e81d920c235ec6f98eff0d3e430485b90c58a7a2eaa85bc0a103aa02f405f8765019a033c8308d7b1bc236fc0ec90b6a183430405e80bf01421d9406680cf20c235ec0eb832f1b41430605e80bf01421d9406680cf20c235ec8278d72a16f192432983db09a535ee2fe90831af6186c6d94eff8eca031c06780bf20c2076406680a1017a42f42fe90831dfe36ca830c1d903ae0754050904f0c921a7c32983bb09b2418485b8d731b420cbc5d590bb9be612dc67f50b7a0c21d9406780c7217642dc6e950bb99761b846f050b783b24184851c50d1be542566ce8d971946143485150859ada32746b3850d0dc23592830c65303b219240ea83bb09b2075c3b280cf019a028482780bf017a1a7c2fe90951f26421485d861b20c242dc6c450bb8d3e365c6ec832f216f12dc5d550858eca033405f80bd0bfa076406390851dff186c6508d890dc23bfa842c765017e07641dd80cf018e019c6ec8caf0a1a370c203842707d93e4e6ae861b1acd1d9605081d3017e02f47c987651a1a420c84647659f261d940e980a1209e3f040e280bf017a015c85d81d503ae076485b9085015a1bf43fd87152186420c6b98cff21823682861ccf11ac6364c860c0eb065e064a382c705015942ee7c981d9217642f285fccf90a1a33ca85ecdf30a1a3e0a85dc1d30142413c7e080bd017e3e4c0eb90b7038a015c3b281d9210a02b437d87f90f1217f484186030c3636e46d9850d08c242d46d750b7a16e0a946c990831b4142de8278d5f1ac6420c84446d58fd61b52855d0891b41421605f80bd216e3e146dc9085215542de2fe90830c3636e42208db2a0ff364c6ce8f090a1a365283dd0210a1a35b27c9d07b1f26075c6d0507ba0fe3e4c0e980a1209e3f040e28057211202b437e87fb0e2a42dc0ea907b20e33f04838819301d633fa85cc0bf01621abc3568097013a007c027840b085d41ee0e980a1209e3f0483f81c500ae3e4c84480ad0dfe1fac3b980bd016e09242c983c30a8641ea85bcf93211942d62068406a167056c03550b182b6050a857c057015a1bfc3f5877306e642b61df8593049142360e98d18a1130a946b9507f9f26111c83f4f9387761d9405f80bd00ce17f430d8f93088610fc6e1840b06fa0fb27c9cf93017e02f4300859303a602848278057211242341e183bf096e0dc41bb840b03aa33ca846cfc1038a1dcc3ba87eb0fae1bfc38780ad054a34140ea8ce901d612dc1ad8146a113015c05f81c50142413c0e98fc1017a18042c98f9303b235b415280ad0e0a41ac83dc05707860efc25683770a8a42b283bc40b1ac93e4e0e98f9303ae34227c9c0bf017a18042c981c500ae3e4c0eb81d519de03ac25b83c30eea1f5c387816102853e4e0ec81d71b391d963b28f9303ae35d27c9c0a10eca02fc05e86ab0d5a3e4c6c785fd210618ac6bd844320f635fa7c9c0a10eca02fc05e8f931af6420c6c7506f86a63b22808c2a5065e004c00a819307fa095a7c9c1d30142413c7e087651aba0a940e28057015a1bfc3f58773017e3e4c1df837106ee41ba7c9c0bf017a164c846476583a602848278fc1038a02fc05e86ab0d5a1d9430085fd0b26168c301862b08ba3e4c15081d503b241dc36b81d30142413c7e082a1038a015c05686fd0ff61c5405f8d0d1b72358c678832f01d6064c163850d04de40446d750778d561ab431580bf20ee36e42229088a0ef1aac356862b017e111c221907b1b951b5e02b86d69f2707643b280a1017e02f430085a30b26074c8278fc1038a015c0ea81d719de427c6c98d9d096e111c36f83c28ecb02847c98da10142413c7c9909f03a602848278fc1038a015c83881d503b233fc6f98f85015a1c043eb876520ee0d7a856c0bf00ae372c784840b1b720dc41df50ab9e12372a854c4b7202d429e6df84431ba5429637d80aca1471b846ca50a180ae01c284fd0870542357a050c1d5014142767e08d05213307f47c74fdb888a111c7ed5097888a111c6ca8f091b2541d66ac82a71b413f767ee8dca9dff14346bf4703815a0c5e37d87f90dce01b2189c31706263b22050c0a119fe02840e98ce303b233e405f80bd19ce41d4381807b038a015c30085fd0b2642547c782a71dfd3e3e7c7823aa12b03340678ceb0c3633d277fc6d319dd1c0e05e869f03ee07f41338ce88143425c84e83150e063bfc84c80c703b202823b1c7632129028618a82a7038a02f402b80a11b1232c40b0828520b63e6c6b640a181d60c5415380bd00ae1a7c84f832f214208e40fb81f904ce028468d8c9d03d20a2a850c1c52141426618a82a7038a3dc60b08fa89dff425c84e8315054e015c0668eff1ee241fe0ec8df29ee3015c1538315019a3bfc381807b03a6071405e909f0d3e3dc48388feb84d2098a77fc0bf017a18042fe85930c063bfc11f4703854e074c05f80bd21323fac39787270f56) (q (ReplayFast.packedGroup 6 0x2b415282a70eca34f41bb828504c60ef464d82690ef2104437c81869bdf015c37e86ff0ff61fac38a877321c20ef267eccfd0b2a354c25b8ce699fb37bc25b8cfca1c307240c1807b00260ddc0c9832f0ec9437e0568fcd0285437605090db8a9e41fc15783cf0c0143661b883770816370a86ac00700d9418676d8d969a73194432490608307060c0508d390a95434e06f90d68dc33b6c3704f819f02030a69ccd390306433622d826e9f9300c41bb841101161bdc3f587731f9134e60c180a11a72031406680cf21a6433486a90d71db643546d98065212a378286ac44d08ae36ca866c1831a72033c06690d3018a028486690d521af018c15580c2a1ab0eec83f8f9ca1a73b6c6c150d1995e0a146b350cf9ae60a1465d507f8ca2192483f50cd9a72033c81b81829a73060c05081911a71426635586ad08ba3e0c813c2b9204d420e15c90829a73060c69c9097814210ec2a550958ca2192415786011f3e16aa69ccd39212d37ae05090910a9e12b402b8dbf212a12f4075814302c637aa84bc183014242442a54eff80ae3bfa84acdbf1df633fa39bc1c900f61cda842c0572109424622b845b1b7d4236026809e9a73060c0508d392056374a83fc2af20c134e669c82a500f6072402b80ad0dfe1fac3b986fd0ff61cd438a818320223f2281bc44d08b637827e4c05721220ef269cc1831f9234e27f9c0a10a953f2605081909f3f115c3a24d3983063f246e98f9f1ae6413c6ac835520ea072403d80a100ae02b437d86ff0ff21fac37387731a7236fc77d845719fe153c0758315095a405a69cc3770142015c34f83bd00da12b401880350a9e32ec69c80c11fe540a637f87eb0e561bec3fc86e71ae6413c6ac835520ea028402b869f211e0aa40fc806904ce08e40ac8023004e0c540a78cfe9f9302848154edd82c636a618a8fa89b430a841538d4098a71aac35682b50bfa40a431547658776359484687648e8b037c061473781d60c5480b4183830614ec6f9428585520a12370c3671b2d1b5e23580c2862f3784189c44901c609c683f840a84df00246d04187806202320c1c07b0142015c0c3853b03063c2422a84072192102c6dc840d1ada0dc41be8da9006e09c46ec86e11962031c189829b055e0ae46c48d5304de07f4129806d0dd61cda189c45508160094163d0970bf909c603d8057019e10fc138829b057636740e4870284e310fc06785fd0c02180c2c984611dba34ca0c1c53b030e01ec02b8dcb0306113c138829b055e0ae415d82b51b12354c6ce8d6d019a07f40e482c71b720c4c1fd87448627015c05686fb0ff20f5437390371b510b1e2218f8f0b2a37ba138c183089e14ec6e5818700f602842fe861b1b1240a46b682711f9201847a04271853a0334300859300ae09546dc90831aa607f47f48f8f0e560fec3f5873704ad095606684430dad060e29d8dcb0a12143c629818700f6015c6ec80cf087a060c060829b055e0ae415d82b51b12354c6ce8d6d03fa07247c780ad0b261bf437f85f70ff61fac30187350e560b1c12b8f9504e209b42e18312830714ec6e58dd9087a028434f8255030635b418b81c921290c5e30085930a76372c21e80cf00f6015c8668d9d062e3f9c6dc90831aa60a8c84c4fe7887a015c7f350cd8c02164c21e80cf00f6015c15280ad0dfa1bfc3fd87eb0e2a1cd43b9872b202234cc6dc90831fd2354a699c057077d060e2fe86030a763764067818700f6028402b86ad0d3e413c13182671aa609a4011820101860b5c6c48299053e0b1c04781831299095629d8dcb1bb2028434f825521290c5e6e5843d019e01ec02b87730fd61bfc056829d2199095629d84591b720ddc05a843d019e061c03d805703920c5c6b682a5015a1bec37e86ff0ff21fec3f587890e6a1dcc1df85930bf2180c230840d07f2103c20882551b5232c41348ffa862f015c34f904f04ce354c10082a7062e34ca650c0cd018e3282865c78908c140a634f8267004640a285bc0250815425e85b8406a0531ab434f826304ce030c10090ca9a57110402b853907851dfe256815902a106266e184410ec9061e0c381890efe34ac05c82bb20523672695c0a10d3e34ac84ac3651b3941de30182c89a571a7c19790291ada008c133477f830a061c03d80571a561dfc22e907705360abc15d82b5212a357c84b8d75018e00c41378ffd011141de3bf844f014217f483b8407081611b483fc025018541de695850d0da636523bfcd2b00f61abc356907708aa101c205837106fa10e404090cf05360aec84a877f20fd433e356907708aa101c357840b06fa10e401290d0a0ef34ac28690ce9a57143434f832f1a56008c01280b90176099c83b50cd86ce3622814c07b01421ab434f832f1ada413c15a82632192099c6a98dcb03ee08041538d33006a40a46ec844f219940a602b80cf087a3e3c05685930dfa18043fd84590da240a46dc50d181421aac2fe80c301ae18aa867c0a10d3e365415d8364a16f11b40614d2b8a1a061c03d80a10d5a1a7c1978d2b20f6413c15a826304ce07dc10090c91b5e42dc22590cd8bfa030c30d90cb81b20a62864c69f218f0ad4133802b2183115420550b780ae36bc6e18d4908b2033c22082a7210b180477fc5931f1d34ae197850d030a061c03d80a100ae0eec2238d2b08ba0384227908d1aca) (ReplayFast.packedGroup 6 0x28462a8d7b194d31566f5844f08b236ca389c36700f603a482782ab03121c4c62a80630142329e06180e31bc1315615e80570bfa18045d78f930b26365c86c82a51fed1c4e389818918a240dc6f94c5188b6113c6ec4713831203a4827818300ae1c4c855826f00f6015c05686fd0ff61df439a8715031203a4155806303061a7c814832f176242bc0c9818f0d7e36b4009801101de03b462a8de10a92094c6e983530bae170c64d83fe8e2701ec34f8455089e370c6cb8c511ace0ddc152832f015a2ec437e85c10b861afc3fd87150e6a1df40c98713031d062607482ab0312018c050874483130d9c0c44c4f8a7a304a3bdc69f21891dbe16a809a83131dbc0c481c904a2115c6c94189831209bc074904f031242ac03d8057015a329c3b7c1890ede1de60e4826e8edf062413780e9209e0624855807b00ae02b437f87eb0ee61bf43fd87150556018c0c19029065e064c00990ac831303a4827818300f6015c34f845b08aa116412881891b26313c6b18db91b5e0cbc1528bb1015a17042e186bf0dfa1fec38a87350efa063c0c990110e270ffc296801101de03b4837825284a307240e58d9c8313116c074904f00f6015c6ee80ad0ef201ec02b8ddd015a11540748063030602840c482a51b2a0ddc6f787f90ede1c4c3bd83bd080212b425b84af04a233bc6cd819302e603940a84def80ae1b9c038806d02b2059c0188ccb194606f477c418981d2413c03d805708aa11746af818906ee3e0c37387f90ede37ba7c1c05700e201b40ac816700623be466281bd1939377622d80e9209e060c03d80570df61bf43fc87fb0dce1c546ee8d9d21aa35b26eec4550dfe1fac3b980571bba36547bbc3771bdf14f41de4ddd8a7a37ba3bccd9d054a35b2074c36701d11bce1518f9481d31bcc0748d970ef22ebc1374c9b8a5a3b225d7c2af1eed1de637980e91b2e113c13740e98de60284074843b0ef2436c7ce47798ef23e146f94779887641fc15785fd1e12186c6ec84451b8503a60e486f300f6028402b80e9206e1de20d5c2d504c503a60e486f300f6326c6ee8d59039201ec02b86f31936377483a80ad01d20eec0e4807b00ae02b437e87fb0efa1cd438a81831bc240a47c180e3065e07f480883ff031e094c2068087034a09a404e8cba81d341d432886490b5e36fc37e87fb0e6a1c540e4818300f61a7c6f98c5520520cbc0fe8bb1031e064c1298baf0d7e03a407780ed04d20d4c2eb85971d9233840d58fb919753776050907f055e17f4032861b1f7a35346b382a703fa421264dc6f3193641d46ee4deb9b7e112c6f04ddd9ab2072403d8057015a1bf43fd877d0e6a1c540c1869f1be631546f090290892374c19781fd20222ec40c7819304a634ce1ff85c10b861afc29680ef01da41ba64dc1c90de601ec02b8455089e11646e18d4d1b660ddc15380ad0dfe1fac3b983bf0df316546ee46f38df21bcc86690dd04dd1be637980a10df210ec21f843d21b63e0a37cc1c90de601ec05080570df21de62a784ad21b641d405686ff0fd61dcc38687791bd51dfe15480c28ef3015c3bc46f98de6116c83a8d5900f6072402b80ad0dfa1fec3be87350df61fe4373845b08ae114c05d81830df236bc6998c9b07fd1be603d81c900ae02b437f87eb0ee61bf43fd87150df61fe4373818301421be4197819301ca004c00180eb077a01ac3bf8cfe8df301ec0e48057205202b2379c07b0df21bcc7ee909b1b3a35146c981cb00ca09bc05082af0bfa18047de85931abe0a8c8384fdd888210f47ee509b8de6426c83a807b0392015c05686fd0ff61c5437d87f90dce07240c1807b00ae40a486ac32f0326000c036509b8306028434f907f055e17f430080650b263ef484d8d531a7a0cbc1e790c4a137072403d82a720e3015c05686fb0ff21b9c03680051f1d3ef634f826305af0b5c0614df781be07d2379c6f90de6364c22c826e8de710ec37c818300f6015c0e486f320ea02b4653cca70dfa1fec3be8715039210ec05a818300f63e0c81483ff065e10342078411031e36b465d81a51b47013c04c4ca78df61fe43738c9a8de7072421d80c100f61a7c22a84591b5e351c15380ad0df61bf43fc87fb0de61c5439a877d1a660ffc00390111ac60a141318ca704d20232699c2a7016a01ec206840f0822368c6538285009e358c84d809a9937015c86a46f987761be483f826f07761be483f9075087e060c03d817f0142015c0e480ad0dfa1bfc3fd87eb0e2a1dcc3bc84ad01be326c20580250052030c154815720e1326e37f87eb0ee610fc64d8d331ab235462ca8df699370ddc6e94779877a0dc41bb840b1ba51be637c8d9d1a8a072c137843f030601ec02b84551b2a0ddc3bc8fe70b2a367a3bcc7710ee61fec3f5877d0dfe0ffc056841105461d9665182851abd1be621f807b0142015c0e486f920ea02b437d87f90dce1de425690bb1f7a1d923bcc6ff0fd61dcc37e87fb0e2a1bec3fc86e7039202d421f818300f6028402b83bd000e004c035818d02b206940fa46f98392030405d843f00f6028402b869f0df212b43bc80ad054a0a9c6a98d3d096e12bc1338ce71aa2009c0b981508ef31be42568455087e0eec22e80a100ce1bf437f87fb0fd61c543b990e11a6633f43b2817307e11d9605d81548df311540e480c1087e01ec02b869f1bde)))) (q (q (ReplayFast.packedGroup 6 0x403a0c4c377087601ac6d080e908b61b7c2278caf00ae1a7c06080a10306068c013826710760394079806700fa02b437f87eb0ee61924329845909b2057c7ce8deb03120ef42c98411062640941278fc30ef632c20c1c0e908b61b7c2278caf08b210ec05a80c100ae341c6878d111a1a0a8403f81890306103420784110b26342c64b804f013609a4812406b80d609bc03580a1062e3764155878906b137660359075062e028434f83591076068c3c480e501e60aa45d5c05719fe35cc6ac81cd062a3e6c5d54dad81d21b7c34f80a1034603cc072883b00ae35cc6f98bab00fa3e1438787d70e02376405647898d3e1e2218bc317017601ac6d68358862f377481b806b1bba0304050831701d21b7c03590750182028434f83591076068c01380e501e6099c6288dd9818e1b82628c43b00ae3144033c43b0182015c0338dd91a7a33a403f8315015a3f3480e4f9d819e10ec0608057030637647c1ccf319a23e0603e803302b63e926eec06b06b233f405d8dad8d3e02847c94cfd8d3e030405081a3004e099c07980e5107633f4695c1cd19fd33f684480cf0876015c6b98c5180fa02b437f87eb0e1a2eae6ac805719fe33843b7c31520351b867e18cba86b303a468c406b81d2028434f82af175e32bc1ac8d09034600843a280e919ee342434f80a1034603cc665815b2062015c21d845508b611646ca8d9d1b260ddc035435986b21dbc15786e10bf91dbe15783590bfa028483f80651e551b8603180a11e550d663708baf195e03a405086490d3e194c21d845508b6116436f8d2b0ede34446288dc31076068c03f8cf509b2039425b8bab06b233f2695c0e908b61b7c22c843b01762ebc65782af0142015c34f8dad1a1a01f4152883b034602b467880e501e61bfc66787eb02b61c340a08f9d062a351a3b7c0e908b61b7c22c845508761b845d78caf055e0284324869f0ca61dbc6ec8d0f1b9601f4152883b034633cc26c80e5096e2eac67ec357202d1dbe67e904f01d2116c36f843b01762ebc65782af0142015c34f876f1076068c01380e501e6092c2c98fe703061dd415287d71ada33a4662870f096e42c23b7ccfd209e03a422d86df087602d45d78caf055e341415281890306103420784110b26342c64b85f9009e1dba67ec0e908b61b7c22a843b175e32bc15780a10d3e33f46a48dd91a1e372c153807d1bb933f6074845b0dbe10ec15780a10d3e34ac41d81a3004e099c67e82a51b1f0a9c69e4cfd86ee01fc5d78caf00ae060c05686ff0fd61dcc67e83bc9a5703a422d86df08762ebc6578d03054e060c37cc5951a2d1b865d78caf055e03a4050869f0dc234240d180210e8a03a467b8d090d3e02840d180f31996056c818815f00ae10ec22a845b08b236546ce8f811b251b865d78caf055e03a4050869f0df21b846888789834600843a246e1975e32bc37c80a121a62ebc65786f920fe3c240328d2b055e17f430085930dc20a9403e80e90142015c84a86df1fba02b437d87f90f12363c8388d489b1f180c5d78caf01d2057c1fc84609a570abc5d78caf0df217f430186010b261b84152807d01d2015c21f8ff30dbe02b46c786fb0dfe1fe43f587890ee634ac23090b51b9532be07480a1018e033c6578fc31a211be6074845b0dbe116422a843b01761b84152807d175e0abc05080570d3e02b437f87eb0e1a1be47ce8f831a22314441d81a319ea039407984b7216233527cec0e901421a7c6868f938346009c8194f8381d2028402b869f1b1e343c6e5883b034633cc07280f3096e42c466846f98dc201f415280e908b61b7c21d8057015a1bf43fd86d108b211545d782af1f0637ac6a686f91b853e0e03e80e902be028402b869f1a1a351c6d781a303fa0ff407280f3002e00cc6674deb81d2116c36f84550876028434f8d8f1a1e372c6a48ddd9076068c67980e5062a42a2370cbaf055e02846f58ddd209e359c37090d301d2341441d8ce90d3e02840d180f3198a056c019815f00ae115422d84591bb235b46d68f8187fa01ae25b806b077a37be77e86e6975f113c5d74ddd9bd60abc07480a11bba41fc30085fd00ca0eec2c98fbd2042359c69e807f087a0a9c7cf86df20e137766f582af01d2115422d84591bba36b46ec86df054e1be26f5c0c7019e434237cc07f08760abc0748057015a1bfc3f587731b1e344462886f910763f9467a4dad81d2028434f8d0d1b5a358a6eec0e901421a7c6818dad1a79376607480a10d3e343c6b28dad9fc6068a6c7c0e902be0fe40c446df839a074467c883b1a29062603f8057030602b42c986fb0bf21fe430190ca8307015c03f86df1fcd03a605080e9018a033406781830312360c00482bb089e3e020c4c367030736b4137869f0306062407480cd1b5a363c07480c7219e36b66d6844f175e40d26d6c0e9019e031c06681830d3e360c6cb818921a135ee6cb869f1a9a0c345ac40e981d200246bd80e89b13015c05686fb0ff21d0c77f904081d303a481a4d7b81423f2a653c32f062a2d6262ac0571f191c4e35586ad204d0c4e6c484b719d506261978a2681d3028415e80e90556062421d86e1062635ec7c290971be50c4e370843b05560eec223871306262ebc85347138a963762370c43b087e152c7ee418983121c4c0e483670dc20942389c713031203a41558063057a) (ReplayFast.packedGroup 6 0x1ae22d80e900c2028400486410caa1a7c0ad806b1b3a354c642832f02e2053c18680e501e224248348cd906060424576415b80c2002463c815582e203b60a7801b1f7501ae074806101423f0403587fb0ee203b47718fa11f7503be030815481db11647f6843b00123ddc63a406b8a1a116422d843b175e01843be818902e201ac6cb8d9306ee0ffc208815b194501ae21d845b03121df439a87150a1a037c5d7869f065e40446bd806b1762064c0c783ff04d2175c35f85c301de03b40d2852d06a610447e38c4b1d9106263be87350e2a14340048c6718da31240fe832f2022095c03581931a66063a074c0e91ae5060e0b7807681d3002463480dd00c20abc0b880c31aca2ebc6b3843d1a7a016c0048c6901423f0422d845901d202b40658c9d02b7010c81140e99aca358c1bb8d051ada143421e800918d23f0437e87fb0efa0ffc20784111ac2327402490228143028415282a31a8902866c78d5e80d7094c00881fd032635242868d5280cf116c83f400980ce01ac15d800880d71b4c033c0e901421a7c0338d09034600a40358d9508161154137406b81d2019c684869f0142068c010802700d63514759826e80d701fc074806719ee342434f80a1034603cc665815b1f66069403583172062403c37487fb0dea060c0e78d9d20c23f0c65184110115060e03580671aea03a467b8d090d3e02840d180f31996056c18b900f0dce1fe438486fb053e01fc0728057015a050c21d8445095a153c6ce406780d603a405080670306413c3c4818903421b7c22987728343028434f81a106b2068c18b802901e6102c21d80571ae633fc7c08ce0834303a441d8d188313018c22a82b9058e1c4a0c1c06b00ce36840c180a10d3e06240d18029081633f42248de0831336841ac81839e1203a4050805708aa4324205802906fa3dac6858d071a1a340c6828037019a01b437387f90e4e1be47f4406780ce0d6441d8d2b00ce068482783590d3e02840d180f300d60c5c41d90890306015c0c48cf319a23594019815b00fa0954056843b21323e146e18edb1b95095602b8f8a8313019c0d0904f06b21a7c05081a301e601ac18b883b2112015c03f8189062602b20c4ccff0df61fe43738057031233820d0c06706b220ec695806b00ce41d41ac869f0142068c0798317107632c4033907500d60d640d08255062711147da4255a07201fc34f80a1034603cc07283171076015c05686ff0fd61c3412a807f0a0d095602b8ceb19921dbc6a041a18d3e02840d180f301ca20ec5d5418380ce01ac0c1904f06b220ec18b8d2b06b21a7c05081a301e620ec84483bb214e015c0d082551f06359212ac0a10a9601fc0508fb3034a40dc7e486e083430d6434f80a1034603cc072883b0776429c02b81a100fe02b437f87eb0e1a33fc85d90b119c1068602b8d6519e633446e5807d02b612dc86f418380ce03a41ac81830dbe1dcc67e9036830701ac033907506b21a7c05081a301e60394013883b062e060c2a5806720ea01ac1ac883b062e1a7c05081a3004e039407981830776429c02b8313015a1bfc3f5870d0e86019c035907506b220ec189869f0142068c07283170776429c0d082552072141e1348c54862701fc6e942559afe347c675831300fe405a0d0cdad06b1060e34f80c104ce3142033c06b0142019c0c1806304a9060e033877300ce02842a5806b00ce060c283883b01420c5c34f81a3004203cc65e82b51b42015c2858d3d0342339c6618d5300fa056c80c8fa48a1701ac03381830a0e20ec05083170d3e068c01080f3197a0ad40148da10a16314c66a8ccf195d33562fb86490d561ab432983d309a60f6c3154ccf83fa01f402b85931dfe3fa4222872f19f233643d5831502b63f5a65ec0a10d561ab42fe80c3194303843154c5399e23284667450b998a328467445079b4203a40508d071a1e343468180cd0a0e153c26484bd19c6344c0e68edc8a0f03a40508c531a0a07f403f8d07019a1b7c68a8fdb1b11092e28585071d91060e033806b01421a7c12581a30042060c12ac71305723d020c1c067049620ec3b9806b062e1a7c05081a301e636840c182b504aa32c66a48caf99e63344650c31502b63ea23b9c0e90142152c36f431781423f0c650425586ee110c03f8da10d3e02840d180f301ca20ec02b80ad0df61bf437f87f90ff61fac37386d10e1a1cac12a83170e87339c661901521610c5e34f80a1034603cc072883b00ae07f400b8033197a0c547ca42558d3e02840d180f31076331467483171a79092e033806b01d2341c68782a100fe092c38982b90c02164c12a8edb0dbd092e03580e91a0e3fcc0748d0303060ad468281fd088601fc15080cd00ae1b7c0568f8f0df6164c3fc85f70e8641da0c1c3bb1a71019e03580e90142015c34f80bb018210ec227845b08b232bc36f81831076068c01380f304ce1e240338daf19e2333c03f815b015a1bec3fc86e7201e090c6a3406780d61a7c06080a10306068c01382670f1203cc41d80e908b61b7c22780bb00ce092c2c987728f13421c84f8d5c8ee73e746b38dc31b0601f412a4189806642ca033c69f0182028403581830346009c13380f301ca20ec074845b0dbe113c657843b00ae3684033807d015a1bec3fc86e70ee606246a48cf3062e33423b9ccaf1a9a33d466a831782b6)) (q (ReplayFast.packedGroup 6 0x1dc81981f7055609240f781eb0132435c206843b079a0992089c0df0556018c16d8251031100f606f8067209e018c00486410caa1a7c634885f1a3606840218fbb00ee33a40ac817700b203ac83c905b06023314384803d05f21fe45768af50e0e061408941a180ce413c64e800918d2359406f82ab0d5e190432a86ad10be346c14b830105b606240228fa1009233146b08437034e0be4209897a8313037c155806300ee07ac124905321ad042606f8067209e018c00486410c921aac34f81091b9e31e46b28263065e010c7dd807719e605ec6e3869920fa1a445b0410980ce04245d780df00c606240d581a104c6010c7dd80770482103481981f704cb1924329817b09aa0cbc15281c900ce413c7e081ef0a8a3f1c13490590e6a1cec3fd87ab0ec21c6c3c0835f04ca430c1bb83fe84cb0c3c85f4263975e1abc356843500c60904128c01d2065092e0ea80c28483194432086ad10be162c0848baf01be018c357865300ee05ec0bb9033094a0fa411ac02b077106861978235065e002406f869f0342435c22d8ed7144d08d60048baf18fa037c35786ad0d3e316421a841117463b5c0ec845b21ad06ae5d78067209e002435786ad18d2359c0d58045008e010c7d08f750092331468d8435193a358420881a71ae215f44d641ab8012413c63481091ac6037c03186410c921aac3298fbb00ee33a40bd90791ad61a6426a84b31fe22e220c7c3cf09a90626221843d1b65042622c908281db0ad430040ad8a1e142476440a188ae16ba041c6ad0d3e08d4131406b8e0202b2033d03500ce01ac6848d191a060a9c02d8d0f00fe071405f80bd0d3e2ebc3008d110b2610f4041828504ce325c0fb80ec8107343c5d78d11087a02f405f86010b2641fc681800918c2071404180cb0312325a041c2a700b64272035c06b04de01ac6ca800918da020c35786410ca21ab45d78d971b3e02841268265050a1d94691858b086a104451c83d90afa3642050c0a100d6019c05e80bf0c02164c5d78d971a8a36540048c6d010604246518189808606240f38f0e8313010c5d780b10d5e1ab40c44109887a410c02d807b038a03b60658f8e80d703b46e9806703b201ac0768083077604241268285031e0f74074418f8776063a084cd73065e042434f90bd16b103b603381c5017e02f430085fd0b2603b46a4805b054e07546798315035607f4120872b0fd61d8a0d5c69f03563592076c067017e02f42fe869f0356019c0ec80ec8313062404c40ed80d62ebc04183bb00ce03b40d0c0bf017a17f45d781e905aa42e2076c6af0d5a03b421a824b065e0c3c0d0424b9ace34f464e907b08220c545b341a18d3e2d7c5ac83f916a5020e03380bf20fe09bc03380bf20fe374c03381d900d6019c05f907f016202f405b869f049603a46b98267003a07ac03b406b83aa019e1288d1904a209bc128869f00ce0aa41338023050a093403583bb1f3e062c07480831ba6063e35686af086a03b46ac83151bc2433c85e841116cd062e071844b0185020e033869f0552099c0118027058d01ae0e4807b04a21a7c03382a904ce008c035808304a6374c154869f04c609a41338fed03ee093403d8cff1bc2433c8478dbf01d60682041c2511ba6094403d81c90c92194c03584d90106062c1ab818e8107194c32484d921462dfc85d8dbe80d709448538fed0d3e019c1548267004e008c1318269050a0994041825300d60b1e0b8814e84a7038c22680c28107094434f80670552099c04180e884a3019c129845904a1094e34f82a904ce008c7de85fc84a3019c324869f0552098c32882d50b5617e20d0c37700721044065808d002e1b5437b40ed8d5a1abc21a869f217e33d464a841117460d5c5b3406b801201ac63c4083804e008c3248653029e055c0ba84ce80d700246338c7d18ca316415380390822032c7fe808c80cf01ac03387791a31019e0418d09039a1b7c0338ce2810707240e3825119de019e77d806680d73f0403580ed1a320684163826f1ba602841dd80e901ba020c18683168317143485f83151aa5020e197869f11022d645af83fb0a1a33fc1fe80eb1ab237cc84881fd0a9e12b439b81470e1e1c343eb87eb0db21ce438b801704a6062c017808304d2069404b8cba858f03b413781a101da3464035832f058e0c4c18bc30f19cd0c4e18a8cfe858f192432885af0d3e2d746ac8d511b7d092e19786490ca61364851818e834303b46b9418987b210ba076c06b00120abc0768d091a1e3184682805f01ba056c6818ce3062a057c2e185c1189a192434f865300ce343426c8d15096e2d5c5bf86bf064e0cb412540ed855e01ac07681a100ca1164300818904af0f3c2a74189855e062412ac0dd01850686324865300ce13640c481a11b2a35146c98d9d19de12dc286831116fd0686329864900ce13645d7869f065e063c85f81a11a9236bc6e58315096e2d5a0d0c6530c92136435786ad0d3e42fc2868d531b720c545af8b5707f212cc5a98de507ca10ba0c7c69f16b21dec6a9831519f10626004869f18ce317c6368ed7194d03b6157800918d2357c6b28d3d19d2017c06e831501da056e22c80c281db33a4324865300ce358c26c8d6d096e14345bf406b80d603a40b8806101d904261868d5881d30024646406b80c20abc06f80c300c20024035815518c1) (q (ReplayFast.packedGroup 6 0x10e23c5c6ff0f15325636686bc991b04b42544c898ade15b40164c858e2a1bd2640c45d0aa931f62748495071e31e621c845d0ab90b5e2e885c8859f0b3c16b4c758c7e1af228bc51d0a2d31c6097830498db048c2524c69822206ba38ec7570e39319e37a82e10eae0ce2632cfd10d253186172833e98bf0b8419c4c5d8402098262cc12f060d31563498c538fe21f42628c79f0f5e155a626c5630b95145e23b851698970acc19e903c9893016c3bb8ff51f323fe4006823a9763006c1154baf86ee2eae1df8ba39bde01b25aec1d91e851db602c84b70eda3bdc0a34b578cde19ac1184b53806e2426066806c9103010c04c483b81f20b1a406c5ef086d202602a822f045a00ac09783b8900f0c3c0a04805845a08bc17383029007032c01d8417011912c625881468b4300d4036459f8b3e168432e48019f6e1b623ffc5310d790afe299809a854b01f415282be8ffb1ccc11d4285862a0a147d582388ff707bc46447f98ebe1e8c28847f38e9a0bf23f5c6e71f6e187a045d08b20ba022a3f4c1e3029d1f9e1b686bc8c3f0c3436c424b80c2092a30ec61f0c3a1af23f1c0c70062422a3f0c52f0d791f5e1b180c28fa70ab40f282528f8b07943e2436986d21af23e6c135027a03d478347cb89e2120c7b4479586e60ef2196c1e100c20cb23a3c747006e1e523e4c45b0f791f1615d8ee88f87036c7c8472986221b52387c417011510b629784a4851f0a3c35e41c181b207042168098872f08ec39487310dfe41ac38783970782137c2dd47c1896e051a3dec2bb0bfd1eee78a822a8f6b112c13247b383c203c40a747ab88d218aa3d3c5d90df11e7677785828f370e9c2f58f250b111e56375908a8703059c845437f87020dfc32e478d8d923b7a3c4c36b0d791e1e06d81770f0b01147c847838df61cdc2aa47818e4e1bea3bec0471f211dee7db8fbe8ef33e64377806c8ee7056485043218d220c82038c05700e11dbe02d8f8e8d9f017436744d7824a135a3b6c4451fc91dae3668f3e8ed314cc78647678a623c323b2c0511e011d8e34f8f12831701940c5418780f2061a036c05700d901be02b806e8b07198c2c1423980b608e2046c0790119063603d818c832701ec0c943c180ba0f021dfc05d077d022603c8088877b01741de43c580ba0f121e1c05d078508f602d823c8477016c11d423f80b608fa0a3c059028d050e02c8142828b01640a2414180b205021ffc07f07fd022e03c808a8ec3117c75242fd8cce0bf224dc665093512663328498892f199424b440180fe100224ac665092915fe331857e8b03198c2c043138cd20c4a0afc06102bd1d7e3f987e68eab1fcc3e147518fe61e6a3a1c7f30f751be640086f88e7b200439e47418ff2429239fc76b0ebd1cee3b587508e731dac3a047218ed61c8239bc7b50f651cd63da87a68e5f1ed43ce472b8f6a1e52393c7b50f0d1c7e3da871e8e4b1f843e947238fc21f1238dc7e10f091c5e3f087bc8dbb203436e4715901a1f32389c80d0f811c3e3b487ca8e1b1da43c647098f561f22383c7ab0e491c063eb87548da31fec36846ff8ff61db237ec7fb0e451aa640486a88df7201c35446f98ffe1aa237ac7fd0d511bce40286a88dc3200c354463d8fd218f236ec7e30c79005e36e80168da31b4400b46df865e0724152835e8db3016c37946d581d601647e246bf80c640ca34ec05f1f751a6e3438f628d331a247b346978d923cd234ac6690d35194e0288f0a8c8319a434e458b8cd6162a182c66f0609170e0318ebe8487018c121424780c6091a122c06304890926031824886831a7c1a044a58cda12920a7c061029d055e030815682a701840a9415180c205422c4c66b0b11164633585908b1b19ac2c6458f8cd6163a255c66d0955129e33684a6894719b425144a98cda12a2181c66f06050c1e33783068a9f19a434b43478d3e0d1a1a1c69f06850cfe34f833e8a1f0fd40d3450b8cde3bca284c0631d5500260048c848a0f002464043fd801231e21fdc00918e10f4e0048c6486b30024644432d857640b2193c1d500c23eba18bc7e10e7d0b1e03081d5058d0c4e27b86890d29055603081d502a90c067e98734850b072402d831520b509be021805f204501c6066807084cb01941e942638f561d9a128c0cd1ee1090635a836e83570c447d441a786ce00f20d0c53d158d06263b487828307011c787415f808a060a089c469085d00f6355803d06dd042603c80c904f600e40444067802e4124397403d80ce018c01e869f03a63e4a03bc0290771019e34f803d03a6068c00d80211f66037c00480671faa31b2033c69f03a6068c00d80211f6606cc06f8fc302fe057c41d8fd500121abc3568c6718f2317c62e831503de05746468911175e0fe421a890a807b40d401e80671a32002463080630c82195432486ab01ba345c42f82631a02010c03b817b02ee344c34c8301197e1a4417c8a0a807b00f40339035001231b442f8d2300c6036c356904f02260a5c021807702ee332c17c82ab0caa19247dd82490c820c040bd8d9b19de194c0f590d7079a364c26a84b313fd00f681a8067209e3f0408490ab039200f4074811304d2018c42f86ad052e010c7dd903303ee416439a87fb0ec20cbc0c4835f20fa33ca0c4c06700c6042482781c9007a03a442f86ad02260a5c0218fbb01be) (ReplayFast.packedGroup 6 0xe56020857d07293ffe4a38957042a25222fcc1b7033917de2fb80c10bf1346e2b08d1b1afd392e02780969bff37fc0b08e4a9ffb177c2bf4ff789d2138c44842bf815e006415f80969fe714bc2544ff18c8a18fc26c4fed836a02627f4c51d08ee12527f2c7910f5e15726b1cd630ab93f8e0e784b702853f762988cca9fa319342524f318b123ace32b84a89d470194031868b0b553a666b9860c811b09ec0464e9183f208e2731c06500c2195c32584d88a1f07f43b742a385463ffa1fec50f07f9397628e8eb29c1f1b743f64e0d8ac6174c2c04e098ad6162a703c6570c9613525d5c66f1da116b63668fbc8b5316b432585a8913b00c47d248958ce61b02445c5ef012a10e2413c015000a2eaa410c5e50b11002641385030012206a2adc51b20150026365882700121174032805f09ee13f41f6838f104e136c030854f0ce21a1c4108e0d1c12156c445859502c2398a445c88b112a22742918475027e3cc22adc06100be381c70783110ab53836032806100be38340b08e5c9d1b08c42f686bc9cc304fc7304d6d8c2a35b273ac4750929209e004845d00ca017c1f84821817602dc344854c801300243204615817602dc2a5455b8b2a222a004ce8d0d92156c27e80b7017613dc2a68e0909b619a403288210a9e193c74888271cea185402f800902b202dc05781f50d7a06fc1818fd69d1b156c05b80bb09ee153427e84db1d1a2084748c88b112a227423a8fd08b77148c2dd4e0980c6018402f8e0902c23952746c0bb0172019403185930bfe39f673e8e759d221654751482780ca018c74c8e8d0b2a39d22adc5030ab5208e6a087ac904302ec05c806500c61a1c2a785ad0d9217f22adc4db017602dc4108f770c9e1a24412854d0ab60d547aa88150e6e155428d88268ab7018c0308e5906ae208c1a0817f0ab61ebc413879f20ad3f462ad8fd11e513cc625d8f3109293f6e67a8f069faf211440d8319107d3f562f685909fa715ac2d54fd18f2e1eb22ddc475047a3cc4794423d821a347a10dc1f90ee21ddc37e8f990e12086c11e831b0b753f367c88fcb803a090a0d5c16103551b3e367823a9f933d9412141938a1a064a314c38b0cb9189631286b30c513f1e1db80510b1d3f163798fc38e4a17127e0c06101853efe03180c29f7b1a7c35e4fbb8cea1a4a3dac3ef0f6a0fca7dac4fd1ed13ece2b1857e9f5f075c0754f9f8ba214ec7cf86370c6a3ea62e28fa19f2e1b027cfc53b0ba235443c044918c6e12442c14f9d8ad616227cdc5d90ac634042e24f9585d2047c18247818a3614ec28847618a4a1e043b04f938aca17127c7c5ef012a0a527c5c39d075e00b203bc01b00ed027e027809e9f0b0dbc15e860e9f071d0c3ee4f818d0e3dde365854e9eeb1b2c2808f348ffb1ff40364f718f1e3dae3cb84ba9ecf1a0c2b28ec89cdf148c3328f429cb339641888e6e9ec7140c0fa4f599ac6155a7a1c2e31e830d5c6d94f179d721b0a789c307020a1262786c63d1e171cac24a4f018bca1af277fc3f91d513bee29984349def1be43f78ef38ce61a4a774c6591e0d1d3e38b874e9dc704140e14edd8d16063a0d7c6a90e4206ba76dc5630b013b5e1fc85109d7f13ac759c477092d3aae23a84e1092d3a9637986e30c191d6e392875a8fbf1f7c3794df38de61c5c2bf4deb8e4a171a5d7c443175d37962b285d7049e378664285c69bbb401c3614db3869636ca6ecc5db0df5374e24b878f1e72412a6e7c031211641740c346e58dca125a6e5c75f1021371e23b8dc3993a1b826dfccf3092931963308c6489f71a2427d8f449b3f0aac6cf4db98bae1be44078d929b67175c1278daf8dea1d5c199420d841a083c32e4dad8cba083c1a24da19d52138c29c8c509b3f07fc1224d9d81c611c26cdc07f088a1d026cbc2a703a23fe26cac223024a0c1a0cdc1dd067a066a6c9c67b0d85364606f8d8f83ae030a6c4c0df1b070764061477d81b61df26bfc5d91a45202e40587ec9adb01846b64d7b8ac6160a6bac60f1ae71b8c3fa41639c52058c7094d718f42144a6b6c06509a135ae07080d51c4d359e21f8ba3078535960288138811341740444d638e6e1bea075c2b30185039e07380eb1c29358602c90de86030a74160830120a9357e2c785eb0bda027a6aec1db01f2055a6acc5c71aa70d54126833e9aa31cd440a87a50e4a17146a6c6330d8135265048a0b0b6e280a6a3c2ad06c9351620785549a833ae43604d3d8a06190269cc53d1a5534ce22f8f1e9a571a9c26e8f589a4715842c04d1f88ea137424b4d1b8b3a1c4c3db4d1988ea137429e8f5d092d345e35286a10ac2400a68ac5571a271cdc40a412182420c0a688c39b0059343e0948302827b1b242a74137827a006c09b4d0d874a12aa685c38f092934262518d078cae1622682c36f0a9e0d5433886c29a071b2c35e4d018afe33fe3a187d099fb1b2435e4cf98bca18aa67bc0d9013533d632c858e99e71cac37d4cf18a7633be28d855699d71e443dc857f0c6e1252674c2e5060931e604a8c7899cf0b941814ce38bae1bd438a85c899c30eac66cc483094d33561d584aa99a31bcc667c7250b95332e24184a499930ec42c74cc5844a142a661c66f0d7932fe27c84d2997b1ebc2aa4cbb87563c5a658c56f005932be29d8514994f11dc651c7a3193b1e4c24b4c97874e))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc2748479092e04444e9853b217111e63c78f3921d9019e33988a7138e30b408884e90b6a445c7dd87ef0fea1d2c3c88723092e126c31b863b08f211ec2ce82fd054e0c340fc8e910082019a7ddc5b51f7527561fa90ff0cce432c08889c99392173489089d4a197328c5304c438cce09341fa90cb190a310c61a51238cae192c2674c438a7643b439a9121102a440462150cb87ea311c61b89dd022244622e6c67b0b9a447c39283552195447e23b85650cf617343e887d50ebe1cd416e910d0a2d446623b90ed0f461e943c98725093217341c78f9d188941860488fa1049a0fd48619061164e3214594506187ea09340488fa1212a430c830911f223144861d38f9ca23f321488d511d892a0e3c2c4511b967a13a429d8c5121d944661fa90e6a22f16d47b9511183b603e40ce50e7a20643ac1c78f9ca0c32d445a785d120c13cce2b28f32a19f18ec24b4f3b9d523cec68f50959f4202447b1c24d07ea31526e3c4550bf9329e1aa86c2993b03441508f8c98ab42543338dc718aa433c1a890f098ab329c2e88c9d19a213a47cf8c549def1e4c17b849698ab270c16b86730b6e3152668cf9f1395327633383510222434466886e109d218dc64e4ca7994e3d8c4e74ca78cce0d4408890d1212e13a46538c289b8f371c84e8c0a9b8f43fc6e389c713b6439c4e64dc78cce0d440889111222a13a46e38ef7184d44568798c34a2231764848910f9946309a87fcc3313b2311c651d0ed08ee13a46515095a062443c87f9111222613a484a8f9f166d444e7cf8b3ea2232cf45a18ccf999e43b2887cb4f16822d3459d8b2721cf19cc27485b721cd3e863658fa0a20b0e9c882510d82fe0d0287ac56b21e9329e65390eca1e73b2c8764fa1a1e6112405f80b5084930163338bf91f3e32141a889b297f330145fc867b0b9a14ec7d0510b85ba0d02884c7cf220f1f6c306510587da164402390e8a2072c9c59d8b470a7643b43d091018cf61b0287fcb2121fb3e7c5944f638cce174c2b190970b960d443ea90ef1391109634f86690d7a10947848f6307d143ee29c85baa1f31e7c75450f38d9643ca87bc68909ee133a879c6690d3e1af421090f2a1eb1a1c2d249d993b2044460450f38816007c1be8f0921e60b4c874d0e907d143ce205837d004a3c241b7836301d6036c1f650f193663e7c4dd4beb8a7614f45f550e78d2611dc87350ef8e6a43b623b87809e6f11dc3c084e91e6e3bca875cb3b169e11dc27487811e761252874c3ed0a063e42873cf370f0133f63348cfc999f158c66787a48123096436682d521be102c012802906fa438404890e5084218aa851c6cd2145439634f8c950872191c23687d70681024616a90df0d3e024421480c3192a438e1b18647068143860e9819ca1bf119422a900ea1bb13a424d50db804602e41334d038cd2340a86cc46911154356366836e8b9b15942e650998e561fdc7794daf934a276417090991b5d434684b8c85187d433e84b8c8517fd433639290cb90261b0a864c3b5044e163a862c469074e0fb25fec66717f9319e4ee811118192ff65fe8c67174d430e3308665165542fe16a900ea17b199c64250bb874e163a85cc5b51d753d1626d8f44a16b19cc2da8c54a1670d241a889a49def16dc77b50958ac616dc84a85caa163261c1a68b0a86731aa4379873f0e4a0ce2629cc531f7533fe67f8580a15f174461f4c8585ae174464250ad8fde1a4a855c31b21530c7c46550a796462c9c331909690ef21dc84b8878a14b0ad431150a385aa0dba84fc3db0b51426684c85d91399427618d8b7898cf1764633509b875210e284cc5d10ba6273a800d0010d8526761a4835113392c06591897d16022c9c33185d30ac60d3466850978ba6158c668509598a63bca0d7c66506a204440d75091988e176461e508f856a17f219cc5cb0c72158c19c8b04a1132c141a68980a10f13a426e8b34a10b2c241a68984a0c32d448308b4ea06340c45a085d1168540c62ec85d316990a960e482a49a3716c468d4fcd8cf6166a6cbc05b1b2d359e0678d668edb073c3b64285854e0a12128c29f04a117e62e99030870300cc1c0408d83a617e201cc03901193afe1558fcc9aa3147475f41938396064a258c1cf09611c3e2e88d508197032c3874d91855a3642841c1d90a99201e0e68806995f146c65747ab8bce1eaa772c51b1dc906460ef8190911714cc4454d7b8ba635ea83fc5d11f2535fe2d88d7e9a3f148c68f4187818e061a369c0b9004a02ec20586d3007941ee1a4907a8383012c0e0507d88a6101a83dc07b00fa317a83cc45f0aa941de1aa8f54a0eb16dc75d506f89ba1252834c6f30e36106a830cc8505ad416e33e86c0a0b313c425150558946193479a505389f21342827c2ab04914126013801b0461410e0ff8246a08319642d5503d819a1b3a81cc2e5068140de1b983c0a06b036404e482788aa0ad42fd46cf904e1b3a819c051027540c61c88d7a97b72f6c81885db0bb22f62818cbdb1876177c5f24bdb8ba217542e98bdaa0532b042ee8c08a04f0d441a98a8c9183248c29088c09bf705a46fd50258ad61692811c34505061d8a440c0d31101408602280f102de04d280ec201045d406e32e837f203315cc0164ebb8ce63aec36050158a4640462748c64a01f1b343135003868a0d92791c2071e45) (ReplayFast.packedGroup 6 0x20ce1c481011de2102a28bc66700f601e445085d1035e391429d883285af31e412d819918aa102c77880f90202024419e8f090d3e019c12683f51a060b5c28b8c9690fb22647cf889290eb21d443d8f9f10f9145e14384271abd0b5e03d80790c9615ac26c885d1392199c16b8c05114241fc2e887d5035e1cd428b88329143447c45642d7915620d444b82d71141272623d90c310f621f44e48c8498ab0e2c1be8c8c83330664210869f08d2340c7b148b9915620d444b88b90222328a0ccc2590d3e019c03d8079049a0fd40488dc718aa340c2148e31033210960588c7c83330fd4126809118aa1b2c87081990849409687c87ee9f4302d42054f9b9d62128c252837d1e7b04740164f19a16a41fa77bc31b129536be18d8a1c9acb19f42a1900a99a3344c2aa4ccf8816112421c4c958aae3c643494c8d8b1e0a1c21c4c7d833a02d4014840a981f14f46074c798036007c0ce80bf0815317e29783b3191931363e887431f65310e33086631689227e29e889e88f31a2427d8f09099e1344244848b081602fc0a742d782223cea033c0670a66025416b847898530254299847988f230940d181c303de359409c8299003a4142612c0270052099c060840a88f302f405f8478976f1e7c65e4b23902a44024d1c029003e04e2453c01f04610ce604a853305aa437c14c840b005207bc0f48d650346070a16bc067114e079e0f38b23067209341fa82d7148a3e7c52642d787ea268c16b809516050b5e1fa8a6105ae1f443f884e9134b3eec8908a5c9347025478483f51606199c04a8533134a1a945db867305ae1f443ea87250f9e1fc43c9873710261f6c36089a309d231f429e8fbb08e6303c18f8c250d16133c27c8934976f199c4d286a51852158c27485cb0fa21fc477b8ef308e611d42d9831f182a30bc49c84f9176d079e59181e70d3e14cc1fa8d03181a3e7c5fd41e796460ce412c869f0a6609341fa8d031886298c0f382d7223204340f7894498871a7c2998d030cce0fd486886a51886079c2e5856305ae30fa621c69f0a66340c5314bff92760c645c94b239646292c04a83f51606297a5ddc02517752c8e34f853316462ffc6818c0a97ff1a7c29983f51a0614ec876879f0f5e155c5a4c4eb168707bc4a14b238a66340c61a49a18936125417c8490914f019c2e6c2590b99185e2e98c4c8b9b185c16a89a121be42da19cc259049a0fd419c86a50b9a2ff45918bff114e11ec1fa81e70b96159416b912116912ca68898b50914f2c8459f88a716792c8e299875d8d3e340a2e6c3390d4a096434f824d07ea17343ae8c4318be2d0c3e781e70fb62c8c5948b2b134716dc4d14b438b96158c16b8b4298bf2cdc59f8b3d0b6e0b5c4d187150fb1310e2998d0283cf11dc04a853307ea1f443ea87930e6a145c0bf81c3020a12641c7888b0892102c0128029003e079a4d1cf9b0c1a0e3c22e888a8ebb1a7c29983f51a06268a0f3c1c3027203840f380c28b9b0ce43528259049a173430b875d10de26823aec5330d3e33f404a83f50eba2c0c4cecccf16891d7643989a08c2f1a7c2998455081600941be888b08da185c06186bd032a438a2e6c879133a268219cc259049a0fd43ae8bfd17fe11ec33283392242199464285cd16912ffe6e38f0907ea268c87a910297fb14cc34f8bf98cd632525ddc0bb08152ed61c5840a93472cec4d18b268ebb09341fa875d214d2c0e23b853321da1e8c3cf87930f5e31f2580d0ed0a7621de39a88150d811d761fa824d0cca1d7443b8259133a268481890f293472d3c29990eb09d243b41c7879f0f5e31e24d0c0950a660b5485f90df083e11b487281950185267622a85fd08160df486c475d9676425c59b40679e1209341fa8067218e1d744df89dd133a0d441a4899f160215942b189a3134243d44e989a896031a9458149dd93ba26fc352824d07ea1ea45808ccf21112c0e2e590ef0fa92776581834d12fd26fe85990848ebb019c12683f5137e2c143ae8bb50f5227725dbc68b099d27763339097190a2ffc4e789dd176d2ed612683f5217a29824d2d097190a30a23aec067137e2c141268a5f0eba1ea44d286671b5e0d5c4cb475d960a09341fa87a90eb92e9e34484ce8ebb2e9c0c28c5f0eba1cd428b8bfd18112e9e3338bbb174e2ed42ec90f296130c6c5c74b05a18e11a485f49dd830a145c79e8c5e93ab1cac3df49bf80ce0cdc3d4c20f04ce0304205838b06fa162219ccc851679083e10782010b150cde12683f51602199419c8337212e2c1459b8981030a145c3d4873f205e2bda19bd03116122cec4c289bf030a1ea439f833706aa428a19cc6650dea3ce44df909706722c1459b8185130126fe5848b3b130a061428b49b988aa188223cc2670056102a033cf09049a0fd412c80911f4242546e3806708f211ec1a890f1137111ee59090fd164d11e623c847b139227541a882d70ce61f4439287f110261b047cf84e90a7a3eec4df89c50d1640924eac351138e274e23b84e921da3bdc3d149c988f6439c453d12105ae1f443f88f9f167213a47dd447b88f60d4466889da88f7444c5a744798d4211e488d8351139243fa23ccb5106a22772033c091212a09341fa90610cce019c23c8c85149511e61fa8c09049a44845fc4067a0c2199c0488fa1212a09341fa8c4313aa32141fa912100ce)) (q (ReplayFast.packedGroup 6 0x9d456d406780ce179c20484071e1206bc313c01f06fa112405a90e884eb0d3c87941af80ce179c29185e50bd2173c1fa81af13423cfc2918b4121d60e4458c41af87ea019c2e785e90bca179c204837d003e00ac11981af0a46199413a8985217a2f5c3138ad8930b42dc868834f20c221d618d8b6688cb090c2d74275a16a42e20d7c5231406431c58e8a8d167e267429d8391190a09cc73340679606148c033846517fa21d2033c27516061b2433481af07ea019c5ca85230cca271c4c28971139a43b41a785e11d952e5687190b2960709d40338b9517b10bce33984770cca0fd48768ca316061e8c17984270ebe157c2c44bd98a460fd44d08a0716022ba461e85e11e7d2686291866515aa2cec6138c35069e178410a867309d22f6437d86f321ca1cac38b82f3134212442bcc5791d91439656a8b3b186a0d3c33990149e7f199484b8ae9069e445213acf3f04e91196456840b0812119422a8c549e7f19a443a8f3f084216b279fc6c90c423f9422a8f3ea1c71a7c76850e18a7639b219bc5190a660cda43ac6c9216509d613a88751729437e126834490eb09d45dd852317fa21d286cc4771b7d2ff65fe833690eb1024015887484eb19941fa806704ea437c85c90e10a3a42f623b90e321b242f2871c5630ba61cd437d834f153e0b7c33f863ca1c3199456c834f0a46066285ccadf18560d3c28e90b8a1bf0fd485a90b70cca0fd429190d121b30d3c0cc50d186362a5a867c39119d542d652d8b018ce62c0213ac66507ea40c485a8b45167e26742b1847721da14ec12687a30e6a205457f8f550cfe0d5413a875ea16b0fd485a90c7940242de23b85630ce61994876853b0f461e9439a875f0e4a205416e86171aa63d7a85ac67307ea2c0459b50b3880e11244dc50a7869e42da84bc51d0cca43b44e98eca99c712447644627869e4182033c6cd05aa189c203852300cd17362e68f8e80cf0cdc0338f8e84eb0b7419f41af84ea06bc5cac8ad08161024232845518f906be13a81af0a5619941fa8b9502220d44671909708f2178410a86e10dea3cb479c82fd05be43b45c7447987ea2b5479d84791595425e61383f51e76306423cc4f708f1338e5ca8351022214ac1fa866519c62f6457485e122292f6633287d50bc208543708f2d0e861e4c17e86390c762f642c04ce3a21e30f25cac52b0cca0fd459d8b41151217841a990f28fab328c56a4275834a14ac19b90b2835f1f5429581a5212e0cdc36690b5214e0d44295866507ea06641fa90c70bae14ac33283510dea1c5437c880f0dc23cb43668111172a0b7c33f82fd19c61b0c126827506aa06bc865c17f0685431e3668351022214ac33283f50332431c85c50b58d9a429c1a881110a5619941fa90b50bae1b8437a87930e2a171431b84e9092d18765dd869f0c42188c210844905a23cac30e840b06c6191c0158261067d42d61a881110a5619940cc90b4a18f2b4479d8313159142f68768ad8a173199456f8c2b0bae43ca85bc21505ad42d66518ad0a167101c22a8449217d425631f86430b4942267f283388fab14ac0d283f5212e0cdc85990890ac642d42e283530faa1cd484a50b58cca0662844c52b034a425c19b86cd21120d4c8538a84a113425c29581a5066e42cc366866507ea1bd479c90a7211142ce3669031214f19ac45685ad081610844dc50978d9a06942038409018202fc22484550c4e00ac01490bf04c206741b38342a12b43b45415089a1da2cda842c4b71c5541fe3e887431a453afe06e8ebea0f71c243bb50738c760bf2831c53d0d8141862948c84a0a30b7c34186dca063174c2eb8a849e7f3cfc3004cb18b22162c1da8cb09fcb418c3154fc5a0e618aa7b1c6590ec5391618784ba8d2f1a2434b4dbf8cca36fa718d0cf05f906b60bf81ac972b2e647c98f3f1729357e34583cf099d33ce2348620992f0c6c5494c8d8c9e3dda642c3910baa199437d86e1212e1c9c3a1841d04ea17e263ec6cd0c4118a61c4862898f30c6c54d4c698de61c947c94c558d921882614ce090b52217c3124c0586362a425ecc691092d26ae2e989aa915b00ac00f88ac962b175c2ea8a7c960b0d4c4ef4aaf89b619024eec7430bf1272616f82fc937f1aa439081b0937b26f42f085df156526f656d85e317b126ae2eb85d5155d22e604386fb0e4e1072456c38b06fa22ae115858e9143148c2938525135522660268098912f26f42968bc6911b223417e48938baa174c58a488d8c76126243ec5d50ba62f7243ac02910e921ee7f2849a90eb3e2c2c485910716089c016462788921154313485d9f16162241accf3093520b626e8c1a8f530e4473a471d8d16169228bc53d1eb110a61f4804907e10ce622a8600866f019c147c69f0d9a0b54149829521be10a4147840b0c8e00a41a281dd867e07740ce42d78ac6174c0f3ceef0b0106662b185d31f89019e0338c290332079c033419980ce0ce42e6806783321ea40cc80670a2e09341fa871d05ae277419b471d83322c1228bc07b00f226fc43d8835112e2234634871d20f50b5e33382d7212e321445942d786a20d24416419983320b5c20f8449084b102c1c5858885af0b5c12c806700f601e40488dc71c62066414384270b210b5e0cc8f0904b2019c1fa842501220b5c2148dc710ea441445c887d067a093428b912110b9) (q (ReplayFast.packedGroup 6 0x2de2584c66715b61b843f885eb0d1e3eec8908c031e7e30b256dc5230a362fda30bc3f5181230cc29190970b9e0bcc11944178d3e00b4175901a854b14f47b04233854a2f942f18ae6810b019c34f83f51e12411c0428e83080e102405a844908aa00ac00f838906fa08cc04d85f121d6105c30b90b515b630cc56a8c2717a6304c10a845f0a7a39b256dc9850cce4384584847d15b542d61a8834f1a0614c44b84adb98322b2c56d8bcc9d070e942978067208e021474184a9216a3ed461a50b5820a26141fa8fb50a36199c5748c3d069e085437086f51e5a3ce485a82fc9d07019c4c283f50c9a3a0c61a8f7521cf2e3c74dc319126d3a0e241864d08e6199c28d8b09069e2ba45658f750a761e0454d88ef18771e8c3a88f28810b02141d88c1d86fa1022042cf0907ea30ec2038409018210ec224845500560e248758667010a30cc61a8ad5054a43d430b834f185a304c45ac6f50cf614f46a0408584c2199c87082a5010a0d3c559845f090314ec74d42a58bb6177455940858dea3ae479c8ea9010a43d430b8f9b1839021637d87270dea3ce457488b517ce117c29d8781195e106c74186350902021404382a5201543863338be515ce311c1a785e30c2e2c2423e8c1e9cd3120c30b4c3b8bd630c6683838b0b112b6e10a845f21c126164c285dd0bb22b6a584c6fb0e6a1e024c2cc3b0bc22b9a1c5c52f076212a42f58bbb0cb215bc1c58f11081603cc05f844921ce0672033c0670842281a033d0ef080e11542248e6921de10241be801f0056101c22a8449016a3c242108337013608cc03390e9082f30d45748c3d17ce08544c2853b082e39b2033d0ef0842102419b89bd080e030401480bf00ce43ac618819d1e5e0d546078b08986343ac204840701820cdc4de837d071214c4254812318620d54584834f11de0c7454d4b098cce19cc805853b161143ae292851b17a53156293851b138d303e1a8834f12e12e9e1a7821518a9275e29d8c0e8843019c21086c909fa3b7a30bc4f3174d119629e8b40884343bc204837d071600ac20384550182108478483f513ae2cfc58e85d50a762d045a589ad08ca2d1457f864f0d162cd475487a50e6a1c9440a86171aa63d5261cc51b0a4a2f5a4ebd0ef080e11542248e6921de019c4eb840907120df429884a90246007c2038449016a3c247c883ec986306cc79749d7a1de108487884090052101c05f819d11260cdc43e802b01820e2c22a8f0907ea3cbc87583551872275c61850f186a2314e1a7897493af199c37c880f18a6275c7cdc53b220138d60bf83550d8a1e846574c31851e30c261ccc2b15be38d461c4b958a3630aa449c51b0a4e272a210d0ef08120df41c4801f0056101c22a844908422eec784806707ea187444985311f3612a426d812321e22e5450286250d7e16a2878c99d15ed224e20380c1081200ac22a84491cd21874449838b005202fc78483f5218e067479790eb06aa0a3c543898316720d4c29d9008a1df42f40334d018ac63e4c2d98d00a1d73c4432785af08ca3c8c15b8342a1cf14bc62f802d06fa10e40dc84a89e230d147888340a1cb146c59b50c78a36149c4bf442180ce42f4204837d0712108429884a9024642aa489c31f1225301e28d8b8a884342f430e840708921154734840900560304130838b005202fc78483f5033a0d1432784650842112422a8e69180d25b61a8834f12d9301e85e89ab07ea26bc60390bf863628624d7c31b142d10864d584210a4e26ba85ec66d0bce14bc2d650b98c9e0d0285ac63b0f0142ce7628692a0ff18ec236506182fe40961aa83429f87196419f4c558dc211b6796874305fa11b42c14c078cc2301c17a819898a70d4437985631f8522fe18f88be935f14944d78967042a301e2d9907f1f2526b62f28f9c915b096c14b46278d161972236c38f020a12a2212c5270a4a26c2210c5250a4e26b2048c7d10eaa1672033c0670122292a19bc5e51159024619b84250bce02443648bbb1e121a7c681842108da18847f28455081600ac1c5902488db1a7c2f38d0308421b2462a84550c02102c01490b2866f10942f380910d9219a419b8fbc884b024478484070c4e1022147cf931f2e364a048c06707ea11b430e84250122314c53f828f17f62b1471a8c06851f279c2eb828e94ff2c8453f8b251c6b175c785461d8bca101c204844908aa42fc456446d9c6a179c366809117763c2430e8455081600ac014838b2166418423684211e36191c2d650b3817a0d8415a833f0686191c871819ca0c3179c30090258d9a18ac16c86bf1e36193c2d5461d8bce1b34048861c9e37030c733c2610b9b0d8c19f428f86363c6a048c5e70b9a024414745cd85aa179c2e64e3580ce0fd4203840908921154015801f06fa27f471a8bfb18022f1c28f8e69158a0d3c33381989c6b112422a89fd016a39a404d823306362dd45b18b731526085429d8e6d1cce105e20b8e349e372ddc5b98f0b8a762d02734c5e9217d26ce28d8527136510962f284490a921092629c5e51e1215ac614858908aa0e842054bfd8baa2d025eccf1b1de50c2e271830a972b174c7c985b318a52d067c98f9722012c0e2f086f88f7f3c2c3df430b8a723aa43d187510ebe0c2c25d49cda04a1a4a4cec31d11fd261610a8e6884eb148c3328ab304ea2f4a0d7c665184e) (ReplayFast.packedGroup 6 0x27262419058923b14e45db8ea8846708cc2ea85d70ba22ad2042c3ab0109105e3458416914b3a6477944f38aca35646c94085810a2294279891d138e27244e9c9d31866175c56b49d38ba2177456a49c98a62173c798812d0a76002462749c7a036175c2e88aea923b14c434f8c0f15ce184630885d50bae2ada308cae90bc62f9a279c8a50a621a7c48e86110d4e0d3c56c8d030d9613cc6078a970bd62b1c56b867f155a14f4360845f102a1cdc2aa84db20a9184648e88a50cce271c4e98bd50c2214f433e86c1101e1be461c85311eee1934327864b095216340d9c1b30ec518462988667139213cc5e4852508be1bcc37a86e31d72184415e86cb1a0927263338531187222bc60b86a909061cec2548105025a2ff42c6821313922e4a5eac6670a622f5461b852509e61bd460a8eb90a7a44046168c2e93a702142f58531086e3ee479849a19dda2ffa49dc3191275247645280850cce14c428d853b138e26841a78e69123a274c7cf83f9156e13cc5558a910cfa11f416f86c1101e20443f287510aca3ca455888e50d0e3dd24e9cab515d60fe4365869b13a524762f5891d0f5e1eb43e78eb90d821b1c31983550b8e16241268fc29cd30d3c4f849a1938e14ec28d86670de61bd437d87251d723ce439b891d13421b04363863318ab18d41aa85c71d7a2c2612690ca9343146c33386f51e723ae437087510a7626848808b0908be1562584cbe7185a2f7a4d0c53b0a62311c2798c1f08fa415c81f817f06aa0d045ce865b1e52128c2808940923b14c42f58f21086e11742aa84db094612ac32b865b03721d8c66448a5938e229418d831f123a175c2e88a9c923b2c242ee8a9a914b271c45289a1123a1a9c1a78ad7155a117c49c8ac71dda0c7c47549398a7a138c6688894923b199c49c8c55112a203c37c8525063e393c48e4c558cce14f418f8c550a4a117c37986e30c1a1a446b14c5597923bb448e49398cce2f5429286fb0e6e24e460a853d09c6155a49cceed063e24e24d0cc55069e39a47368c55069e2682736cf9f07f2393c18f88e49cd331541a78a9b1c9e0c744774e4f8a62048c27f84aa9a8301340f8809a994719cc2da8f1e98ab14ec28d86670dea2e4675c8894961307bc4a048a5810a271c29885eb1e4210dc22e8093161231545c888a50fb23ae444a831b063e14f44888eed16fd22964ec85890ad622945fe4b9186362e4262ac53b18aa0d3c17b831b063e238c0918e4e98ab14ec28d86670ab1313e5fe858898632b542f18bd295cf17945734c2d8d0e3e74359854e981f179467e4bfd8a62195c2b7856d1e7a12a20d7c3f91d8e06bc2e2824d06aa18dc1a1817f1d812b9e2988437164606e45734b238b123d8c2c84b09871617da573c5eb1e612b8e23984a295c3350437a44f3890613cc25149d98b6a18324e3c5310cd617942d64465875626b2042c08508a606442a580bd03ca3cba042c2ef01090e2e2f59120871319ac2f590e2810b021403383f51e120e244e38e690716101c22a90f513a62b5c5638ad30ba211924e9c53b1f3e2ad45fe8ae2938f0e240428067138e434456c49c787ea3e7c57589a186362a721c4cf09010a199c1fa834f0bae0e24734838b080e115487a88751342149437986f50e4a3ae47c98b8d182219fc83149a1979211945e848758a3626821c4c0850bae0d3c298866707ea21d437986a90e4a1cec1c585c50812157c31c838906fa12a408282fd042616324d0c6f51e721bcc392853b195e1e040bf86370c6a172c805824d204921d6292851b071621d461c49718bd60ec42c446178a7a138c75d4479840a08aa1c5c5eb076230c213ac657071506be2e286330d85021623c8c0f00ce09d44c280850cce292c29181af12e2044437087931a3e2b2c54d8c7915d20c6427d88ee835f019c042827508f2292c607898507ea06bc30b427f8cce1b843798f2d062e0bf413f80811dc511e60428275138e26841a783f513a62ba423c810d03de23ba4d0c3f500ce021413a8985138e148c30b8667035e43cc56a41af8a46199c0d786e10dea08543a18f391afe43b46168f811341271e03389850cce2b041a783f515b62fdc37a853b1d723ce428886350d8109d613a837d074e10223eac4dd090314f42aa441b88be021c20d42f3810e41a213ac06705e602141fa8f090902101c119844908aa185c736827489033c241fa85eb090240a43ea89c70bba2b5429d90ed1f3a1cd45918ae0938f27646238c331e76307c68390f68fab40a462a89c70bba25c408887d4938f31544ec8ca3186512062f58c551e12303c33383f50c2e120457391151612271c5c781110dc21e4c68f8319182613ec49b4b0998aa199c1fa90f295cf2b9c7ce85f68903303c1fa8b0885e7019c04283f51e120bcc79f84070466112422a861704eb2b6c3338ae704ea117c627834f09022b52627c6f5222a3ae479c86cb21ea43b46168313189e4402573cadb0cce2b04741834f200d185e3338ae7069e185a741cc0b21ea3a0a79fc66b0d3e17ac29986bd1e7e1b2c80dcc470bba2ba279fcadb07ea1b2c6058f3f18693a0e5fb8f9b1805185e56d8c0921e630ca179c067010a185c1798e6d87ea08cc3478adb06362de479f8b8e85e70fd44e98adb0bd62c2481485dd05e62b524e9cadb069e2b044e98ad496130c6c5848be589d2)))) (q (q (ReplayFast.packedGroup 6 0x19025b5c6670dea3ce4365831302fe2dac5fb905717dd2dae0bf86670dea3ce47b186670dea3ae45b547d59866304c22f87d4835f2ac404282ef036a1b2c1c48bbf0cce175437a8eb91e721c541898bc3035e29125e1d09716292dae3658313162b2944559c67d20c52ac604282ef036a1b2c1c48bbf0d960e243358ab1178a2dac5e98ab30cfe0d3c58a8b498b9e08cc7de81b7836e351258ac53b0cce402c37a83551e723d8c0bf90b916912ac6365838906262ac41a78aa915222ab4555853b0b7634f44724ab18d960c4c1c48b150466199c37a8eb91f022ac40bf8bc316c62fac5a34bc38466199c37a8eb917862f245e88bcd8a7a44025e1c6670dea3ae429d8b490ce21b0258ac6cb071235140bf8f811563199c58a8bc3069e2aa45488ab115592c563338c31162a401c2eb8ab19ec611dc33f82df1e662ac25e1c6670dea1c545e18c8d18f12f0e33386fb0e6a1be44078bc296f3013c0e1491f89b60c4c281891f16f211dc24b810d1262250429c907896f32de45f7892708fa14e4794491f978a2dac5e690fb123d3b061c78fe8978721d429d8f6307f244045e14b498cce14ec5a486b31e6a136c7ac4b4996922c8a44fc89f001139a61d7858c9a8b17943648fc31a83193c2a74c2d8d920c4a5a4c38f1e8a43625a3c67f0d812b9640786c090ff148c3c1486f8df2203c363441988a610120dac419036a2802436c9d91ae63eea0dac41910de06d443f866b10da179443481b70b5921e62b5906890df06d420c8085177e21e443784e90a76345444a4a7f8e6e155a437c085161e21bc1fc853b14fe11ec4d685e510d20ebc1ce817f199e3b1c657833f0e6a0d5440a8f5e90f32a24593887916323b0423b84e915ca2d3422f855519461ebc5a387910f3e15ac24b8fe9223a3d8c082838f0d7605fc2c68d4103852b962748869160205fc7b187a30f3e1e4c3d78d451fd12afe0868d5090d317947e18b2305d60bb47c547a58d162afa20cc1b510d21064531471d8e3a1c6e15c8242883318440428bbf16920d3c5628ab715d20fe44358c2d0a7643b42f286cd16821e94572871b1f3a38241c783af073a1064734845d1e2a18ac31081950be63caa5a4c085177e3cec8128b490cce184437a8eb90df61cd482a50259e7602145df86670c221bec37a8eb90e6a409482ad055212f0fe48765025a1b21bec39b8be7222a14ec6a24f3b810a199c3088f3a90d321a46acc31b142931e65568d5917a1301610082a890d306d443490250d4a301463c83f9212d31e61a78c78a04b02145df9024a0b315ac2c65025a04a199c82c50b58f3e3d8a573c38f092e0414573817f1ec542766288f62a0d30f3c38e4e358bca38226accdb90aca3562561c5e50b212afe1e785aa90d341a40428b15213a0fe433386730a7621d47cf8b41069e2b0c55f88690bca26b470483af073a39a46678ec71e2a38d419f5069810a199c5df8aa9069e2c5482cc6f51d7240a63399028977f148c5df4bb7976e1e02602c34f180941565b7904b8cfe40a629d86c0a04b0c6c803d0070bc6175454d500796d6175c5484f3b981630dc5e34b15962a178c2ea8ac0962b2f142eb8aa895cf3cec3b18f110b1e007435d900695132c545738a88a03711dc75e50078386035404d4bbf8a4a146c5df4fc39e761d8c2c54c31986217542eb8aac9ec711dc8254f3f8ade15b47344f3d8742163a707d0290ba2175c56147bb8cc219d42b28e0f1f7506d60da8f3b0a6617ac1d3858f0f76024c02881c2836b06d41dac5330bd6007c04983b5185d06d60da82751e7a0e9c2f5858f20ca08ac175833e9de30c6c5084275832e06542b7856d1de209d47344f3d86d60e2279dc6590ade3c4278fd03f1eaa2e22771c4530a9906d61d381b49dbf148c86e4ec7841e22aa60acccf067d2ca629e85ba91572ca4734448d80c2017c0be41b58a6617ac042838b115630bc24680930d1a3054115858f0cb206d478848ab8056007c2b688aa91c70c6c471448d8cae196c246858f032e1d8a042c3ab01093b0629d8b3a83db14c409181ed1ff6070a48ec539123a15541fc87b10ea22bea74cd0570a722eda683c31d11f92bee598890315f6341c741c47d1e51398e2b285c69b4319e433b8af29a0f2cec29c8b30956b04bc1814085810a14c427e8ab509461acc68348738a7a14ec59640858a62272404242758a96398a0dccb3316362cf477f8b4c810b021413a81b910e604bc4368da1140227ec5fe8a069b4320cc5998b1b167a2d341fc8da0986f0fe443a4b298172098247dc4ef09c623ea439c5310952196c181808504ea14c425581b91066136c5048a07140227ec61b89fe90db2d3c59f8b1d07f22ca20dcc5310bd621b42c485910cb215b43b181b9185d21b62f585311e6109d62a280850a6217944d682750b12195c2b7856d0952102408e812d025e00b477880b910e621b443c86010a760fe47494ae78bc62c62419c5250a362c4a13ac5e50a622b9c13a806719920b941108229025e1d8c41984a89cdb333c1a04e69999e00b40cb8f109a0b2b6482b8ace999f0bac176802c989f0fe472f4c3788be0fe448e4c2f999e10da154c2a904c102161d58084985b199c1fc88751f3e0d3c5754c158cd61a7c175856f0cb90216042854517ff120c298905897fb0fe47cf4bd58a023b7a55ac4fd20a9) (ReplayFast.packedGroup 6 0x68476089d7158e07bc47f834f15320c6447648ff965e2bdc47f847d18752b1e59b834f15a12aee4fd8abb189d240e68a86c48fab35740a9802705da3c420d0c1a11d821f540f786a712060d3c54d831911dd240e29d8b3115f6240c3a884e50f62155a3eac1a11d821514042853b001207bc3ea8ac705ea277429d86a50d82203c40887cf0ea224741398a8114f23a0c4704ac78a762b1c1a7822d1ca227a4463813f13c12b1e29d822d1ca22aee46489f7027e27fa4d2cf750c9a26923eac15301de07c401382ed017a02fc78d46a1a07e3d545c241a18d421a7c76081a115aa158c5e98ad7124e1f542988a01069e2b1c54b867d05be1dac5699101101e1f942398319134a23aa3eac1ef0d4e2aec3cc87910faa1ea65968b21162613743d449278a66249a56acb3b069e2b525e9c1a10d4a1b2c58c880f10221ee43e78751123a2f4c5f58a8304e61a6c6bf8b3897d70d3c4f548fd965a2bd447e84fd09ca398258ccb4716312b5e59e834f15ad2f4e0f78abb83422f4c3eac34f0faa2aea5e9cb2d16422bd47a488fc834306841a788728d8f24747cb86c697a335342e340ad8a361bd479c86f9101e19f481f9057015a0d540bf910a978b0fe46424bc38a3613946288ea8977714ec28d833f068a0d540bf900b176f18d475e4b9da0ae418481f4b4d88be358a584c53b0cca1be4584880f1a992c9e28d86630df21bd44078f390e2a2c8e29d85630d8e31543604b098a76146c37c86f5101e3ce438a86c71ec6171c56ec355161109e62b1860f04da09e467f891c930b26142e885d70ba62b7258cd05b16fd208e33e88230aad2b367659056956319f433f8b8084ff085413f41a18a7606824eec67d0cfe2bca4d2c1230a0212924a0c53b0a7a24aa49bd0cd1239249e2f38cfc923b158c2e348ab8d3e36b478848a99dde3eca44fc5230a362fd2447c5230a362c8243fc6f30ac637aa435c3a51c9d1b5e23186d682b701940ad4869869e36fa42ac9dd0dc116ee4d589bc88f718ac0c183ec876b198c16b438989a6135422b854a857f0ae47e4427788ea3dc20ddc0b50a9906d62f590ba835f0d541268c60816f0fd47b74085816e1a3c0da81af0a660e9c2f58c79035e17ac89080b70d1e06d41728085024206ec52f853b16d6302460189270b6a13bc75d41bb8bd644840dd8a4513a617ac17284e914c226943f787ed0f9e3ae42798a5c837717ac89083a70a6614ec5b58e0f149a3e7c1fa842f08ba328c52441af816e1a3c0da8085035e297c5b58a4a835f02dc34781b505ca19ac0d785e51f8606ec2d641af810a2efc05b868f036a08cc0d78a61148a09dc22f8a3684ef13a4436893905ca239c335869f10aa294452e8f3f178506be04280b70d1e06bc0da427585ca04820d7cb6b17d502de05b81af07121b2c53a41af816e06bc0da88b717a202dc0d781b505ca30d429d808518162f9c56d8c4708be04844a184eb156232f20d7c085035e09d459d8bf7115230c45e982e51ea619945e88937186613ac22f86cb06260c0c60981050a7a34e443f4275810a2b6c0d782750d920c4c44f8bd1164e2cc4434817f216a06da13ac08515b606bc13a8b19164e2d3422f86cb1a7a0c4c4818b3109d6247213ac2e5010a2b6c13a8277178a117c36583131e0e19045f7876309b605fc74c427785ca2b6c23b8f07060619043b1810509b605fc6e942758a763d4c1728adb1812250423b84eb15621b2c3cc8313173a3ca460f40b7816e06bc7608a00836f203c55940b7810a02dc1c483b50d9606d452782e502420e2436586cd138e17ac89083a70a6602140db8f9f07ea10dc1378b230b1215b413a85050f6906de29d851b188a251488084eb102a2b3439b8c80816f02140db81b5016e2f1c44d83f9181d02ee28d8bb6816f11dc33281b7036a0b94473866b0a7616ec23d85e517a216b40118025016e02ec447886b17760afc455854b07f23b3c71e82771d0116ee29d82e50242146c7cf83f9124213ac558880f168e2dba23dc2e502422fa44a283f921da1e8c3c981b98b7635420dbc1af010a1b2c69e83131d8221cc0db854508f62c3c58f8af111f218746a283f9027e357472f41b790e61a7c23b8ec7036e06e2763cf9f07f22bbc47b8b1118772d1c8228f28837324145998afd187606e2760c2e503673c1c0d9830298f311a42178bbb17a1303e7cf8bd118192fae5198bfd14992f4617288e71e7e179443488210b16065c82f4bc98892101a5e1c68b1daa19720ddc1bb06052d265a48f6296d714ec23b852305ca13a448f87a310223d8c7af8b4982fe0d5481c491f8f26247a573c3f5071e10ba566d1011682203c1fa87911d8210ba558c4770f221e7c5738494923f16ec24b447b961e2c8459383f908f523c679c851291cf04ac11483048b77041418141af810a0bbc0da86cb035e0d3c4738ad515822a6c29d83131a7a2b2c2dd88ee91cf06bc1a78ab1010a0bbc0da86cb062634f447888e715262aec55c853b07f211f461d8ea891e31f541fc84770a763e7c87687a30ea2247c54e88f11e522b3248fc69f036f06dc60747d5952e2b1c59488ea835f2ac404282ef036a1b2c1c48bbf0cd606bc5a486cb0712199c37a86f90dc21e5c3d7879316d635143ea891f17ed1f565b58d450cce1b843c986f90f5e1bd43cb86cb06260e243ea891f923e)) (q (ReplayFast.packedGroup 6 0x19742b8c5712031044e2f383a5022521ae23e86fb1aca1cd41aa910d0a251a661c78ae28a2b0e7c25442fba08a12ea0f6cab5037106ce34c8ac70a3606cc47c84e309de13a40f6853b05f62b2c4778eed15810bee33986630bc208541a7900b0dc21bec1aa87430e6a0d040bf85130c6e1a442c041ed8d3223e427484ef03662b1c28d890103da238c7768c9683db14ec2e984ef09c6146c33188ab0a8a23a4727812310d60e3c0f6839b155610240bf83f9186e145417d8e4c9203198c56848f983661a6482381b3158e1a644de88f78a36174c29d8663069e3d6240fc31f11c5105e47c881f0cda14c42418ccb0f96128c09688f7071e0e6c1fc8d01082e240256dc1ef11f506ce34c81b303de27dc56bc31d1191241618e890486172c7c587847d06152b563c881b695a721d45774ad18d22429a475c31d11d52b1e34c81b31573356450049bd86362782476c4e3210e2c7a455c4e309d22ae2363cf6b0fd91a660d980ad03722b1c34c866d0906146c2988ab10cc614ec36388ab02fe23b410a834f0dc21bec39a8ad11d7923b629d8ab115d22a7c2b1867f11da093419f83550d8a203c3cf8caf07f21f2c55b48ed8a7626aa455cab10cc60d041a288ab06aa093433886c52016203c1a787cf123a2ba2363c53b15622d3c57f867f0d8e05fc4de824d067e0d54362880f0f3e32bc1fc88ec937b14ec56946c7969e2ac436348ed8f962c7234ccac70a3606e429880ad156206cc3318ad502fe1a644768c2117122b3c2b182df0cfe08541a786e1137a3b2234cc53b0a362cd434c8355067e09345694ad58a76146c558866306820d141aa824d1e3e203c40886f915a60d3c5748a9f159e158c23e875e95a72d3c57f8563135523b628d8ab108fa23b2568c63720fd2b1e0dc80ad03662b1c4d08b3e958f06e40568ab103662b6461a8c17167e08541a7853d172619f42b1853105be2d1c331880f102226f43f249dd8b9e16b44c2489f8ba6227a28acd7b07f21edc79c851490ef13c466547a39dda3082248ca11063a23420dcc0ad010a06e456f8c01187a148c2eb849105ca2d141a78b091855124604280ad0372300461e8adf0bae148c6158491168a0d3c58444918a76148c090893d158e2e620dcc1b9015a2ac44ee866309222a345748563153e2b6423b87a30ebf0b7c33f875e892327740dc887705ba148c0568ab10cc62b441a782150d521cec17e810d168608543318523069e1bcc38b86a90e760bf424885631d9219fc5848b9295a302b45588663169e2bfc2b1867f167e11dc3af87a38f461f444088b2290ef277429181b9015a2ac43318877169e30d41a7853b0df21bd44078f391ec605fc1a09077173d21de2b180ad1562148c3318877069e085435486f50de61cec79c871715a209345dd8b9305be19fc67182fc95a3198c291834f10fd21de29180ad15622bfc59f867f0a762b440bf88771ec52b4629d86c786820d141aa824d0d8d2b362f38cf2958f13ac56387ad0aad2b1e29d85231d723ce45a48f54837302b44ee82e50242148c563853b0a161d8c0bf8f630f461cd43c9881503722d1c48b4ac7815a298a55fc4890ae2189a558c5e10ba62ba24eec0ad149d26ae5a38f970b8d21d63668874934b0c6c59742d78b6e09ca13cc477123d09ce2f0866304e61be437a82d70fb61c54307826b123909ce13c87db0f721f3c76d8273123923fe626891c91db198c476856315d230d41a78acc91db23fc1a78d0511da2a7a47fc6e10df620cc39a9057172523b641987a290ab198c42a489f8d263b1476d430b87f20c2a43ac5e721c51f663cb87ec817711f429c845f07f202ea3b5c75109751a8678b87d88d3319f423e85431ae21b120d0c6cb0d3102b67a381a10d9619a404280ad1d821dac3338875184e306428d89a50d4121d604281a1015a3b043b58ab10d9619a4476889f10ea26ac28d88ff180d26ae3338ab113ae2b8247fc3191269227e33486cb11da199c4eb889f15c123b62e790e313551dae4eb8b3703de23fa056c1a1010a1dac056851b11da2b6c5c788751d3523b604281a10ed602b428d88ed10ea2774056851b142a21d4056851b157e085418c88ea957f14f42b180ad0a3614643518abf10222c6255fc2df0cc620cc4dec47308d923b604281a10ed602b413fc51b0a462912056c6cb0cd223b429888751f7a173c4de90e7015a2e1418c8930815b14ec33186f51e721be4407879908fa415c7548b9d02fe02b4126863904fe23bc7948a9a937b19a436588ed0a623ef42e78b2711da21d44de89dd96fe0c6449549bd8cc619a436588ed0a623ef42e788fd8df206da476c6cb0cd223b447e89a58b9e438c4de48fd91da198c37c86e10f32203c3c988fd0d422fbc55f81ef12611a8637c880f0a761a841aa86f51e721b2c82b8b9d02fe40ec79748fd98262e3c5fb867d0a7a40fc26e84751c8923b633185d30df2203c5938b1490eb14c44d2483385be1a143af476b8cc606843658669010a1a7c760854510e62b1c2988fbd0b9e23f449388330df21e64476866310661be4407887522021dac59c48fd8cd21b2c56385311f7a27742f8851b10d61f5447e4ac78cc61a7c44789dd124e16ec37c86e10f321e4c3d488751a7a2bea43ac6630ac630dc43a80ad162127764ee8663130a2b82476cb3b03de2bea0d0cf47010a) (q (ReplayFast.packedGroup 6 0x122c26a4ca39b2640146bf4c97869a1be2642d0bf1409320606884411f19301e2b187170e4a301c2c04c79a2121712636c05515f521fe331887e98bf0a7c81e4c558bb628f2627c5d10baa28fa5f3cc3d0bbe2f9a626c5db1a65311e5ae844b099d311612c80849887074c0708fce8e07015c3814c3b83fe090a1cac40f072930e618886d8986f110c1bb83bc8117104c04547c1839e1f02618c3ab0bda3e7260fc6ed2115305e60b8c1f107d1d862ed8760904b13bc27184db1fee30c44124c338a4a1be2618c53118d920be2918527105d309e29290789843061482b4c1f86362112004c53d0011305e60b800910c930661d58820982f14f44284c13861e0c3472a4c0f9dde3ff2605c0210032302c0be449b8a56126a605c1ef02751b9637286929813174c3dc87cf1a46301e48e8213049a0a4a601c5e90d9a0b543114bfb8f2239d25fbc2bd06dd2fd62f68eb30b1d2fbe1d58f9c913712b47fb84dd11352fb62d18aaa97d719ec68d425186220942406c095101923e62e988f8923b174c48e41138a5e044a5eac6cb17a926ce29189b297af17bc8644bd38ba63eca5ddc5eb199100e60648038965f17b459744338cce310a218c4330d7610c25d8c0471eb52c0e3318b02974f0f3c27c83f0973b0b4c16680c2972b0ba41814b8b855e36225aacfc50c412d3e5a78c470bb62f9a5a7c5d10baa2fa2405c80b1de52d2614c8297059a099a5a1c8d1063e27f259fc53b1ea92cee05e80bf0bf92cde326864f0205026e069809a966315b41d1858893bb0edc4ee4b2f8ade087c2c5420f841e099a4d2c53b13492cb601681971cd92c9e244838c964705240814acb84522b2a590c24f04f92c66028822a962b0e8c24284a8880b17942c5433783ca0d020e1c1970236070a0edc337080905460ed8150819700ec0654b139bfe059c0ae8e049623076c07c814e9613009c5d848f7982e23dc6104afb86fa00b257bc2d505312ba63398c6495c7102c01e4adb8cb60c0a0ddc0b103752b6633390c295a70aec3004acb9da62ad45654ad18bc60a02565c11b06052b1e774858a9583162c32c856d0ade0c1455dc11b00592ad617382e9005927761d189dc95570ae412249dd825e26824d2c53d182d26867ca830505ce00b24cec53b1429250e04a8efa927713a45aa49358a7a14ec52840f581ea03dc32e44178ce6105a406c53310191f5e1b087d690d711dc28e886a924b317463049138632237a3f4c4d50fd2133a2e5c24d07ea172a480c21513e923e62b185c484e3115413848f787f22f3a479d047140d23c650d831d11b5223e2a1888e91df0c6c53e48ed872227ea474ca1111c70c6c4fe48e188ea294245bc673101e1b0a457cd751de5223e23e8f2690eb1ee4883486b91e21bd2414c67d05f61b0220bc67d0cfe2e22139c67d0a8611f46b886c083db07b428e851f178d07b65fd852917ad06e623b847d17e506ce2d88272815b14c42524085810a06cc533808503720b9405681b303de11b20dcc1b3010a06e428d8b8b015a06e40d9808510520c6c87241b9905202140dc80ad036607b4776846c83db20a404281b90cda14c44ee80ad036619840f688750a7221ac44781ef082d223e54c834f15ed21d64d28b8090532ad40dc481f84023d5a0dcc0ad036602140dc87a9942e1e8e18d8a0288db105c4898af6882f0c6c4ce41ed97160c6c59b41b9810a06cc056812103da06e418e8b6b12490c2e2718bec83db2dd45b58b8a83732e2c18e8934815b02140d980ad15be06e45a2834f0cce175c5cc8c2b172a14ec37c880f168d06e617281ec836706cc17682eb0cb602b418581b90a62105c26d84a50946048c096846d09de0e6c4148cce88db22dc68844178616105c8238417037214c418581b305ba196c33180ad15622e7c574834f0cfe30d428d853b201622bc370830f063218dc3a8894309761e8a0dcc30b0372411c20bc1b305ca281c185c1b305ba196c236830b082e21d43d48eed103d21d620b846d10ea13a47784875882e11b44de88f71ab1105e185887508da06cc17282ed13ee3bb46838eed091e174c18e84f1082d21d60f7846d03660b9443a8a79063a238243ac46d03660b94447864705ae2b5c5788af515fa42dc1fc8ad28fab13a44fe47a98a62158c2e988af0a363562185c30b08da26f43318d590a36429c34888f6861706cc1728873061611b42a28a0115b641d447490bd084207bc3ea8aba861706cc23682e50c8e0b7405688ed10e61ea45419075061621d454547a990e6223c6d087a905ae0c2c43a88e8861736841858af115de0fe485b430b8ac6198c1858477216e1f941fc8799101e238c58848e995fa07bc48247a9911e158c3318b21165a0b5c23a8b3d0c7a21d439587a891c739147aa48af8cc62e9a236c8e9115e06e42b185d303660b7432d80ad08da2a7c56c853b0cfe1f2c4718ab688db14c42b185d30cc608541a7846d0dc2146c4d048e983660b940568b3f15fe22bc0dc85630ba614ec33f87cb163a238e1fc8fa8915f158c0d982dd0cc602b44578a9f159e2b64342853908fa1f943cc8f2903de23ca457c0ad0cc606cc16e82e50ac606e432d88e30a62174c17682eb042a0d3c23686e10a62146c61c88af1726317c016839f0952048c49d48e395fe2cd43428b3f0a7211f43f287991e5207bc48348ab8d16) (ReplayFast.packedGroup 6 0xe942428c2e87030a5c06b809885ef15bc10f8bba83db0d4c065c5270df100fe26c86690cda19bc01f8bf312662cd201fc6b107021adc315866b0cd2032c01f81ed174e37fa0f6c03f09b20e04412866b0cd219b4337880103da3604635803302ce241c49e89290b6224fc6b383cf1af107b6334866d0cde182c3038c7b02ce241c494852305ed00fe26c8381104a1ae433586b10cd219b435b866f00be036c01f8dd51b0213e41f288011b4a181c1b78ddf03ae0aec0618455085e07b417b8b451d822caa17bc65f05ee358a01fc4d90702209401f84f91b0a182c45d403f89b20e0441288010c1636346c280db00be13641c086b90d621adc1ef83e506de075c6bc82bb018611542178d7d1aee10fc334866f007e0dcc1de87710dfe103c58e8921021a0e4a400c6690cda19bc5a88b4b1819032e26c8381104a1ac46f38ddb09f2200406d83df07ca36ec6d5836f06e610fc0eb83bd03ea1dc40d2900d019609bc65948018cd2321c0b388de89b3136440084f910e1200626c81ef104a21c44488de689b3228c337831f063a27da1c0c83109b22094438838109f2228a26cc6690cda043418f8a4e87030be469789451baa379c06f866b0cd23bbc1c0818302e213646ff4381928a3b5c06f8ed91b22435c6cc8d4f061a3b5c63f8ed9019e0e043bf86e7100235a2418c871104a20c226cc6430c7e191475183cf0b4a0cdc26c4831906219a43378a0a9063037c33586690cde350c67688311a92232447a866f0cda2d0c35c86b702ce321c1f2826f1b5610e447648f58cd619bc50148318cde0d9c3368b430c7e1ac435b86451fca188467281d903aa07a426c83cf049220c447a810b12ed3396337866b05aa08b406f863f0c8a3bec69a8ce5190e017c7c88f2b066e0f2c00d82c709b13bee337866b1fae11b479585b30be62812676c66b0cd219bc6764d4381be19ac334866f09f233b66f389451dde3522438c66f10e227fa499c10d126521c64388ced0222234c0f78952926719a449981ef1df533b6438866f021a27fa418c8311a860c446764ec187222c72672c16705f22322451c6690cde232485588de90630c3c1868ce4904b3c9c4188ec1104a228c7a2849309b607bc0b881f3128a056435886b7190e3b640198f3b1e2e3b1465980c721161b9c77e8f031e56188c196836e9e8b19a43368a4f0cda3bc4336866f13f93cee7608f271062228c0b884db07e2376c26485511bd9228e26d89450c7e19141c448319e4e07bc79d8870904b136c33486451dae20c441288a29e7f0f2c26a4f3b89d23bea799c0cf019a3602794d0d70b4d3c9e0b4866911be19b433784e916853c7e7d1857e9e3b07e478dc29f0475109e21383b89d8b0fbc1f88ec50856368a78bc3d51b553c0e6d58ed907e236ec0708471186e107c6e64df38ac237ca77dc6690cde3bea454c5d311513bee59a86690cda2fcc08889c0988f251476b863f0c8a311c0614eef8d621adc3108fe51dae18fc3228eeb018611642674ee9817e1ac435b844d1dd5251631f864503b20754269493f8cd619a449f810d128a16c449e4edb829e009c1224ed98c7e19141e584cf089a0fc276bc63f0c8a018403284d49d9f1ac435b84670c4211641f845f58bea169a760c6691d8221c42748a589d83136c76084e91d9d2246760866b0cd219bc76b81111a92280c44885b314093b5e33589570b6e16cc4ae889112b13b3e26d8ec10cd219bc505810d0222237c765c1ef12bd2d2e0868944912318fc32183cf0b4a1914267845b09aa078c35886b70bea22447e0493f8cd219bc49f810d169522ee33586430c7e19a432288bb1bfe0f3c5d384d5099e16942d580750296116c15c80c29d8f17d43114ec581b2034c1f84ec18cd6190c31f86b10cd219b435b8645109a291c52785b70b66293452483cf09aa169426781e308b617d4061889188de18ac06e83f090e319b452148318cda19bc4488831022221c2754c67f06ae0d346ee4d1b9a36413c3114e9b857a301a3ffc66d0ffd3a6615b8f790486082478340f581ea00b2590c34b164133ae67590ac9d170b9c7834e838bda08947044b8b8a5e0ec4251433788b62e2a0efc1df066d380602b805900ba3802164c0cd0c160b226d6cdad00d13a0633b85391e390bee33e82fb0d89026e35d82948087010c04d4e7386ae0b8c1994e6188fa3b5a72fc45b1ba539562f585908847108c0258cf69ca314c42544e4d847e3fbc81b4bb7818e01b2360c53b1d723ce45db86c09c8b14bc2554e3d8cca14ac37c4e059d2a39cc2ca8e8a9bff37ac5358a770b6229c2480ca6b1202282a6f5cdeb14d216d45324deb8b6616dc5374479808e11e26e9c2bb0bf9372e01381329b5b424c1604da1854e1d026c4c37708860efa0fdc1fb04d60c02164c29d059135ee0238231045617b42c44d7583c63b62158c2070562090a6b8c0f11f62053a6b2cc3b008e02cc7c8415181f205426acc0451e050e0e228838304c9086e2ca821b077d003e00780150edd35361be84189a8b17a41494d3381e2054a68dc2b9049133be29c8cee9a2b10f42304d11956a00b408b83029a0f11d426f9099092d341609484ff094d34066e586c490eb21d47064cff86aa1f6c7c24cfd8c9e3c1a5fbc35517ed33ce5f5830d1945338e2978438993b11040e88c9c999307441ad8c80997b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393407c8e1506aa343470c80fd01f6009c6498c911db2164c2cf8e230dbe143e0e48bed0052143c76fc4431db7102c7124ed98c0238ba76bce2503260cbc36f4ed1a1823892760c4c906bd3a467178e4d01f238540e48d0d1c32016c03d80fd01f62fb4010820919263244035843b01863a447158ec1087e10f47118e250992167c1c14ec19c5e03e470a81c900f62fb46868e1900b639340358021041210ec6de4e91888235aa726c0210412031414280c3089e389a36fce1b0682099a131cf4b04c61b7a6e7c32504cd051e10487c1028e38ac256854c9b7b35ac0614bed97da0a6c686c02704852fb670c829f1c3a0a9c6ea47eb9c361fac70f48f5855e40b2396c7311f6e41ac37383bf000e01ba36ac1cd035512ce8408e20850b033c1ef420987be082470c81d503a6075c7098e151c3e0c5425986d5050a3bd40028cec841b08341334711819a0f7a36ac1d503a6384c36a8e148413039c6fc84b304111c0677a86ed21410d1e07381611bf1082638081d71c3e074c70a8209040e386c1a3832f03d62332380c0bd048512ce0ea84b182c2384a1f3c4b707850f7e0738df8872f0f54710435f88b2099219cc0df1c3905ce71780bf006a39643738efd0556115422d8e251c563f9c61b84af096e164c0b94321857217fa10dc2b908b217ea105c30f1c25039e716820b1c460ce471480e706be387c34881551c2612cc1878a1f1e8e284a105ce2f01ce11641058bec81cf38bc70c8e2d0436387419c8e29072e388c0738e1b06421df41ec83dd1c2e23d41488e2704d6343430585910bca27ca190c1fd053e38b40ac81711c260c4411c872d0e020c821cbce2d067238a414f8dcf0b2a389c1f18e21072e05c470984b3062239321cbce2d067238a46e78e2707c638841b98595053e036c7c8877d005e385c47a81f9072d0ce6716817b07ce1df471383df1c2e0ce4711421b9c5a12c41f38e2707be086c71144b19c3238a4716864106ce387c1868691143d0d7e1af8e2c872b0d9c70e435f872a036c7c8817b1c521a7470982b700be0d7c3488e230966373c7138b5d07c6414c61d824911ea416434a8c1a86730ce46e78dbc872b0adc7e5435f80be036c0eb82b701860b0e22c8e2e84bf0f6c713424b86ea0e52073c45901b6017c7d782b51c3e030c12582a7038a07640e98e131c560c5407384b10e22098c3a48f991d22385c1008ec11c3a08fc1af8593064a17fc12f860304d20b0a760c1eb030512c625883df1c5136b615c8e2e90770a741358dac8f1712b425b878a81a3073c0e58e131c2a20ec0688df89d7f3bf42e185091c463ace2c983c29d4713247154181867a07940c04da983563862009c013002a050c7d5823a80231dd43bb8ef51f32050c008823a84ab017c12a4d9b877e37bc8504547889e151a068c05d1c3a034401a806d0dce3bf46d48e19053e38bc22d84551c5638946cd8c37039e072c2568e131aba38526d4ce1d01a200d403686e71dfa36a42c98e2f08b611547158e25186e12dc25781739c2638a40b98eda9b533f9c71284551c5d1e2e0ab8e12841707fc70b878b040e38b410583d90b1a23d468690d703fe007470b878b03d63e42686ce1b1c2e3874148826b13d91e2e10582071c36084c06e8e1d052209ac1ec8e2d0b1a23d44f6433986e610fc717821b0afa3874068860b1b52165470c82b906720ef475184551c4a34343c583949d47036c02f824b0186384c0ec9084867315f402083730ee21bfc1ca8e2520d61bc43bb87091cb237e4717821b08aa387430583390b713966067806c867338bc2ca8e190572018c83586f11fea10fc02e80d116a60ce46fc80db018607140eb8ff90542387a6d4cda9077d086e6e78e2907ca38841b9817b087e060c70b88f50082086c75f8e189b9f373c1dd84db08ba0fa26e7c0db00be012472c83771c4a38bc6e784551d46165470c82b90186076472a4ea3887e0f0c259869d1c25396671780db087e373c1df83bd0b2a12cc2578e191c2638ac15c81d508b63f026e7c0db00be1ddc7cc8dcf08b639562a88e2a9bab0d9c70f4dcf8aa238ac0ec80c305360ad415c8e1b1c3207f42ca823a9b7b38a41f28e208673164c03f8e2500fa386c71782b5067136a683d85b88a1f01f428747fd85663faa12bcbf114ed00367138593053e0034838843f0882388c12b8e2a801b000400687fc84a30944709425783b2115c12b41518146073470984c902a205640b88da5a14237e26ccce1302c636a26b4c0510269130626084c71ec9355e335866f03fe08c2213c1bd084d350e0638dce884f012c09d404f809e19ac33684269a2b014c09d442786fa109a686c40f1a2908d6335866d003a08d2676c6ed00dd339646488d1022222f2658c6690cda13742718a4e9827137c5294bf39aae16546de406783be019a5d3cc131cb12d361ea858896970e9c4194b45874e39525a1c5251699157622f855c963b0e4476f49b588ea137c24b493f875627220fdc0d103f524f664b880e8333198c0cc49338bde3b42494c64f0cb21692490c6cd19f1241e327904091eb385c2be8e2091db17ac65848bb89fa3432419c5eb0b111f462ea866708fa0fe441987d10b89224608c814909ea05f2438c52f07623acc5dd48318baa14b437c477f852e0a6486d877e900342cc5e946078a4e148c4da44d99f6a) (ReplayFast.packedGroup 6 0x11547128fe70eee1d2416482cb1c3609a479140039c3a000c71640a7806a3962051c1f9006a396410c87070ddd000e0738df90412000c2c981011c32018c0518d9f1c2e029c7118e2f004203f2053c2ab014d040600182090b2a38bc71182af02b503e601a8778800703e41b380e71bf2018c70c80610006384c70f82a70da903e607c8e2e81fb05cc71340f984120abc06182090042389c0738df908aa389422c8e231fce41ac3788ff500fe116c715843b050a03e470c806d01ce37e401a885f1c2d03e66cb8dd4809301247c840d19d46384a02ec2bd1c5e1154712845b1c560ddc03f805d050a10ec000820903fe081c70b8e1b053a03447fc8ff50f160ef2068c0c104120342053c2c301be08247df40a588ae324c64880a504ca130412340a580560512051c20921a501be388800104121bac8508159029e058a006c45d0e22003202cce13039a3662009ce1b03363852008c2511bf1000e3888e1d050a389c104806f0316388c05380a51c2612c400184b71c56094c0318e190b2a0c44396823e800712c470987111c3a0a14713820900de062c71180a7014602940018e2b04a6018c70c8595002600441df40038962384c3888e1d050a389c104806f0316388c053800300b20f9c03185951c31000e3ba906b1dea1bc40018fe280df1c440c48e1c8007000c0374059841203141428e270e22387447a8e2e8043038c47a40018002388c02c8e150042111c2218e2b03223892010c0011c4603f470c80211c5e03e471583371c3a039c6fc8c5f01ff165471640fd9b5a343207dc161214103e601380fd1c32050c07e8e19004e387c07d80f90e22387415581470b26091207cce1f0002388c07280f91c2603ec0e784b717da405c07f8e2e81fb38bc07e8e1d01f2384c0e780011c4612dc5f680e5055e393407f9017062a375207fc02900fe3b4207ec3df0e2203e47098bed039e06aa007cc49001e0f1202cc05901f901ae21f8d6a80b338bc0358e1901f2384c0e38bed04120abc726805904aa06ac6fc40599c5e03e470981c700f60004711805917da10ec22a845b0e0a3894715906b06ee12dc1de40fd81f2384c0358e190622387407e80011c46008410480ff020238720c0ce2b08b6420a07ec7111c5e01ac70c80f91c260004711820905760ad470f8e1b062a03f4223902b1c55051e0008e2301f2384c07280210412031414280c31c4e11342248e2b0eda3892035c06b004e05165558e2e80d7009c0358143856e090a080c0f91c26071c03d8bed1fb20f7a07ec0f91c2601ec0e38bed00b2098a035ce1f02fe000471180f90042082407e82b900d603fe21d843f1b7901ae07c800102fe03f415c8e4d1c26071c03d8e2300b22fb4072806b1dea03ec3e08e2b08b6051a07ecb371252169432b8102800303f407c8e13020200042d18e2e800303e470980e50052064c13284ad01fe389c1ed83dd1bf2058c00080a9014e050c7d38144800300a40c980ff1c4e0f746fc83d51c4200dc1ed80f902c609942568e1301ca000471581cf02863bd4676400181fe389c0c980fd01f2384c0108209000238743e980e31c3e435c18a8e18800303fc71383dd1bf203e470980210e2200040e68e1f1ad6063207fc0290326099424580f91c262fb40108c931922072c71584bd098e039c6fc8163041602a40e681c71c3e38546c880ff1c3a19740c0855f1c3637e4714828508ba323c71683f32142182c1c786ef0de21d24384870d058a11842f1826d04d6154c37087430d22160c2df420b8052064c13281cb1c5612f407c80e71bf2058c14284ad1c260394380814283970a1407c8e13039e11041ef80018052064c13284ad01f2384c5f680e50396050c0008d60839703e4258419381fa03e4709802701820914080c3111c3103f616180f902023bd437680e71bf203f470e819302c60f5c5a98e2083271c44850414587b60f540b184b2800b24240028238820303e47098029192632440c981cf038e38ac70a80e701fe04046fc81cb01f2384c07284ad097a058c0a241cb84ca167c717419381f2384c0728347028103f607e8189855e38ba07ec02104121d12000cef50002307a07dc20b01f32fb4072802901f2385403d8189039638bc15782bb056a0ae470e8e1f1c363864388832f00b603ec07e8e231d8238ac8608e250326111436d40fd831238bc15c8e190576387c15a8e1b0c3e062471782b91c32016c07c8e15055e387438881cb018201ec5f68029203e3b7c7fc40fb831238bc15c8e19056a386c1578e1d0e220aec70f80c101f2385407e80fb192632442c9859f0a1e388a0e5c189016603e470a802103960724195ce2b1c3e06363e28e2e831338bc0c486df1c3e03f407d80291926324456985930b3e388c76d80210412062406180c51a1a38645f6844301ce1b3c6fc418983120b0c71141899a1a38641ca8dcf1c3607f421d805b01f2385403d8bed01ca323c717845b08aa38ac71281cb0a1a0ddc0358ff90e0a1dbc38c8ff50312165c2cc8193031a30dc20083ff06560cc425a85c119350e5636f8e1f01ce37e406683949b9f03e470a8dcf039638ac22d8e2e9b9f10ec6868e1900b603e470a807b17da01ac38c8e2f01ca009c22d84551c5638946e781928dbf03e470a80fb01ca009c1aa8e2f1d221c6436f845b08aa3b5c71546df9c5e)) (q (ReplayFast.packedGroup 6 0x27540b343c58bd21ffa1e0c0850bde438a1cbc357222d0e5636682d90bca32821bbc53d06ae402a10cc66b1e0107662f482d504322bda07ec1d901f90d1e09383ad094d06362ed818c867319946e143318736128a197c6c70d250cb629490ce86570f3c3458483099d0c562f78fbc85970d4c2ee86e08007113c00142c98ba222ba162c11109350b0e10a8d22857716043a78250856b01e402b80c711390aae1a980870a5a3b0c1404285874e2082136c6a10c19098e29784a284bf2c2481942558ad6189a129c4d501e21fa2128c2e106920bf2122c2e30fc908fe2a891008477199c29184eb021a08ec3338523021a1fca11dc63b1b8508e626e8068843308b411885e920d9082e1a9834d154d08263328834840f0074013813483bf035404e41d1881610c20e7cba3186d031612780c4839b171c3ad8332839716242b68c2e8393322411280a8838f03cc0ce41ab81aa068e025809881cf1aec0738cf50609063e27c818e8337146c29d8c510a25064e013801b045d0646644858c831b117c30641898ba621fa0a3c12b028d060636685e905aa18aa0b9cab5060905ae2c686590609059e1c88ffc82cb0ecc7f941638ad639a20b0c6350a56370a0adc48907a213520abc52d0bb61b820a8c3cf1fa5051e1118ce8828b114c6c141438a722f0a0a0c6b306dd04060808e4902ce380a080c15d02c237f207fc53d182103f677c854c81233e4c2b2809081f717642d885610c1a3e0c2bf40e787460edc25089a081a30d4c2f188b8818b174473140ab874a3912054c5ed0b1d02963668cc280df192c3268cba80d7093c171835706960cca034c475072214a424a405d83be3b8a00ac21d1159004e1118131060900462f78084801f036404b400d8cca21aa005c5ef12850016589816502d637ea001c2bb1b1d0006000800301be387414e8e1b1c5e0a7c70c80ab001e384c0028e2300161b9c75f84ad096e0602005c00301ce37e40078e13018a03ea002c001053a386c717829f0b863862000c00f1c26000c06280e71bf200040548d6b1b52001471184411c5638bc2d180a4800b01ac0014001801e384c0738df902c2000c008800f1c26071c70a8005001638640068e1d018a039c6fc80010026386c41d8f791c2d004e0f8819a802300140058e190022000c06280e71bf2015c00a8fa480230004104807d00f6386c70a833d0345002e0738df9001e384c0b0800500161b9c7db8fad001e384c001800103e230e439480128017000c06280e71b4900160018339000603140738df900ae003c7098e1f039a002c7fc901f0e821b9c0088e19062a0012008c0e71bf2004400ac0351c2e07fc00180b3048500460078e131c3e07340738df900ae000c0628fdf0017387c0078e13000602bc0738df9000201f403f800b1c3638940088e17040231b471080150dce3eb40b08806802b000c0738df900b235aa008ce1f01ce37e40078e1302c2039c6fc800b001e384c0e68003018a0c3c0a08fa700d1003e00180df0022003c71184c91c5612fc71480150aa2389a00ac0e10005003e70e800f1c320a7c00884ad00ba1b9c77e8fb701fe08ec00a83c080bb039c6fc8003018a00041048773029d003e0008209029e004400180b3192632440078e23098a13347e4400f82b2000c06280b301ce37e400786e700d230ec70b400f9dfa0044256800f1c56000c059805d0b26092202ec4471dfa0f0a007c011095a000c0598c931922130c2658f651ad6091421f8eb2801b037c001c003001e388c032800d1c2607340e7832a801b0034008c0010412055a006c00d1c3e000c0078e2300ca004470981cf031a38aa008c0111c4e003c71184bf09923954714400d8006003c71181cd03a20342001c0fd1c3600340078e2300ca000c02e8e19053e039c6fc871100ae08240378ff900fe389422880c3056a38ba07ec00d0006017470c829f01ce37e4388805700fa3fe4037c0e71bf2000c0088e270dd60164710800f1c460f5c0374059806e3962008c00d001e388c032800300ba386414f80e71bf21c4402b8209089638bc06182b51c3601f40088ff90dd60402008ce2f001e388c032844b0412030c15d8e1f056a386c02e8e1903a2072407e8e2b1c2a1b643998150801b050c715800300ba386414f871101ce37e4008800d00b2387c0078e2300ca06320a1c00300ba386414f871101ce37e4008800d00b2387c0078e2300ca082422084451c4e38bc71282bb1f9d00360078e23001a38ac220825e801b003c71184bd04be039c6fc80a9001e388c001805d1c3210f4712800d0705004600082090022053a080cb53072d00460078e2300ca039c6fc800300ba38643888001041205640ab84c91c5611042228e271c5e38947e790a1065a0ad43f5400f8002082408080a90022003c25681568203017470c80ff00060a7c0738df90e221b3a007c01100c2003c22181011c49003e001805d1c320a7c38880ff001d04060808e2704123f3c001805d1c32039c6fc8e2f1c5a0ad42ca8e1b05461cc47db906b0dce0f0400389088023000c02e8e1901ce0042080c00300ba386414f80e71bf21c4421f80ff0d9d03f602e830d1c3101766d6805d1c4e018c10480c3089e38ba02ec0630006082406180fd0586388c02e824481fb38b407e83cd1c4503f62c980e71bf2000c30587111c5e) (q (ReplayFast.packedGroup 6 0x61429086f50eae40ba45dc04d046122e61e28084915f1ccc3b148ad83e6030a455c7b70e2a247244ec48310c9121e254888f090e1214111821d0059226e28d8e80900b0154402487b8bde0182103c20706091cce0ce81c7032633a2004c0090e651d3e004874e88830024220455d801215722e3c0090b8d000e0048002832300240c84173801205ca0e4c0090391051600481448ae300242b84865801222aa073c00901cd21860048c6c80430024010485b8012322242cc0091dd121460048c14909b00245ce484b8012310a424c0091a210cde0048336908b0024596483f80122b0241cc00915f520be0048aca8faf00243eb482b80122ad240dc00913b91f1600489a08daf002436b47bf8012333a3a2c0091cd91b9600488ec8dab00247c5463580123eba075c00901d50b3e00482ce8c2b00245ae45e980121f122bdc0091e5515e60048eea89af002426b457780123b4a29cc0091da9030e00480c2805b0024016449f80123ac224ec0091d69123623a84df123d0cb634284c2852f15e42bb857b098506a6294839107fe18cc31a87bf1ff9040619690ac817314e469581a9213902be33c901080cb17bc04a829680c31b8c2ec8e9b0c1d017e0828ce6804b0e7c1314019801204ac55d400980120064365831310a10026004801980322114432402388ea0ce200cc8650032018400c8745109a13a43a281ef105e019402f83f108ba040200cc025017202bc26d861503de123427c882f109a214441584750cee0064011848185b6018e11285ed158d008e3308025057a019402f82d5218a179441c884b158e178c10982aa803307bc4158661004a0064011885900c6218416a8839045e0d4c2f08307020a370a031c5b70d261b943f781050daa339c4244025804a20fa030c06100be302c44e8c16804b0094432884508ba07bc246882b13662134274810107c213e4428867708ea1204330806500c61ebc3d887f1123e1a4c32c82e5120e212442d8c970b66173c2c4885882030194030805f07de05f41c7810510f5009602f806507e2219401284f91089009641f88af00c2017c42880251036141424e83ab074a127c4258307020217a422f8860804b219433b88af071e136c0f784ff1366213444d872b0f221fdc3d78693004a0e9c425892110c214f46134025804a006442c88ad077122be032805f07d920fe41f8865063e185440d48ad8b6e218436687aa908b211418e881a8b3f196c2cf489d89ea35b2447c88f06091b4e0978c710cb639422f4c6cd0da60064011889d0bd208ba44ec0190046227411548a98bce029244ec6d30032008c5ab8e8c9137226c73a48979f6e1b9c484488f8cb612a2435c0950bde0a6230ac06500c2305c30a905287ff177c1ff45798af236fa246c4ff0252123242ec5df0ac2303a42ac12f15b639422f4c5e9198520ee187830d1cad03d607a8e70906b1744306481f8a42325a403c5610b6215fa3f5c05316f11f864b68a8506a626023ecc97306a22a2a3e9c34b069a25d23e0c6750cf2286215fc6590c9e195432d85ab057e24a23bcc4ff0e8b04a42468d0f0cb61de43a2420d856608323c5ca8f06a6262a3a2c3471a220e6c3a2477985ce343a3bbc5eb076214bc7984775875613f479a86b30d6a3422207c40f0c191dce325864d09fa32ea0c3c411030d1dbe35b86b10c411db63058e848ebf14b41da407d8cc61994600407980fa01e403f8e3a8e673ac42544731987e30f47cf8c2a8b0f410c2c381ff008e017c39987310f0e0c0c49483c915691d6e3c383028e9f157425347459d6234123a0c4e914991cce02382310ad635ea2c3c73110be1e1c0ff82b11aca410c1ec8929008e0c0c11582310b0e0e9c14a81ef11011cc615c8c3a8e5b40cc68a858e8b8b0d341a48988882b01b426580330001103e20a840f0b891ca633687e08e33257c2d9895881eb0c4472d404580be011407a471186922592386c8970a5614a44d84707835238f2382c7050e0e245c26f890e8e0f13842768b888e0b24345b884e716f91c0650f84e914211bb632786590b4d10d621a8e4b085d1bae3758bdd0bc62b7a375c5e10bbe2ada36fcab115be175c61e46db9716195c5dd46d989fe02aa36ac6630bb2325a367c66311510cd63ac879f066a18ec75e46c788ee1b92309c45f0c251a862748e5c8c4f157c3f2461f8ba2175458d413b8052007c09d45c7965e21722e1ceb91b251706332866713f916fe51485d31459167e32784d48b330f841ea8e06841b193c32386550cb608322cbd0b106920d444d345838636281a25cc67708fa14e434987d90971157608c812700590cb62ef832c80070384001418f8d16063a2a3c1e50a8d154e2e885c68aa3175c590454d8a3e39821a3c4ff068d0a1e143881e8437168c10d45158a5e1452287c52f117505be0b78d588a1b0b546a244cd82de35c2265c031176d13262788ce0898f17a457b41ab837a06aa262c05f1761130e3328f0c8983174c49b44bf8a3a2f1225ec5df10a912ce2e889aa8837149c20d44b18cfa223a250c6670ebd126e0668bae892b174c47f44618d9a3f9204dc22d0462080404d445381aa368a228ceed0339111606a8fec888301447ad443d88ce17942f983cd1851100615b824887ff14941c884e919d5048e298812309fe33521f3c5250ab90f7e2b082390b62) (ReplayFast.packedGroup 6 0x19c33081db075231743e38ea90b7f19e4330831d0b7e23323e3c36318c116fe5bc8c9b06aa16fa1d4c66f1e0e0c1c15f8f8707920ea4415462b8d9a179c23487ab159a14bc1d2811305b217cc2058439003e025a1fbc3530cc21bec3958241941e090425e8a168483084c1838a0f142e041458e41db943627841a989e10bae198437c880f133a2252068c353069a29ea04fc9dd0482000c315407982220d443708b911e5a41ca033c59300ce11941c5843d135a38d40ed838f075e027c12f822b20ca07dc03c80d107ee1f1c521831b12f9290e296831b161d1f1e2958529063625ea1fbc3f716c614b44c743f78a5614a44c640d18b9215d430180d082a31a2c0a840d18b721f1c4de86610636281c4a4883d13f627f404380d100020fdc083810f0da126f64a589f7142233d4507406780ce265418d90c6932b149c4a5406780ce238e54287a38f4626f245fcb2d13d91e8e2eb904680cf019c2e4c9e10636277a25fc94706a2277a040c08114350b1623483a51486044a033c691058a2b5c39c82c500ce12fc27f841d83321ce411686610f460c6c503894913f6021c37d8e330e4e15f420e858387f2280225fc8e30b060c6c50189fb097e2802162c067143609be3488081982a198439c86e10f261d0c1168081142213fc0cc894b13ee285c5078215010e38ca0ccd03517f502060408fff132a17e44c6408193ee285c50783910589019e03385c915ad019e50d86cd0f560b6423487390d1e198437a87150332172403384db0e0a0f3c55840678b92019c45f897680cf1ce450d86610dea1c540cc8a110dc21e4c033838f058a27da033c7390d9a2b3450d86610bce1bd438a81990b9228442f987ab05b22d4c15e84690d1e0204033843104de0fcc1f683cf0a09066685e811307ea066239cc34f06a625222e4c6cd0bce2b342f987ab05b207ac5a94281869e0d4c4bb406787ea019c0ccc1990b92093c5ad40818cc21aa439c8647057e0f3c1e4820903a20204140857d142d344633b86791705343e4f7835312b1260e1b58844852b0a54149496f92de260a48ac221093d1ca62f78728920b245418d8904922b2bf418f8914913b19b444e4b678a5a14845b34d0d982a2b5e18d8ad69a13269c1814c15a15227da5efd059071e305418347d98fb22f7c1a9898699eb021c088800099db286c2eb89e0841336fc104847502222bca492c0bd06c62492675c85f1d8e090a541ca8314f60cd44b04ce186a60d3c4bc4ccf945a256c19a8a5e99870d341a589469943281c4ef8e6f13f1326e0f987d6992f0c7446b43d18cde0afc1e8882a989f179460f4c41874220ca5e2cbc51fa5187e30f8a06954b2a942da8be1989e29ca552caa5188217545f04bdf85de0d3c3ec483186a220c2583c52511f92a1e291860493072a1c1a58353160e02144c14aa58ba2176c5ef496f869e0d241a88aa5010a25ba59cc35304112c5e58b8bfd1671324e58d8a0707f22cf2521cf0907d113b652485b51499139e2768a4309ce2342276c4df09da234a4b9ca4d14ae25cc4ae4c91940a16d45044b9d8e8216d45ce416b8b1a05ac647c56d0ade269a2e3c5ed0b8d322605e80b105b531c646c85b511b931b663685b50a462922636c523149931a662f85b50ba229b262fceaf13e5314605980c108e12b96572858c989303842384c1794460d2c4f3444180360edc2208c169887269c2544441966219ac2c486570ca2192c2204c37823a3942269c4f1186e134a61dc6d510b616221afc35f0c4130e627484ef11a1307e1d584ff183d30de0f28388985313e479f4c2783d22d4a355c6ab07fa33e223cc2850c96194432b8469168a0e2c2f2866b0d9a06043108b5508f21164862429591320a5260fcb310b12195c2b7874e982f16442c583b710b5305608282089823422431049b9937210c2607cc030302000c8514c0b96620ec43bb85890ade1572603c89100592fee04f804307e52fb62ea83f918d12f162c383ee97230d44088833892e714f44b949d793ae14f45c84bb189d2291a5d1c5b3173b13a452449a1973a2682117c02b003e08ba49ec68f0cc216cc5d88719174624f4515427984f2296a5e1c6610b662ec451589ef14ba19cc1a5855a976f11b42d98a05063e23625d8c5b30bc227ba5d1d03f17212e762d9852514752e462d98a5496432c841a7834913c52de686a8b5d83d615ea5a9c6cd0af63b1c0614b2d8ba627c2590c9f90696277a589c4ef09c6234a57dc6610df2203c0db902914a12bde336865d0d5e1292572c58707d911be233846f01852b6e5fd880e959719847ac43a987520742560c4e909c6290a55dc26f07d92ad635b86b10c552ac61f884291f21269e09889a6873f0ecc25284a3073e15721d9c52f090a127c2ae83b309552aae29688ce91770a4c45d82948b7f16fc2ad8a26950b40c450349dd8d761ad43114441888212a24eac05507d926c62f983cd0b5126ae2e98a72934f047c01646058a7a198430249a18a4a148c5e049818bb62d0a4b9c1111a3e2e443c7460595ca181437c496d8a7a240a302c6051271135e26b8f0692cb174453349438912219249bc0f3026924a63eb8850866b0d341ab8b3f0a76061419a880e84a3198457486e104123cb42be82509243075c7bd81f4920f0d4c58148ff8ba6301a47ac24f0981156e29d855a91db)))) (q (q (ReplayFast.packedGroup 6 0x10c61c18aba885313c466c441d87562b0a198c4ff094a13fc198855c873311a40c04195a07231840ca8c4501850c2e111812519d10b4617284d719cd011660780448517191c15f422b8b6608aa13ec469168a0e9c14287ab051615b40e8422b91b20c7450c411389d20c2a040c6751a2101160408113008a06b62f2853118320eac2208657186e216a022c11301021794022827111ce20fc1108c3b005220ba022c1ad01020214022822a81ff14ec07f42718cb20b9c17482418daa2082115cbbf05a106b608980810a660a14328855082270204089804503de1f1c5db417991ae0c7450b41138226020402280850d9a05e40d689a1048106b62f384690f562eac5aa8621017e11546a3803c82f301145db411383de0206348808102f20eac5618c190ade196432b85e51662342411583471a1902060bc8045010212fc3bc8d0f05f216cc64b4081808a05e436681130b76019c33986610df2203c0d6808105ca339c2858131203a329c19f4081810209c427f8ad6835b198402281790d9a044c03385bb0d521cfc1cc84f104e21de40d6831d119a236c03588c6835b286c0d68189142d09c62dd8081063610744ef40818b7602044f041138bce11a4608811284df13a4525417984de05e4366869f008a09f410c82710a690fde2748b2484e31b341ca85e508d21eac23c8b4508c21884218892504e10be64a5835313c109be13782f9008a0fdc2148435063613ce5828948886b0a044f043f79a1e16cc4f6835312ad09be17c817904de0fdc21487a315110fde17c88a10cc21bd438a86f9101e01140bc826f072a02742f286cd1a3610a41fb831b15ae27ec4a48a0513be281c0db80871b7227fc18684f91c710fde50d89e1143213cc4de865905da1cb2137c8a1008a19842dd86f90dc21bd440787430e2a16ec137831b07ee16cc5018a6705ca13ca1fbca0514ca28ec5248a6d0a16084c2fc426f8b76228450d89e11422252c1fb826e85f305e436680450bce11a43d58b550c420b6405f845b08aa116421a84310a3218ac25f88e305f112fe39c84be8c57142c17288ae85f3118433086f915f622dc1aa8f2f2222414c0fa41798d2205e213ecba3176105e6022817904fa0be4214c3950bca2b1c1148221187600a44248f910852141e29a80a488531944283882108120f8435542f991420b4633082d10dda286450d8a0d1bca278213ec04502f222842dd82f90a762b2c3158bc304f90be652e85b314b5090617c82408733275c565862b127a09f66618a2882f3011436685e708d21eac3108b5505b2116422a84350a3209f4218817907e20fa4214839910561d6a218cb45074e0a2c21841799df205ec0bc8307100a0fb2315c3a906ae186e4a6835313c509f623c827c83e314c4776861a808b01140f8862b0f8f04bc42a875986061d5e1d6839b10551bb6376834b069229e2376ca8f069e2bb2315c5f50089186e34583cf09e2120c12988768beb07bc68645518bca2fe218bc5250a462d8a0f8c317177e07c20a5c14b031d10f632d82e90fd104ae7838307025620aa00cc019060909460f281e109a107c602281f104a2179421e8c2684a30114042825103de0be61d48c17063a0be21d4c9e106962832128c045062e094404281ef048316ec33086fb0e56090418e88d105f3231c4668e6f11b5090650d82411421094618b8045010a16ec34882d1143628345088a0f13ee285c12882f909790d8e415801906050c5e02286cd159a1eac2f981e90af509f613e82d1863632844fe427d9436278450681ad04fa0d2c43f8a168557148c293898e80cf1494293894e808b019c02282ab0ef218ac4ca831d155622f2155c9b3008b01141c589ad073a0ebc03385e51c6a088423286cd19d6054411083950d1e1a444248f910d9a14142838535043109f613e8a990ba62a6a13ec5d70bc22e5a0d6ca0d1436093c4f041939e0e0c0c0c98d68808b019c0d6894b008a18ac13e85bb129a330c1ab86790cc23772022c067035a252c36680450f560d8c2dd894d198617d2022c067035a186c0228cc3129901160d6894b0cc2011437a875712b6251c035894c835b019c1d481ad06a60d344f1827d85ca1bb40edc763124a1cca0d6c1db00ce0ea431585bb0ef21b341b7855103ae19840fa86fb01661c7c1b282e519ce1d8c08281ac83b7019c1d4862b03b61bb415e877904260b442dd86610de60c5c13e89e311da23aa13ec661055609f43ac824f14791d6618e89188ddb19bc783830705ce0afc1e489a68753019c1d48353069a278c1b1861b85ca0b4478345bf817a09843e343638d9a142c673836f032601447bc836306c204d44d888ac85a30b4442f8c5d13621f1c2bd43a983b601141d4420785ce081a022c5bb0d9a2b342f987ab05b2019c2e784691fca030c0228c5d0f8e186c1ab85be8c3722dc2df8759199e01ac45f43a983b60ea42fac6790cc21be440786cd194e0dba2a8c6cd06de3c1c28581d70c9e196474c85f506c90ea61d481db00ce198415e80450426154451e82ab13e11546330804510be26c42bd831d05a231743e38213057a1bcc18b861b118e1544466461b808a217c4d88b5c808b0b44337868f1e0e0c1c32d86550c9e196417382bf1f920f3c1e486ed1056011430d8053024a14141f943a98d9a11a42f38fe5159a17cc3d582d90186) (ReplayFast.packedGroup 6 0x13bc4874017808a02ec00b807900c61cb203cc0bb002e3a0c2fa8078802f005c05c8079010a2c8205cc017008a02e40878353050207bc21880450172005c0878353050207bc2da8a19063a31c205cc0bb02c60a5c00b80b903de3c1c0b583030ec624940e340b9802e02e404283a9063a231c1a588cc82433c442df81c7060502e600b80bb0242081c27982f9063a02e20b5ccc30c3502e627386a711a6234446a80b9117904860b1838b0ad60eac5f7816b0d76088424f8009134e0f24179838c821f27cc2da89ee820f1db474b40bb808a02ec50e8441017701143478dff021e041c0f78017008a01e43bc80bb149a0d345178b6b14c1041e022868f020e043c00b81ef0cde16dc4ab834d06a628a44f6869f05ca0c2c3bc8303148e0b440828117070a219469c8a52821f01141e88430802f090c15f80170b6a04840878a1884870afc1218123183e0cac03c42f38ad62f242038ae508aa16a215fc243002e16d415f81210cc2286446584ef07162d0c5074243802e16dc50b812182420114347810704861de417943d18b6e325a121c24305e6043e0f7810e85e7005c2db8121192d090e09080451bd50486090824300f2048c56b424382420bcc5f786bb127e0eac82c8c31071615ac00b85b5057e058c24e8221093e00244d383c9071a0fd403386790cc20f42103c221040d0486179838b002e19840908ac102a221e415c824303fe41641c784e9149628cc26b8a448243005c2da82bf05e60e2c5df81210cc20c6c5a189fa82430bcc0b18297002e16d415f84ed0242043a279c1510e3621e2276c6610df61cac18e88d10606041435088d485e7005c2da8c85008a0c7463882f3183e0cae27f81290d763352179c017008a16d415f831d18e219846368b9d0df61cdc2a883e714750afe2e88a6d07161e8a00bc045002e2872083c31b1a91005e00b81ef05e5005e1798079020e0afc3bc8016857f01146f5810785e60afc0878106857f0bcc3bc8078820f0bcc03c832b057e011414085270cf22e742768a6f0aca018c0838a5709e615461d38833168a15bc2b68229109113ce27c804513e60a0451f8199010e17dc72141078cc2041a24ec12f0da639441148914820f11d408386e0891b07946a34431943a0c7446e438580560e1424e441b8756129c65d856d134d0bce02282f314390cae022832b154a31a41128b4486570e2c741823285e70c7402288dc81df0754077427989e20caa05dc0bb139d043e03c810f02c60a5c13c88790862054213cc079021e058c14b82790716011474182330ad60bcc337866106063c1c08b82210aee1b5461d83c90d5a127432e838d0ce20fd41e8c6fb0e4e18144a98a35083627a214bc66f052d09e6087807902c609e443c815107a210c615c824304423c1a0b1c22902c509e60228bf100f2043c1c58e8304660bcc33086e114ae29341c580451d0608cc3378bdf091a08a414b410f85e601e433080170b6e043c52384e90dc210c41e7828b04f110c62db8a170cf22a1c529410f8b6e259200bc2f300f201143a0810f12ba005c1e7828b0cc21b84526891f08ee298200bc04517e20afc50e86790b26293400b8a56857f0114539410f808a043c5344297857e0f24415410f808a26aa083c48d05ba3b2200bc6610dc21e4c0228475091a26d416e8107021e3b2414b85690ace22cc45885b90e12005a140c95d0b6a256205dc5b712b901e60228079017615441408c91186213ca068c0d112c20d2c4bc428181760114648875b0176281c2e8828100f21544218866117de1aec49f89fb13fe138c5a145518e3a02ee3ad85b5217e1aac03c8bef0d760e2c3ad893f0d220c6c5078a13143602ec50a44d787f21d8203cc0450e5a01e4022868f0c0e01e44a484d70aa201e4179875b06a627ec4ef845f08c224e44ff455180f2011434785510c0f0e2c6a445518eb601e434889fb140e17443308b4289af1c7403cc07908f30d4477b4079808a1cb403c838b0d5501e6022872d0d560bcc3ad85b506361e8c3478661141e252c3808a1108be0c7c3c180791722232c29b847309f2357a21cc4e909de2432218c3ab0f9614bc1c585eb1e4210e4605843085e7011445082f308f20e2c2db8606888316dc50b42f388f216d42918527136d0a062a88281008a0e2c396428180ce110402282330aa2117417985b509ae25bc4568281140e20fc1a9897b17fa25fa26bc5b5008a198437a8eb91e72135c18d8a070fb222b458b47d990e6225226bc5b5008a135c4568b8d17362ff45b444d7942628545078eff14350bce02284410466117433087d909ae2a2c58d898719260bca456c87902a221fe15c8434907f24e4540428186a20d3c49c896884130a044b140798cc21bec3958209022201e41c789b5042641645c147ab8f560c6c50447ab9b5e2bf23d1c5d118a91d6e02284d714111ce61a688ec888301142a8844108c21cb6648872d1b5d11062a885ed008a11046188c1f215632422fcc35113311106022855108820e2c2fc472d8b6a3212220c0450aa2314421a84410bf332442fc85b5217d17e60228973192111062f68b2f0ad611022a8c5510bf21c76022868f1a911aae2a885f98b6e26ba2a8c0450d1e352426bc0451b5d12962718b3288f3148c29389ba88c30f3c597856b0e3a0542220c243169a16a221ac44f0bf9)) (q (ReplayFast.packedGroup 6 0x2a420b1c16b02c6228400b822b020a198433986e104721d0c3c982a51422059c50742a595d2136c330831d06ae402429b8d5f099e0f1c08b88d1119e217446c4243860e1de409887cc847325643bc83fe8457177c2f089e482c705ac3308a2902c6285c4ab88ed14b501a6034897d045601f438686eb082e082c37d872b054a0c1c082891504862e245b7823916f90a963868bb917522eb45d2839108ea3c4a115c97d00d21de421286eb041628c4115866314d508ae20b86fb0e6e08ac121c357134a402a115cb891336245c062c4e5054902061ab8ddc80d319cc0408069060e0414450892102d6005c63288c11a0e2534062416393da178c51c406980d23c1c32d86c6810301a4783877902c609c4040406992fa08ac0bc8243060e041441488a10cc21b843c988b9063a217c508870500d2284a45cc8d1136a234a414c5df0bc22392115cf0704560c1c0988296845725f40bc88b900ce090c115882884872564121834d0f1520a64b9882892fb3c1c32c82e905ce1b542c646dd91be13ac527432f8cee0cba350c6dd0d4125ee36b83f092f313d466c49739626237c2728a5892d3257c520808713e9258646e845f119d22fe5ee8c2b07f230f208bc117024a00b2455c8ab1c191eee78881c91d6d1cce17283450b9a1cca137ca2f144628a445f8a20820313a446840c593da27944f3810113d102be5df86030466258400b80c513de292450c834b015d031606289e113ce27ac4f882e308ee13a43dd40c58cea005c330834b0de6319439280c504dd258600b8a2d14562884513856512c1259e0f7843087ff288c1ff8a2090fb21f45f34965869a258e4ab89510352253a4b0c3f908be022a3c5c31d117916e653785b91499090e3c5834b0485256e54e85e316d9058e0b182968fbf19843ef48e188ee2382123c24720863a2a4acca0d063a2332475ca11141e23ac50c482d905a300242ec39110b920ae2ef85d916d91b1e3ab8d048027004c783821d1055020618381050102005c4d9892112b2274c3638e0e92b3005c0b58c64929b17842f18bca928f0884120493d8a362552490cac114b21374527424190b60902486c90d156e176c57548e590be239248fd0910ba642ba21bc629086d246629389d08f3b198c3ce475989e2120c3ac84a6922b306c68f8c00921b178c2ee8be8885f0fcc1e58470801f30bc025800f012e10bc05a8bb4906b1f6c41a40b7906a02dc78c459d8ac2167247cc00f085d1c9e306845d0e4d23ae2d981a891cf4404604880e91c7198c6f941c79e2207240e348c5874a338a0e4c0bd1ccd059e1c881c902cd1f663ec8aeb0bb22b7a460c8c10bbe1784554438187020a4a460cabd0bc62f0245fc5b7035122e62f085df12ce2a8454883351559079e33181e68f672c443d983408a572304295851d118922de33d826c916713c41cd88b1878e0fba3ecc5dd0bc230fa3e6cf07060e10f427887cc825704ac10e822306c51f4e29d8a448f071f643c1409f8d9a027a105c7d3041626a242ac855173d22be22f886c915b15dc59886bb1629226e06080b505b5223e1a9888b810e2b421cbc8d911ba233446f8397119521d64a1802c90e33dcc46f46dd8ba6174453440e781ce1b72435c95f143e298c19a8a3090c3128c35d858e90bf0c74507400380060dba385cc1d007a1c2c7bf88988edb237c3b68a1e903f25743308a61103e28ba42acc3d13b62ef442a8c348c5724943154859828206ac106829090ab198c39c482b9056342241fc52f086d20e667e8f769063193c0c9482f999e286a414c08118c9206e42f8f7906dd04d6014801f0269201e05980bd03e91fa61418c048fb3037c0fa80bd05b51e0e490836e820f041c750476d827e29623b0ca4107f2298a3adc0c120251d0629e88288e5b11d469c833882c314ac2e8816085ef21c41d8852f0bd62c54617804d00120bdc04b80b501b2102c79047278f721f3c5e98ae711f11c764358f8f1116002c100805506fa21844228c2482c3058463244df8cee138c63243a196ce263428f8992839318dc24c410189be04020b9c22502e6049408b81c9074218b20b9c2250bde0c140b986591e7905ce112830502e619645eb426389ea120c131471b85ba437a36ecb15111e0edc3e2469989d2138c58f43b385ee0ecc5c5457f8ac615fc34c86dc85d70bac12d86e5868a17340e346d3867615dc26c46ab86ae3dca2a8c2250756154203cc07906051a8653385d914e516fe30d85be8c5b20ac783461b90aa0e8c15f4607825a047442d46059ef20ac463045cb911620e400545bf98b204bc40288548b7319d480a45a98ba20b247b98895193a183221ec64f087a0f1c41545698bae07b22b3cbbb191e21c22a8cf95039202a432c80128077031c01d45158cce20c2276c69f117106a627481a88973138c25c44e789c6226a26cc33b0dc9127640d849c89af0d2c67044bd8bb2201a220c0b510b10cee2b68c4080fb198403e420d867608321e8c4850a2905863168160879314bc26c408b8ba231e201dc03b0115072e2f581ca8753199c828438581c2311a195c5d910e90bce29484bc857f20bc095428180ca172c40641539a662e540a94243869a258a103c12f1fb9059634583cf090613c43f4410f802e319205dc213113d02e628d8527138501e632d851505ce269c0b2882a808b) (q (ReplayFast.packedGroup 6 0x202a23ccef30fde1e7c3c889b30ce623a43d585d918ca11e418d8949140213d672e8707209911e623c89f684df13a447442098fee1cdc3f789b304de2c0c48382088593061482641fb9de61fd437187ef0f9e1764339889f059224740fd860c89ab198c1da87df031207ec75244979de61fb475c86730d862fdc16442ab855619cc347870118c90e7e29784ff073d0b9e783830705ce045a1dbc5ef05aa23fa195d029171d099e133870c85f317e457e42c38a4e24f2137ca93152e13a4678405f802e15d416180690656084c17c858500ce1de43398a3309d21a4c3f787b90f22303c5ed8581202a18dc137805f092d0cae00b857505860be42dd8585129e1de43398a33202a0d4c4f242f9802e0b0c0348213076e1de417c8c0f0862117c19588f085f30b0c1db877900ce135417c831d0f160d4c46343b792c60b0c0338069042613541a984f50352303c1db8a4d08be0caa27ac1a913cd1356034821309ea13522c2c85f119d13d618e8069042613d43bc878b0ebe236a27ac5df00d2084c45083b50b0a0e4452544ef8052250a26bca9306a6263a24ccd230b861eda161c1d9002e0b0c2968069042612641a8831b09ab0ed450d449980d2084c5038e0d0f721f6c116818d181e1eaa161cef71291090e3368483116622443458205068e00b20dac391093106662718af28133280c1a8895680d30264054868f0f5205e4285806909ea135c3bc826f0152026434787a900d205e426b82c28133026405484d5002e066442f81d90a1609bc3bc88ce833316cc03484d501321a940d48199036a1f743f8824284df258c1a6826e8487142c0548ef309de138c2dc87790486234a2dcc965144516ce26a87ab013211e45038bfd1401135626a84f589ea01a226ac09908f225241a98c0f13bd026600b80a901320b0e03484f517b601a427a80670cc219cc57486f9202a13bc3ed8199036a233c3bc8a32836b3c1c173850b060e184c15e88590369066621887791499026604c81d900ce1eac22f85b70bbe19847524099981e005c0ec85df00ce02640d48ae909be136c0cc85c905860c6c30f42c39a1a25244fe89ff010e120c1e78edd196a0d1c1458149113908fe40787db047e27620ecc9fb0636283a04cc067058609a4054868f01320c1c27a8dff17b63c1c173864f0cb619cc34786610df2319480a87db101e136c27781d90ef2045c49083c709aa40841f8845d0b72276452441d98862207440c870511b1026603382690cc216cc68680990636283c4238a19108623ac2ef8df30df2137c1c787db101e284c4bc8705024e1eac0d581d8813334342d980670cc227ec2ef81a90df2137c4fe87db13fe120c30e83470f5607640f980988c3b27ec22f89d914090b0e03480670c3a16cc33086e10e861d3c18d8a19058627823a7c66113f6281c5008bed14091c460f580c28b6716cc642470d95da0d344bb470593b2364c8808c9d0fbd05a60b481b08d8f22046d183ea8c3f252c10a80871c6d01a6347850b00d118762f085df11de059a2c1c5830459009624280248c0f1dcc3ba44d38906134a2d4c6631e3d0dde33e83768b070bfc40240918cf6024227ac4c703560c1a26bc3a3181e37fa24ec1ab05310ede51e81a9149506d60da8b4887470c1c7838125052d0c5e4f685b713e509b6330831b03da277a0dac04b0369097624184f50e9d069e30e81a681a3034426b83510e210586335858b0ca21af2054c0a902c202bc12e8583024642aa054c0a90d1e1c0412ec0af062e097405487ab141e005c36340a9862e058405780170cf20c6c12e861f074602a43d589fb13f2117c1ab826c87470c6c05787d5015e0c6c18b825d0cf2005c34987f70e6e1eac1f389fa862f058405780170d1e0edc18b8531083a0e8c49f812312e50e8e04286ed200e0e8c18f8ae90a4a07bc48543a387462bf218bc3b70d1e1c040b08085015e0edc3768317200e12721dbc161015e005c18d83b70b06021418d8a890cf2198434987ef164230cc4fd43b7815e0584042831b151219e400b89fd164240521d1c583074502a62f685310cd61a7c05442a5854a256a1d1c6c715dd0da61d7839d108902a63ff80a907460edc4c1825b05260da4428425d9c6a097428640a98a6202a43038bf48b0714c449f812311f509766018181089e03b2115c22b1516178c58d416184ba160c508825d0b0602bc00b868f0b521eac4a58a1b13ee0d44088870102c11b1e33986931ae606322d4c583015e005c71a894b1436283c4fb87c106a2175480a458384ba02bc00b8679063625244fe85830f561e8c36384e9140e210441e86930fea1fb43718eb90b511b1e33c83532029160e12e80af063627f44a489fb002e160c1a989df21460d542748f728b070c6c0578a070baa19e400b9014893b005c57443ff8fee1cdc1f342a58bba176c548426786a20d244c5425d815e005c1d5841d20b2099c12e8daf141e252c50d851508be20d2133c31b04bb27ec5048a07140a117c2b28583011508e618d8a128457176c2ee8a7c836b0e040d180b304cd02be031850b015d058e12e8928815f02bc1159058815f08ac5618163003206d405740198cb215b42b78018815f058c24e80af12cd08ae0b1839d057d058e285868f00d217ac1d38fda80d301a44be8f07060e196c32782e70486058a0b3c5df0bc2) (ReplayFast.packedGroup 6 0x1a661578b09181e2b640149067125209fc19eca751416287c53b8a310ba20d243af42af8052009c42440b381660abc79442ab88b62b4a09bc33d1fc104ce34c82aa81ef04dc09980f709451a8e82e880289b3198c2ec86f48817337466d86bc866706643d441cd8d461a9c19981cd0e7e18cc40b86c280c31b2c0308f768507169c2d58459211d083e33f835711e905862bb80ae81d3293446e877314c1020e6338b508043025429985ed165e0cec26c802100362d244c18160804307bc299866b0bda1df40418f8f05aa0b343f3802101d1020e04a833b044e2cbc29985ed0506020c060840b074e2032041c66b0106083c3c48844812717bc36b80930b95156e33f83570ab51d7e33f8080879319fc3af427d810e178c4df40cb86a2032a026c5e508d20e9c13e804d13710266529853d0792255c04c87ad1ec1026652984db09c629ac04c8bcd0d2a299204cca5309ba291c27288d70792255c293880f0ef21a8450180990cce1be23d6c7ad1d722aca1e4c3c914d607bc0bc43c98e9e294c29e80950bde0f245598a47102a13742918a7e8f6314f46688ab28f37296418d89fe8e1300746e540f5907603d22dec7090b791e2e42d88328eef44045f144a5894a2a32389c22d120234d2260c67f0981137e26f90271311167633f8eb90e26364c186859c80f304bc03c477588fa150c3fc477389d6170a3b5c225015d1d861ab81cc8ebf01ac1ab90008e9f28e45338a6917fa296a3a1ca1f1226282a31bc227043e00b221cc637087213ac5be473195e21c14579423b8cce2c1c11d8b708e4f2d941628b6281ab035444c470d94ea29c43b08b4086bf0d7c1f646cf89c62732140c5d30cc61b3c1da86f3071e084c39282808e0f147c5f6470589ba14f429188228d570f3c34582528c6f10e448b462b962213e46ae461f99ce3c54118461d839206747884613893e129a050c45b01411836298893e86b337fc1ac4601917e1cc22fcc53311511366597802d044e13622fac5ed0ade087c2c745c99be22b822e2c53b1ea239722e1ccf11e9e39722ddc45f0aad013604b801b009a13620d3c5e50cd6069c3f345b98bca1b3423483a7168a1e6c23d83cb04f9165e5388f9b14c508fe330823e816f1a4c3fa86e3016d08fe57486f9047d15d62ba856f12e115fe2b28de08aeb0cec2ae87768aaf14f4290c5551a264402286cc5f0bba17444f844f592be0d3451844ef87f239aa26fd02718a513560888a4e894b2b140888974893337dc1b7415d8a4619f429e815c892f0fd4766447988ee298a1fbc6630a2d057623a85571a561ec40ae876a876f0bd415340c59a3e3d3c06243318cf619f452a432b919e0e444684215842a231a194c6a50932354c45542a78d4a16c46918ca317d61edc3dc82a71d721f6c880860d0c1e1504640430b8b623a9217cc6630bb222d2178c5610f390b5e2e28b0d06a226a2168c2d1151a0d2c58642d1869e0d2455342c595b62aca155d087165509be29788f9107d09b645e852111a9085610a88c884cf063c1fb42638ce614f464a42178082085a104c6550c8e24ca0fdc0bd017e18020d4c49f0661024e29980932135065e0cb834482d7417426540bb808a02ec0f78017035102ee0b58199008a1f1c29981ef1152124400b88f10caa19cc27480bb1e0d05ae022816b0b6e259a0b5c16b008a07bc0d4c199008a1f1c2c281a9092105ae0cc80450f8e07bc61c804503de10c42ec85b70a6605ac47841998bea01120b5cef3092e1fbc3fa86b30dc61c9a010cb3b0042371c00541018bce1b3479240618c9231d202fc02b114d011600b805f00c204043bc87cb16260404030877911e2174c02f87cb0ce61a3c44f82130a1625640228357063a21c2080c06100be066418d8a070ac6040426d816b217a1f2c7b480ab10e6196c372824d096612920b5c10109b6066418d8a07218e09bc030805f0cc61f2c43982c502d60b5c5a38a8310f6204a080c1990636281c863826f00c219cc02f8ef315d2227c40081010fee084c1c7873703f642f44828b3d04c633bc59941fb8b2e034485188370a190666137806100be26541338325217a07ec10487cb0332138c5c2899106a213520fdc06100be099c85e8325132a09bc57482f903f6286a133c99504de017c030852f0ce6198c13386e10df61bd463287430e6a136c13682ab171e265c5af8c210f962e12155c663076a0bc42bf426f8ba623ca022c99512960d3463284df008909b626f87cb15e5082627187cb170d05ae59e89870e722c2a080c6ab03f5018602f868f0aea0184490826f0cde05ac18e826d020213a452289510fa60cd4511869f05ca142c673862b06160b4437285ef09de1fa44738a4882d70184137866f0d1e248402f843917ca174c2748b73131e14ec155834d09ae24ec2f7869f05ca142c673830b05a21b9427787e911ce2dda030c9b30ce6017c77987f50fee1cdc104826d0ba6227c63282130a1605ac2f783b700c213d2136ca4b14be2dac417420984120c6c77987f50fde017c23c8a071292174c1db826c84133bcc3f68eb9136619cc104832b18ca284433983290a162dac109889f171d0cae2e9832a84133bcc3fa805f08f2286c1db82088b6725541a68a2689eb33c453043299de61fbc3cf879106520d3427a8b5886533bcc3f7879f1316264c29d904d0652))))) (q (q (q (ReplayFast.packedGroup 6 0x5942788cbc800b05747bb86891426232c0aa815d0c82136c00281a70cc613f40b381631421059e0e6815d0c8213f400281a71eee193c32481d1181e059c493819283a3176450e41cd91960554002815d034e3ddc34486490d9607442ec81f5181e07345c341f58bc227820e6c5d9181e20ac57e8729039a2dea0e8c8cb02aa05747bb86891f02074457c8b83039a060c5bb41d191960554002815d034e198c3208f770d12074457981f50df61cac27e8b71021a35445bf41f5910e22241a783b7152a303c5c341d191960554002815d034e198c32084db03a2058c57888851106145c1a783b71526303c5bd41d1830605720d3cf770d122e0432084fd0e0a2dd20aec005143e023605d8178809b1f1c083404989ca14f4411400f817611b2002c08d00c6001419d82bf001e008e36683950099003e0468063000a1b4c174830306760afc1d38b4b067617ac7dc88071df2074423582db0ed2003a002c1a7011a018c0ae80050a7201240a88023087207d413881fa83eb02340d3815d000a018c29c80230872006411082290092054418181fb0bca0e541208029023607d477c81d715c6141a0fdc2a5143e28644578a1c8283006411080430daa22c42bb402380320884278841a800b069c046806302aa232c20b8153142614f400284e50c360eac4818355004604c408f885b18321624359814119121262011c303060e0ba44564005942610e42828023020a0c1c00282290f8505762c28b6e80470574248802313c1057654f8b7d0047178c0ae8022834f023403181551f023ddc32086071e8e20e4324864f0c96136c109822904420c0c0828b4b034e179405282411042027c08d838f057a1c9c0fd8a9516e226442f18b3883f706dc382873d131e135c4458a92834f041415282770e5a284a046c155119607ec04681151f023ddc32086071e8e192c26d83e1104208ca046c11503f605544658f770d9619043038f470c96136c1338c0f080a208467c821300aa0e3c1ce8b0913c2069c1b3808d0e8a1bb439387310bc608ea133c64109b63d1c3038f8103f605544658233846609dc0ae826715e509de5b18b7b16ee16ec5b84233846609dc1338a1084ef2bbc4c08afc84cf073450942338cca199c57841fb8bd60e9c2c4864b1eee04520e6c4eb0a7a3d7411e419184ee08f20b1c15d0a2d055613f85270a3605540b1818389fa19020b1c51b17250556465868f063e041c05d81790c362bd20a6c24f039a36ca08acd0d0e85041e4a5831d12bd03d612c83610685025e61780971f4209ba079c677002e139c367845d07ea3c82076c5d11149036e7bb864b0509034667c81830bca208423d838706bd020e199890080e7175c12782e30ec1012600c81ff09e6410c00ccb4501523d1c00c89f500922b0c03983e1030101ce7a38b45015201240218ac31c6a17941d7801913ea101442d807307aa16646ba912280e7290453a85d507e20f2c5aa80730c4a0b3c0a68ee70a6e1c32039c61901da0a4a00ccb4501523d1c024841d149e19942028a751c6a29c4039834f06a6282c00c895e80e729043838a6280933d1c5a280a914ea290453b8bfd14c5010e0688083168a02a47a380430b1a16447ea86590ade1aec783893f15b201245278a410a52036c7c8801b0cb20cf4042861c8093020c021858d0c96195c27c8073032205240f58388808703440418b4501523d1c1f183d9075e0f9407a85ed00861a742688d4d0092050472f887914e21004079404987ca0f641d780d101ea17b4024869d09a207ac44d854a8093036c02440f587ca0f64041858b02aa381a068c083158610141ec83af07ca381c42d8149072a3e42041c10701a21794041858702a2011c42d882107c60f641f283950d9a07ec2bc80f4820f03442f28083008e216c41083e318f90346068839d074e1df4041858702a23d1c31b8577020e13e403a83e307b20454023869d09a219cc29b8788822b3fec023858714e21a742688d4d01e7106407941078b0e05442fb40d18efa020c023878b01a20f7403a84f908e2113407ac2c709a103467a380470b0e05443be807501061e2c42d85c70b121aec49f84f907d20f2c1e3857701ea034438840f584fe2b641198a7112de005c37c87db0f5606340ec40d184fe2b64023802d046603440b1833c81e70c4474a40d184fe011c016801702c607bc068823f0f55020e34c86bd07560e9c2c381511e8e1df41f283d907c6122c01480270b0e052403a9053197a193c04180f3022a045c6d18d4d0bee03d4702810708320c42083c0171d3a07642088e4681eb29c408380172046123407a8a18820f17dc3d58107217e099a041c0470b0e020a20cca410b2a117c53b40838bee00a40a483d920a6122c1f28cbd0c9e040c20c86710a6e0f8c15781ef088a1d7c70287890622290404185959cee1654747408388be10440418000862339fc7328e9d1c8e0c442088b6e8f13005c3d58c4d03b11d7e53880170f56076422f8e9c8d7b1a641f18029004e011c1ca81810092212458446998efa01d40a4802709f2161c2458151008e3d1c1578b091af6303c2af864b1c0e3b9c61483bb07ba14dc34c8673002e17dc44a8e7f1cca204418887550b36286234cc047055e2c2460780271af6157c014825d15b21a640e88a75143e29dc5278a41096614a412689290679) (ReplayFast.packedGroup 6 0x1a6c04588d8808f011c05486cb0a9e192c5a54047813e180c4b0804709b6046c13f823b0f62234a04fc0a901a2011c04f8c2d11a5011e08d827f11a202a402380d10bca1a5c36488d31e6a11d426e864b036e16243c88d0a808f02a402386950c06258408d88d10476234c26e827f0aae2362023c11b11a208ec46984dd0c0602a434a83a7168a0cec2fb853d0f6a3a7c02381bb1f2108ee7a380a88237181c054c0a9047625cc49f86bb11aa2fbc46c853b022a046c40791008477237c3398d0d0236005c856411b8152237c330876b0b7e22f4463856911b502a646f823d0152233c61c827f0cc234343b582210476231c46985e309e6236412a827103b60c0c082811b117a0d4c13e425581a22584436423d91be30e44688d0d04760e2c46985b9072e2dac46a423b91be12b44b9823b04fe005c131423b801e0eac00b88d509ce12e422e83bb07d10736468827f08ea41ba045c0d10b6210342b0896101160fe446a4191919e147c46a40e989da0b0a04fc0d10bca136c364860701b609fc07488390426076c11282210452153c030802906c6192c04f8821057a0e3c0db82c50e7a28cc4f3888f12a103a67c0850301d2181c13f850309b61a0430385c1036e04340c888d1063228420c8c79108ea08f473a88cb071e0b7c3138820821b1c144fe40e99432281418c88d881a300245048daf143a29dc18c88dd01a200245048daf14ee287418c8bd511b9034627d8a5701a2257429380e9020a346452640d1943a07bc06888dc81d3287407481cd021a29dc29881908467043453b41cd801207344ae80e9143a06840048a0905be0d4429380e90cce295c18c88dd0a023dd434a864d14de2984216847d17c23d9c539419181d20024504831911ba14047e88f7481d3002407481cc821b00243d540e99a7a29340048a0911ba043407440d180120c645044009801229dc3658f4714ae03440c887790a0609fc5268f3509ba193c18181050d421cb20c8c00914ee3d1c52b8f8114de1a041238a1d11ba054c0c884e5027e293427e87c71ca62574186852712d903460048a77143a181c69e8a4d03222372004c2330ef2034452b8233017629a400b861b09c619cc00486928467034452b8a4d08ea2874271853d002e03b2068c68f01a223743bc8a4d017629a405782210a7208a4424856d078e0e741c6801707ea3cdc530422382161dca0dac529036908563d58b50841f247c42a41fb8ba2103a0fac65b0f75027e35d809e83b708a44a341d1978a41620e6c7ab14ed03460ac843114ed00263b589f3015e088411482ef0cc225743f787f101a228fc29783b102ca002401486531d5a187440f41918cca3d1c52b847509c204fc34281cd14c212c472e872f020a064418182dd0c79073623a878f0f2e14f425d4191839a18cc28e81d114ae04fc25885430f3206443c88a091d561b2c0828d41060507467a381cd863a29da0d3c38f085105a6387854c82cb0ec4297849f188503b6197830f101503461a98164816f12f43dc87db0f6e3ae42ec8d9301f64404664860e8113031c0448414801f003c27e84ff11bd003e27f80b7001e10c2052c40d00d1003e00b800f017613c427f84db0d9a185c49688c3121e179460c841d08ca0eac33c865101a224c4349845d08d21fbc3fb891b0e6e145446480a50a3225042aa400f89fe003c3e388c8801f13fc17781ad001d02de26d867301da005c34987ed1d7205a455983ab09e213fc26d891b126214bc2f5838b016e24ba0b4c0bb09b619cc00b86930fda3ae427884ff156624b2076c4db08be149427884ff002e2f64076853d1261059e2b6858e82cb14b42f186e082c719ac12a412b840204aa0aac21511ad04ae13082a9214901360268a77181e0592026c04d14d6198c2ec812b13ea05540428a310696287c2ad8a6282ab04ac0268159022a041c0aa8a3105ca076c285415593ea0d4c53585d90cc6059c50f412b809a29ac2ec8663143e04ac0838155146213d40b34155825601345358a1f02b20454172850b19ce1ecc109822319e629c40b181551126012452c4163943e04d449b83450e8a29d41268355098104ae0268a6b0bb2198c50f8159022a19bc09587c7005600a400f8a4f02d228c434f82e50a16084c13f86dd19e6058c538887514b105a653a8a1f06ae056408a87c7149e013453586630cfe158c361880f08f209120b3c8ed14c505964fa804d14d6287c0b28a31041e29d20b2c159022a01342858ce700a24074630835513ea287c33f8a6b0d86021440781071126241a026c159022a018c02686b30bca17ac53b8a1f13ea290453a852508be0594518850b124a021484684991df225a46e98c491c7d0596171834b02ca3d02026c159022a059c293804d04fd059e0ac811500c6059c53b81a7081a176c22f81cd13ea0744083896906a637646b1871f02d107460ac811500c6059c53b81a708be16fc15f86dd073a3e7453885210a76298a0e6c66502b2059c53b81a708be103408a8063149e1f1c5f783ab12d23f6c8468cb71956113c40385fe834f05640d386650c62290452787cb12e61db43a08a58834f069c0ac811500c627d41a9834b020e021451841a782b2059c08a8063138e290437c838b101e165a0b3c159022a09c456383030452251c082811f149e1dcc53141658c5e01ca0aac3cf0d16)) (q (ReplayFast.packedGroup 6 0x34e2788131087a3c1a047c08f01371f2c02f842909e20b541698785085e0fba047c9c90d761f2c24e842880bf13c43e584831dda0d1c08189c90852341409b815f00be09742fa86bb093a035404d405f8d760f1c069805f0532070404786c682bf057c1e384830f963bb427881030852046468282390c820b540b680690c6e0cca0b6ceed04ba17d417584330679057e0818429090634141a38eed1e0a1f2c0af84f109a2113416a8d9c82bf13c4081842902ee0faa09bcbc9080641f420383eb20a602d40af41038756120c1a38eed09e21f2c0b680690c821de443e843302fa0b5c21281030d760e0409b8453098d040e0818876826f093409b41038f963bb4241834702da05f41d5810300d213c4320877910fa0e3c0c04137826e06241074181a14601a432082d7084a10cc7828edd14e237fc471813682fb13c43208eed0f9605b4034810307360eac1c78483068e1d144289111049a3b7422284c70c0237fc24a8a7482db040c1cd83ab09060d1c0b6885104021de4118416d83220e6c241834709e219b40b68205005a15740a4825502f905b6776816d0292046459b81d3033d05b634487cb1dda084c1cd83ab09060d1c016821d08660ccc43e82d70d161a245388eed0f9610941d5838f05e204de5cc8c2b0ab62ee2081ceed09e21f2c0818251026e05b43ad81a282db0e6c278810304a204dc0b68129023213c41cd8483068e3bb40c8855d0f7e096c44e8f051c0e1004108416d89060d1c77687cb10ee1aec1c08c4b041a0acc1b2825b164600b209bc39b09060d1c0c8866d026e1a2c0c78205029200b209bc4f1020609441d58483068e3bb43e5813710ee1aec0b69053099e444432783030462187c1008f7d1a8e0a520b6c4f104a2120c1a38eed0a961d6c3ac82312092077209bc17709e2040c3e583f102da1344155861518063142081c1d702060f641d587cb09060f541cd8eed032219b409b8027043a080c10282010d1211441a284330302019c19e80bb0e9d04de2418347180d040e3e58eed079607ac0d1839b09060d1c3df82610352157401686bb0292040c09b838084c3120c1a3839b0f7e3bb4013825b033a0d120d1cf7d1a8e368c0758290832313c43e584830d3e1ab432486510caa1abc57b89c9183a00f43ad8f7f03223bb413181a3053209843bf4263983a00f434f870b1a8e09861fe83d904a10646278869f0f961abc4e48c1d007a19043ad8649090619543288af71eda1aac0c88ad307b2300c1ac425587b20f9465e40d38ada2c9a047c08f01a614d427883ea84a7247c5a78021138d093e56780bb15910776101820103ba3c52122c05b1b4108f66ee86f919fd08ee67982f50b3a136211cc519094609fa104c45f0bb615620e6c401209e0dba0d9c4e3036506ee297802505ee0ec42f58127012d06ce0d9823913fd06ce5898779158102862b880a08323120c1294155817629c207bc6630f4d03a61d882f70db60144054c0f70955027e28d853b10dd022e04f811b0d96022c46d80a9119a03a4023811b11b602a44668155011614643ae86cb0cd217c41e0826c82ab046c36586690116146418a81908153011c46b8563013e046c0d088d3119619fc33183570d86203c122847d11a9027e04588d10a3a2352045c079022a2abc05488d3008e235c04f88cf0bbe022c1fb40a9823630b402388d70cc6022c04f88cf0bbe034408d86f50dc21d5437c880f015201e4464804711ae1a1c34488d911a6232c2b083a90b62440425a8fcc81533ddc08d409f8152237c04f80791192022c02388d70cc606cc46381550bc21aa439d88cb05be0bf4082850f19c906ce05488df0d96027c45e808b008e235c33188d511b6174c2b186e1119601e4464804711ae198c39c84a1119a11dc34f872911a1027e045804711ae198c46d85d3013e231c04288cd049e1aa439f8e731195027e02388d711b6158c04582810bde011c46b88db0ba614cc0458663002e237c3ae88cb11aa156c4664079808e235c04f81bb01a2073403c80a911be08ec3658f811e0e236c46c8209036508ee03c823b008e235c0458213076a236a03cc09f039a01e413f423b8376034402388d70b6e237c2d88f8111b10736467811b0376034404f804711ae3d1c7c087c711a623641ef88d08377046c09e809f0116011c46b86630c9219c4344892711a6233c29e85df0a4a2b8204fc04711ae073404f81bb008e3ddc6078830813f06ec29588d10116011c46b866301a2176404f8f4711a6137428b41b38366231a0e6c04511bd06ee13681bb013f027c46f41bb801e022c02388d703421e3434a88d301a20be446c409f808e011446b408b808e235c0dd808b11a2003c320408b8116011c46b848f013e02a446f81cd1f0223647bb85b10c92193c06885f9181e064a0e6c04711ae08ec46c809f0152237c2d880d1185a234c247832b091e2b540e6423b81523e0446f41bb8176237a04fc09f0237237c054c0470176235a04fc48f01161a9402388d71e8e1b2c7c088d31196236419884750ac2027c466834b069a0b8c46388bd1a2e16a4109832b04123c1a04fc04711ae022c172850b04260ca446d408b91b623241a488cd06a222f41a788c7022a232c16f804711ae1b2c33483c1119e1a7c353856301162344195831311a611d434284dd0985022e02388d7078a) (q (ReplayFast.packedGroup 6 0xd403686e71dfa36242a48dcc805b007c643805b00360f546c58d35006e033403686e71f6e3c746aa821b1be9007e643810b00b6006c35c86b10d6e164c02983d51e2e362c01b80cd00da1ba437f802d070609946e6801f06e200ec2058493072610342098cb301b233dc0eb80eb052500ee0148dcd0cda19bc4d1813b02b2069401d8427196500b602d805307aa00dc6438d350036362c066806d0dde1d243748f1700ae042c35c86430c8e1ac435b84ad078e2094205817501b2012c064816b1b9a35541ba829f03f20644072802d0fae08443fe82c082eb34d400d866b0cd21adc33782990105032600d8d8b019a05ac6aa829f058203241348423196505ae15b838480a7321c02d801b0d721ac435b8d8b1a6a0fbc6dd80cd006a029c2568825039e102c6e6805301ad05566398c7f0c7e19a43228449089a118c63b8c83099e06cc25788f68227006c06680411af206ac2578825198d031e0b580388083006c06680c7193d00de01b8c6f0082318a085c01b0d620dba071cbf31be9037645d822c81af19ac336837d083e0ee202dc66b0cde08b400d86430c7e1ac4334818b0666206c0018a6b00b6169c0aa400380361ac40014037806e00d469240bf8cd619bc05ac333021502ce089882c814f19a43368920803719a43378115038206a400d80dd01c60fc41f684db014d02c62d58dfe814f0e3c336827f01ae038c06e80b50162056433586430c7e19a433782d905a605d43ec89010216318c64c8d271a5a293c6ff8d490fc610fc2c985ab0dce1afc77e8235077e0f0c206847f10d2350a00dc1a90382029c08582d5059a006c0e985fd2129006e0d4810b059a070400d86690166092484a845b134a37b2059c1a902160b540e086430c7e16ac05f40a78352070400d866b0c8618fc33481d51bfe164c2d590950166113c22a845b134a37246db8dd71b121dc483586ff0de2029c698858713aa355a053c6690cda029c1258c831b4e0f944908de281670704334866b03aa37fc84a81a901660b342fe41d5835207520e0c66b0cde0ccc0e081d58cde19a400d80d50cda09fc334866b05aa1b7c33781a30cbe23f20e0c1d50cd619a41e681c083ab037c05982cd0e21074e3358669038102ce33586430c7e19a4644889b05b6042c0598dfe838337fc05f401b8316006c33586430c7e191c334866f0c8a0f3c27c8d5f06ce0cdc0f785af06660ac419f886a831719bc02f88a282eb19ac337884d0459053e32187a4821719ac334866f0e2502fe2fb8df4803702fc0858669035229c400d82bd0cd619a433780d1020617642ce8f88821719a400d866b1bfd02fe33481a90cd629aa00dc0bf003615ec060844103163fc200dc10b017e07040ba8f0f0036053a0e0c0bf0216037431f86451dde0f7426784410af502fe334866f03aa045405f863f0c8a2de40f28cbe8317062c22c876e821719a4085866f022906a6335866f0665042e27c8ecf128a15ea062c10b01890326064827b0581068e168808509bd036e1bf8436801f017c00740619a7a17940cf883903b6018401482bf01b5067e02f808a81b7181c06d853480f701ec153419b80f61c0a0c8c07b0da1063e6ca862d043a21220c6c7a10a21062641c8d3d0ef905b60b6836e830317940af81db158d05b628587e918c1057e00d82ae826f017c49140cb942a0d5c5134099904a333202dc0990b26303c068815900b634f450f8dff0d06018c2f68c1f141609fc2e08a4f026e032c18681ef12be0d741ad835102221aa457085f70e4214fc70582b50361032e60780d11a7a164c6ff8063026e17b460f85c11b26032c40741378ba229d2065ca0b01963b2a02dc593181e016c2fb8e7e80b7026402d8c0f01a2056469e8a1f026e0c341848a0b02be29ac6c9880f10261d2c371818d148200842ba8b4512be039c109835105f9057e134807b0bb2282c33383b7013e298a09bca1f046e0c34431826905de018c1918a6b0ea6328c03f86fd042d026660780d10b6a04dc3bc8063017602645238181142d04de6078333026e057c26d84e907e60eac77887d482bf0ccc33a80d10b6a1a4c3fa87f70e461cdc1f381d916960e9c2af83ed0776166a09bc1ef03d605b4060844b02be02ec4a5813701a505b60f581f3181e03442da815908e2030c14d816d01760ccc50b87790132291c0c0c4f909d239e40bec30d1ee505b62c98c0f04d20e9c2fb8e871c223a2406687470581057e0f981a5181e03442da845d02b210ec227844d1c2239f4231807b181e03442da80690f46226472380c70fc61b9c2a088b7048a39fa09bc45d181e03443bc80630dae2f6c52384e910d90436144901c82070ccc50f40e789aa282a070c233143e16d450c40d58f36284a069c31b129102de0698131023e02dc24285770c59034e1d580e704520884309804d001d02de1d58d050137013408d407f816e01ee423807b00fe0c7404d885700f21de4580884e813701ec423831b1081023e177805e80f7219c32084db1e8e214c42b807b08fa066a02fc05f06320c740268f4713fe190427e810c80bf056400240138342004c02f81148027023c10e80130736269c3ac408f80260eb41cd87c500be034a009c429011e2ffc02f80d50eca272404d8bff00be10a4047865309e2004c3be8767078e03841f540d589e2190402f85510229) (ReplayFast.packedGroup 6 0x25ac1a68aa280630d2c1a9899e805f25540168cc5003500b61a989ea803f02bc3b582210241006e4aa83511401001e52880c51489000e00d800700063d143c3801f19bd006e00d80071bd1006e0c5817b0005001e0c58003003619ac31f86b10cd219b4337864500ea0ccc7a28a0b06de17a40bd81ef02ee05c44af8cbf0222248466b4003805a001c00d86b10d6e000c311402d80362ad4003401f89ba2092003c007003e006c0168593006200d46358d5b1a7e3ccc1518fb70dce006c335866d0cde168403690a11a3a00bc0198159209204e46634035806200b42c98007003e006c33586b70cde00d41168269117607dc01b8f330072352c14f877b1e3500e600d8f330cde1adc335822d117607dc00e8269209219a411985930d721ac4336860b007201b4850803302b204e420540398dce1bbc7db87491e360b0414e8d3a806f19a4119801f006d00c6337803120ce007c1008b5700aa0144017866b045a09a43348233007200dc33586690cda19bc01d8cad19a6022419980e68077182c6d580590dd240344018cb28073006c6c08c6b193e35dc3518058806300b4003801f0036190c31f86690cda08cc01a8d8118d6347469f85ab0062362c134814f014616dc2be8a4f14b235dc1eb84dd1b0900d63348233003e00d401bcc7b0c16321a01ac669000e08cc00f80351a96182c6aa4035805a19a41198037006a164c44b8f1c806f007c696860b1a6900c60168593000e007c00d8669046602fc018860b18f6352c6968f3301f23c72018c6690cd619bc00d80831a3900b6003801f003619ac334866f1bfe321c6c58ddb1aaa3ccc14f8df5005a209c6e680311a6a16843778749058209a405a40318cd619bc116906704d232cc265905d030d00b6334866b1bfe376c00d8d8b046618247998d6f005a07f40188213035229c45358d7f0f6e19ac3348a6b0ac219bc505866d149e006c6c58a1f07520c0423a803f057500c6016801b0cd619a435b866f1a6a0a4c05180bb1201001e00d866b0cd21adc33780071bfe14240188d350526020a018c01b0cd61adc33781ff01b900b6335866f04d208b400d8d8b1a6a09ac6b74007800e00c401680be8063001c2d18df4805b001c64380071b7600b40038593003e006c35b8ddb07da00e414c8d35009e00d44848dcd1bde3f9a016c0070036362a003c01b005a36342d1801f003600b46358d8107e2136c1f6838f1af210fc06785930cd619a4336866f00be366c003837b06f209fc6b38d4902063d1416f832c805b164c00f802d0062182c6ef85a31b620fb401b803980aa355a01bc01b1e6619ac33486b70cde34b401a8baf1b82013c656829904f60c5c4804031805a164c335866f00be29a403881990b7a1bba016c01f18f6182c068401f80b6007c029802d07de00c463f8057006d00c6029801f005a0fbc02d801b0062361468e8d770afa00de33586690cda37fc5358a47079e304a018c053003e00b41f7866b0cd219b40188dff079e2482018c05b005a00dc066806d0dce3edc02983ef0062086c6f4403180b6014c697801f0cd619a46a78dff0b263c72016c053005a15246e28053005a31fc00d8d8500b634bc01a83d51b6a126c2c9804a805b007c1ea802d0076006c05380b1007200c405986150226361a018c05b0062007c1ea80531d8a02c40538041006a031c0de8cb1013101061ea8d27018e00cc0de8cc0806300e405880a700b6007c1ea8041016601dc6938c990062031a03bc6b700360a64335866d00ee19a4337803512121ba480680c7194a09ec08481a51a2a01a42528ccc818f19ac33480c9093502ce02d801f003619ac3348d791a3a00d40648bae807302c4053805b003e0f54016803b00a6006c33586690cda1034231842b12f601040e280391af2347401a81cf175e12b412b85b1016500e602080391a4e326422180310336126c0e782a10b2612bc69b8d210f9234c201cc03512121ba48068039194a126c2c985fb197102c6053805b003602c4206841f085634a46be80c7195102c605880d9009e374422784708163029c02d801f07aa00b401d80b100b601a435b801b053219ac334866f01ae240464c40d780b601a433489688163010400d81a5016234a46be8ca90b42417408440b18d72038c06b40a780b6007c1ea802d00761ae40538c77009e107c06b80b101c7212c3f5403b8c8618fc15c85a50075029e053805307aa055407180d908e1038e05383d518e6016c631801b18d6007c335866918ae02c40d281090dee3fd46c480c98b2637fa058cc63003631ac62b827b0d6e0a64335866d00ee19a43378d1500d2129462d40a787aa31cc029815500b6318c00d8c6b005a10342158c5700721bdc7fa8d891916164c190405798c615f4637405387b600b443f83db003e19ac321863f0cd216946ff404b803e00ee33586691bfd00b600f866b0c8618fc33480b0803f016c00d810b003e0f6c1f080371b56321c6c58dbb12121b9c77e802d095a40dc3ca8593088e37b43e48df4805b007c643805b07c200dc00d8d8b12121b9c77e810b005a151c6fa402d87b636ec1f08dab06e637b422383bf077a164c25b8cfb005a113c3de402d83c2164c32380e3056e18ac2849002803f18fc322801f0896113426780a71bcd007e6f38c8700b6007c016801b1b1634d41f78dbb019a)))) (q (q (ReplayFast.packedGroup 6 0xe433980350cc21a4c3f882cb13c2279c4f484750a7a03b2004c043000200b4057822104521a3c01f802903b601040044043807206ca020c02d000200d400b80390082284c4a989e9063a186c2ee807904fe2ba413a834b1449010600b8616807f0d8c4248107008d00e60168017000202bc11084f3048e08a401a803b0ef2057c0c084f910921b5442d80090a1a17dc1e38b2707ea00fc02084e9149600e4524404182fa39ea01fc68f0e02286478c8a1a80771a3c023831d02b900e6147830d012100d6000876b005b00d40464001808209a401f800106361a3c0168215066607642ed845f00760354230801300721f54436403b80020c6c347802d042a00fc0ec845f0076149c49c404186660104016800106362814021803b0a4e00fc1158679034a12fc08740438076069401f806900be000418d88c90d1e136c27484e311d203547b680430485010601d852700020c6c016803f0456069434782150b6a12fc11f403f80020c6c008802d06661f541c58c91006e3aea016c03b034a00fc0168332807f017c000831b119200fc27c8333007606940348c0f211a277c0ec8c4f010e1f5400b8e40807f000418d803b0d1e303c33089df03b203542f181ed036d0006199803b034a067c4fb804113c200fc6278023072a23a40ec8069013a04440438000807f01044f0803b13ee0d44339803f0d1e011447481111c7a1fbc0248a0f0716038438086928093069420680a5010e077c000c25f00010116068803b13ee0d440d28661002207641d0899d0411010601d89f706a200fc60780d1008207642968045002e30c411f8c84808b198401f803b13ee0d4402081d90a5a1bd438a86f90fb6303c06881570f263cb40d28069042623a4088888d05fa38c431c869103f6286a020c68f181e034401d89f706a200fc0d2838b0022321407089b3047d00fe01f8c0f01a2174450d403f807606944f085dd0bc61eac0118a0e807700ec4a5803b0d1e0ccc0cf89f70ce6048c7788701002e1a4c01f9015069e2784607802101a20ffc0ec403f8ce600ec347819f0666048c38080170d2600fc3d58c0f19d900fe1ff85dd141e00844f0403b81a60c6c02f87fa807328143b589ee806b00d43bc8332806b0ccc0f78045006a291c2748039020a170c003403983de01144ab8ce714520cd400340378a76001a01ac045142d00ce5d08b9f17fa2dba018c69f20fa123401e400380062afa017c003078100ae0018864804b000c262401f800616b200ec0031f91006e001865c8023060c00f8011001e006a008c011003a023200fc011003a02342b3822104520cec0b2401b8bd6007400d83a50a5e128c05580a90cae3f1a00ec0110db204a41998011000e1b6409487cb01e60352008c01b002221aa00dc7c7074a393c08a401180360044097801c80230e94008852f07a2007a00ec01b003a006c29783a5004a04b408e81cb010a00ac0f48092805731141188064804b0e94008852f0056007e617801d812a021200dc7cb0036173c2f585ef003a02ec0d9801701722ba400f87e0803b006c2f785eb0b9e1f2c0038893134a009408d802f0cc600c401984db003a02aa019c6e10df21d443d78f61133612c44e0401d803617ac01283a50bde14bc251865b03ea1b9400e8709021a142a012c7cb134a224c20b801b0bde17ac2e78007074a14bc27f86d9024e04a425180250866137c23986fb0dea1cd475c851302fe1d141aa86c48037000c00d87cb00662694449852f0b5a00dc2198035022900de297801b074a00dc254848719d21ccc10081f4806f000c172852f0b5a006c3e5869f074a1b9415880370056009401c82590076231406d8435213e1a3201dc2870a1500e617281c6806f04c429789a705d6025a01ac52f074a001c27f86d9024e0e7c25182eb08e6271c26f849704dd00ce85e87cb0ce602ec33081b3002e1a4c3f8801b0172007c04686d9073e0bac4c287e10dc1007e3bc81788037000c1d2869f0f960e2c17b868d003600cc2a88567003e0b94114862904dd006e27f801a806714bc00780e880631a9c4af83530092093a017cc1b1232012200fc11f02c202da00dc3b30375001e0038f470036001c69e8f8102a601e452880070d96073432084fd09b6151450a8935148a238409f8ba706aa0bea00dc0071a7a006c02f88c88037001c69e801b000e190427e8d3d003e04dc594808a800f298c05d800714b6285418e81ef008d006e02f8910800f001c531801b157100b66078022800f190427e8d3d09ee001a00fc05f1255001e4aa80070115006e016801f003619043658d3d09fa064c32782e5027a1e0a00dc01f1f0200bc018801f00363d1c32086cb0732002426d84fd04fe03dc3d78033138a03fc7b040338bb2198c33d85b1047900c60168a5b00ce303c018801b001217643318a3714ba117c18540319f02007e00f8a62805f296c016c063003e298c016801b0c0e3d1c4e9827f005e1994522402f91fa2942016c01f00c2298a00fc02d003e19840658a15144e27ac171814d14bd00b63b5804514b5007e0228a5b05ca007a00dc02f14b6006c0228a62803716cc017801b12aa3e047a386411a7a0d4c0168ce70a1634cc27e8c0f0efa084c09a8ef904ca380452d8a5d00f60022017c01b005e00c43b5822500660d3441c89ca806720e45d940318062) (q (ReplayFast.packedGroup 6 0x6e005801b0042004c00e85cf0a6a007a00dc01b0026008401d802f05de02a433380890046020c00a403b8042008c04e402181a20084016402f85de02e2010c5d1003b007433f8040803b006c17780a90cce022401d401b8026010c010801b008a022401f80750cca02cc01680911b7206bc2bf401b80861a7c172801b0a72058a00dc69f00860b94001868b003a006c2b9802f022e339a00ec48b003a142a017c04305ca004c0c94027811201d437d872b007e11dc0da804c803b0b943b1801d03920672010c043005a004c366802100fa027401380b30cf60224017835518c2093403a857e805f022403a8ddc804f1b3401082e5002603340c940218d3e004c10c80230a69007601381dc802b1d3401540138342120c008801309e2005401080b707561834264893f183210742f280a90472041435a806f0abe15b42b7821300a204ac046802f09a6214402a801c805f03c41204021802a13c424180211dba09e40f1802f19961aec35a80c70a9500be010848309e20c9c76e40218342004c2788021040e01d40d084f10042081c04480bf0cc60044009809900d2084c354872109e2081c0098011034201cc3ab802f060901ce2788207002600440d08cd9005f0414044802f00cd01a62788021040e068405f80b30ac20044009809900e60e3c034407381121e72034c1a109e200841038089017e02cc2b086630022004c04c8cd9020a1aa40f387210e3200be05781b08043068405f80b30ac2198c0088013013202ec04180210112013402280670f3a069c08280e080430684005401d805a017c023807300c9005627880210d160f3c00a83ab03a1005624180210d16007427886ab024e046413c812903e23b740b78013045a068404183d3002a008400e84f109061aac0a5854b04f100860d080130022029c27880b3004202fc6ff8561005e081c044806900eb01141a9806680d319ec05f86630077001c29d8ae0805f068405f8663010602ec01485811dda1c5c04486f28043068400e810509e2004c24180b70756183449f823901521aec0218667004200ac109886102ce15bc02083190aba046a015c2fd05be0102010c1a100260044053874c803b068401484f119b2004c0088483015a0684044838f0992029c3bc80a9003a02fc0598dff11c500762788ccb0d5e33641d68483079e3b74145814900550056060801d0141002e0f780288003001c607802d002a146c000800b00a601a41fc853b004202fc2b186630cfe00ec31d82dd0f020d0439a8355102a2cfa00ac00b005d0006005802f001600b401080bf0ac6198c29d8bfd002a01b4009807508ee000412684b300e1000629d860306860d141aa82dd1a0219fc000401588fa19f4559880f0f9e1f9438d85528017008405f866302fe303c00a8043005a158c03c853b00162d1c020400b901e20543cf8737195e0fd4005845d1dc901e6016851b0a76000433f82df00762ff45a38273101e01b43cf8013203601d201dc06907f21fe40728477010e004c01d4015981e05fc00a853b005a0004825880f0f3e406c82b807b07f232ba017c1e9005e03d41b6836b0dae1c72010c00700423314091819e8043008428d8cc5008600b403c80950ce203241c780b108c22cbc049808506d20fe41aa853b031a1b12058c02d0166159405a866700e201d416f84770a761f9440780b08193008401685ed00f23e7406480b2812b03640598c0f0bda382410f8227012a382206cc02d004201e4064c04d016b0fe478540959f3a15ac61d836901923de4141408580ea0364036407b80da004c03a4079816a303c042406b802200541728067007e14ec111811b19ce05cc37280bf005a09342b184b30081005617285ef0a6602540a381c3002a172c231846b032a01ac06180eb055a3e3a035c6350b99015633380550fe5012e03d804b00d601e206ac0d5008d02e605c806681cb19f43ba40c788ce031a06cc4dd01b1038e345815a816f181c05b40e18a5a09f206ec5230e59036e28e85c480e70d2c03940d98a460b1206bc3f90a8605a206ac02d00ca0f2402f40cf819e00cc069c51d000d033e28f8006807300e404640cd8d9a0b9478381f302da18144d887d6811309fc008808880ab0b8416f80548197015c02a87d100f103261768196818f17cc31040c58082013c1bb8048806700fc008804c8003000401940bf800229aa05dc001034502de00080b68173000407340b58002094a059c00114e102c60008776815f00044b440ab80020b42054c00109bd029e000890c814b00044d240a380021f6204ec0010dbd026e000820a81330004375409780022d3a049c0010371024600089c6811b0004308408980021092043c001184501ee0008b8880f300045d6407780022cd203ac001178d01c60008b6e80db00045e7406980022fa2033c00112bd01960008b0c80bf000457f405b80022caa02cc00110c5015e0008ba480ab00045b0405380022e82027c001146101360008a4080970004567404980022962023c0011519011600089f48087000450540418002287a01fc001149d00ee0008c0c807300046078b4e806b0004026402d800229d2014c0010135005e01481db045d002627981ff02a10006000802d001203440c0803a801319cc02180170d261fdc39b8001001200443bc83e70b09002600485270086) (ReplayFast.packedGroup 5 0x102400c8e9306a20d241fc800100ad003e00d80150012000c00e801f1042195c00784a6803f0eac001401d800606b400e87091632107200ecc4f0005006e2fb80b30012000c00880a70cf602ec00380198006004c29d85450a36172200ac015001202cc6ff8019008609a405f800301a2067c081805900fe08ec1c78e4f0111006605f85610176020c05180cf03cd00566078015001202ec219800c802b303c04e400d8006004c2478033160e0122004c0030ef200a2001c041002a003419280030016026c13f8009017e03dc4078024801300740598009082e006a004c0090031007633d801b801a09fc001801f008a00fc020834b0cca020200bc0bd1e990036005803f009e000c00d892100920034673810504fe007c23a8339000601d2006c0170085000e00b80430006018c05f4003807e0034026801508be008c001811b09d6036c0034003807e00340268391002a117c07d80b3003a005c02184f9031e038c2448d5f03de008426683a305fe000c018870b07f5008600b80210085008e01f800d009a0e4400a845f01f602cc00b8043020a00d408d80219b2a0a5c181401d801a013401080150092248422f87b0801b001c00e800b003e013c033803f030a0d3429d800c803b005c021801500d6001a00bc023009e005c1a8801c802f001c00b80890cce007c37c880f0de61c9437a853b005a007c04f86c115ba2f42012c67f06ae1b0a011c01700ce199c00f8349002e022437a8f39007e0b24003401d80ce005e17781ef033d00560688017181e0094054827f004600541098ad9003e1d3400e402583de005c0cf4023802e016c069801701a2303c05d801701a2303c011801b00ee2b6400f81330a2d008e00b806501a2303c0238ad9005a3d0c02f4015804600640688c0f002e010c022834f003e020c13f808f002a046c0f780b88047012400b804301a2303c022834f15b2007c13f89210a2d005e068801f0046005c1838105007e248406e8048802f03446078017004a08841148849005100960688025004609fc607801f00fa00fc022804901ba145c082834b19ce013a012c921004700a40af84f9028213e40f78023060e3c1c1738125078e3b842cf4023981e006c0f7809b017e13e40af8213045e008c32d86550c9e160c01283f308d200b401f82f30099008e607801b03de026c03e8303020a008c2348067008a0384026402383d6303c0f78303020a01f405f84f9003e05dc1f883cf07962de4569857b201e179c0138006804300fc294804c803f00e400f80d1181e02740108c0f050a0404011402181a2007e2e8802c803b02e401540018002019a00ac6670029))) (q (ReplayFast.packedGroup 4 0x3d1c00b86410a0603bc7c081cd0015002600086cb06aa07a47c08f470c82140c07781cd06de037c061800908ae002e003800580060012004c00100121b2c1aa81e9007a0dbc06f800b05b6249c09e846f0c9e20e40c483ed10120c0a005c00106aa00f464680010d960d541b78f0706060a340df8d0280130004365835506de037c0308480800714ec5d34001800600440038001002a003c0048013005a00e400c8043186202fc2b1800b0692032a005c667005a146c370801b17fa002a00cc02d0a36000c009853b0156035433386a90dea006c39f8f3907f23a9c025400d802e0512000c00300220002005c0030026021c029847d09410006006800900160004021400d8072002402186670019002e00a80d1002a003c00580030b9e2fbc051400b80060044004800b009a00643338003002601dc01680d7000d006605480890df2203c00180131566012200ac0030022000c607800f0012004c00c8083045a005401680a5009a00742a284ef000d007620184210516017200acc0f001200640058089017610cc00a80030026031200dc003002601b4038837700ad00660018465001d00560018c0f001e119404c400186a20002007c003002a003c2f68b31001e303c00185f7002202cc33d80070006004c2a2853b181e025c01680090086) (q (ReplayFast.packedGroup 2 0x34f40cf4003806e000432084fd04fe136c0018f770ce2240a001c00100063d1c002800707ea1904281808b0286284a001c0011e8e1b2c1aa836f01be001400680070c82140c0778f81039a000a002c0070002190428180091e8e03f400086cb1e8e190428180ef1f0207341aa80048013000436583550012) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35343 : (runProg 6 (evenMask 217) (s35343,get4 s35343 0) p35343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h55 h63 h64 h69 h80 h84 h91 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z5777,Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),Z6757,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4313 u91 91),Z247,Z247⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨(R u57 Z2102 57),Z6016,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z7675,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4794,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5330,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2284,Z6240,Z2284,Z2284⟩,Z3386⟩,⟨⟨Z602,Z4946,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z5475 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5104 u20 20) u84 84),Z899,Z899⟩,⟨Z1952,(R Z5812 u117 117),Z1952,Z1952⟩,⟨(R Z2925 u116 116),Z6893,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4607 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),Z5224,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨(R u62 Z3190 62),(R (R Z7851 u55 55) u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z478,Z4857,Z478,Z478⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5374 u109 109),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u62 Z2358 62),Z6366,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4973,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1744,(R Z5506 u91 91),Z1744,Z1744⟩,⟨Z2656,(R Z6600 u55 55),Z2656,Z2656⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4127 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R (R Z5146 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5863 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z7032 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4741,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5273 u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2226,Z6114,Z2226,Z2226⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z514,(R Z4898 u117 117),Z514,Z514⟩,⟨(R Z1496 u94 94),(R Z5404 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6408,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3534⟩,⟨⟨Z696,Z5027,Z696,Z696⟩,⟨(R Z1789 u36 36),Z5711,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2729,Z6654,Z2729,Z2729⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4178 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5169 u20 20) u84 84) u109 109),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),Z5968,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7287,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4768,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5303 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z6168 u55 55),Z2246,Z2246⟩,Z3328⟩,⟨⟨(R u28 Z554 28),Z4921,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1581 96),(R Z5429 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2509 57),Z6464,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1855 100),Z5744,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u62 Z2790 62),(R Z6688 u55 55),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z5085 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5783 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2894,Z6815,Z2894,Z2894⟩⟩,⟨⟨Z268,(R Z4335 u91 91),Z268,Z268⟩,⟨Z1109,(R Z5204 u117 117),Z1109,Z1109⟩,⟨(R u121 Z2123 121),(R Z6024 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R (R Z7817 u55 55) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z452,(R Z4799 u91 91),Z452,Z452⟩,⟨(R u28 Z1343 28),(R Z5336 u117 117),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2304,Z6260,Z2304,Z2304⟩,Z3422⟩,⟨⟨Z618,Z4950,Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z5479 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z6524,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4034 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5109 u20 20) u84 84),Z910,Z910⟩,⟨Z1959,(R Z5825 u109 109),Z1959,Z1959⟩,⟨(R Z2929 u116 116),Z6897,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4634 u109 109) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z482,Z4866,Z482,Z482⟩,⟨Z1450,Z5379,Z1450,Z1450⟩,⟨(R u62 Z2365 62),Z6378,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨Z658,Z4977,Z658,Z658⟩,⟨(R u100 Z1751 100),Z5549,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2662 u116 116),Z6620,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4134 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5152 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2007 71),Z5874,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z7048,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4752 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5279,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2233,Z6128,Z2233,Z2233⟩,(R u126 Z3301 126)⟩,⟨⟨Z523,(R (R Z4905 u20 20) u84 84),Z523,Z523⟩,⟨(R u62 Z1507 62),Z5409,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6428,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R Z5033 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),(R Z5717 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2743 u55 55) u61 61),Z6662,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4214,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5180 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u100 Z2068 100),Z5984,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7545 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4775,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5308 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2254 48),Z6188,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨(R u28 Z562 28),Z4928,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1641 96),(R Z5459 u91 91),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 Z2525 57),Z6478,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3613⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R (R Z5064 u20 20) u84 84),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5750,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z6698 u55 55),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R (R Z5092 u20 20) u84 84) u91 91),Z859,Z859⟩,⟨Z1928,(R Z5791 u109 109),Z1928,Z1928⟩,⟨(R (R Z2902 u55 55) u64 64),(R (R Z6883 u55 55) u116 116),(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨Z289,Z4554,Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5211 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u28 Z3091 28),(R Z7831 u55 55),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z459,(R (R Z4805 u91 91) u109 109),Z459,Z459⟩,⟨(R u28 Z1349 28),Z5364,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2316 u61 61),Z6276,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3428⟩,⟨⟨Z624,(R Z4957 u91 91),Z624,Z624⟩,⟨Z1729,(R (R Z5485 u91 91) u109 109),Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z6572,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z914 u84 84),(R (R Z5113 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1972,(R Z5830 u109 109),Z1972,Z1972⟩,⟨(R u57 Z2936 57),(R Z6931 u55 55),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4681,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5263,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,(R u126 Z3200 126)⟩,⟨⟨Z486,(R Z4872 u117 117),Z486,Z486⟩,⟨Z1464,(R Z5386 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2393 126),Z6390,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨(R Z678 u16 16),Z5010,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1755,(R (R Z5562 u109 109) u117 117),Z1755,Z1755⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4154 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1038,Z1038⟩,⟨(R u71 Z2016 71),Z5934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z7212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4758 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1217 96),(R Z5286 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,Z3319⟩,⟨⟨Z541,(R (R Z4911 u20 20) u84 84),Z541,Z541⟩,⟨(R u62 Z1519 62),Z5415,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u48 Z2459 48),Z6436,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),Z5045,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R Z5727 u109 109),Z1805,Z1805⟩,⟨(R u62 Z2774 62),(R Z6670 u55 55),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4278,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1080,(R (R Z5185 u20 20) u84 84),Z1080,Z1080⟩,⟨(R Z2080 u112 112),Z6000,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3018,(R Z7603 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4781,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1290 28),(R Z5317 u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2270 100),Z6208,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3359⟩,⟨⟨(R u80 Z577 80),(R Z4933 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1659,(R Z5464 u91 91),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6488 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5758,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2821 u117 117),(R Z6705 u55 55),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3977 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1945,(R Z5803 u117 117),Z1945,Z1945⟩,⟨Z2913,Z6888,Z2913,Z2913⟩⟩,⟨⟨(R Z295 u69 69),Z4579,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1128 u94 94),(R Z5216 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2161,Z6046,Z2161,Z2161⟩,⟨(R Z3120 u92 92),(R Z7846 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z470,Z4815,Z470,Z470⟩,⟨(R u28 Z1397 28),(R Z5369 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2348,(R Z6292 u55 55),Z2348,Z2348⟩,Z3446⟩,⟨⟨Z637,(R Z4963 u91 91),Z637,Z637⟩,⟨(R u100 Z1739 100),(R Z5497 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2633,Z6586,Z2633,Z2633⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4122 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R Z5142 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6967,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4715 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5268,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z6098 u55 55),Z2210,Z2210⟩,(R u126 Z3205 126)⟩,⟨⟨Z490,(R Z4880 u109 109),Z490,Z490⟩,⟨(R Z1472 u61 61),(R Z5392 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u48 Z2402 48),(R Z6400 u55 55),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3522⟩,⟨⟨Z683,(R Z5017 u117 117),Z683,Z683⟩,⟨Z1763,Z5575,Z1763,Z1763⟩,⟨(R (R Z2689 u20 20) u36 36),Z6644,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4166 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z5163 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z5956,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7262,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4763 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1228 96),(R Z5290 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,Z3323⟩,⟨⟨Z546,(R (R Z4916 u20 20) u84 84),Z546,Z546⟩,⟨(R u63 Z1568 63),(R (R Z5423 u91 91) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6448 u55 55),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3591⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5051 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1848 100),(R Z5739 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2783 62),Z6680,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4298 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,(R Z5193 u91 91),Z1087,Z1087⟩,⟨(R u57 Z2091 57),Z6008,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z7628 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4789,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),(R Z5322 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2277 100),Z6224,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3380⟩,⟨⟨(R u80 Z585 80),Z4938,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u1 Z1674 1),(R (R Z5469 u91 91) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2563,Z6506,Z2563,Z2563⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R (R Z5074 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5765 u109 109),Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),Z6713,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5082 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5779 u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2878,Z6759,Z2878,Z2878⟩⟩,⟨⟨Z259,(R Z4329 u91 91),Z259,Z259⟩,⟨Z1103,(R Z5200 u109 109),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6018,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z7679,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4795 u117 117),Z436,Z436⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5332 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2288 100),Z6244,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3388⟩,⟨⟨Z603,Z4947,Z603,Z603⟩,⟨(R u65 Z1698 65),(R Z5476 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6516,Z2585,Z2585⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R (R Z5105 u20 20) u84 84),Z907,Z907⟩,⟨Z1954,Z5814,Z1954,Z1954⟩,⟨(R Z2926 u116 116),Z6894,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4614,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5227 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z6068,Z2183,Z2183⟩,⟨(R u62 Z3191 62),(R (R Z7852 u55 55) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z479,(R Z4860 u109 109),Z479,Z479⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5376,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6368,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3489⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4974,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1746,(R Z5534 u109 109),Z1746,Z1746⟩,⟨Z2658,Z6604,Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4129 u20 20) u84 84) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5148 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),(R Z5864 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z7033 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4742,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5274,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2228,Z6120,Z2228,Z2228⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z515,(R Z4899 u117 117),Z515,Z515⟩,⟨(R Z1497 u94 94),Z5405,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z6414,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3545⟩,⟨⟨(R Z703 u94 94),(R Z5030 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u36 36),Z5712,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,Z6656,Z2738,Z2738⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4181 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2057 100),Z5974,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7290 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4769 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5304,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2248 48),Z6172,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335⟩,⟨⟨Z555,(R Z4922 u91 91),Z555,Z555⟩,⟨(R u96 Z1582 96),(R Z5454 u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2512 57),Z6468,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u71 Z749 71),(R (R Z5059 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),Z5745,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2792 62),Z6690,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z5086 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5784 u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2897,(R Z6817 u55 55),Z2897,Z2897⟩⟩,⟨⟨Z269,(R Z4350 u91 91),Z269,Z269⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z6026 u55 55),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),(R Z7822 u55 55),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z453,(R Z4802 u91 91),Z453,Z453⟩,⟨(R u28 Z1344 28),Z5337,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2306,Z6264,Z2306,Z2306⟩,Z3424⟩,⟨⟨Z620,(R Z4952 u91 91),Z620,Z620⟩,⟨(R u65 Z1704 65),(R (R Z5482 u91 91) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),(R Z6526 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4050 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u84 84),(R (R Z5110 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1963,(R Z5826 u109 109),Z1963,Z1963⟩,⟨(R Z2930 u116 116),Z6898,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4635 u109 109) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5259,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6081,Z2188,Z2188⟩,(R u126 Z3195 126)⟩,⟨⟨Z483,(R Z4868 u109 109),Z483,Z483⟩,⟨Z1455,Z5380,Z1455,Z1455⟩,⟨(R u62 Z2367 62),Z6380,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨Z661,Z5002,Z661,Z661⟩,⟨(R u100 Z1752 100),(R Z5551 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2663 u116 116),(R Z6622 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2010 71),Z5878,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7049,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5281 u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2234,Z6136,Z2234,Z2234⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z526,(R (R (R Z4906 u20 20) u84 84) u91 91),Z526,Z526⟩,⟨(R u62 Z1509 62),Z5410,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6430,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R Z5034 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1796 100),Z5719,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2744 u61 61),Z6664,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3800⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4246,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,(R (R Z5181 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u100 Z2069 100),Z5986,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7554,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4776 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2255 48),Z6192,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3353⟩,⟨⟨(R u28 Z566 28),(R Z4929 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5460 u91 91) u117 117),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u121 Z2535 121),Z6480,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u100 Z1866 100),(R Z5753 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2815 126),(R Z6700 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z5093 u20 20) u84 84) u91 91),Z864,Z864⟩,⟨Z1931,(R (R Z5792 u109 109) u117 117),Z1931,Z1931⟩,⟨(R Z2904 u64 64),Z6884,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z291,(R Z4559 u109 109),Z291,Z291⟩,⟨(R Z1124 u94 94),(R Z5212 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6032,Z2151,Z2151⟩,⟨(R Z3092 u64 64),(R Z7841 u55 55),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z461,(R Z4807 u91 91),Z461,Z461⟩,⟨Z1352,(R Z5365 u109 109),Z1352,Z1352⟩,⟨(R Z2318 u61 61),Z6280,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3441⟩,⟨⟨Z625,(R (R Z4958 u91 91) u109 109),Z625,Z625⟩,⟨(R Z1734 u36 36),(R (R Z5486 u91 91) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2613,Z6576,Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4091 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R (R Z5138 u20 20) u84 84),Z915,Z915⟩,⟨Z1973,(R (R Z5832 u109 109) u117 117),Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z6955,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5264 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z6094 u116 116),Z2198,Z2198⟩,(R u126 Z3201 126)⟩,⟨⟨Z487,Z4874,Z487,Z487⟩,⟨(R Z1469 u61 61),Z5387,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2394 126),Z6392,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩,⟨⟨(R u80 Z679 80),(R Z5013 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1756,(R Z5564 u109 109),Z1756,Z1756⟩,⟨Z2668,Z6636,Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4155 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5159 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5942,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z7223,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4759 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1222 96),(R Z5287 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,Z3320⟩,⟨⟨(R Z543 u91 91),(R (R Z4912 u20 20) u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1520 62),(R Z5420 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u48 Z2465 48),Z6440,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3582⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5047 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1817,(R (R Z5728 u109 109) u117 117),Z1817,Z1817⟩,⟨(R u62 Z2777 62),(R Z6672 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4282 u109 109),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1081,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1081,Z1081⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7622 u55 55),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4782,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R Z5318 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2271,Z6212,Z2271,Z2271⟩,Z3372⟩,⟨⟨(R u80 Z579 80),Z4934,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u1 Z1663 1),(R (R Z5465 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6492 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R (R Z5070 u20 20) u84 84),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5759,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2857,(R Z6708 u55 55),Z2857,Z2857⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1948,Z5805,Z1948,Z1948⟩,⟨Z2914,Z6889,Z2914,Z2914⟩⟩,⟨⟨(R Z296 u69 69),Z4582,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,(R (R Z5218 u91 91) u117 117),Z1129,Z1129⟩,⟨Z2162,Z6052,Z2162,Z2162⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7847 u55 55),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z472,Z4850,Z472,Z472⟩,⟨(R u28 Z1398 28),Z5370,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6356,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3447⟩,⟨⟨(R Z646 u69 69),(R Z4964 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1740 100),(R (R Z5499 u91 91) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2634 u55 55),Z6588,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4123 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z5143 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z5857 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4722,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5269 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z6100 u55 55),Z2212,Z2212⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,(R Z4881 u109 109),Z491,Z491⟩,⟨Z1484,(R (R Z5393 u109 109) u117 117),Z1484,Z1484⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6402,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3524⟩,⟨⟨Z685,Z5018,Z685,Z685⟩,⟨Z1765,(R Z5581 u117 117),Z1765,Z1765⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6646 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7263 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1231 u84 84),(R Z5299 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,(R Z6162 u116 116),Z2242,Z2242⟩,Z3324⟩,⟨⟨Z548,(R (R (R Z4917 u20 20) u84 84) u117 117),Z548,Z548⟩,⟨(R u63 Z1571 63),(R Z5425 u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6450,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3594⟩,⟨⟨(R u71 Z742 71),(R Z5052 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1849 100),Z5740,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2786 62),(R Z6682 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5194,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z6010,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7629 u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4790,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R Z5323 u91 91) u117 117),Z1305,Z1305⟩,⟨Z2278,(R Z6226 u116 116),Z2278,Z2278⟩,Z3382⟩,⟨⟨(R u80 Z590 80),Z4941,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1675 1),(R Z5470 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2572,Z6508,Z2572,Z2572⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R (R Z5077 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z5766 u109 109),Z1885,Z1885⟩,⟨(R Z2874 u117 117),Z6731,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5083 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5780,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2890,Z6760,Z2890,Z2890⟩⟩,⟨⟨Z263,(R Z4331 u91 91),Z263,Z263⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6020,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z7729 u55 55),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4796,Z440,Z440⟩,⟨(R Z1339 u94 94),Z5334,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2291 u112 112),Z6248,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3390⟩,⟨⟨Z609,(R Z4948 u117 117),Z609,Z609⟩,⟨(R u65 Z1700 65),(R (R Z5477 u91 91) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2586,Z6518,Z2586,Z2586⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R Z5106 u20 20) u84 84),Z908,Z908⟩,⟨Z1955,(R Z5823 u109 109),Z1955,Z1955⟩,⟨(R Z2927 u116 116),Z6895,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4630 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5230,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,(R u62 Z3192 62)⟩,⟨⟨Z480,Z4862,Z480,Z480⟩,⟨Z1447,Z5377,Z1447,Z1447⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6370,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3495⟩,⟨⟨Z652,(R Z4975 u117 117),Z652,Z652⟩,⟨(R u100 Z1749 100),Z5540,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2660 u116 116),Z6610,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7035 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4743 u109 109),Z334,Z334⟩,⟨(R Z1205 u20 20),Z5275,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2230,Z6124,Z2230,Z2230⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z517,Z4901,Z517,Z517⟩,⟨(R Z1498 u94 94),Z5406,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6416,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3546⟩,⟨⟨Z705,(R Z5031 u109 109),Z705,Z705⟩,⟨Z1791,(R Z5713 u117 117),Z1791,Z1791⟩,⟨(R (R Z2740 u55 55) u61 61),Z6658,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4182 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5178 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2059,Z5976,Z2059,Z2059⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7292 u55 55) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4773,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2249 48),Z6182,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3337⟩,⟨⟨(R u28 Z556 28),Z4923,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5455 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6472,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u71 Z751 71),(R (R Z5062 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1859 100),(R Z5747 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),Z6692,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨(R (R Z2899 u55 55) u64 64),Z6866,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨Z270,(R Z4407 u117 117),Z270,Z270⟩,⟨Z1115,Z5206,Z1115,Z1115⟩,⟨(R Z2131 u109 109),(R Z6028 u55 55),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7824,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z456,(R Z4803 u91 91),Z456,Z456⟩,⟨(R u28 Z1346 28),Z5338,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,Z3425⟩,⟨⟨Z621,(R Z4955 u91 91),Z621,Z621⟩,⟨Z1706,(R (R Z5483 u91 91) u109 109),Z1706,Z1706⟩,⟨(R Z2610 u116 116),(R Z6530 u55 55),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4067,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z912 u84 84),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1965,(R (R Z5828 u109 109) u117 117),Z1965,Z1965⟩,⟨(R u57 Z2933 57),(R Z6899 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4639 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5260 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,(R u126 Z3197 126)⟩,⟨⟨Z484,Z4870,Z484,Z484⟩,⟨Z1458,(R Z5382 u109 109),Z1458,Z1458⟩,⟨(R u62 Z2368 62),Z6382,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨(R Z675 u16 16),Z5006,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1753 100),Z5557,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2664 u116 116),(R Z6628 u55 55),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4150 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5154 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z5890,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7160,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4754 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1210 96),Z5282,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z532,(R (R Z4907 u20 20) u84 84),Z532,Z532⟩,⟨(R u62 Z1510 62),(R Z5412 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6432,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R Z5043 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1797 100),(R Z5721 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z6666 u116 116),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4270,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1078,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1078,Z1078⟩,⟨Z2072,Z5996,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7558,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4778,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z5313 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z6198,Z2258,Z2258⟩,Z3355⟩,⟨⟨(R u80 Z573 80),Z4931,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5461 u91 91),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u121 Z2541 121),Z6484,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u80 Z795 80),(R (R Z5067 u20 20) u84 84),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5755,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6702 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z882,Z882⟩,⟨Z1936,(R Z5793 u109 109),Z1936,Z1936⟩,⟨Z2907,Z6885,Z2907,Z2907⟩⟩,⟨⟨Z293,Z4570,Z293,Z293⟩,⟨(R Z1126 u94 94),(R Z5213 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,Z6036,Z2157,Z2157⟩,⟨(R Z3118 u116 116),(R (R Z7842 u55 55) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z467,(R Z4810 u91 91),Z467,Z467⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨(R Z2319 u61 61),Z6284,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3443⟩,⟨⟨Z628,(R Z4960 u91 91),Z628,Z628⟩,⟨(R Z1735 u36 36),(R Z5494 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2623,Z6580,Z2623,Z2623⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4107 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z916 u84 84),(R (R Z5139 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1974,(R (R Z5833 u109 109) u117 117),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z6956,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4713 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5265,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R Z6096 u116 116),Z2200,Z2200⟩,(R u126 Z3202 126)⟩,⟨⟨Z488,(R Z4877 u109 109),Z488,Z488⟩,⟨(R Z1470 u61 61),Z5388,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6394 u116 116),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3519⟩,⟨⟨(R u80 Z680 80),Z5015,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1757,(R Z5573 u117 117),Z1757,Z1757⟩,⟨Z2671,Z6638,Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4158 u20 20) u84 84) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5160 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z5950 u55 55),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z7224,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4760 u20 20) u84 84) u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u96 Z1223 96),(R (R Z5288 u109 109) u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2239,Z6152,Z2239,Z2239⟩,Z3321⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1553,(R Z5421 u91 91),Z1553,Z1553⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6442 u116 116),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3585⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5048,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1845 100),(R Z5729 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2780 62),Z6674,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4283 u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1082,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6004,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z7624,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4784 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1299 28),(R (R Z5319 u91 91) u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2272,Z6216,Z2272,Z2272⟩,Z3373⟩,⟨⟨Z581,Z4935,Z581,Z581⟩,⟨(R u1 Z1666 1),(R Z5467 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,Z3647⟩,⟨⟨(R (R u80 Z806 80) u112 112),(R (R Z5071 u20 20) u84 84),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨Z1871,(R Z5762 u109 109),Z1871,Z1871⟩,⟨Z2858,(R (R Z6710 u55 55) u116 116),Z2858,Z2858⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R (R Z5099 u20 20) u84 84) u91 91),Z895,Z895⟩,⟨Z1949,(R Z5807 u117 117),Z1949,Z1949⟩,⟨Z2920,Z6890,Z2920,Z2920⟩⟩,⟨⟨(R Z297 u69 69),Z4602,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1132 7),(R Z5219 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7848 u55 55) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z473,(R Z4851 u109 109),Z473,Z473⟩,⟨(R u28 Z1404 28),Z5371,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2354 62),Z6358,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4969,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u100 Z1741 100),(R (R Z5503 u91 91) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2635 u55 55),Z6592,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4125 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7024,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4733 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨Z2220,Z6104,Z2220,Z2220⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z492,Z4892,Z492,Z492⟩,⟨Z1487,(R Z5394 u109 109),Z1487,Z1487⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6404,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3528⟩,⟨⟨(R u80 Z689 80),Z5019,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1787 u36 36),(R Z5582 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6650 u55 55),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4171 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1060,Z1060⟩,⟨Z2030,Z5960,Z2030,Z2030⟩,⟨(R u121 Z2964 121),Z7275,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4765 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5300,Z1235,Z1235⟩,⟨(R u48 Z2243 48),(R Z6164 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3325⟩,⟨⟨(R u28 Z549 28),(R (R Z4918 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 Z1572 63),(R Z5426 u91 91),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6452,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3595⟩,⟨⟨(R u71 Z745 71),Z5054,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),Z5741,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z2787 62),(R Z6684 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4303,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,Z5197,Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z6012,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7631 u55 55),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4791 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5324 u91 91),Z1313,Z1313⟩,⟨(R u100 Z2282 100),(R Z6228 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3384⟩,⟨⟨(R Z596 u92 92),Z4942,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1692 65),(R Z5471 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R (R Z5078 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5775 u117 117),Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z6743,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5781,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2891,Z6761,Z2891,Z2891⟩⟩,⟨⟨Z267,(R Z4333 u91 91),Z267,Z267⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6022 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R (R Z7732 u55 55) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z447,Z4797,Z447,Z447⟩,⟨(R (R Z1340 u92 92) u94 94),Z5335,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2297,Z6252,Z2297,Z2297⟩,Z3412⟩,⟨⟨Z615,Z4949,Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z5478 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6522,Z2605,Z2605⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4018 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R (R Z5107 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨Z1957,(R (R Z5824 u109 109) u117 117),Z1957,Z1957⟩,⟨Z2928,Z6896,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4633 u109 109) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5233,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z6076,Z2186,Z2186⟩,(R u62 Z3193 62)⟩,⟨⟨Z481,(R Z4864 u117 117),Z481,Z481⟩,⟨Z1449,(R Z5378 u117 117),Z1449,Z1449⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6374,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3498⟩,⟨⟨Z657,Z4976,Z657,Z657⟩,⟨(R u100 Z1750 100),(R Z5547 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2661 u116 116),Z6618,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5151 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R Z5869 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R (R Z7036 u55 55) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4751 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u32 32),(R Z5277 u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2232,Z6126,Z2232,Z2232⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z519,(R (R Z4904 u20 20) u84 84),Z519,Z519⟩,⟨Z1499,(R Z5408 u117 117),Z1499,Z1499⟩,⟨(R (R Z2449 u109 109) u112 112),Z6424,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R Z5032 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),Z5715,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2741 u55 55) u61 61),Z6660,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3794⟩⟩,⟨⟨⟨Z141,(R (R Z4183 u20 20) u84 84),Z141,Z141⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2062 100),Z5980,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7543,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4774,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5307 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,Z6184,Z2252,Z2252⟩,Z3351⟩,⟨⟨(R u28 Z560 28),Z4926,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5456 u91 91) u109 109),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u57 Z2524 57),Z6476,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3611⟩,⟨⟨(R u80 Z785 80),(R (R Z5063 u20 20) u84 84),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u100 Z1862 100),(R Z5748 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2812 126),(R Z6694 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5790 u109 109),Z1925,Z1925⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6881 u116 116),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z287,Z4546,Z287,Z287⟩,⟨Z1121,(R Z5208 u91 91),Z1121,Z1121⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,⟨Z3071,(R Z7826 u55 55),Z3071,Z3071⟩⟩,⟨⟨Z458,(R Z4804 u91 91),Z458,Z458⟩,⟨(R u28 Z1347 28),Z5363,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,Z3427⟩,⟨⟨Z623,(R Z4956 u91 91),Z623,Z623⟩,⟨Z1712,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1712,Z1712⟩,⟨Z2611,(R Z6532 u55 55),Z2611,Z2611⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R Z5112 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,(R Z5829 u109 109),Z1971,Z1971⟩,⟨(R u57 Z2935 57),(R Z6900 u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4642 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5262,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6084,Z2194,Z2194⟩,(R u126 Z3198 126)⟩,⟨⟨Z485,Z4871,Z485,Z485⟩,⟨Z1461,Z5384,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6386,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨(R u100 Z1754 100),(R Z5561 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2665,Z6632,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4151 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R (R Z5155 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z5926,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z7171 u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4757 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z5283,Z1212,Z1212⟩,⟨Z2236,Z6144,Z2236,Z2236⟩,Z3318⟩,⟨⟨(R Z540 u91 91),(R (R Z4910 u20 20) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u62 Z1518 62),(R Z5413 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6434,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3568⟩,⟨⟨(R u7 Z723 7),Z5044,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1799 100),Z5723,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2772,(R Z6668 u116 116),Z2772,Z2772⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4274,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1079,(R (R Z5184 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u100 Z2075 100),Z5998,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7602,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4780 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R Z5316 u91 91),Z1288,Z1288⟩,⟨(R u48 Z2261 48),Z6200,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3357⟩,⟨⟨Z574,Z4932,Z574,Z574⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5462 u91 91),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 Z2542 121),(R Z6486 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R (R Z5068 u20 20) u84 84),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5757 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2818 126),(R Z6704 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1937,(R Z5794 u109 109),Z1937,Z1937⟩,⟨Z2912,Z6887,Z2912,Z2912⟩⟩,⟨⟨(R Z294 u69 69),(R Z4575 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1127 u94 94),(R (R Z5214 u91 91) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z6040,Z2159,Z2159⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7845 u55 55),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z469,(R Z4811 u91 91),Z469,Z469⟩,⟨Z1359,Z5368,Z1359,Z1359⟩,⟨(R Z2320 u61 61),(R Z6288 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3445⟩,⟨⟨Z631,(R (R Z4962 u91 91) u117 117),Z631,Z631⟩,⟨(R Z1736 u36 36),(R (R Z5495 u91 91) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2629,Z6584,Z2629,Z2629⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4121 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R (R Z5140 u20 20) u84 84) u109 109),Z932,Z932⟩,⟨Z1975,(R Z5835 u109 109),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6957 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4714 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z6097 u55 55),Z2207,Z2207⟩,(R u126 Z3204 126)⟩,⟨⟨Z489,(R (R Z4879 u109 109) u117 117),Z489,Z489⟩,⟨(R Z1471 u61 61),(R Z5391 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2401,(R Z6398 u55 55),Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u80 Z682 80),Z5016,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1758,Z5574,Z1758,Z1758⟩,⟨Z2677,Z6642,Z2677,Z2677⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5162 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7225 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4762 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R Z5289 u109 109),Z1224,Z1224⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,Z3322⟩,⟨⟨(R Z545 u91 91),(R (R Z4915 u20 20) u84 84),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u63 Z1566 63),(R Z5422 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z6446 u55 55),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5049,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1846 100),(R Z5730 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2781 62),Z6678,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4290,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1084,(R (R Z5190 u20 20) u84 84),Z1084,Z1084⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7626 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4788,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),(R Z5321 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2276 100),Z6220,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3375⟩,⟨⟨(R u80 Z583 80),(R Z4937 u91 91),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1672 1),(R Z5468 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2561,Z6502,Z2561,Z2561⟩,Z3649⟩,⟨⟨Z811,(R (R (R Z5073 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨Z1877,(R (R Z5764 u109 109) u117 117),Z1877,Z1877⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6712 u55 55) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R (R Z5100 u20 20) u84 84) u91 91),Z897,Z897⟩,⟨Z1951,(R Z5811 u117 117),Z1951,Z1951⟩,⟨Z2924,Z6892,Z2924,Z2924⟩⟩,⟨⟨(R Z298 u69 69),(R Z4606 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),(R Z5220 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6058,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7850 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z476,(R Z4855 u117 117),Z476,Z476⟩,⟨(R u28 Z1410 28),Z5373,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2356 62),Z6360,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z4971 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1743,(R (R Z5504 u91 91) u117 117),Z1743,Z1743⟩,⟨Z2651,(R Z6596 u116 116),Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4126 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z5145 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),Z5860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z7030 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4736 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,Z5272,Z1198,Z1198⟩,⟨Z2224,Z6108,Z2224,Z2224⟩,(R u63 Z3230 63)⟩,⟨⟨Z503,Z4896,Z503,Z503⟩,⟨(R Z1495 u94 94),(R Z5395 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6406,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3531⟩,⟨⟨(R u80 Z691 80),(R Z5021 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1788 u36 36),(R Z5709 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6652 u55 55),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u48 Z2044 48),Z5964,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7280,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4766 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z6166 u55 55),Z2245,Z2245⟩,Z3326⟩,⟨⟨Z550,(R (R Z4919 u20 20) u84 84),Z550,Z550⟩,⟨(R Z1574 u32 32),(R (R Z5427 u91 91) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R (R Z5057 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1853 100),(R Z5743 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2789 62),(R Z6686 u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4306,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨(R u57 Z2097 57),Z6014,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7632 u55 55) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5325 u91 91),Z1322,Z1322⟩,⟨(R u100 Z2283 100),(R Z6232 u55 55),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3385⟩,⟨⟨Z599,(R Z4944 u109 109),Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6512,Z2581,Z2581⟩,Z3666⟩,⟨⟨(R u65 Z840 65),(R (R Z5079 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5776,Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z6744,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35343 ok35343)
