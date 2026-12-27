import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39101 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 990879889489084564) (lf 7822239228152575868956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325103) (lf 1117009263874195540) (lf 12819325103) (lf 12819325103)) (node (lf 9445746396616225063072) (lf 8191029983444245594120) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 221195) (lf 3391845) (lf 221195) (lf 221195)) (node (lf 12148121765) (lf 9150422824656682041388) (lf 12148121765) (lf 12148121765)) (node (lf 14564253833) (lf 9150639028225121796196) (lf 14564253833) (lf 14564253833)) (node (lf 197920146923622) (lf 7969849205141493235732) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 5570224147) (lf 13690830855) (lf 5570224147) (lf 5570224147)) (node (lf 11068316684945203691532) (lf 112162266251316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040730831) (lf 134700107366420) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 118754235842608) (lf 991349) (lf 991349))) (node (node (lf 18143619768329) (lf 837753099614896152) (lf 18143619768329) (lf 18143619768329)) (node (lf 134152566636692) (lf 1116992771199811638) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769431) (lf 138001460478000) (lf 66526963769431) (lf 66526963769431)) (lf 3318163))) (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 8265096193911231774748) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290339) (lf 1026915279752052780) (lf 12282290339) (lf 12282290339)) (node (lf 58829979607107) (lf 1130484879457419272) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498250) (lf 8191102048734865047574) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801122323) (lf 1117021359509012586) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 1008905279020679220) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1130493676758532122) (lf 14027448525) (lf 14027448525)) (node (lf 7986798647) (lf 1071978764487688286) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394327) (lf 8634031073187070640152) (lf 119307817394327) (lf 119307817394327)) (node (lf 135801968320663) (lf 9150503897146556252218) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554264) (lf 1130517868430622782) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837687255184) (lf 128653330300956) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11953940561512599404548) (lf 15301640278) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074083391570215076) (lf 7453160222693544607756) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 8634103141776224976940) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 1130534357481406472) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 8191291202118238208026) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190661) (lf 6715389545532692463640) (lf 99516071190661) (lf 99516071190661)) (node (lf 167129056133136) (lf 128654940913716) (lf 167129056133136) (lf 167129056133136)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (lf 2056379)) (node (node (lf 50031738707987) (lf 8486511163792654336024) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 125356808634426) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (lf 3244315))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 7527091331768779194412) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 15435874394) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 936825695286984716) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957257) (lf 1008889885857349643) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 8633895980591412068404) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 999876090942701580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 999890383049981990) (lf 2023669) (lf 2023669))) (node (node (lf 47832447000599) (lf 810731501850624024) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 954863182601158710) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 1130517866820010022) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 210014640652382)) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 13690945612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1071978764957499486) (lf 53332287299617) (lf 53332287299617)) (lf 3260709)))) (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 2214846491) (lf 8633895967397272535068) (lf 2214846491) (lf 2214846491)) (node (lf 1556640) (lf 1053958868151517268) (lf 1556640) (lf 1556640)) (node (lf 6778806339) (lf 8191075019440519381000) (lf 6778806339) (lf 6778806339))) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369412773) (lf 8633995055385167888428) (lf 15369412773) (lf 15369412773)) (node (lf 14564335753) (lf 136355146301546) (lf 14564335753) (lf 14564335753)) (node (lf 61030076801067) (lf 7969930269934786052116) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10403094675) (lf 123151745466379) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 8265096207105371308084) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1130493676490096662) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 972881980096708670) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346057) (lf 9150422813661565763608) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309031) (lf 123157516910646) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332377) (lf 134703730999344) (lf 53332287332377) (lf 53332287332377)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884652048) (lf 1008892084881113116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 123151745499222) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453732493) (lf 3359091) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503646887) (lf 1116987273641639980) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444022773874507946) (lf 7453367393773962166294) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46731190509573) (lf 6641530511643681980440) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449600047) (lf 1116991671688183860) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1130507970409906202) (lf 14027432081) (lf 14027432081)) (lf 16577781943)) (node (node (lf 119307817394313) (lf 1008889885857857560) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 9150539925943575281722) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275530) (lf 1130514570298343492) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 6862999537914772619308) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 15704342614) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273482279) (lf 8191048000041778364428) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695889) (lf 3441021) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 126455380754476) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 1130485979237498892) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 999883786651680794) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670533) (lf 774702704563159064) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 137999715532836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056429)) (node (node (lf 85232590957988797898440714) (lf 126454038577176) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 128655343566906) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087639) (lf 138002266128458) (lf 6376087639) (lf 6376087639)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 16643981402) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 8781650055176219508748) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 94567060422700) (lf 9731940489) (lf 9731940489)) (node (lf 1053944579064430763) (lf 7822257255745224917044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465223) (lf 1130485979774369812) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 8191291208715307974694) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279848181766) (lf 8633886957998994522136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 1130534359494672422) (lf 52232775720983) (lf 52232775720983)) (lf 17249018081)) (node (node (lf 10478020867438799962132) (lf 6715425576528734748700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074925) (lf 9150593979034708475980) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 5460866824533992112136) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3227961) (lf 548875) (lf 548875)) (node (lf 2080595991) (lf 8412553052910864777244) (lf 2080595991) (lf 2080595991)) (node (lf 2097312) (lf 8634085149367948017748) (lf 2097312) (lf 2097312)) (node (lf 7181459523) (lf 7674728314962298044424) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000834017453136398098442) (lf 3309929) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229436549) (lf 954857685043019820) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760544960648) (lf 137999850315814) (lf 118760544960648) (lf 118760544960648)) (node (lf 1630363545429098538) (lf 8781650059574266019860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013723795) (lf 1106010) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 9150539922645040398388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1130507970141470742) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8191327254005001420868) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 8633995044390051610648) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 138003205521456) (lf 136904298930389) (lf 136904298930389)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 1035913683048022044) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 737366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604255219359170628) (lf 7305577262904345001996) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 1053936877918961708) (lf 11208532105) (lf 11208532105)) (node (lf 129206509461699) (lf 1130512367248523272) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676941) (lf 8191327228716233981974) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190675) (lf 702645110525100056) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (lf 8121147481)) (node (node (lf 972865490711134344) (lf 10201251864) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623129) (lf 1035930175722405946) (lf 8120623129) (lf 8120623129)) (node (lf 12765570287405265141786) (lf 134703328591940) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (node (lf 6644129827) (lf 810742496966901804) (lf 6644129827) (lf 6644129827)) (node (lf 15369609413) (lf 1053965465221333082) (lf 15369609413) (lf 15369609413)) (node (lf 65427989127207) (lf 747674510937079820) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 113261375783046) (lf 3359103) (lf 113261375783046) (lf 113261375783046)) (node (lf 90068884532267569981440010) (lf 136350985551916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 1130494775330652172) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 972865487422292000) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822122132367603810436) (lf 8486276976612030644248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840787) (lf 9150422830154240180278) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 134701181108260) (lf 119311307530389) (lf 119311307530389)) (lf 2105565)) (node (node (lf 10470252690) (lf 136349643374616) (lf 10470252690) (lf 10470252690)) (node (lf 11584825526706189451290) (lf 8634031101774372962380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1835231) (lf 134704133898320) (lf 1835231) (lf 1835231)) (lf 3244321))) (node (node (node (lf 1188963496369373188) (lf 3490139) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10773348927599370608674) (lf 9150404810258172526636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 675621314945531924) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14026940553) (lf 12080021511) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 8412553066105004310580) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1130494775867523092) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 972870983906361386) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 7822239225953552613400) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094074901) (lf 1035927976699150390) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 1130512369530224682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075)) (node (node (lf 88521223397525) (lf 810733700605444124) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 9150639015030982262860) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 5534689829625983565832) (lf 123709890961569) (lf 123709890961569)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596055) (lf 112160655638556) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 125358553464916) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 972852293282758664) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3441003) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 116559775957036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 138002266234954) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962059) (lf 8191048005539336503318) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 1035926877187522612) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252525584) (lf 1130525562327777302) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147447) (lf 8191327257303536304202) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929301) (lf 954846689926742040) (lf 88520954929301) (lf 88520954929301)) (node (lf 100617327796375) (lf 128655075131446) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026649) (lf 138004682096688) (lf 136903762026649) (lf 136903762026649)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 10805780625) (lf 123155772080156) (lf 10805780625) (lf 10805780625)) (node (lf 55531042086981) (lf 1053965465221333078) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 8191020978444014092300) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647179) (lf 3449251) (lf 647179) (lf 647179)) (node (lf 11141415048) (lf 8634085127377715462188) (lf 11141415048) (lf 11141415048)) (node (lf 128656552321218) (lf 1130522262853320712) (lf 128656552321218) (lf 128656552321218)) (node (lf 1957999) (lf 8191075029336124031002) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 8633778871607937433624) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 9150611980239078457396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839151171) (lf 1130534358689366042) (lf 5839151171) (lf 5839151171)) (lf 140754200477940)) (node (node (lf 50029859676187) (lf 1053925882802683928) (lf 50029859676187) (lf 50029859676187)) (node (lf 171531867439128) (lf 1053944574500356154) (lf 171531867439128) (lf 171531867439128)) (node (lf 14832804045) (lf 1130522267014070342) (lf 14832804045) (lf 14832804045)) (lf 3277079))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 12013838499) (lf 8633886968994110799916) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1053967664244621402) (lf 15369543813) (lf 15369543813)) (node (lf 65428391780391) (lf 972854491231944716) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 3288473613) (lf 3506559) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 819754093999734836) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 1130507969470382092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 972867685371478052) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 6715425574329711493144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 8633995060882726027318) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1130507971215212582) (lf 119311307415701) (lf 119311307415701)) (lf 1153058959936815324)) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 1035940071327055948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 134704670769240) (lf 1843297) (lf 1843297)) (lf 3522851))) (node (node (node (lf 10268844169) (lf 3440993) (lf 10268844169) (lf 10268844169)) (node (lf 15369281699) (lf 8264979109117012951084) (lf 15369281699) (lf 15369281699)) (node (lf 14564253893) (lf 9150639026026098540640) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720617126) (lf 765693307493105684) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1130512368053829652) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 972870984980430890) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 8633895965198249279512) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1008906378532306998) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1130525563669954602) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309039) (lf 1026937269984608340) (lf 4228309039) (lf 4228309039)) (node (lf 8302034753247350751392) (lf 8781316786604770230280) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 990879889489084556) (lf 819740899860201500) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292335) (lf 1008922871206723668) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 675614717875765256) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3424613) (lf 352267) (lf 352267)) (node (lf 11611185285) (lf 7822338316140471222316) (lf 11611185285) (lf 11611185285)) (node (lf 14564335813) (lf 136354743648356) (lf 14564335813) (lf 14564335813)) (node (lf 197920146923620) (lf 8781505944386189901844) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 3422773267) (lf 1035944469373550599) (lf 3422773267) (lf 3422773267)) (node (lf 11068316686594672459788) (lf 9150503893848021368884) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893198023) (lf 137998642249748) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 122052770775088) (lf 958565) (lf 958565))) (node (node (lf 2214797335) (lf 8412553050711841521688) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 138001863180336) (lf 53332287348761) (lf 53332287348761)) (lf 3326211))) (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 8486457122796149047324) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 128657088397396) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 5903624713299868942348) (lf 15772442819) (lf 15772442819))) (node (node (lf 774704907479523460) (lf 3309935) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515811) (lf 1035922479141011500) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498218) (lf 8191120063133374562326) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 1026919677798596660) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1130494776270176282) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 119307280507017) (lf 116558433779736) (lf 119307280507017) (lf 119307280507017)) (node (lf 855784546461073558) (lf 954865381355978810) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905947) (lf 1130525565012131902) (lf 52232909905947) (lf 52232909905947)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 9150638988642703196188) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1053968763756265558) (lf 13758931139) (lf 13758931139)) (node (lf 1099008066820014244) (lf 7674521151578461880332) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81605370723245044590002182) (lf 3375485) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 125355869110316) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 666609718516678668) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 8191327230915257237530) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235077) (lf 6862963498122637312024) (lf 117108257235077) (lf 117108257235077)) (node (lf 167129056116752) (lf 9150639001836842729524) (lf 167129056116752) (lf 167129056116752)) (node (lf 116562394103954) (lf 1130534359092019232) (lf 116562394103954) (lf 116562394103954)) (lf 958525)) (node (node (lf 85231410240267290920763402) (lf 123155503644696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 9150611983537613340730) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 1130517869235929162) (lf 53332690034775) (lf 53332690034775)) (lf 3277083))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 7822239236948668891180) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1117019159478976602) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8191327223218675843084) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 1053925884748972056) (lf 3288604689) (lf 3288604689)) (node (lf 837765199746654370) (lf 100067638165556) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854109071898083468) (lf 1130525561656688652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 7969849215037097885734) (lf 2056437) (lf 2056437))) (node (node (lf 84022336846697872777953286) (lf 8264952076524132401176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 8265096208204882935862) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1130522264866586662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 210014640652350)) (node (node (lf 33537051025429) (lf 8633850931400998748188) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 1117004865827717196) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457315920) (lf 1130534363252768862) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (node (lf 2097342) (lf 14227816532) (lf 2097342) (lf 2097342)) (node (lf 6778806307) (lf 720650714149552136) (lf 6778806307) (lf 6778806307))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 118761216065732) (lf 137998105485324) (lf 118761216065732) (lf 118761216065732)) (node (lf 61030076604459) (lf 8191327227616722354196) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 126450683002891) (lf 12013707411) (lf 12013707411)) (node (lf 95119165653132) (lf 8412670159695316156468) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714439) (lf 1130494776001740822) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 8781623061066245931070) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 7822338305145354944536) (lf 5972893719) (lf 5972893719)) (node (lf 4228309015) (lf 9150593966940080570422) (lf 4228309015) (lf 4228309015)) (node (lf 66526426865689) (lf 138002265882672) (lf 66526426865689) (lf 66526426865689)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 10625756950164884619280) (lf 1035913683047989276) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 125351037190230) (lf 15235342531) (lf 15235342531)) (node (lf 57731139264581) (lf 666609713886167052) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 918828892453707908) (lf 3391859) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875298467) (lf 1008900880974168108) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 134699301601288) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726117) (lf 7674728322658879438870) (lf 15906726117) (lf 15906726117))) (node (node (lf 46732801187861) (lf 6715317487938654404632) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 8412724202890844700724) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1130511268944838682) (lf 123709085556881) (lf 123709085556881)) (lf 136356019617974)) (node (node (lf 720660063086346376) (lf 1026904284635775000) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 102260621885498) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275482) (lf 1130517868833275972) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (node (lf 3422871587) (lf 7527082324569524437036) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 1117021358502264918) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391796839) (lf 7969732107153134878732) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1130488178260787212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407344877774) (lf 7969903254934091546656) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136348821) (lf 774702704831594520) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 8486340043499488362550) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 1130507971080994852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056413)) (node (node (lf 85232590957989897410068490) (lf 9150620972045170425880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834534455804051498) (lf 9150639005135377612858) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376087631) (lf 1130534361910591562) (lf 6376087631) (lf 6376087631)) (lf 3490077))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511622) (lf 8486529217773582450784) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 5903633724897170210836) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 819754091852234763) (lf 10805715085) (lf 10805715085)) (node (lf 1053944578930204834) (lf 837768492509249588) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6376005711) (lf 1130488178797658132) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 8191327237512327004198) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 98966247473176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 9150539923744552026166) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 138000118186026) (lf 48934106488855) (lf 48934106488855)) (lf 2105593)) (node (node (lf 10478020867438799962124) (lf 6862999529118679597084) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 125358016593996) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 7231754255613330292744) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3277113) (lf 286739) (lf 286739)) (node (lf 4228112411) (lf 8633913981795782049820) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 7674755336560062316552) (lf 7181459491) (lf 7181459491))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761216065672) (lf 16845283376) (lf 118761216065672) (lf 118761216065672)) (node (lf 1630361895557480490) (lf 1071938082557460500) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 737291) (lf 14161207443) (lf 14161207443)) (node (lf 129753983254668) (lf 98962087002164) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750412365) (lf 1130512368188047382) (lf 53331750412365) (lf 53331750412365)) (node (lf 991351) (lf 8781650085962545086532) (lf 991351) (lf 991351))) (node (node (lf 2214797321) (lf 112160387203096) (lf 2214797321) (lf 2214797321)) (node (lf 65425170161703) (lf 8634112154473037873206) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493337) (lf 138003608223792) (lf 123709622493337) (lf 123709622493337)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 10469720092) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 136347495645270) (lf 1613893) (lf 1613893)) (node (lf 13134604255219359170596) (lf 7453151215494289850380) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (node (lf 11141415048) (lf 11543461932) (lf 11141415048) (lf 11141415048)) (node (lf 113263389532354) (lf 1130514566271811592) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676909) (lf 972859989864153110) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 702645110793535512) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1130522264061280282) (lf 5839167571) (lf 5839167571)) (lf 8121032793)) (node (node (lf 972865490711117960) (lf 1116976278525362200) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120606745) (lf 12482953274) (lf 8120606745) (lf 8120606745)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 87650737709102135901454371) (lf 8264952087519248678956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13758931077) (lf 15033172058) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 7969759128750899150860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 6863008549512073887796) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1130496974353940492) (lf 121509793849541) (lf 121509793849541)) (node (lf 1076488969238724782) (lf 999887085186564128) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230220957885309074) (lf 8633850929201975492632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 92484965266054652776169490) (lf 7822338321638029361206) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510330785989) (lf 1130534359360454692) (lf 121510330785989) (lf 121510330785989)) (lf 2007277)) (node (node (lf 12483526811) (lf 6641602571436743295004) (lf 12483526811) (lf 12483526811)) (node (lf 105015911276715) (lf 116561923440716) (lf 105015911276715) (lf 105015911276715)) (node (lf 15034212558) (lf 1130534362313244752) (lf 15034212558) (lf 15034212558)) (lf 3277089))) (node (node (node (lf 1188963496839159814) (lf 3318163) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10773348923200854310916) (lf 7822257251347178405932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 126458870415456) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846502) (lf 738671709728833556) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (node (lf 33538393350187) (lf 8486340042399976734772) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 1130496974890811412) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 93465468076074) (lf 2056419) (lf 2056419))) (node (node (lf 819738705199775878) (lf 819738700836945944) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557072917) (lf 1053942375477067830) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 1130514568553513002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 88521223397517) (lf 810733700873879580) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 136353133035596) (lf 4228341815) (lf 4228341815)) (node (lf 123709890896033) (lf 5903624711100845686792) (lf 123709890896033) (lf 123709890896033)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150611997831264501844) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 999873891047030792) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192639614982) (lf 9150539918246993887276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829040083011) (lf 138003608412254) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411962027) (lf 8191075027137100775446) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1053941275965440052) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 137998776467478) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 999917871512141912) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 8265096191712208519192) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 9150639002936354357302) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1130511271360757822) (lf 16711950553) (lf 16711950553)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 125354795368476) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412128261) (lf 15033172054) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820260036) (lf 666609717644263436) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 253959) (lf 3473785) (lf 253959) (lf 253959)) (node (lf 1360008) (lf 123156845821996) (lf 1360008) (lf 1360008)) (node (lf 128656686538946) (lf 1130525561388253192) (lf 128656686538946) (lf 128656686538946)) (node (lf 7449960551) (lf 8191102050933888303130) (lf 7449960551) (lf 7449960551))) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (node (lf 167129056133164) (lf 8634112153373526245428) (lf 167129056133164) (lf 167129056133164)) (node (lf 5839151123) (lf 1130496975696117792) (lf 5839151123) (lf 5839151123)) (lf 136905708437720)) (node (node (lf 50031738724379) (lf 10201284632) (lf 50031738724379) (lf 50031738724379)) (node (lf 171531867422744) (lf 12482986042) (lf 171531867422744) (lf 171531867422744)) (node (lf 14832803997) (lf 1130525565549002822) (lf 14832803997) (lf 14832803997)) (lf 3293463))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 15235063971) (lf 98967589650476) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 15301640282) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 76972793659404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 954846689523597319) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 8264961099116549947444) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 90166933192740) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1130511269750145062) (lf 121510330671253) (lf 121510330671253)) (lf 7986864191)) (node (node (lf 18143888236565) (lf 774704903586414620) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 13690912844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 138003205652568) (lf 53332690018385) (lf 53332690018385)) (lf 3178789))) (node (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (node (lf 99517413499043) (lf 8412553061706957799468) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277897) (lf 136354475212896) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 972858889278455828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 12214255627) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350181) (lf 918833285802065972) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448523) (lf 1130514567077117972) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 8781623050071129653290) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 100065759117336) (lf 18143619768341) (lf 18143619768341)) (node (lf 134152566751396) (lf 1026920777310224438) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348821) (lf 134701583761450) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 121506840682645) (lf 98966515908636) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228309023) (lf 1035944469373567060) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191840) (lf 5903633718300100444168) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 286725) (lf 286725)) (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844192430) (lf 1026937269984641108) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3457381) (lf 614411) (lf 614411)) (node (lf 15369347237) (lf 918828887755554860) (lf 15369347237) (lf 15369347237)) (node (lf 14027366537) (lf 128658296356966) (lf 14027366537) (lf 14027366537)) (node (lf 1925227) (lf 7674755343157132083220) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 14227767303) (lf 5570256915) (lf 5570256915)) (node (lf 95119232770189) (lf 954862082821095476) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1130534358286712852) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1071978764487606320) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 8633913979596758794264) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309043) (lf 8486511180285328752694) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882073) (lf 134703462531120) (lf 66526426882073) (lf 66526426882073)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 53328528777233) (lf 116558702215196) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 6051198665889813790732) (lf 15772442787) (lf 15772442787))) (node (node (lf 918820095555379332) (lf 3342703) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282355879) (lf 1053936877918928940) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 1130491476527284232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 7969849206241004863510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 16643981323) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 1053941275965472820) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1130496975293464602) (lf 15101206735) (lf 15101206735)) (lf 16712130791)) (node (node (lf 88520954912905) (lf 9150539907251877609496) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 8265096210403906191418) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 138001460822078) (lf 52232909840411) (lf 52232909840411)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 15435874390) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 8191029985643268849676) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 9150611975841031946284) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 972862188887408666) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136316053) (lf 7527046284777389129752) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130494776941264932) (lf 46734814781461) (lf 46734814781461)) (lf 25502318652)) (node (node (lf 85232590831888008332066826) (lf 9150593950447406153752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 8634112156672061128762) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 1130525565817438282) (lf 6510338139) (lf 6510338139)) (lf 3293467))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 819749695953223724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 15704342618) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 972854492306014220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 10200743947) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695816810658) (lf 9150404814656219037748) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 134699570495500) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8191210143922015158310) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 8412526029114077249560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 8412670160794827784246) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 1130525563401519142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 210014640521278)) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 8486511192379956658252) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315872) (lf 134706147213416) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 4228128799) (lf 9150404801462079504412) (lf 4228128799) (lf 4228128799)) (node (lf 17181425824) (lf 1117009263874228308) (lf 17181425824) (lf 17181425824)) (node (lf 7181492323) (lf 8191102041038283653128) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413499013) (lf 9150503889449974857772) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882010476680) (lf 137999045009434) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 58830516477995) (lf 972858890352525332) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161191059) (lf 123151745499147) (lf 14161191059) (lf 14161191059)) (node (lf 129753983303844) (lf 8634031088580233429044) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040845519) (lf 1130496975025029142) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 999903577860980798) (lf 2007253) (lf 2007253))) (node (node (lf 2214797333) (lf 918817892907712536) (lf 2214797333) (lf 2214797333)) (node (lf 3691307031) (lf 8634103147273783115830) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 134704133701680) (lf 66526963769369) (lf 66526963769369)) (lf 3211529))) (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521223381137) (lf 1053928081825906716) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 126450683035734) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264549) (lf 7010429357724455305228) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 139275) (lf 3424627) (lf 139275) (lf 139275)) (node (lf 127005875364007) (lf 1026915279752085548) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 137997836484616) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 7674755344256643710998) (lf 15906726093) (lf 15906726093))) (node (node (lf 83417800140907063963435012) (lf 6862891440528599253016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 8634085131775761973300) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 1130512368456482842) (lf 15101206673) (lf 15101206673)) (lf 2039929)) (node (node (lf 972865490711134356) (lf 1035911484024733720) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691421721) (lf 1008908577555529786) (lf 3691421721) (lf 3691421721)) (node (lf 1558297154224209946) (lf 1130522266879852612) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 6644097059) (lf 7822230229749414133804) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 16643981398) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 738667311682322444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3506557) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 128654404042796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 1130491476795719692) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407344877742) (lf 8191264183819008819232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283269) (lf 8264916047727113371672) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 8633913996089433210934) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 1130514568150859812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105589)) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 136351925076026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087583) (lf 1130522267685158992) (lf 6376087583) (lf 6376087583)) (lf 3522845))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 8633895976193365557292) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8634103170363527299168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7969669061156398088212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 98961818288135) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064422562) (lf 837768492777685044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449747535) (lf 1130491477332590612) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 972868785957175334) (lf 2023651) (lf 2023651))) (node (node (lf 100615582834835) (lf 9150395792063801491480) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661834789) (lf 100061598629942) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641470535) (lf 1130507971483648042) (lf 52232641470535) (lf 52232641470535)) (lf 2105569)) (node (node (lf 10478020865789331144716) (lf 7527082315773431414812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 8634112166567665778764) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179297) (lf 7453115184498247565320) (lf 123710025179297) (lf 123710025179297)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (node (lf 6375596059) (lf 102265050841116) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 8191291192222633558024) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3359083) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 118761216049288) (lf 138001460928574) (lf 118761216049288) (lf 118761216049288)) (node (lf 131407546245291) (lf 6272586621870053474326) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013756563) (lf 1117015860944044043) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 1008905279020646452) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130514567211335702) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 8191327255104513048646) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 9150503878454858579992) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 126456051843126) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 16442523696) (lf 16711885013) (lf 16711885013)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 8412724189696705167388) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128323) (lf 1026943867054456918) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604253569890156580) (lf 7674512144379207122956) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 1360036) (lf 1116987273641672748) (lf 1360036) (lf 1360036)) (node (lf 1053955576194228418) (lf 1103496267042521096) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906480301) (lf 999881587628425238) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 8264843990133075312664) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 8634103146174271488052) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1130525562596212762) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 1008889885857890328) (lf 1269787) (lf 1269787)) (node (lf 171527438237720) (lf 1116994970223034426) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101305037) (lf 1130514570432561222) (lf 15101305037) (lf 15101305037)) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 8412526040109193527340) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 1117015860944044122) (lf 15369674949) (lf 15369674949)) (node (lf 56631493189671) (lf 765688909446594572) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 7527091336166825705524) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 134699570036748) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 7969759141945038684196) (lf 974947) (lf 974947))) (node (node (lf 7822230218758660702340) (lf 94568200896536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 918834385313693750) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (lf 2007261)) (node (node (lf 102265051635858) (lf 6715389547731715719196) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911276699) (lf 9150539935839179931724) (lf 105015911276699) (lf 105015911276699)) (node (lf 15034212558) (lf 999917872384557144) (lf 15034212558) (lf 15034212558)) (lf 3293473))) (node (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (node (lf 11611185315) (lf 837764094462738476) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 9150621011627589025888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 8781388850795878055956) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 936836693155217544) (lf 12080021515) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 137998641790996) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8191237167718802685994) (lf 2056403) (lf 2056403))) (node (node (lf 100065759912070) (lf 819738701105381400) (lf 100065759912070) (lf 100065759912070)) (node (lf 33538661720085) (lf 12214517814) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 1130517867088445482) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3219847)) (node (node (lf 121506840682651) (lf 8264952078723155656732) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341807) (lf 116554273046612) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 7969660047360073564168) (lf 141302345375905) (lf 141302345375905)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 954848888681562140) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 8634112170965712289876) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 8781650052977196253192) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 94564040491052) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 138004682154094) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 720658410730946582) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004465171) (lf 15704342535) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 12080300084) (lf 7449485359) (lf 7449485359)) (node (lf 1513262256791076880) (lf 1130534358420930582) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974935) (lf 8781650096957661364312) (lf 974935) (lf 974935))) (node (node (lf 119307280507029) (lf 8412670144302153367576) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 136351656640566) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 1130512370872401982) (lf 15101272217) (lf 15101272217)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 15100813465) (lf 9150611967044938924060) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021381) (lf 1117015860944044118) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 8781316788803793485836) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 1343624) (lf 9150593961442522431532) (lf 1343624) (lf 1343624)) (node (lf 1679437) (lf 134699302060040) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 8191120065332397817882) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339658901) (lf 9150287705672744402968) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 126455917625396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586579) (lf 137999447097376) (lf 6107586579) (lf 6107586579)) (lf 140754200461528)) (node (node (lf 50029859659795) (lf 1116976278525394968) (lf 50029859659795) (lf 50029859659795)) (node (lf 1531963) (lf 8486511182484352008250) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 134703462809670) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 9150395803058917769260) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1117018059967332442) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 882782499758440460) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731785) (lf 954846689523597323) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 8412535051706494795828) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 1130514566540247052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 972867686445547556) (lf 679987) (lf 679987))) (node (node (lf 30238650343447) (lf 7822230218754297856024) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 9150503894947532996662) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 1130512369261789222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986733119)) (node (node (lf 18143888236557) (lf 774704903854850076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998013082) (lf 1117004865827684428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 1130534362850115672) (lf 53332690018337) (lf 53332690018337)) (lf 3195173))) (node (node (node (lf 1253513) (lf 3514795) (lf 1253513) (lf 1253513)) (node (lf 125905692565667) (lf 8633913990591875072044) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335815) (lf 126459138850916) (lf 14564335815) (lf 14564335815)) (node (lf 66527500755045) (lf 81370840170516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422724115) (lf 102263641817146) (lf 3422724115) (lf 3422724115)) (node (lf 26941055082509) (lf 8412634130898297126964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1130517865612050452) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 8781650071668893925418) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 9150404799263056248856) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152566751380) (lf 1053942375477100598) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882133) (lf 138000118644778) (lf 66526426882133) (lf 66526426882133)) (lf 3285391)) (node (node (lf 121506840682637) (lf 9150395794262824747036) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732412989545260630046) (lf 1053958868151484500) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9445746397716005126304) (lf 6272568599774962565128) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 548869) (lf 548869)) (node (lf 990879889489035404) (lf 8412535038512355262492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248542881) (lf 1035944469373599828) (lf 17248542881) (lf 17248542881)) (node (lf 7181475939) (lf 8191047997842755108872) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 918828888023990316) (lf 12148056197) (lf 12148056197)) (node (lf 14564237449) (lf 136354877866086) (lf 14564237449) (lf 14564237449)) (node (lf 61030076801099) (lf 8191264177221939052564) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10134659219) (lf 14227767307) (lf 10134659219) (lf 10134659219)) (node (lf 130303739125925) (lf 954862083089530932) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 1130488178931875862) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 8191327250706466537534) (lf 958517) (lf 958517))) (node (node (lf 1677910025) (lf 102264782405656) (lf 1677910025) (lf 1677910025)) (node (lf 3691405335) (lf 8634085132875273601078) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769429) (lf 138001997414448) (lf 66526963769429) (lf 66526963769429)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 10625473221738958618640) (lf 9150539909450900865052) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 6124985642184786214924) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503581351) (lf 11543429164) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224435015574619766954) (lf 8191210135125922136086) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801155093) (lf 6346382606463792283672) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 12080332852) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 137999044444186) (lf 15101206733) (lf 15101206733)) (lf 16712130743)) (node (node (lf 119307817394325) (lf 83568924213272) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161174) (lf 116560715481146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 1130534361105285182) (lf 50033349713947) (lf 50033349713947)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 6715425585324827770924) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1117019159478976598) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616163) (lf 7453178237092054122508) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 32438747488291) (lf 8634112148975479734316) (lf 32438747488291) (lf 32438747488291)) (node (lf 1495239061920104516) (lf 1130484879725854732) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994831) (lf 8781623041275036631066) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516339626117) (lf 7822194189957278826520) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 7822257256844736544822) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130496975964553252) (lf 48933972254741) (lf 48933972254741)) (lf 2105595)) (node (node (lf 85232590957989897477251082) (lf 125354526933016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 126456320278586) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 134703731245130) (lf 6510338135) (lf 6510338135)) (lf 3375389))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 819749696221659180) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1117021358502264922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 999876090070286348) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 94564040146951) (lf 5436219409) (lf 5436219409)) (node (lf 1053937981860438178) (lf 7527109350565335220276) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 1130534357749841932) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8191264187117543702566) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 8486313005409049673752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 8634031089679745056822) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 137999850209318) (lf 52232775721031) (lf 52232775721031)) (lf 210014103650366)) (node (node (lf 33537319477269) (lf 9150359765465805717532) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 123158993305676) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457250336) (lf 138004682096744) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3178809) (lf 286731) (lf 286731)) (node (lf 6375612447) (lf 8264979100320919928860) (lf 6375612447) (lf 6375612447)) (node (lf 17181425824) (lf 8486511196778003169364) (lf 17181425824) (lf 17181425824)) (node (lf 6913024035) (lf 7453367386077380771848) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 954857684774584364) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362498449544) (lf 137999716098084) (lf 114362498449544) (lf 114362498449544)) (node (lf 1630363545429098570) (lf 999880488116797460) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403111059) (lf 737287) (lf 10403111059) (lf 10403111059)) (node (lf 129753983303820) (lf 116560312827956) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125297862) (lf 137998776008726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007221) (lf 8191291225207982391364) (lf 2007221) (lf 2007221))) (node (node (lf 1677893641) (lf 8486421091800106762264) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 125356540198966) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 138002668585008) (lf 15101272277) (lf 15101272277)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 10469687324) (lf 10805813401) (lf 10805813401)) (node (lf 15235375299) (lf 128649974726742) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139271) (lf 3506547) (lf 139271) (lf 139271)) (node (lf 8486322024707295297670) (lf 1035922479141044268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1130507969201946632) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 8191291199919214952470) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657363) (lf 7822122132363240767512) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 123157382692916) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1130514567479771162) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147497)) (node (node (lf 972861642219094152) (lf 1053925882802651160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623157) (lf 1026922976333447226) (lf 8120623157) (lf 8120623157)) (node (lf 1558295504352788506) (lf 1130525565414785092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3260753) (lf 13221601413) (lf 13221601413)) (node (lf 3422904355) (lf 810742496698466348) (lf 3422904355) (lf 3422904355)) (node (lf 14295867589) (lf 1035951066443415642) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616103) (lf 8191102043237306908684) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 9150638997438796218412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 1130493675819008012) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344681134) (lf 8191327234213792120864) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 6641530511650192507012) (lf 8412490000317058220056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405347) (lf 102266795671606) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486509076) (lf 1130525563267301412) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2105581)) (node (node (lf 102265051635858) (lf 9150638986443679940632) (lf 102265051635858) (lf 102265051635858)) (node (lf 11584834534455803985946) (lf 954875276960628812) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15034212558) (lf 1130525566220091472) (lf 15034212558) (lf 15034212558)) (lf 3178785))) (node (node (node (lf 1188959098322862084) (lf 3473755) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10773132750418740527108) (lf 100067101294636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165251) (lf 125359358771296) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 98961818288139) (lf 10805715081) (lf 10805715081)) (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1130493676355878932) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8781650069469870669862) (lf 2023635) (lf 2023635))) (node (node (lf 819738705199775878) (lf 7527091320773662916632) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074917) (lf 1026920777310191670) (lf 4094074917) (lf 4094074917)) (node (lf 52232641372183) (lf 1130511270018580522) (lf 52232641372183) (lf 52232641372183)) (lf 3162371)) (node (node (lf 10478020867438799912972) (lf 7822230220953321111580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11658617006051033448476) (lf 126457528238156) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123710025113761) (lf 7674476113383164837896) (lf 123710025113761) (lf 123710025113761)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 4228112407) (lf 9150422815860589019164) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 8634103163766457532500) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 8191327221019652587528) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 8634031084182186917932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 138001997799494) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 7010456384819777716246) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161240211) (lf 15301640199) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 1026919677798563892) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1130517865746268182) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 8191291228506517274698) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893705) (lf 954846689658306584) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 16845176880) (lf 14564368537) (lf 14564368537)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 8634085118581622439964) (lf 15100813469) (lf 15100813469)) (node (lf 55530505150531) (lf 1035951066443415638) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604255219358924836) (lf 7969660049559096819724) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 253963) (lf 3424633) (lf 253963) (lf 253963)) (node (lf 11141415048) (lf 8412724198492798189612) (lf 11141415048) (lf 11141415048)) (node (lf 128656686547147) (lf 1130517864806744072) (lf 128656686547147) (lf 128656686547147)) (node (lf 1067481769849749676) (lf 8781650060673777647638) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670547) (lf 8412417942723020161048) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071961176664260774) (lf 125356405981236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6107619411) (lf 137999044902938) (lf 6107619411) (lf 6107619411)) (lf 1153058410315284696)) (node (node (lf 32437673631771) (lf 1026904284635807768) (lf 32437673631771) (lf 32437673631771)) (node (lf 171531867439156) (lf 1008908577555562554) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989)) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 1035953265466703962) (lf 14295801989) (lf 14295801989)) (node (lf 65428391780423) (lf 936825693676109836) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 7822239241346715402292) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 137998104920076) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 765702103586127908) (lf 974931) (lf 974931))) (node (node (lf 7822230220957683957892) (lf 9150359763266782461976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 8265060179407863906358) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 137999849750566) (lf 121510599237781) (lf 121510599237781)) (lf 1941725)) (node (node (lf 12483518610) (lf 6862963500321660567580) (lf 12483518610) (lf 12483518610)) (node (lf 105015911211163) (lf 1008918473160179788) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827022) (lf 1130525566756962392) (lf 1827022) (lf 1827022)) (lf 3326241))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 12148056227) (lf 837764094731173932) (lf 12148056227) (lf 12148056227)) (node (lf 14027382981) (lf 128657893703776) (lf 14027382981) (lf 14027382981)) (node (lf 1108012517094375590) (lf 747678908983590932) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 1008906378532012043) (lf 1204243) (lf 1204243)) (node (lf 33538124898341) (lf 9150422829054728552500) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 1130507970007253012) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8191327239711350259754) (lf 2056371) (lf 2056371))) (node (node (lf 100065692762246) (lf 8412535036313332006936) (lf 100065692762246) (lf 100065692762246)) (node (lf 93091568025196665124454420) (lf 1116992771199778870) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 1130522265135022122) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227907)) (node (node (lf 86322065875085) (lf 8412526031313100505116) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 1008922871206690900) (lf 4228341791) (lf 4228341791)) (node (lf 9445746397716005191888) (lf 666607518621007880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 53328528793629) (lf 954848888949997596) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 126458065109076) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 1008900880974135340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1130480481410842632) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 7969741119849947774998) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190509587) (lf 15704342539) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 1116991671688151092) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791060496) (lf 1130491477735243802) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 974903) (lf 1071975465952804952) (lf 974903) (lf 974903))) (node (node (lf 88520954929289) (lf 8486457120597125791768) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 112162668904506) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711884953) (lf 1130514569895690302) (lf 16711884953) (lf 16711884953)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 126454307012636) (lf 15100813457) (lf 15100813457)) (node (lf 11953868503918561476612) (lf 1053967664244621398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 137997836943368) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 8191210137324945391642) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525703317) (lf 6641602569237720039448) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 9150620987438333214772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 1130507970812559392) (lf 14295916739) (lf 14295916739)) (lf 2056427)) (node (node (lf 50031738740763) (lf 8412724187497681911832) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064487979) (lf 123157785346106) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927826794610844) (lf 138001997692998) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195163))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 12013854883) (lf 6863008545114027376684) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1053968763756265562) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 909804097522712588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473609) (lf 83568923705355) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 8486322028001467220020) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 1130517865075179532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 8781650068370359042084) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 47830836387863) (lf 810731501582188568) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 954863182332723254) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 1130514568285077542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7449862207)) (node (node (lf 33537319477275) (lf 8264916049926136627228) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126002723126591642) (lf 1053954470105006156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 138003608305758) (lf 53332689952801) (lf 53332689952801)) (lf 3227941))) (node (node (node (lf 106507) (lf 3375461) (lf 106507) (lf 106507)) (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382921) (lf 128658162139236) (lf 14027382921) (lf 14027382921)) (node (lf 197919140266084) (lf 1071938082557001748) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1812127763) (lf 1053944576446644282) (lf 1812127763) (lf 1812127763)) (node (lf 11068316686594672508964) (lf 8633995059783214399540) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966989007) (lf 1130525562193559572) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 999917870841004080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 7822257240352062128152) (lf 1677910037) (lf 1677910037)) (node (lf 1098977826827436180) (lf 12214550582) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603545) (lf 1130534359763107882) (lf 48934106603545) (lf 48934106603545)) (lf 3293443)) (node (node (lf 720662262378037388) (lf 6863008536317934354460) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325111) (lf 14227783764) (lf 12819325111) (lf 12819325111)) (node (lf 9445746397715736690848) (lf 7969669054559328321544) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p39101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d23c4c26d1ffe3f7c6bf426d8e8e104468e826d1ffe35fc3a0826914ee1cfc55882c911d2239c05b80831b323fc46e98f5501e6378c06884fd1b8215bc54e426d84d20cc42018d69071a299a134cfff1afe09a405b80830f12378c7ef80c7019e0c541988d691b3201741364fdf810602dc3a0840507060e6c6b4805d04920c7c14b87e30ee21fec6cc8fdf06711e260418269016e1d047f68789080a0e0c1cd8d6900ba092418f82970fce1de43d380c31fbf034c0318d991fe2036406f8dd319ce330402180d10a42029a3c4cfed0e7e033c18a8331200a35a46cc8d3900ba3fdc2d28ff101b21e246e547db89a212da3c4c4b70933374c2688ce685cb039c6e9426f81ee03fc7f0426984de378c68e805b016e09a406380cf062a0cb46cc8d7f010609b61148ff11a863d546e9426984de378c68e80b71fbe2b0c3a0873f0dee1bac1f8840507060ea403282a905420b946bf87891a7203fc1368269082612647b38dca84d31ed43ba87730f661dc43cb80ff0106016c134802f0032091c6a98051009a0ac46828ce7198203540f0808a84db016c0b18183031617448008d4284d3016c3d987b50ee21dd44078773201a0a4c3ed826d1aa609a400c500d8dee0d9c7bf83b50562061c660426d85261f6c1368d52893334e43a0873f0942106c24c8a7d1b822a240dd850913c63e767ce80d08fb70ed41db8a57031619f47f1478980b61d0437b86e303ae006c07b81091a0a0df40bf829302c6354c3d983730ee2203c1da426f9a3a016c05b8fdf0e821bdc3718fed0b921e2404285a51a72075c7ff801b004e03dc0848d7f1a0a4034202838302d60df43d982930ee2354c3ed824706e600f4137500d8e82074c05b80c7019e0c546cc82291fee350c06c81f319cd402e3dd8249052e32763c087ea8f1317142e485c11fbe2b0c64e874b0e8e1d0439f8dcb1ffe35fc54f8a75154a181c34788950f12230c8058d3903a6075c01484bb09f608dc2fe500b87821d12804c8d5112f231c44b50078fd6030c3c087aaa00b1d047fc4fff8e821cfc7fec32d05d102ee7aa8de2816f36643a08fff080a0e0c05e80b701621d1c39f833908221fec3fe87710eea1f8c3cc8ffd05d23fec6bf8de309fe14146e98dcb017635a41cd8d1d042234e40e981f103e6341467384c10072023a05dc0bd0176400e12482969ffb3ff469c82150bae378a7fecffd1ff6174c6f14fff819e0cc41968ffb1ad236646bf8de304923ffc2e950018bda37727ffc0bd016e02c47fe83391a721fec10487711a861fbc11b82cb037e06dc4ee4ffd8e82074c0eb8237021e350c1058d1c9ff71d0410c82151a3a34e47fcc10f03ad3fde19c8ff581861fec7f9c8bf0f453fc639f80e706721fec3b887a30186139c2748fea84531d0407183390ff620043b8877d0f461f4c0618fed1bc6174c2ec822903b23fc40e98d389fe307640ed81dd1a0a339c7f7c04b01453fb639f84f509e23fae6e08f811b953fa63a080cb08093f9e3a08fe5818e10127f1c7130ec63cce79987349fbf1d2437986e30c761cfc5668ab308a2111c7ef8a8a9fa71bcc3758fd29fc33f5c69c4fdf897212746e54fd98e961bd43718fd89fbb144426c4fdb85123dfa7ecc4550ab93f5e3a081d69fab1bdc37583a89fa70aa43394fd18de61bac3394fcf8e8210127e6c70d089e16e42ae4f9d8b7a3e727e5c7090b2a1cda7e4c23908211e1e3c388bc9f8f088c2f24fc5812e138a7e1c1bb03d13f0638987649013231c4044fbf827a3ef6387835506f93ec63a285e71f6223127ddc7271f593ee62f287050a6621e442c854a9f6f1c7c3b24fb5827a1c241ab837c9f67215c7d8c8c710ed08b6116880b827e080212dc74504b6202a7d7c70d06ae05141be4fad8ed63e92456c8ad0dbd1f263e48859917221627d5c0f308213ea638487250e71206e438887d10353e9e42a886991a621a27d2c7090e6d3e8e36f886d117222b27d0c85510c3234c4304f9f9172202a313c0270052189a7cec233012e080a7cdc7230b063e660b085729f2f0cb41714f9586560b9a7c9c5b90d62116c26c443f887e006441588bf0edd3e4639a8f8f8bc63e3645b88b910f13e2e385863b0eae15727c4c3db07be095c7c3c32d05cd3e162d982409f0716d412045f5884e17d27c0c503084e12ea7bfc70f06f53df65f58bf30cfa2fba39ec7690e793dee19e8f798fc622fc3fd43df8e820f7a7bbc5090b9d208645f88209eeb03241204f73906a3dc645087b89edf0d5c1bd4f6d819a00b27b5c7030c6e3da63a2888304b722e4464425984b2096c37f4f678a0a12ea7b2c50d01a13d8e3b5873c8e771c9439d4f6189ce146a65dcf5519753d7e08381509ebb16d42714f5b8b361cf27acc82f1eaf22fc42445f58a0612ca2f9c5f50be61d6265dccb30b4a32ea7a8c4211ea13d562f78f5389fe174a7a8c4cf1e9f13ec259427f852209fc0164f4d8b7a1d627a5c49d1e9316a47a3c74510d23d1646988c29e870cbc1744f4184ba0b8a79fc8b51103231c4404f3d8e8a1fdc45388ca8dcf1bd43738f3b8d6a16d43ac4f39893a16ba79bc66d1e4d3cd6292852d01a13cce4598f3191a62342797c11703a13cb67968c130afa30ea796c5810b0e2ffa795c53f0a8200b2794c59712d53c9e12e832b055d3c962e18f238a6e16a239ac7010e69) (ReplayFast.packedGroup 6 0x2402d805f0ee2343468987ef1f020b343458d148f6b02040418d248f13039c06f8cb68957095402687490dee1bd437986e3014e329c1be811905263db4225863a86f70cc405d806500161d243a387410dee1b8c18688e9080a0e0c1cd837b016e10440688de7194e1e242558a5706e61bdc37a811919ea33a4675831d04221ed252bc73f14b20aa435d8a568f6b0204272805b01fe3fdc07380df0f6a1bd43798ca119fa010c27d84fd014e3db426b84308957348467784aa8f131e246778fe905e23fc669382111a1d3fa669282111a1933be68482111a411e263a4830d0e8e104465386f70dc60dec67787891a4212ae04084aa99df349c6a48d0f19ea03fc3da4ca783f23fba3dac05b06e605fc1da81631fa6203a3c4c2f11a4a343402d80ff0f6a028c017804b008633cc3c48ca88f6b07e41178cf306e605fc4b544ab89ca1d2418686f70dea35246848d211a8e016c07f8ca7014e028c25e81f9023233bc7b6817f082612ac0b18d4d0f6a1a2c3ba883b0949329e02d802f0096010c6778ca70f1305fc3c44fd3917e1eca7bbc06b018637767f9878a998315bc0b547c391421f0a474c3310e820a8420240bb8e821cfc474400b8e921d0439f800b017609bc198830d11d30974176426f8176354c6b4824500ba002c17787490e8209bc05880bd1b320c34196901b080909be6cc80bb1aa635a4122800b05de1d243a0873f0dee1bac18c830d065a0bb401180271fae34e404088e90372038c06f8d43198210141d4826f02e123a63a0832d0e7e0bb40118f7709ca03420dcc31900ba3fda0dbc0c30f461dc43fd81a985de0ce205dd011001636641828d7f062e020c17787470e8206a40ec8fe11a7206dc19884050736104468e82b100b6084466080df017506de7e99011001636640dc8cc1060a35fc6b4824900ba06a417781b6845308a43f141b781be07647f08d39062e020c6ee87710fde0b2c0db80bb9fe23fdc6e98fed017506e6808800b060a35fc6b4824900ba06a40ec8fe11a7201347bb80a51b320c5c04182ef0e823f4c13782410a4e374c7f881b9036e2eea137c05d02f2067c68e826f071a08444744fd3a02a350a24dc21102c506a680890151a86379c69c849b0706002c6cc81a91982037c02c83051afe0c5c0418f7705de100c53b8ddd01a21dc427287e31fee400c1088d69073634726f3c1f31fc1377606f87fb0671126e808800b1b3206a466080df00b240546a183051afe0c5c17787411fd210141988d6904920ce43fd87ff0ee21de43f1878f052e0e3468e849b02de041c6828a038066063c035449b80b205e40cc806b006634120d4d0151a8640440058d99060a35fc18b82ef0e820ac46b48249093610140678de7033e08bc0d4823d1a3a37742e9838d1bc615a45014de780ba379c7e987e30fd61dc43c087fb106e0ce405a80e71ba6121423f8db31b82105480e4fd380ba018414b838d02ea347224dd011001636641588d69060a35fc124805d00c20c5c0418f7705de1d1c37586e307060a5c3f187e50fd60a143b887750f02379c39c8fd30ff61fc441b82cd0936407e20180d089370174808800b1b320c146bf831705de139419c80e71ba613ec27e85211b9637047be849b203b194c233501b8706406619c8f79052d405e45f87e2a02b08747ef501391821efa808c00b201f1d243a0873f061e0c4c19682e49eef002c3a487410e7e031c05b830f06260b9612b82ec816f1d1c075841080173ffc6bf80b71fbe366417a8ce701d63ffc6bf8fdf1b320c5c05b82f519ce0bc46a9804d0106028c05381f91a0a07cc69c82e503b2002a172cd990e961d2437986eb0322063c6ee8cc10912121c6f38dd309b2120415880e7130237043388d690ca63182005c2e5016e3ffc6bf8fdf1b320bd467382f11aa6013405180a7062e020c00589811b9616947bb8de29ff71dc442485189eef08dc2e84981897a1cfc7c084d509a237046d98dd3082a07246f1883f8a0a175a24cc8bf105d0726274805f042a030c3d187a70ee21de442488330a2e170c232400b9b320bd467381f91a0a03ec18b80830e7e002c6e58f8109aa13446e08dd300be13a40e48de3042a071406187bf11821e920e4c73f1f0214142e985ed0915002e6cc82f519ce07e468280fb097a0c5c041873f0932374c273800b1ff6378c4c0883f0efa1f0c0e482c5045e26e24c0c0830e82129c25182c5083626046e082311eed002e0e287bf0f861dd43be87a5107e030c00584a2893312f47aa84d71bc636cc7f68215201d0b967ef8d9905ca372c0738dd31eaa378c80885a51a3a366406f8cc1033e26ea172c49914ee100c0688d9909f60b9224cc0b71ffe35fc3a0873f080a033c6cc84b705ea039c24c5011816202bc7ef80b71ffe35fc041873f04de40440b187b50eea1efc0e181c5058a16946e58f811b8215bc51689af0462171461c50118e820e0c1c68405066235a2807c417038a128c3e188a1107d403602e8297044e1f8c45f87cea003089c0618ff30f9d3f863a081d29fbf1d1c2084a778dee1bac031806507523fa2474c163052e239e3dc88a10fd11e2606f826d82c601ac134c7b3045322fc3c540b79ffe35fc3a0826914ee1cfc55882c911d2239c05b808304da1e2406380cf080636647f882291ba6350c7aa8de31fda3fdc06f8cc1033e)) (q (ReplayFast.packedGroup 6 0x370c3f5841b0f0220dc233477d81ce02bc18e87410e7e351c6c1877d1b5a35d46b0832d0532090c1764dad80fa010c03187490dee1bcc37184850c7605d40b88383004e041c14e82b506fa355418282929b071d0439f903f1af1351e07380af063a351c6b28dcf199e12243f18dd71bbe1dc4399888d0d01351e07380af063a1d1c37586e30efa333c6b08d5d0912359c39c8d630e66159c6234ccf84920a623bec0e7016a02bc3f187eb0ee21e0444688370efa36dc2448db91b7e264639986808efb119c23584150ace1df424284891b591df66d584871b9902b605d800b1aae0174193901f13223f4405680d30efa40148208d271ad6092415d8ccf1b1e039469e819f2086364c6a382990fd61e0441b90471b0e119c23584150ace360c2438d90a08f355c6a3873f0de61bac7c08d8b0ce61a2c2d28c5ea087018c1939043106e1e043f59035208b0e0c0ba5043a03e01742eb85090a0a361c6c5865b1b2f106c2334ccf808609248028d27064e365c3f28775199e364c81bc4ff0bad365e193805d1b2d333e80f87f11076333c3ed8d8b0d16169416684a705de12f405347db8e7e1f6a3becfd10162264400580bb1aae0c9c02e8d0f208235ac1249037195a037469e8de7071a349c14b80ff0fd21df43dc903d830e058a81bc0bb1aae002c4c890411ad609246878fd101620c9c02e87410dee1bac1d48fdf071a10146f38297019e349c3f480ff0efa1ee40b1816b031636442eb84811b2615bc6c35025883615bc2364fd1932202ec6ab800b207a41046b59043019e40947e89036a04b0924193805d1b2e4014693901f064e01743f387790f4e409406150438176355c0058991208235ac124903d203e0c9c02e87410e7e1bdc37986eb080a0e0c53b80b707520a5c06890050fce349c3bc87a7018608546c985090a0a19ec6c38d8b0cb61a2c5e281bf18bd41063a0873f207f0cb41748305056940f63a0873f0102020c6938d6b1fae0cb481dc02705d940de687901f064e017406187a70ef21f9c1c6903580ba1d0439f82972006090c6b58ff1865a0bb27e8d0371fe22a8e6f38d3c9323002c80f80bb1aae0c9c02e8741201e335c7ff807f1ad626445518fd10186101406790371a7a40d46878ff104323f846c99039846e174a81bc2090416349c8028d0ea06b40146939025842a175c6c94fd184920c9c02e87a70ef21f9c6cbc2991a8f193c6cb4aa399ae02ec6ab800b0e8e1bac37180db01aa363c6568fd10e72365c244864f1b221ccc64349918176002c4c88d8f1aae403c7ff8d6b04920c9c02e8383052e1f9c3bc87a70fca1dd441d8cd700fe407c37b86eb1546030c06b8d3d1a8e0ea280fc73f09e613dc7eacd8b1f02361a6a3d0051a4e018c8078fff1ad6335c03f8f5501e6364c80f8ccf89f213ec27e8d8b1b0e1a2c20d85a509512a8e7ea90051a4e08541048d931eaa34f24c8cd57201e3ffc6b58249064e01741c182970fce1de43d38cd700fe036c27680c31faa401469382151b2601fc27687e50eea20ec2eb85050a12362c6c3868b0982106c25240bb80161d2c3a487470e821cfc19880bb201e351c551840507360aa42088ccf19ae343c7f882191fc207c46c9822f046e33d47aa85d302fe363c2828d8b09be1a2c2608990999f333c17a873f15921aec5664ccf8e8e104439f8cc90422332c7f081f1045e331c0bf89c90d762732551c00b1a8e0c8c04180bb201e3ffc19880650e823f7c202838307360aa45519035199240941788ccf0562327c81484ed09f2337c7aa8ce2a04b332402d832301061cfc8128cdf1eaa03cc67180d109f613f466e8cdb0d1615bc55250358012139427684f901a203cc11f85d31b9d2a8e191808319ae343c02d8aa31eaa363c06d84ed018640c43d28cad0eea0ac43f88d4905f2091c16690338d762b22551cd0f0646020c6c984f920622a8c656503180b600c406a902f830e3dda551cd931a1e1d2437986e30562352431e8d9705f22b0c3178d8308f6361c2b7864d1545002604182f501b200227f4cf811b75351e05d900f1ffe002c6b58cd31fd23f7c06c807f063a0cc43a0902f080a0e0c1cd8d0d001240a417e8ca90562351a7f4c0bb201e3ffc66983310e961d243a0840507363f7c6868fe904323f840f88d79045e08dc6798f550ba605fc6ba850509be35cc2608992a05f13b427c8d751eaa35e2816c0f701fe3f5c692502b9a5a3e04697502980b6037c0c380c30f461e9c3b887790f161edc813c06b0006058a812c0e709da3fda811c08b067240863cc901d91821ff280ac4fb01a1404667780c2895712ac0614ff391621eda677c7b711d322c43d344ab8f520dee7b8816281770cc405b837b0176019400587470e82101406884110736379c25582ef11d10cfe3d5833f196f1e0440148e989ca1d0439f88e9016202f47f48ff106721fec3b8889d196214242828cb7042234543458bc9037e319265bcd2f1a5a1a2c362864d1a6d32c652c8d350432341a52cc211042a3462474c4e507061cfc4748d271ad6343c07f8a591f0214246c58d930d1632862d28c6494b3016c6c382b1195a365c0c3864d02c61ecc3dc87710efa1e2c41a807114af001c23348e98f6a139400488e909fa0ac43c448e981be0ac41548ca319621e2465f84fb197619346304009863a1cfc19c8ff70ff6) (q (ReplayFast.packedGroup 6 0x13405182370ba634642d2889f16f941460429050913f1cfc37b86e3045e07e44dc837d075a2c922e6c00b015e02ec7ef8d63065a417c686868b019e02b439f889f1fc2379c11b900f1992174c17a8d190b9a2ac244fc0b1001602bc05d8d63065a417c686868b0c9613cc04280ad063a227c683506182fe25e282fc0bb015e358c19686eb0dee0ea4325800b071a1bcc375867319221a2c6be905d8c9e2e52648c73f1731192e00584f3015e02b405d87410e7e1bcc3758c911a1636fc6aa868b1fbe358c0679039001233446f386731ace348c6428c651792192c32385a707920f047a2504f806601aa81cc2110432348c6b290391fc136fe1968d638e821bdc37583a9080902be05d87410e7e358c05746599abe196c6da40af815e02ec32c8dbf209e357a82dc8c10f31413e05d800b0e7e3e04827505981ce03646b087db19a136fe00580af0cb21cfc3278dbf1f0237226dfc00b0cb6193c6df489f8492017439f8c65113e4162825c3832005328639f8d231a5e196c7c08d2c8cb3401405780bb00161964691864f1a6d1966005904b015e02ec32c868b194235946bb904f9aba19346b346598016412c80287b5015e02b41f886590cb6413c82882f320ae325c6bb8c9a9e8b1b7c3a28f45115141663d187ef018606fc1685057a0a61d9282ac7011f82414e3a28f4511a14146124868b063a0b343f787710ff60cea827c00b20961a2c650c73f1941412e80287b5015e002c056831d01761cfc6aa8d2500ba196c6b88f811aee412c6b98d7909e6413610a904981861e8c44fc7710ff60d02057d005001602b418e80bb0e7e02bc7c08d77113e41246aa8d791a4a35cc27c8779810a412c02e8d771af208547fb8d771af2169410a808500ba1de4061904b81ce037c6ba847f19511de6177808500ba1e943d387750ef21efc41d87e7053a0a641c18013002e3f9c0e284a303b212f404480a919a541263a0873f1ac70cb417482ed196709d415a489f815e35dc802800b015a0c7405d889f19661a2c8248d231ac63592824c08300ba092466782cd0fca410646087f09ac7002c05d80ad015e227c659868b0e7e1bcc37585a50ce6317a659c0831aee1cfc7c090051a5e357c6e2821509f206e407380df1b8611fc65948e991d21f9a48ec2370821227e6bb9005063a358c279868b0d8a227c3bc87e7123a35946c1c05d199d247639f891d18ca333c2d28d229ac70bd417882ef010635dc39f8f81200a0c7466e8d2f1abe35346e2805d199e013427c82150fca1f9c3ba87790f7e1e9c44f80c30d8a039c1628d631b8535de28485d69ac71cfc7c090051a5e0c7407684fd0146175c0ec8dc509f2085406181c301c603ec6a08ca719f5351e7aa8410999b08240ee80c3011a32ee3d188bf0f2d329602780a68f03010c051433f8e8231845e381bb147d02be05d8dad0dd61bcc33d9005001602b418e8741015e403c7ff87b5067e334c6aa8d7101b213dc3c08ca900fa31845e389c91b0635da3c0c0310e6e01bc14c878b002e1dc44178466867f4014057900f01761bac379867b001602b418e833f0f02329465d82f5159132ee6d68cd119b6327c66784f70e6d329603e8d628f03038c06f80d9199a327c7aa8d46867f0cfc07380d919bd02be05d86eb0de619ec80280ad001602bc82087b520921e043c4833e8f031e043edc4fb0fb51e0618e873f178a1e0407180df194a328c6598cbb0d16317a5e2c4f309ee36d23c0cdad0e821cfc3c08d5d1a5a36d4667868b0fce2f1462f8779037e410a3c0d04b199e1fac39b8781196620dc6cb504b8e821cfc6918d5f0d16106c5e28c5f08ce06fc3c2c83901861e143d647378fc61fac3b887810f1620dc39b5049817641046d686eb0de619ec802800b015a0c746aa8d71195213dc06f8d6f01da412406787db1ae6106c233882f106e1dc43c0878b0fd601bc0028298a093401469287b500c61d0420280d1070613fc14e8d790fce0854823c77920871e9c06150418e821cfc19682e9060a0aca6b7c789063a1d043da8d251ae232a427b8c61178e06fc52bc0c30f461e9c3b887790f1620cc39bca5700dd02be05d8dad0dd61bcc33d9005001602b418e87410e7e01f40578d63123632146308bc70d7a1cdc2438d77065a34946b88d6f037e105481fc0c308ce1e9c80fc8b11065360e3a386eb0dc61ce464383b108062e526bbd0050e8210141c183410ff61dc43d187e301860a746c147378e8e1d0439f86eb0dc61cdc64382b51aee0cb46dcc30505d135de6be87331aed358e6d686eb0de619ec18e874b0e8e1bd4371833f090a12242ae8737139236e460f8c870ff6162c3b88d630fc6333a7e8cccf08ce37363f58873106d0cfe6d686eb0de619ec18e877d067e333c3f187710ff636e63a0873f190a2f1c162833c867f020c18e87410e7e35846918d6509da08546428bc701860b1419f4dad80ba017c6ae477d81060c743a0873f0efa13b46428c61178e0b1419e87fb0ee21e8c3f180c3199e360e0df8d228efb35846db8ccf09ee36e2057c0e901761bac379867b001602b418e80af016a038c073877d1b0636b46b08db7199e36e63f58781106e119c20d883f1b8536b639f84ff1eaa1f6c6a0868b1909360e0318d8309fe3d54068832d1a75360e03187411aea35846db832d080a03441c18505053a) (ReplayFast.packedGroup 6 0x360283fc66d0da50756018803319a20754678507d80b200dc03640af8e7e02ba83dc3291afd09b602c902710e61fac14b8013000a09b2813c0590f261eec8134fed89f23fb2474c8e9053935266c083911a1d1f067f987c08feb21cc3fa42e58e7e1d046a482e51ad541de83b8d38a0f3018c0b85077878e35fa839c213010241ca83ac257061d20e64138838a0e70ff40e1882510e61f1265dccbb018541be3d280c29eaf030c28e8f570f4541766b583c71b0133266648226a09f0f1c1654fdf8a6e170c2d54ddd81060b2a699c73f0e82328a40cc8c71031347e02c80dd0416089c0b18ff30fa133ae41984668f43214c41387a08f3f1fd4439879e995f08bc1004ca384ba0cac1764c8d843a103247fc745116a231c46248b79bba01b23c3c78710b9227e46a886b918e21aa42bc8b9116d1eae3d580c2908334a48028d10902f0fc420647fd9a0e413c67447b390ce21f446c47b1918e215a01ec1d3007a40b4693905d1a460c6402e84a3201e0024834873f0e8229dc05b840501a20e0c28385011a5e34c404280e7113e0ce469287ff05da22c412187e7052d1ebe15483a486a322c43f39002807b00f41a881d28f0308dc20743cf85a21fc446087fd06810d461778fff205a349469382f105ea3484665804d001241a439f8741016e028c47f8747082208bc1e78984807b1bdc375873f03a641a401e900506a20ea415486cd00110f3e053874b0e9236b40688ceb0a0e14040c7819109b2328c2438d32807b00f440b88d311860f941e746e38e3a171c3b243cf991a1d12160c73f0e820b021a8c74120d21012160c2eb004e3f5a01ec03d07e2074a110c03700dd074e3a3840a807b0f941e683cf06a20d341a482c1007904b66d68410807b0bbc3d8803d205a328c0e9812d19960bd469341d390820bbc7ef8d2705ea332c3c086e30dee1cfc6d6837d045e25a2096c04301d2029c25e878100c241a404186e30dee1cfc3a0812d1a0e1014068839b09ca14846918d3100ba400c3f588730f5621440e98d1f1b5a08dc004837d165a143459285c51a69074e07280c30442145a096c17f19d636b40c18d1e807b0bbc6948caf200a34440e98cd901d21e040ea81f319ee34fc0bd90051a2203a43c081f31a7e082c0ea8cf700b6058c3d987b9117e22843d787e9025a400c01e8d590562352a3d8c74120de34a48028d1120e634fc0eb8de70212336467b80d502fa1ec2839d0051a2203740c087b1a0e20164035878d11821ec40968cd903a70bd46c0412d8e82075467b812d03b2074a0eac74103a941c63a080310066336467b81d5821207dc0ea506fa05a0bbc69382f505e2332c690804d0dc61bdc3a3873f082202dc6d680a319d60df4117818f12d141a619a8008a05b401437b86eb0e7e1d040048335080a40b41d45061869a0fcc1e64dad81d6329a676c18102fa33b46f38cc691a3234c4688fc099bf34943458d2e908303bc7ef47898a1a1b3a251c74100120cd42028fff20ba002419a8a770dee1bac39f83830752128c28586ce894740143da90651b5a418406980b501b2039c834906d0a0e140428687891ac2337c6988dcf1b8636dc8018043014e106c2d287eb097a21cc42084a2a0db1bcc375873f20d719dc36950699aea419e28080d0a0cb0c5c18c8d54a0c336b480287b50de61bac19c87ff11621f9c83290031a4619dc39f86d30d82143483050659b5a35546b8829d0ca635f2831c00500dd418610a8d64a0bf14342e9505d80120cd439f8741080a40b615486cc9983016c6bc8d71205a0864660505988360062057c4f509e202ba828c0e90f01413e0848fd68d831cfc36984e51fed0dee1bd805d0f521fa406186c1053d40e639f8d731f0235c27f3c32d0e821cfc17482ef03713f4602e9003053a196c6b84fcf818636fe47490029acf22c43f34d1b9a1a33cc6548d0982fa058a664c7d1192322c43c74b9380ba413a3b8c68b1abd17360c08226815f357c7c08d5c815b016c0618cef02d5002605d800b015a02bc00485cd0ee2357a5a5c56f0bae35923b8c73f1f02357427b8d0b00b6416418e8fdf1ac6033c19690391aaa020c82445cd8b9a02bc00580ad063a02ec39f86f70de61bac02e83a91ac6033c1968b931f0212ec33d84130ee2344c68684f70cb63f423b8c73f1f020e343b88d710cb62e523b8c05d063a1d0480187e30ee21fec64280e701b2332432d8b4b058a0cea5c9c0bb015e1bac37b83a90012002c68a838d1725321618e834097271bcc375867320ba37223bac8d3102d173605780bb0b9a1dd46df8d0c8eeb173400480af0176002c39f86f30dd61dd47c0867b172636fc6aa4b938e7e3e0437b86eb07523f3c1968b931ae11dd66df8d728b9b0024057800b015a0c7405d873f0dee1bac04183a91fbe3f9c2e68d151abe016c124838d20061f943ba87f1059a0bbc17882f51a9a3374653804d014633ec11790608b9b02ec05786eb0012002c39f86f31f0219ec2e64b938cb60e345c945cd8dd61bdc1d48c91190a0e342e64cc98e7e3e0425b8cdb09a236da642c73f1abe359c7c08d5d0c9a321244fc2490c970b343f8901d0679173639f86f30dd619cc68d864f19090026325800b09e602bc05680bb0e7e1bdc37583a91fbe3f9c6b180cf065a417c686868b0b9a00246648de71a0e414417782f11a12)))) (q (q (ReplayFast.packedGroup 6 0x92414f42c79b8603840648ccd19760b2a0e4c5a5042a020439f81c9058e141c01284ba816f018c05b850101a242861f8874701e6103a848c7490e7e1d0417482ed01a2095c87d40b780c607043a587490e7e0b1c19080b70b4a085404080590e7e370c07084eb01861e8c3d388bf1162212441987e721221b4c32290951b6a41fc6678d5ea12b13ac07080590a3a170c2355091810216946e180e1042a016427580c30f4a23043f887bf0f4622fc424878b00c6032466682cb1976070c07b800320b301b466ec17902e1333602c9062997707643a5874905de32ec05180a9009e136265dcdc309d6337404485c50a2d0b1e2d282150102072487c903921da33320e4cdc309d635020e0c1bf03820b1c0e48cbb01960cd482c8da2997734643a08cbb1b4610141c190911a66364c6bc80df030e0c5c813880390e6200c1a04cbb8e7e1d041e390591af2008c17641c9837606fc0408059212a072428890f7062a0cd419790a91ada42846c080d500620bd465d808aa1ef072428090ef8e7e1b3a0e4d09501021d2c3a4873f21de141c25b84bb097a104c21084e3010e43dc18a83352152072486d50f78e7e4414877d0950b4a0b1c0df80810e8243746cf8dc3066a101427583831ac634cc6c58d7321730c5c81450958b4a1cfc3a083c721de008c01280cb019a0bb485c42c7838206fc02c873f0e82018c16390591b460cd420283830736359487b85010da6191484a8d92a1ef0cd43a08405070601643a587490e7e373c0708fcf016e37127e7cdcf0102139c87b8fcf1af143de6e784e701023f9c6c9505981021d2439f8741078e35e4699832f05d243e41768d651b8a090c12b83251a9e00d482c8dcf0a0243f282cc0590e7e03842739007018619143d286d31182142c3b990591b750b1e03180590e7e1d042d290ef058e436c19a840507060e6c87b850122121b4c7c086451abe362c84ac0df0632425287bc06321de0b1c86d83350b4a06fc040874b0e921cfc87b9101016f141c25b84bb01a2108405b84e2a203370c2759102a1ef0b1c03190ef0b4a06fc87b90d909d643e46e142c780c643bc2d281c1037606fc04080590e7e118c27a9101220e144428091092152367c06a8031096e12ec25e8413011a1e6c3cc88b111821ddc3d28019058e030a884c5010de61bac39f8741066a1014369839b0ced441e0df85a500c643bc23184f5220202043a587490e7e440c28384b7097612f4209842109c6021c8838315066a43c485451078e7e02040df85a509ea440c882c5070d9d440e02c87411b3e370c19a80e1080a0e0c1cd8d5f1f9f0c7c7e751018e7e43dc280906b1ada43fe19a86cea1ef018c3a587490e7e43dc28384b721f212ec6b68421066a138c05b80d0a1ef02040dcc73f0e8235cc6cf8dc3065a34cc17480e11abe0bbc0dc8d8aa1df16940df80810e921cfc3a083c721de4364699832f05d20bb4121825721f236d487b84fd21fb034487dc0ed062543e63a0873f065e0bb40158507097543de02c873f1b6a370c6af850b01c213ac19286d321eb191480350ef878e16940dd81bf0102016439f846309ea3334876851101e614048358d7321c612dc06a803101a212f40468315197543b627a85a501021d2c3a4873f1a82141c25b84bb097a00ac209842109c643bc07590f101a20cbc6ba4d4180b21cfc3a08d731b8634cc19780e121d9333627a84630b4a020402c873f1a821444280906b1ae634ec87184b701ba00c425e8ccd063635aa835c5010de61bac39f8d33065e41aa6a0c4f50b4a02043a587490e7e1d046a08507096e12ec25e802b08261084271808721de43c487190f3865e0bb2878c081039303840e450ef8e7e1d0418a831b05da35aa6a0c0590e7e1d046a08d7301ba34cc19790ed85da357c12b83251a9b353484dc0c3006a426a875d07f1b0d43a66f1856f1a39439e67187db1b9d439667387db1ba542a66d18da119b2169485450e39af2334c6ba85a50fb635ca870d0c11ad9437e3af8d7e8f5b1eb406150dd9a32169468a50d7a0f6435a7f5c73f1fd5436e39f8d9d1b463e042d28d9ea1b340e42d28d78a1af35b41918da6a18343046bf50d5897a12da869c04f0145434669d81db19e5433e0be806ca19b05f40b250cb806a01ba864c059005e01ba863c56f1a29337e01e8cdf1a71431634584a8a1871d7c6e550c18ebe35e283dc32120f542f685e80c2a17f42f43af8db2a17b1e8c45f878b00b2088285dc2211b5d42e625d8d72a16f177c7ab50b587da3d1283fc73f20fd128619083c7002a005c0e584a105a142ce3af8d9294af016452b50b18ade13d43c2846aa15f15bc0564d1f8302347a5e2cbc51b8213bc6e550ad8f46030a855c78f11621ffc1a050a98fb6367a853c05900e54296840831b1ad9428e1249006a0571cfc27884f52055428639f84f109ea367c7c08d9ca13f427c19383291ab1427e6b483251b4d3fa67f48dc4a13b030c84dc7a3117e1e2c037456d8ada3d121c9c393071e3d1284cc68b1771401e8038298a12f061c1365095853a424e7bc83409157231c45586dea123358c6d1508980b24222847c3c707f9423664887fea11717642e85089806a01aa843c18101ba0c64136508580b201b2841c74b0e8e020c03f80851a76334c6b990390fb615bc2fe8d750bbe2422840c321062e) (q (ReplayFast.packedGroup 6 0x360486d83cf1b4214ac8544649842a0204328875f0c911f6e29480d08c933fb4190805901861e9c45888330f4622fc42487970e7e3e046e08d99079e1cfc8728dd30a570bd427d90d519a108860e087db016e0704295864900161cfc06784bb0842104c18a8f811fda0854040805901861e8c45f878b19b6326432d82211ab5192639f80cf0976104c18a8f811fda085404080590c92030c328c0d501c21d7c87246498ebe1e9c45888331fda01646e085c908c914ae0e087db004602dc324800b06461cfc0e08f811fda0854040805901861e8c3d388bf1162212466d87e710661cfc2e283cf130213ec25b84bb004a104c06886510a561aec63b4cdb801236724c0c32300b21d046b08da10492196c2028383053d192605b81c10046085404083c70ebe192406a80e121c919266b4824906421cfc7f6805901861e8c3d288bf11821e2c3f882cb1b32336c17a842119ce135425c43cf80b21cfc2e485c508ca145c20984bd0971008e05b83cf00460cfe69980bb1ad9008e05b83cf00163fb410a80810c92008c18a832d21b635646c0865b01be295a011c649016e0f3c00581c100460cfc28dc31d064e355a19fc73f0e820bb401584b9097a12ec27d82e905de1bac7c086f30cf63fb410a808100b2030c3d188bf0f2e212466889810142171419f851b1ac2196c6db400b8016369a324c3cf0e7e07047c080b71fda085404080591afe35546b683270c92008c8238cea8c9302dc6bf8d55064e43640e0873f019e12dc25d84bd082643c43244ceb8fce0c9c3a0840507063f421e7c1c1079e033c18a8ceb0fb7037c07087ef0fb6363a675c0b70e7e070425d84211fda08540408059217e030a66dc059044236ca1e7c1c1016e008c1e78d3321bd008e39f874101a6037c06a80e121c60bb401180d109f6363a1e7c0b707e2427c0e08fed042a020402c80c30f4622fc3cb875f079d3346018808e9303334466d865b14ad0f3e040873f0e8235fc17482ed05de00ac12b84b91aa612f44c08035011e339a0e0c5a503820f3c2d280b72185070605b85a51b9607046b983231fda085404080591a9a33ac0614d4d816e16946e581c11ae60c8c3a087a711621f9c8618d9f080a0e0c0dc80bb1abd070605b85a51b963fb410a8081038233ae06f8d8a879f41a46cf41c180b21cfc3a08d3305da357c12b83271a9906e602c9002816f020402c873f038202dc0dc8f810a0e12dc87c84bb1b7612f46bc8413084236bc01b83cf1b9e1f6c67180d50b960c541998d931aca0bd412482cb00de335e64887f28b97141c87743cf8102016407084e9079e0c5419a8da3042642721e7c4e901c21cfc36986450a323d640de41b9816e070404080591b8a06e42e5831506660cd41978d931aca368c6bc80df0492084c66b8dbb19d6127c1e74ceb80b2030c3d188bf08ee1e2c85d4cd789de401c64dc6531bbd172e0dc8501016e37140e0808100d21d046c982c71af2172c1098a591b4610141cd82ba8b970c5c06f873f0da6191402c83931b7641fc6b28249199e401c3f3849f11621fcc168439381be13bc52b41b9816e37142d38c9b0382020402c8dcf01c2139c0dc831506660cd41978d931aca368c6bc82490426030c3d287a7118222c43f887e71fee0b4480182f30d1a0e4a0dcc1b921dd0e3e27380591b2d06f602c8466837302dc6e28dcf01c201643a080c90a1636ec20d81b91b4610141c181bd1af20e3c05e8a59073635946c985a3a126400a1c7c0b71b8a03840e0808100b2168c273838e8b470c5c6c941bd8e8210141c18dcf01c2020402c873f1a660bb46b2824304ae353c01a806f0f1622fc3b78019037a3f3a0dcc0b70192139c07081c10102016410981b91af20c841c7c0c30f461e9445f88c110921fc428c84bd093a12fc26082cf1b5e338c0e4c2ef194906e602c873f0e8234cc1768d6504ae0c9484d8d4e816f020410a80b7062a0ccc19a81b921b636046ac85cb1b4906e60dc8511016e0cbc1998315019e168c2d282150382020439f838f1f021f6c25d84130c921fbc02c873f0d96191464c81c91ab9326602c84f5208e19423f7c0df01aa335a328c05919d519262d2821501020164871903901aa00c427a909c871f0cbc199831500b232646b98d8b1abe037c1248dc90b9636d423b8da9006e01bc3c588bf0fc61fbc667829705961944324838f199b0bcc7a245cb81be13d43298a568393092439f86cb0c8a172c80341b9816e0cd418a80cf0b4a1cfc0dc90db1b3e368425b84bb097a104c87841b9816e0ccc18a80cf0b46169410a81c10102016439f81c903723e0425b84bb097a10846668d8f1b6e36ac06f84f52179333610a808100b203842758cbb81863fec3d141b980b232646e18d8b1abe038427582490186401c3d187a50f4e22fc46088b10ff61fc43f3833d05a20a5c179860d072502de39f80b70a021b3a05bc73f0d9e02dc0dc85a5042a02043a084e50a16141c6da8d9f2202370c20290dd01c20e0c07f856f015a0c5c6c541b98b4a085439f86cf0102139428381b8816f02dc28090a101a20194033906c858f1cfc3a082ed0046424205bc73f220a072419080b70b4a08540e0808100b21cfc86e8dc301fe038427580c30f461e943d388bf118222c43c588490f7e1fc441987e703860b1c3698645212a36d483f8d5f0722) (ReplayFast.packedGroup 6 0x357a0b8c08100b2030c3d388b110661e94460883b0f4622fc424802308360e3c25486450d820b1428e85d9176d03ee3a080cf0382141c04080590e7e072417682e9004e090c12b82ef194e03ec18c8d45006a01bc3c788b10ffe0d0a07dc0cf019a020402c8d8b05ca106c01a806f0f1622fc417876f08ca00642b7856701f6343c6c88cf5033a05c2653c73f019e1d040e482e905de016406187a711621f9c7fb8c9b819e1d042028383206a355a0e4c0591ad6355418c90488383143404081c11aca368c1928c9b1b4d070628380cf0102016439f8741039207041768257038a35646c08d4b0632426a0e2c08100b2326406187a3038a22fc6d741c98a0e032404080592102030c3d188bf1092147428c8fd1097a367c6c084c1097e3fdc66c81c91b35070628380c90046020402c8d6b1ada0c6c06187a30f4a071445f88c10ade1e2c3fd87bf1a1a01bc19e81c1006200cc1778cd3194e33ca6dbc5010a1636da848c50d0a02373a845c73f0e8236ec6bc8de31f020f1c84c8dc4a0db106c862504788ca005420d816b1a2940e63c58072976f1d045db85c717553fee10982151b453f462e381c4837f1e9c45888330f4a23043df838f037a06fc6cf48e991d2030a7e7c31f20053d666e7875f1ba53d563af8d689bbf09245dc81c703960b2c346875d020a040c85a4dc9918220ea69ec0591a7936e639f84eb09ce3fa26d9c1cb000601ba6d7c8490b8e14726d3c05901861e8c45f878b00de00148034da1809e029269ec46308ca11ac209841b067e19646e541c580b21e943d388c111621efc41981bf08c9070606686f70dd607041d281768383084c06780810e7e1d0401380f7020e0bb40e581c5078e43420dfc2130046020400a841b03960f1c0e04023804634f40df4d478e8e351a66dc0c319de05925e4c73f21fd06fe01181bf0bad29de06187a30f4e22fc458878b106601b400384648efb36847aa8d3e8caf0e6c202433f8e7e12ea128ca7701a106fe12880230a12143466d82510046143427f81bf001236820dfc25100461434005850509ca170404080590e7e1d0419f83230efa02ec6cf8c950d162f240df83c101861e9c4588833071e195c82b477d8046143427f825100160cfc19185050a12139404081b500b21bcc375873f0e8219ec3be868b0c92030c0df8bc88efb01646c586590ef919263d188bf1092365c2e8433f80461434128833f0046143427f82510016142427281b50de61bac33d8d531ab606fc3248d6f8e822f1a6adc51b1ab5354e02c80691ad6355432d8d6e9a9b00c4260808d0f3223044258d4c84a3008c1288d3d81ba037c0708d3d1eaa363a6a0c73f09da369c7f54251804620fc011825109ca175a647c33320fd12867aa840e84a3350419082130046020402c80c30f4a23043df87f1107612846a982511aee36d2645c73f1b4d1d6e365851780b243d205bc213010202da252c5d90a2d12866a083210102084c02c80c30f4a23043df87f11076354c12880810426016406187a7116220cc3d188bf0f160b3c0de864d1b910b3e02c800700dd09461e38321042602042d384a10d16129416882cf097a004c1238251049e0bbc3ad81c303b20fb40448f451916323c6d5c04d015535f632c90a29aa7008c39f8d7d1aa6372c6d4c50d1b4f0ccc3674d7d9a820c84040821300b2030c3d388b10fce35f46af83892005365e2ec851c9aa7350419080810426016406187a511821fc43d188bf10921e2c1e380231aa6353425e849d0982432416785d705de032428680a719cd35f66a083210102084c02c80c30f4a23043f887a3117e21241e380231aa6353424e82d10bae09242868d689aa7175c6a7c4ff0a1a374a6a6d08b0a2d3506011883f00460f3c6a68d410652084c011808100b2030c3d388b11066353c6998d731aa6175c69984ff1aea0e3c3268d7c9a9f35040118d4f1b2e008c1098081065201640618da51b4d06a60d482ea9b4f1cfc3a082e905de35dc3d188bf0ff60ca419c8d869b2f0ca41098d5b810201640618d5b1b2e369606785d69b2f1e8c45f878b00b21cfc3a082ed04ae432c6a24d5b80b21cfc3a0865b0bae033c1768243200d353e19480810426016406187a7116220cc6b98d551a9e354e6bb8d709a9f196c1c790371ae9350601183cf1a8235366bb8bc49a8335fc69983f1213e084c040805901861e8c45f878b19d7016439f874100de00c401a85d719ce354c0678db899a30e441364c9986360c946ab49818e7e194619786ce879f14342eb41c188c635cc8358d40816f03fc1c880ac804702dc01181c1079e19440048da28ca326040408213078e19424c0c0d501c2439a328cde306461cfc7c08dbb09ee295c324c73f0e821aec5e4452b897212f428c43cf816e008c6f1873f03823e046dd84f7010235e46998d65064e196c29583cf1b46084c324452b804614aa324c73f1f02295c6dd41c180460704295c0df1b2507060118dc50382368c05b8008879f016439f87411a660cb47ff8d6505da1014177832704860e0c14b87e3117e1fec19c8d928383008c05b8de309e6020410980590382364a110c6871e8907061949048804702dc0e08023044219241e780d501c202ec85443cf804602dc0e082210c92002c1918fed042a020402c873f01861e8c3d388bf11621e5c42488330176))) (q (ReplayFast.packedGroup 6 0x345c6db909101fe084485741c18046041418b81d30e8206fe19a8405070606de02c85a2820b074c3a08335080a0e0c01180fb00b206dc28085cb020a070483f839b0bae06fc6b841c1804603ec0e98335036e1404082873f0da619142e58d730de61bac6aa867720ca1de20dbc741080a0e0c02c873f1aea34cc7ff82ed1ac20bbc1218319203105c63b88d6880db06dc1754023804601b40044105865a0b1a036c02301f6363c04080590e7e1d042808335058e10143698d6b0706191403690eb1aae351c18f8d93042a23a2036c3350b96362c280873f0da6191402c8463083644242338d0f105e22fc0c390388047008c07d8d8f206e146a011cd810426008c699806c804703ec6c785011b02084c64980230102016439f87411932355c06187a511821efc3f88105020626042eb8d6b20ba377c6c941059b02084c07d8d8f08c641ac036c06d1ad503ee07d84e509d2139c6a084e91b7235dc27384e909da3fac39f84e50d961bcc375867682071cfc7ea40fb8206002408180fb004605c40828d33038e07043af85d72115070608181051a66435c0408059004603ec0e3821301861e9446087bf0f4622fc3c581b5038104160b883cf0206427c040805901861e8c45f87fb068204120b8c10301f6008c0b88d3321ae071c10981c4838f1cfc0058d9d1ada3e0420e41c58102016406187a511821efc3d188bf0f1634cc08180fb004606d40e385090389071e3a08d71078e2eea0b8c10301f6008c0b885091ff61cfc01180fb020604140b88f81213e033c04080590e82071c0058d9f18ca3fdc34582ef05d235b20e3c02301f6040c0b88509019e1cfc3a081c705d20bbc04081c980b23fda0e3c08100b2030c3d288c10f7e1e8c45f878b020603ec01181b5038b422c3af81c1a0ee0b220b8c6f30dd607046e04105820603ec6c08d871b3204142eb90b2820b1424859410381f602040da874102060cd42028383020a05c46998c8b073614342858cb11a2642e46b84171820a2f243a08335080a0e0c04080590a1a142c6ae8dbb063208547f380c31b7e35c2082cd870a162f22081c0fb0046020402c873f0e8205c40e28d331916429428685070a163fec64b8db51b7636746b880c3078e1e945dc88c10d1a1d743df87f10396004c0828103199a0b2a0e2c0fb02e207241e780fb02e20724011808100b21cfc0e28d9d1ab23e044c083191b3e35b406182490f4a145c46086d30f7e20ec0638ff705de0bd41788cd91a96013405380a3097a076425382c5038d071607d8171063607120e4c08100b214342858ffb1aba3674192904882e3020439f8d811b0e084c2858981191e35ac6ab8c9904921d6a07dc0230de61bac231817101f602ec13781c18cf6070207dc0fb079e05c40e48d3321ae008c07d808100b21cfc06187a30f4a22fc4608849107614ac0058d6d20da146486a8d9e8a5705c40e48d3321ae020402c80c30f4a23043df87a3117e21243c580fb0a560f1c164452b9afe14743af85d90ba635e20e4c17101f6118c011808100b21bcc375909f0cf614ac0e480c28a57118c37586f30cf6427c3d187a7117e22c43c588330fce34f42eb81c121d2018c02c8d6921d201bc039800502f2411414b451b9b0242cc6cc417181f61cfc87f80fb191605c41e7c5d71ff505c607d808100b21cfc0b8908101861e8c3d287a7117e2304458878b0f7e20cc3f382c9078e35646d3900300de01cc3228383000e05e43698465019605840ba8d1080db020402c908101861e9446087bf0f4622fc3c582bf00461d0482e88fd039603dc00180ff00da3374687417182e20f3c64c83191ab10f3e0b881c5810206e602c904882e336046b590f9079e07146c940fb80461cfc07d8d3302e202ec0dc82131ff6002c6b68505083b367c3458c648373008c07d8d3302e202ec86b808100b21cfc06187a30f4a1e9c45f88c111621e2c3df883303720b241e383c90782002c64a8c650d121aec0de846b0e3a10747a242c98046020402c8db283731cfc6b68d7f18ca1d7c35d8d79071e14146b9417181f6033c3a0850d02e23fec32b8a5882e3141c28680fb1a66033c01180590e7e1d040dc840507060e6c0df8171062e0b9461782c9175505c6040805901861e9c45888330f6e411c1728171205234620b8c171218d0b966c9856f1a1d06fe2318d791ae6343420d8cc10ade1ef441c84648373141c067808100b21cfc0df9081037106fe28380fb1a66033c04080590e7e35b46b5831b0373030c0df86450d9903ee23180230de61bac07d867b03720726109800b03831cfc63286bb18c106e607d800901f607040dc82bf0102016406182e5039219246b242e5857e07040e48f551ab10726040805901861e9446087bf0f4622fc3c58023036a369c037865b0006002c83b81ca8383427c28d826e83731cfc0678741036a144407d81b905da00ac231808100b2030c3d188bf0f1621240e0850f1ab633aa0e0c73f0a5506e623186eb0de619ec6a98d7e81f7033c02c87410a1a03ec05e82151ff635946c98405070606e42d18d788373033c39f874105da0ba412182ef203103ee28680cf010201643a081c1080a0e0c07d8d651b260c640618dbf194d03ee07d82bf0372419418f8d56837303ec0678741038210141c185070102016406187a711621f9c64d81710372) (q (ReplayFast.packedGroup 6 0x1d040eb810904de40143d280af213e06e403681a9038213c427984e701f6374a0e0c2c1010a1d040eb810901ee09bc802805901861e9c45887b7038202140e441c180b2343c67a875d1aad06a63a081d7021203dc80287b90f1d01b60118d391076349c6978d2d1a460214279806d1aee0b1a036c0df0046016439f874101861e8c3d388bf11621e2c3fd87e70352341c1c88297048601b20d4c0df0e7e1d040e0802703510706033802300b20704844806b1a4200bc01b8257005a107c69541c180ce01640bc816f0706418c14b41b9815e008c01e81b91a6620ec802826f0d1220ec3a081d70212401483d8463178a01640e082510ee235ca128c5d720f6016404280c30f4622fc3e7878b004600f480281d50e82075c0848fe103b213fc41786c11a9a1a2c67682270d19070641d874103ae042407b900508c62f14011803d00b2070404280c30f4e22c43db81d504a21a2c87490cd1a09094602c8cf30b9635e20eac37b1a39070602c8d731a2a33ec6e2808302fa15bc66d41b9815e008c84f81b903820b1c2d18171105d0706057909f03721d040eb810901ee009c802826f0382175c057909f03724014137874103ae009c07b81090382118c5e2805905ca030c3d388b10f6e0b24057909f03724014172874103ae03dc1378463178a075412882c103930bbc0e442e58dd6118c379867b010a372c68a8dc50cb215bc48542519b16352468782e5010a02b20eac1b9200a09bc3a081d7004e03dc08481c108c62f1402c8251218223f40418d7c83831cfc3a080cf05da1efa0dcc4630dd61bcc33d8bc5004634e46978d230cb606e41fb8d6e8373196c04280231a4e037c02c838911d102be0e08c8b0382168c0e085d7038206e4802826f0e82075c08490ef065e326402c85171aaa07546858cf11aca020c0be80af1eed145e0e081b9200a09bc3a081d7021243bc1978c990fde1fac28b87788fd71cfc36545178492020c02c86450a2e333c27887eb1a3233fc439839102fa409a3adcd130eb633e23f7ccf30eb634320dccc99004634bc2eb8023010a349c06f82c71a6a40ac0dc47a59abe1de668a8cfb0eb70e440be826c8b47008c2eb82c684df037406f8aa30fdd094620d84ef010a32643a081d7021203dc802805901861e8c3d287a7117e2304458878b0ee61edc3f3825104de0b266858cf116964332137c74103ae042407b900500b2092400c803319d20e4480142518e82075c084900519e634341648d548383008c02c873f0e82033c27285010a1a142c0e082c704a240140eb802702120bb43c2826f1b6a344c67c80850eb509be3a080cf0e7e09440eb802705da1e140849005004614341638501019a09bc2d186450ef11e1684090a51ad51de63bc8d751b86363c04183928d83070402c8cf3094e3432137c741019e1cfc12881d7004e0bb408480f7200a008c28682c70a020704272805919321e1404180c30f4622fc3c586c104de357c68a82c919f51b060e08d611a2e33f4164c17d172509be20d84e51932008c28682c70a02070402c8741019e1cfc12881d7004e0bb480280f702121e1404180c30f4e22c44198fe1007a1d1c3bc82c904de119432284c105ca1b0420782c51bce08dc5db8ce284a3008c28682c70a02070428584e50192033c02c8d271a5e34c4696831b010a09bc12884bd097e13043228d2b1996013c05382ef0d811e3e02c8d1d1afe35a410b839120161e3a082c75f02091ee63a081d7021203dc8028023007a016404284f30d1635546798d0d02fa0e440b187b911421ea406180dd01aa34ec6f38cd291fb008c163874103ae042407b900500b235fc6f1878f01063fb43dc88a10f52030c06e80d50d1920ee0118cde905f033c011803d0e7e1d0427f8d4f0a0a34c46e181d70d16009c1768d748f7f1394011803d00b21e1404180c30f4e22c43db878f0d16357c68a875d19f51e3e02c8d1d1a0a1d746b4478589ca033c02c8069079e355468680850722030c6778d1a8ef3038427280cf00b209441e787719a2a33ec041875b806605f47bb41718e82033c39f81d7004e0bb408480f7200a008c01e875b0a0a05c4344c2171a3a34541bdc68b1a1905c683d80e109ca008c01e805906f61a2404180c30f4e22c43db817100b2196c68e8d050ebb0e44684437b81c21394067805904a2372c6af83cf1a2a0dec67d475b88c61d04067873f03ae009c176907b0052038428884e500460164163850f097212f4870808319751a366a18de719cd0dee0418249072205f41bd46899afe196c6aa46498a0a1d7c69a45cb8ade43322d1c6f70dd60e9c157452b8ca634da28dc56f219a33f2253c033219d0b26011850d058e141c2728741059234bc6e28d5f200a075c68a80f7072242ba20ec4990f150b2e011873f0e8234a41658d6c879f008c39f87411a5e35cc165d03b03ad0b26011803d093a09ba163c217043634648028d3484df021402c8cba84a301640428785071d008e01181c781a6037c07081d31b1e002419a850104a1071680988308383038406f8d8e8047074c004802303a61cfc27290fe820b1cfc7f440fb8e8e12846f1402383a600240e9802301f61cfc3a08335080a041418b81c1038a140436982a903a60cd407d8741080a008c08283170382071404080591a8e41346b241c5870602046b0839b1916) (ReplayFast.packedGroup 6 0x1f7a3fbc8bf21591aa645f86a88fe322fc44e42539052094a3f7c82910391fae414880c8fcf20a43fc47cd90521f323f1c87d10f51f7643e88708fb321f443347d390fa21723e5c87d108d1efe43e87ca8f73229c44d47b7914e21123dac8a711091d6e469875a8f53234c44a47a791a622223d2c82711491e8e41388928f33209c429478f90e6228a3c2c87311211e0e439881487df22841f7435391420d4a3bfc8a110251df645087d28d832304360477b918220b23bcc8c10fb91d1646787448eef23343a24773918a1d123b8c8c30e891dbe46587448ebb23243a246df915e1b7a3adc8a90dbd0fbe40f83ee86a7201c1a942538fb2094a00cc78300311cf63bf80188e771dec00c47398eee0062360c77300311aa63b7801880d7037402c806a8d4f0f1c109832107f91a9602e8fce893703fc02d849a845b16ec11646a38e4a3f2a350c7090e791a36384873a8d131c247b1463d8e1618f21bfc70f06fd19660328f368c931cfc35142af80ca0aba1edc74107b5157e386855e8c871cfc353417580c605d20bbc06302ed05ce03181728c771c2c31d46418e16190a31fc70b0c7d172e38586408acb1c342b245618e1a15822aec70d0ab9158e38685628b4f1cfc35245a38e7e1aa2295c73f0d410df6387837c87031c3c1c0451b8e121ce21f0c74107c10f763a083dc87b31d041ec45178e1e3dba253c0651e4d002e0058cb88943002c6564475801632a21e7c00b193d0dee0058cbe86a30cd4833406b999201aa19fc62300590b9645387f684df03ac05280a304de09020b7c063033e05ba165c6b506190b260718338858f1db420542c1a03a1fc2137c76d1e7509b635a84d880e7037c039425180ce11d20eacff3104507264398824838f037c84b4023864a01741098023211d07063a8840a837f0e3413641b98b8e2a720d4c827108505ee07c817b02c505f6014846082e3009c0eb41038e3e3d1207dc5a71e89030e3d480c28177167430040af89fa0342036c4ff01a100f628580d080470d44411400b807a008c05d800a807b002c816800b00461d041988405073634cc01e8cb1035220ea011c00b0e7e1d04011806d200a075c01484bb019e358a036c0af0047008c07d800a804700f405880bd0016008c02c873f0e82348c693806d1ffe0cb417682ef080a090c80d406d804600f405880bd00161d0441d81bf1a4900f6005803d00da02ee0b880ba80db00f439f87410206075c01484bb019e01b2081c03d015f002c0118d231a4e0c640578008807b071c005803d1a66040c81680231a4a0c5c6934103801600f43a0833100ca01643a381031fc2075c07b841104660344272817d0186020c04283ce82fb002c3a08331080a0e0c02c87a30f4e22fc458878b0f6e40f40058741066210141cd802300b2280c3fe4103801600f43a08331080a0e6c1c18d33004634bc41d87b51a0e349c81484e509de323c696403d838e002c37b86eb0e8200f418a8405020640141d441038046348c18c8d26807b002c01e80fba0d201b68028d63001500f60118d271a5e348c01e84f109ce34d46a38d30807b008c6978085001601643a080c31fce1e9c41d8d2511620cd43f3904b0809002e01180590e7e1d040368d29108240140eb826f004e00a407b81090016367c7c084bb0972367406784e50a0e13ec28284bd05960bb486b8da3010608640e080c28017008c03688411a521d040eb810919ee05f41379071007a021407d8d591a6635b43c2868b0016040c08282191b4606a62868c8a820b01647bb410389ca13bc6478d9c81f70214011806d108234a43a081d7021233dc0be8fe103b209bc8388b930f1a23043cc80fb0432082c6d18d3f0efa379c66c84c1011903ee0368d8100462104694874103ae042467b817d04de2e4c3c588bf0f460c6404280590186139427885d71b4501b6011806d01f60194699878502e2040c39f8f81092e008c3a081a91fd634b40eb80290976141408241a98e7e01643a081b90352075c137802901ee042425d84b909ca13ec28284bd0382030c041807f1a1a35e46698de72105070602c87a30f4e22fc45888490f6e146468b851b1b9d06a601180591a4e341c3da8d3901be13dc06187a7116220cc0d4833f082611942b785d71a6906e60118059200a349c3da8d3901be13dc06187a3117e1e2c0d4833f00521084695803720b106a601186491a7105c62838c8a81f701b401180fb020720fc16340fb99321cfc0368f81092e008c3a080fb020634b46ae80df200a075c084875a81f701b464c80af0e7e1d0407d81d7005212ec0b884fb0a0a3d6207dcc99015e125c01180591a72349c6918ca109ee037c6d38737001e0a62057c73f1f02008c02c850721f20cfc01484211fae34ac6938d2d1a46349401b80df00de1e2c45f87e30a56333a036c023007a02bc0368d331076401434480af00da34cc41d874103ae0424137900520f606e402c874701f6345467d8d73006605f404181a9018613946a08fed1b8612846e241a980b222da07dc0af00da34cc41d874103ae0424137900520f601643a3808501f6030c27884f309ce378c2508dd281f7008c01e8d3303aa01643d188bf0f1603ec34584a719e503ee3d188bf0f1601642538d0480db06e40578023213e01b480280fb042e0b1c6bb8d1281f702bc0dc909f00da))))) (q (q (q (ReplayFast.packedGroup 6 0x10323c3c7870a953b3629a8cff99fe1d72765cd3b0a9123fe38088fe9d7f1aec3b988d51b9d231616288c484c3098413186fe9d3f1bfc13183de9d3321ac74bc8770bc9395e2f685d49bcf021427887f69bc705041c04ddf9bbe3c642ef8eca9bbf176c2f08ecc9ba70f5c0e74dcf8e361d8a6e6c25705c5372e46888b29b8b181c31a4dc3894e0ada6e0c4c1097e38ba650cca108c9062671b81891c3d227e44f85aa9b7f168c35684b29b7703cc0758e348c971a2c325479f85ea1e7a0aac05102a91e7e045879f1bb936e633682ae9b6f1f8c3bb4db5865a03426d9cf810bea36be35686489b4703e407f8e2099b7016c66d4d9f80aa00b26cec7290dfd366e35a8099061d0b3618b824705e20b326ccc4f70c9a119a6c9c10f02ed3646105901102d1363e1eb8f969b171a446c3c3f1057e0f626c0c6d50ec135fe1ff835d07b135f62de80a1040d35e625f85e29aef167c3444d758b8e357c6b88c8d87e232326b9c23d082135c62bd8fb89adf0e2c74f4d6d8c0a18ca6b5c5330af6152a6afc5331abd35a644086329acb15ec2e386e31ac717946b0c7e311b1357e2bd86e30a96357642c88d69ab70a047bf4d59827a0df26abc445005935560a2837c9aa716cc66b4d4f8b6615720acc109039d054e0ac801b02a5353622a863a9a9718ec21985489a9315746a3c6f90c75205e40b86e29a8b1dac3ac4d4381da14ba6a0c55d0dde3e9269fc631100e226269ec0ed014d34ee3e987769a7317142f24d37847a1db43004d35889e158a699c7b1110218c436c85489a6314cc3d885489a5f0d5c1bf4d2d86ae0df2695c6b90ec134a630b82850c79349e22a85649a4b0a241c04d238eda17da690c07d036534761aa837e9a37163c2ae4d1988b6172a68bc76d0e1e1d6268ac2db07bd1e063b687809a27186431d4d1190ee178a687c4551f15343608481d09a1717142d64d0980fa1252683c5351a0b21b467fc8590a95212e3e687448ef71dec4254cfd8502145a67dc281191533e60a4856299ef186c30c802c99eb1ea43b84cf38dc21d62678c13f0abd16c629b85b099df163c2fb4ced85b619221e8c77106921dd41e848ff91fe1cd2675c2db07b133a63db886e99cf0d5c1ec4ce386920f4266fc0850106336266ec5c31fbe21ac43b8c8d0bc93366303869299af1db43ac45af8a6a16ba669c32d07ae1012667c05d106e407c64e9043001e0a62666c08509e61fda665c0eb01a1332666582111991332e6658e9704323afa665c2170426086c74c4cc9842a084c7534cc181c2035406f8e568f2f119c20e806e846b142479782350b9d0796079806c82f7016c2b788291ee605aa01cc03900b6035c0f2817b1fa61e5a0f2c1e5011532fe18d83fc997300dc658c0df00dd32b630e852a99531eac0e483fc994f00dc2338ca1883a421264fc043014905be087816e99371ad42704c998c9a1b1264bc38b02c517fe2ce85f98bfe1d442fc4c95821207c40e7464b85e2192a19fc625067d19a633186690dfd10ae21584290dfd324e1148298991f204c43685a883bb08240ee4c8b86aa3dfa5e4c50904a12f163ca87990a392ee63568642976f185c31d4bab87121a925c9c06301a12d2e06a803121092a8e1e382130385222e445808a8fbf091c16687df04e529660a8815902163dfa501c6d10d9e18743214981882a1192485c10702ed23f6031835083bb00c40ee806a918b23141e548e9802e119a469c50d117d233e18c864f0d89233619a8f649143228435248cb871a126a464c3490795231e1848758918b1dd43b848c38632193c7bd8298918315bc0b548bf866a1b4245cc74f082122de09a8277005922c632186170c4a0a4a457c41f04a122b619a840491531914128425984b20a4a453cc9d0f26429a429c65310a6360a452c4fd04a1228e067840491431fa43bf83b4913b0cd401e489b8d5a1d6244acf690c69224e013811106fa0a4a448c7d90dbd223e7e9849a91171e743be822691133244853488589d21fda441c6af061d21f619c88470ffd21ee079824084d309a4842487399ae01ba325c083048e192a212c42508461bfa438d08504d2126a433c4070eb11f7e3ef87f290cb1ddc1d5c7e30bc509be02581f904dd0e8e1d186f10755217614e88539b9a119a424c7330771211e648806e80e70164039484581c64032325c3170c95210e03f902290830174803483f80ba23a21c9c085072506de18c81b68e6f017c39b483b80fe40c2419c083209d20be18d8340905b021483640b7864a02da414c4f12049209e2de8f82904b16ec7c2481f8e823e220bdc20b02f520761059086837b13a40de48158e123d6a037c05900dd01c602c80708c6b1c0c31a41c38102070a14bc05d052d023e03f808e859b020c16641cb8102072a234c05f08d1119e02f8466811701fc045446580be1192236c05f08d911ae02f846a8537017414d429f80ba0a7a14cc05d05310a7602e829c82d7016c0b5416580b605920b3c05b02cd05a602d816882c7016c0b1408d80fe0232048c07f01210dde38383768a9f1c142a7454d8e0a15322a5c7050a950b4604182d08953021425445498e0a152231bc7030c6d18c638186308c671c0c3194813917222b2408c8b91115203645c8864900f22e44414773918e1dca39cc8b10e711ff6458888e8ff322c440847df9162) (ReplayFast.packedGroup 6 0x1084246519b8afa28a28ccc57d1871465e3038f699ed218ca8cac4bb085e18ea8c9c8b510d63c928c8c0c90975463e09b802ca31b44fc7f1518b8b9216a28c4c71d0b92415a8c3c4bb09f6138a7c6c5e51f1a1cd28c2c5c71855460e2dc845d19f146061d78b8ea2ff04240a7517d8e021c0c59c517b8b72113c7e685630b2e053a8bcc02700520bb406784ba9a2321ac688517783ae08128bac533102545c60129170a2e7153c2a48373207945c606684baa2df10bc25d516d91b21d828b5caed07ce27ca8b4c7d3110d098e13182570c79459e29a8587227a45668ac886ca2cb2d148b1c3eb1489458622887b6a2bf10cc31d515d821e07428adc6dd0a95456642c83710a9545468a88c66a2af44f429a85871a0945561f89153836a0f6a8a5c6152295341e683913ca2a33d1c89e514f868a0f6a8a6c2850625452e3928670a293171c2b951478d7631ca8a2c6bb183d450e2e285c717e945062e28c60a27f1aec59e513d8a6a40e27d3c5350b5e3e9c2a4513b820e0ea289cc0e71975439687281b099c70f8c6714d458e12351289bc2570b9544d60958d6aa2671f4c45e9044a2631b8c58d512f8a5203d2896ca450256309a895c7010e0a2c42507c3e307d6283a894c3af1705449e63c9125875e2e1a6c8c05b1b213eb62bc8faca2470f8c1f58a14a2431dcc45a9044a23f27ec1f38af4a23b0a14320511b916a1cd288cc21d0811445e3e98d6aa22b0ebc5b35113875e282a4cbc581132d4446294845388a6138a1e8c3e307a1443e57883e713ed44362c3857b163d022e18d808a916f0a1c45b4893820e224a421c0d91085442e3a4826ea213039c1a0417b843205ea64cc4f71931071e18c81c6836f037c0db50dd8e2e43727e1c3e71f8539b63578e6ca0e308548384f6f8a663dba64bc217192d20ce1908832a20f038c417482d89de20b2414c05f1051427e2d98d1a9b7316f484f4815866636e23b4c769102943f61f190fc9e830cac7a05103809a0a4a880c65b0e6d43f6040808319c543ee19780d0a1f30fc47db50f784d60c0287acf3d060143c61ae83a49a83049c7bd4ca18b2a350253bca770002004465050ef8df619da876c6170d5618f26dfcdbf0c9143ae06f8736a1d31bf41d450e786ae0f6a234c41508d143960ba890b0365438e07680a88e6f1e5c39b506584924192870c05102ad437e21c8dc4a1bb15f42998574a1b70fac1f68a5ca1b316cc2af4df1832237c286bc9c7132610e44d150d58256357a868c5e10a39239e06080bf052e239c0b44c9f81d2327a867c6ff084a4336310802c9e671c4c7998760a197161c47f50c987be10127cac25d1f29431e1928389107d4316020862f0881430e28285d2a1831ab431184af0a5542fe01980df21091b3612a82ae8d971b2c06786cc9cdb0b6c1864df59bea061c73650bd8afe160c2c28c14a177335c12048478cb6211a85cc5bd040d42d62dc8562a16714d42a44db79b6e17a2445c0d7111542be10c856f02c942b631d90a98df2158a709c391103937be12282969b070924420431f863e360a126ce13098637ba125c24d04961d6a852c75b116519e630a863c8ceb19e43768674a14700c47bb50a18e261d8284fc6b50142138a84dc26b0c6d1e5e00b80050f2d426610e81aaa12f1acc3ac50958a661522653c415194d4236846833c9bf7060c6f84df39bf605fc6f94e6b8326063c0c38e6aa123019403082ba87570eac46c508f8e4e4032840d0811f35422e4098878a10f019c03290838c2a19da840c86110e93e8629990811f423e6a840c1271ad541fe34e869f0ce132fe1068cbea0f70c6442041bf830e06fa39bc737053141de37c86fd04c94006176835d07b5211e19382988feb211c42647c5803e00940158f2b0ac11e7e363861d0ce1195e19886568f3b108425941c3841a4002045c3c705ea022c0e1800300261e7a045c7c50f861fd43ce8833000a022a838c5a503951e7e18b879ea0db016c10c87aaa0d710bc37f4199833241e2832c31f053d418e0898176a0c31e94362445f88be01442e5505d8f7221ba82cc941011224aa816c08907da40b2827c7410eb1413638a8734914b12444528494a097181c31850478c661b642a550458e261cd281ec6d90a8a18d2266c3ed099940ee10182010096029a3dbc6150c751336044876f0f6e133269fc6071a7e1a3a81cc5c50b5140d635a80a1061d40c62238459005940b60f787c90a9905f600d817ca057013c05550278e4a4032812c2810615408e3b585991f4940761f687729927324c037501b80fa0af280cc855200f21842b94ee58e4218347a24eab8e0a0d348034e438c0a1c0c7a24e3f9d56390c25f8e3e9d5713042618eaa9d4f3a9c1c68ee4a0231dac2064e459c8a0e34727500d8ed6146a805cdb70bc9401e1f988c4a00b10e431850038dbe3fee3e985489fdb1f4c36f4feb893a3c927f4c5bd09bd3f9e2e090549fc31ae42d14fd78b2e157a7eac3e71fa306ec3a287ef20c13f3e08d82049f971d143e681ec9f73181c3194f89893a16a27c2c5891f0714d42a54f7b8a6615fc2a54f6f8e4605842bf81250ae63e842a54f65893a1a4a7b1c7eb10bd3d6e3b787b50c613d663dc86909eab0b1467accf50d21280e50185a68ec7414c3b148c587ca2312690c23d1a413cee3c187929e6f17142d54f27845e)) (q (ReplayFast.packedGroup 6 0x362c6e746a38d464a4c351890f0e4e4a02888c5c70e3a351682987608e4f1c1c6328c690ee230c479885c724164a1c63046a3921e4a04888872707d2485c6a28a8b15a212743b586a324e935162dd87410d623514568521787d22b3c488c5950d111c9e2e287070ee21ddc79887e312221c9c918920b093a485a8f9c2bf23e5485e5f9928717dd1c9e383877110d23cc43ae880d0b8a16ec6448c490a6e3f7c37181b507e21c9c1ed8b990dfa3e6c2ae8599139924462dd86b11f26138428885e30af215742b286f90dfa07dc40f8d18921f4a044889217121e4a4e1f48ab2921f243c9494913a0a64282487c70703b22f8448789130ee21ddc79887e31862171c2c086e3214217942f183290d7a0ecc28a81c2a52749fc1d989b8a42f4a4c90b83e91516127493a926724e54a4e90b83e915994a461d88952a4ff16ec09f85970ac9485e2e287070ee2415479883f1075e485c918920b093a2d6c8dd8beea42f0ecc1d79216a1e346fc6bf81b51f2a3f7c87887291885485e2dd8b99139a49dc09f92169f631ca415486150ce5244688892810b761ac47c984e10a223ec404e86b1122249fc947c3af16fd3ec67d883e9075e49dc5374fb18b8a1c1c7d8928da0aa4a2e10e928987e21022943c7250f6e1d3c28d47af8e521eba940d28118a54a0e1ff90f0a31f16ec37c861b0c32463c2b1528188aa31dc888928125064a161f48abaa5071c1c5f3849d0ee230ec4348fcea5031ac42dd84e123c607dc94051e38c76478c32052818d6242b293fc5bb237e35fc0fb91370ac60b74795527da0a6482a93dc5310ab949e63a7840ca4ef46fc1ff926d83e61022924c3ff247b08bc2045171875e2d828b0c6b122c1451e38586b11e99444691e84971f02451c936911122e212dc283914b24ea2a749248aaea4eb17147fd8ac8a22349b4568911124e70ebc537526da28e3e0491e8707092e0fa49369171096e141c8a592310ede1ee48e08c60a4db48f48a3911107d21c1c24b926d24631dc4434876f0f7217146859039036a1b6436b869320ae0afc91852718d62116c31d526f8b8e1604799526d96fe0ebc6345147a28e2aea8fbc48f232b0ac433a5147a47a4444383849707d21dbc3b887b91e62465481391c11712451c6278c370e3e17243b051958b762e248b884b9085a10842b1813f075e0eb44e251119afe444425b91f70971462e1d78b88a223116c3588d7f226e033c8ca4fcf8a6e462a393c72706030d7488842e58e0e1d743b78f9f05ca0ddc18080871f9d49ae08d821d040149a61358f6aa4cf1ca48eb52658b8e3f1a931c3ff08194986111900aa4bf2df41d689b8a4bb21b44068f9aa47b125c63b8c650e0e2b341f4923ca4b715c492cc80d10d9495e210844f097149560da91bea47b1ddc3ee8f25189148ee18e8ff6a2e31ac422d9171247618ea8b8c45b0d6245c437c86fd0a7e15042e5881f097613ec0e8923d24a709e4795523b8b72116c2b186b122e21bec30d842f1f0e12ec08484fb24760742928c1f103a1493e2e29056a49b254c1d88a6ca4970fa4135922ca30b17148c252498b8e3fea923cf9f248b1b6c1bb524387d2279a920c5c52415444688883d8a47f17242e28c3ca47b16e404e845d09c548ee2dc9183005a108427181f70ac53e1e1ef8f8707b525de1d98976a4730fac1f489e0a46f1bc41ed52359e7e1cd2919c1b524630fc41ee522f8df60f62916c75d11333e7c4038377113218d2915c4330ac548a630d82790c79433e16b8310913310cc08d856290231ca4867465f9132204432f522780a2158a8aad1551f81489635d91c1244740246e75137a26e0b9a910c537151d3e3e7c79044a437160490d4ffba382402490548879ff6221a90fc535243b14cc6194fc58b7a3f1290dc5c31e4a21b4406881324330e1c2b95193a3261cd24b2c3b112c9485e1178206a26f186c89b52158c563d12909c4391d95484608d83769e9b1d047a6520f91b2482a906c7771e8a1f4c1b5854aa4171aec38d8760a41314d47655207875e29a2902c3af16f1480e1d78a66a40310e469951ff87fe46ee15491ba9b0f14d430387130e0a44f42e2886d10de1f7440987b911b20d1466c8d871f8147c61f491f0a3fb0dac7a251678e0a44f48b38f46a3f740f47a251f980fa124a8fbc0cf00560b9a8fac08903dd47ce0da83dca3e309ac8cb4e4581123912370c6e10dca19c28f7c2bf19b147b63c28836a3d71b741bb51afa35e221a8f4c35d1afe0ffc3938f950749479e2e38760a3cb3e546bf4721868e1c843ad51e38df6207a8f0c7290751477e29985c71ad6477642a886123b70e2c2b94ecb8e0a3b2a8e8c70523a21dda8ecc3f120a9475e6bf83ff2221475620080d0a2b7456c1bb51d3875e2e328e8c7d31a81473e393851aa39b1aec59f51119f2a43c2049c0932221472e1d78b6482070d1c08151c9847a17ea8e3c3af14d941ae216906aa38b1dbc3dc91c0a3870ebc53051c18c1a1aec34750df900e437a8dfc35d07fe0f6a8dec3ff23771ca487850f5811243d2265c0890eee1f2c26551b9809a02928dad1b506ed413633e904ca36f0a1418651b58dba15328d9c0ed014946c679f9044a35f1f4c2a751ad8cfa44828d5cc9f062546a61ff840aa34f34ec2a751a5887242528d1c3d30dfd46862e3900aa33f109c28184b4a33b) (q (ReplayFast.packedGroup 6 0xfa453080cd06ce032c8478be71aee2a0c4a38a6315222a3c2e2849d0a6e49747924a83a11e2a0c24e8535211e171489e886d101a29bc4aa8f9b154d2a0e5338a9d24ee252a4d0c0cd06ce032c5f38a830e0e1d7442c877110c2423c63289a10d112a1e436885921652a0e53080cd06ce032c5f387070ee23cc443488610f522a0c95e900d0d121bc440f8f8707be18fc12e848705712a0e0da8a83150e12746854a8797ea171c806920b0e4a301a541c1b5258a2a1c80686f10e4a2a0a543c57b0a661c742e387610ae2482c35c846322963182541c72718592986066836701962f9c3b59147211e29845e88b5917be2a2438f83e90b8a1c1c82b877107e221a479b81b5246e3142530c76b228e423c5a983e9150629845438a850b8a3e846bb894496a71dac8a387070ee23cc48138be124822fba4c5cbcf16a636744c54b67a58e013c10249a18af2167c4d085350a96049c4e649a196ce2ff44d08d9d8a6e170c7cd4c518e0e1d7442c85350b8a31443a787571f4a15e42a5926b2015314662891e29b171f749074d7988663b2a688c4590c7d2f9e942870701961dac8a387710f5231dc7d48c5317ce31cc24e91c098a310cc7d692089873114426c4c2587e23c9a415c22f08211fce3b988d50ecd0dae28284b481970dac593836b168a032c1b58b2f03b22d043f98b0111ea12742c385350b8a44f48ab8d110fba21ac47885130a2a236443b8fc12142179435f818d03851fce0668b0e8d53049c7c2436b81960dac63486a907d22af45469281159d1aa635487f3184a14d43838c390af61ddc3ee882b17b930e65f4923f1e95309663c857b18952fc61f8923c8fe71aa438387770fa614d42a5811b241210cc3b88f310fba1fcc63d8f37036a4b341ae92cf1057127489e47f3a4121ddc3f18c7917e245442e28d788d5303343838c2518290dae354882b06d60fa461c92028e73091c39c87f31bb930e606683e9152235fc7ca8c390a662a7261cc71307d20ffc2c383710746152c0ad8855153a21848a4436b905630e4947835d0b0e1c1c3a087710f5231441b585310db214cc6ce8d7f057e1a4435d8c2c86d7161c38387770fa63b2c2a584330e0e1dc4389836b0eb6180c31d8d4b8e9e46a2628c7070eee1f4c1d989b907fe35fc1178f95081a30bc941874f0a661bb46a54c39819a1c1c3b887a9181245c4383835d1b1647fc603482b8e0e2aac1f487710f52314490283e90e0e0d746c591ff189d1aa606591151872470c89244418d5220ac22051c3a5a6470c96a849d22cd4b561f491c6a5a746fc0da9158a24b449461c52d18c2a18fa892c1d9077a161c29a87070eee1dc41d787d30fba3cc42a58f370e26171409090570ec20ca48394f398866152c08d92cd036a3cda61cd28523161c1c3bb87dd187214d48df81b50b563ce42e48bd69b173afc35d860d1b1530e6892870715720fa43bb87dd0a6a46fc0da85ab0b9230e288ad2d325a2033496a92d722294b5696992d1019a4b5496bc49d0e0e48c41f48a98a5ab0d743838a9707d21c4c2e2877720ae1f741f883db036a3f7c5fe52d3819a2f4a968c0cd182534462e28d112071470e1f491c2a59f1c1c5f88b5d24621c7c2e2834701f61a1c3b04c25984a494c5ea52cda57a207c7c385cb003a4b2e3ab92c6a59314d42d552c78402081407580a6a2b314d42c391591e6d4b1629a8f38a5874af440f863c9b3b1c2c30a8d9c9e6f14d479b52c18516190294fc61b0c324a7a95fc61b04f2172a95ec6fb0c363e1a95dcc550a6a305295cc6e31f6e2dda065c45101954ade2998ecaa56b302c7ef8bfea5634a641ec52778b8e3e8290bc22f0402364c0d64d1380c601840d740cb8b7a1ac406691611a26461c04e80cb242e35fc2d0872b256a018445252178d62344c2de91872562458411792770e564ad490b806100c606ac0fb863b0df63e1a95ac5bd0d62461c958809d242e4a7a959c3af128144de1ff82dda0f20e8a065d13701960b7494f52b18df21bf42a185cb039a207a066c455019908b62dd813f045a329410252ab9fbe170c68851f7963625a457091f7255314dc7cd52a78b7615e42b2813f255e2cc458f858312d949e638c871715b147de59285c31635463e33b8671054e1b3a6a3c3571943052c1be40cd819a16ec2ca8ca10aba1d3c6a34feb8b8e171458946a39fd625aa066c6a30b764aac0a58b45019a1bf41ae855d1e523fae1d88ae291e72c745808b271fd62d02066d2a72556052409b88f3019a49e420083ff231e1c2c3a086ff0c7e1cac13c802d08e210c425b910509f647da93cc149026e0f6c0f892a924f1494e24e9230819b018403380c5019a494a954c61b0c3218548c78f6d04a2018495452afa55a258c2c28b1491e74aac37c86a3029623ca93cd2790c754ab62c6858112bd4aae2dd85630dfa0df435185bb0ac61be4479c8f30c7d4aa606292538a5e123a479c28b11e6494a953c5bb0d624a9c31d86410df6186440f81f7230d4a9e35885bb21594a966c981aaa5474a641ed52a192ae160c554529fa53200b494ec1cd1f0d4a6e55a8fdf15514a661b1836500594a5e24e890ea30f461c2705295851618fa943c42109694a06383849d246249d61f48ad0a42f1c2c3a083630c361bfa487c5c31a223c92351c4550d451f3e1fe822710421f3a393c60d0d76) (ReplayFast.packedGroup 6 0x3e5489b4ddda0121a426bac3af162d35965c48ce9875e2cba617c869259130ae073923a96e70ebc5b94c298e0630a43038acf18ce0fa47a34c2998560fa494d8c2914e130ae3ae8777157e1f747ef8b8098532afc4364bdf84d62aa2543c5c325562f7c5434c258e0635d2604c7351e7e3ee2602c58b0afa26a25e7c8810f623ee48a5854a961b127490d4aff901a15ca57ec72302c22ab2563c537155b37742d544c799d2131a081c103019631bc0818c77020607648f4914f155a0ef45638b0c955b181c3818b21155630a45bc8aad04d61c741a38aff0b762bf47a24b0d8c0e1c0c61d877110d23cc438e85370b9246247a28b2f0ec216ac1a583470d7e41ca57fc3470e061d747a2889915fb14cc6014ac7a50a2cba556cb2107d22aaa550c71d0a6e172444f8764935f12747e74953804e4a72392c09d21711a1e4d183ad16d1040e39280cb0206453c59b87070d0e2bf462c4687819647a43928103229e2cdc86f8953158e1c1c86f91850d0e2dec1d689b692a71c1c8c289530d0f48c43b988d50ec21a1c07d8c4092a71c1c3b58c2b180a474482b8c25136d040e3928103154122661a38703157e0b962988898820747a408185bb158e2ab492f82e516e60eb44d742e58b8a1c0c3b888690ee6235443185371fbe3c9489281b501f60afc36d82e512a63e6c5364aad8e06040c56391e90c0e2ab491880fb13620eb45ba4aad82062b1c8f48b7f075a26ea081c1030e0647a43b9886311aa2ab457ed1e90ee623542e291ef07e21dac2054aad985e2df4604871d0b8e1b8c2bd853323b5040e381875d0c0e47a4556923101f62ffc5ba853502052ab6303870323d230c46058aad16fd2b1e2dd8fdc957f0d1c3918812955b0d1c391917495431c948a78feb23d24204381876b0ee61dc482b886310d20fc45508b251e4e47da550c7030c0e2c9c58e853701f640e2544c5c120ad1d0e0da82008e4b1d0c8f4876b01961c948a790df230a202c544822f081a0fc43b288d50f6221ac55683e915822a845358537068e22ac3069027157d2ab658b8b351fbe3c940da849d15fa16f4100811b027e35ac5854a89a3d22cdc1f48a6b075a253a405cb2307d22ab2392c74323d21dac06585d122e22f3c6b285c51d6e3e84117840d07e247bc46a87b110d6202c1f48a89154a29b438e8537068e22ac3028ac70e4a408c7d28a970af23b7a405cb1b15fe202c2dd8b0d0af63b7e21c90b29d6f35dc8f48eb70ed61c2435b8edf0b76413a6b1cd630ec93ade6c98173004e0d947c34d65a2e22f3c3a191e90ed616f475b85c51f4208bc20683f123de2354435880b07d22a94536871d0a6e0d1c4558605204e2b1a405cb1b1fbe06d44058d649f4347a47d083e914da0eb44a94fa18b8a1dac58d91f712d21f64406858311b221e42f28c8d22613ade8b88bcf0ba235dc8f481751f4247a475b83e914de0eb44aa4edfa3d23b7c7d0c36f1f42409c89f4fa1a10217143b088d511ae225c4068fad05ee293c52392a9127d3b7e2e291e91d6e0fa45538a6f12aa3e8454c4eb78b8a47a484090270d9644fc76f8eb70ec2235446c886b0fc6403434486f10af2207c2f281b503063f7c4af4fdda0461bbc7ee4bcfa3d20d5c5e7837d036a052c0f891e2a3df1b8c7db8b72a3c71dac20683f10b8a478c46a886b25924ad28f1c6e31f6e2dd28b8d14f22e1470e2bd91a4a32f2c941f48ab0a2e34a4c593515783720fa47f5514f8ed60d5c5e7837d03e210426b2cb1b161a35949358d5e81f71dc4434877311aa1c743718fdf01f60fc40da914ea2a3160c74c8f24a297046c133837ea29317141ec83df07e206d482b86d70b5544967ef92330dc536062e287050ee6449446a8d80a28f099c7bf51258b8a1dcc3b888d510d21ea43b38f370d220fc48f951158b8a171c6184f479e8e3f7a86fc71d0e3e2dba172c26b05c906e62e281b8a1031c7438f8ad89fbb04fc2cc855e9f6b17142e389a69f5b181c3484e9f8e823a7c7c34f598ede181c7ac4fa988de10c27a5c44f24fd3ce60b087230a6e170c7ef8ddda4b215ca3edc5210fb52a1e54392c89aeb437c3ae4c65893a10e48598fa710b606d43dc91ef07bd31462158250980f1c0c8cb4bef8a6640625f3c7230ae52f7e2198fdc95072da44d0c3b11345146e84085e284ff496479240cb81961cb454140cd86ae3562065c9a10a36032c4c58b2c8197146c06691470ed6032c490827e819b146c64480cd13422f7c5928c0906ae1dac1be8c2f023635d25efc9a1168203342e28fb506ae308c4e685350b122f7c8f4886317323e6c624451b8a3626844c58b268a37146c4d0898b165d146e28d91470ed62a0a28dc51b1507032c4c5c3571fb523ce5418f848a3726840668d770a362c3c7f591e90a6a25ac58e8ae324ba23ca28dd1e90ed60d5c28d8f7f06fa1a24388881f03e215e40da840d07e217143b288d511ae21ac5ef880d1a1612744c54291851218fa13fc3570d624b0c0e68291253e18ec31e844b04fd2f862e2853506ae161c5e8886d11ae3cdc7e081b507e2439a5e8c85917a12f7e29a87b110d63ce42a44bd19506152a5e7c357103e145a5accf4725912d4e43485aa8523051c148837e9507046c1be4a619b163cda4d0c0cd06ce032c8478be713420fa45308ab1152e29b42e28d77154a3e844a94a619342)))) (q (q (ReplayFast.packedGroup 6 0x2abc3ae838b0db220342b98c4a92d31b7c11680fb06ae040c5a18357164a16ec1b286fd12d22a9609f8fd69157471c1d78b0d16f91b7e07d822d05fe1b7c1ae83af17311b7e07d8357045a2d0224fc587161d08b611680fb154a0d749398703251e47c41d98733093d08b607d83571fd61b7c1ae8aa50c0e1c0c0818b2715c216ec5588ae3045a2ab236fc0fb154a0d741ab834502062e047f586070e062c9c45585bd0dbd22ae93c88ab15ae2b5424e8d869157181c3818af90a6a361c455849d10c623545948afa8dbf49e45588b0f15c62c7455681b50a6a08bc10086df0236445a594d1db1f6d2c6e3038aaf8e06492a552c2ff0b76181c07d835d068a1c0c0818aa514e22aa455a87230b8614dc455881310c621b47cd929b045a255a552c1030e0603ec1a2835706ba181c17f86fd154a16ec9254aa58b762b9458f87231652170c29b88ab1026218c4368f9b1fbe25b4116c1b5027e32ba07dcaa5045a03ec8c58d7f1f2a254c1ff923d226d2a9607d810318f52a1630f90cc950714dc3bb91890fba0fc48a985aa939f18841518676845b08b407d8b2e845b08b407d8fa11ab22e241d889c28d47172454344b9886649ea1bac4490ac508b607d8103045a2cc2172c7b30ae508b665082fe81f70b9454186a301f6160411685c5154a1c4c381826b07d2415c3ae877707e2201c3ee83db036a16ac36c87330c6508b617280fb0d462a0c55785c50b1a160438188990ba2252493f813f1e9610cc1168445150a12e40da849d24a6273c1ba8e86959b1b742d54aaf8e062aba07dc6a315060b9407d8acd161b171438183e9075e448482a87770cfa0fc43ee90f1173103ee3518a8301f60b923ebc9470762298a24fc5c50e0607641f487732462494c82a900b10ee127c10685e301ca089c28c879b8f321f5a07dc5c501f608bc3cd8aa70a6e0ebc5438a6f209a0ffc180872915911e6e2e283e92512415207dc95301f63adc1d992b281f7181c38183e924620ecc07d89b08d470b943cd86a30b022c6c54185c505ca1e6c351810315c316042bc8b81255a4a9c2e885bb045e04fc7a5844508ae081c57d84b91a7a12746ef8f168d471e6c3518b40959714d4543c8b5116621ac79891550b5525a64b48a87209a0ec459d8ae1055244da543cb1b116a22cc43588611fbe49548fb46a38c0e2a0c172879b0e062a1c2dd86a3027e08bc10081b50b8a2ac41ff83010e522cf489f8c28956317143898ae3163a14dc5fa8ab10dc51a8e172879b12a63adc3514aad876225aa543c2e515061714389879b150e0ffc6bf91bf1f2a06d41d1815b161e2c7429a8aac950f1e6c571879b15062a1c5654af9960a2be429b8b0c95972c3c6328b00950f2a0c172879b0b7a171438986070e062c3c58e8d870a6a2fd4371849707e20f6c0da8a870e9e3372558c38b15592abe39991f095070b943cd8acb0b762c9c55785790b022a0c09f83af0abe2db437791d6955f4a3c6bf8f9525061ca45578ab118be09ac302867d209a3cfc3194acb85ca1e6c3818acb164e4a3c6bf8f9525061ca46309197235a317a630cacb155f1c4c63081b918c62aba630c26b181219f46304c638d7630a633e8f3297eb235446b88ab101a48625c0c581221a2c12565c5810b0e2fd244cc5810b0e2a3a437d00711650b9643782ff0b76040c3cd870305ca35fc8df8f95036a4a0c37787290b8a226456587dd253616ac13583e90db21b749164acb91b21ddc1f48acf24162b2a44cc5c516862c7c59f8d8b1fbd0b9643782ff0b76040c3cd8703170206d45a2889918962ddc5548607068e1c7c13583e90eba0b947a24b818b8a1c0c1ed83f12572235446b8773168a0fa45678a711552181c29b843c913314dc614486f85fe040c3cd8ab518ce30cc3038b2904d60fa42e3886f170235fc15f8f9525061ca463186bb1bba482a437c6070b761c0c44c875c8f37328417f886f0f352a0e2c0858d134d273e6e2849d10fe21a42d648f384ee0a1c016486f97c23e846ac8b7f076226ea3f3c7290552187c23886768f370bfc7d08d59150508861108d8085ff032c0818c83020623cc17f8c79157a2cc43cd83e906ba2e2c38f83450c0e1c0c95d8f448f37040c17f8abd11e62cc41f48c790c0e1c0c95d87730ee21d7446a87a9087a1c9c5c5926718e90bfe08182ff15a110f61a3871f10250bfe76f88f3087a0d741a281030e063f741f4826b0ee61d143b888d50fd621a41bb811b024e0bfc6338b9b139e171479b8fb7045e0fc420687510e850bfe135870307d21dbc3da87450fd60ddc81e81d90c0e30947a2871f0e362e0417f92310d16360221ecedf11e6040c381843d1686319c1f485c50ee61dc446a88691e6e06d48df83db21f22e6a21ec1030e060764303843d1afe0afc7ca879b07d21dcc3b88fad11aa1ea439382fe8f3746fc0da8d7f057e2ca479b886f0f721a448de91cc887b181c081870303b23f741f4826b0ee61d143b8876f1f5a23543f588690f521ed439382ff057e45245c083470e3e47ec1bb42ff84d61c0c1f4876f0f6a371421e87450fce47c487b82ff01b202343cd87fd0d013f760818b449f5b1c0c9298c2504d62ca2479c10311e631ea7d0c3571ab2254c75b48f382063b7c1ab8d591f42145c40f81b51e6e21b442c88f313a13e860818c689dbf040c6134eb79afe) (q (ReplayFast.packedGroup 6 0x3b7a88bc2a90745442e795855c9fc71ae47f151098512322a87cc4a70569350e02a8c6489a313446a1481b903616aa7acc7031eb143ae18c90eaa1ef0b7c16980caa1e303cc80a50df81ce146284ec0592139431625f90c4a19b0e34352406d81e201840364db3884e3e046d9861d04a1421e19580d0a10313bc20d8464918308644604d298d5e34a2839c6170c91353635586171a991ede22a86b30f6d419e30e8cec8a770e3443840f981f214ec2b9503d892e14aa678c5bb19e1408e0dd8fde954b16ec5524101820203e42a5500987160e2475050018b8a2b2a7ffc6fb0dda0ea27f4c3490eb53f761a2875a8f0f1e1c39a4fd7814a0c4a7dac59f1f753eb635990a90b953e8667682db245d33b63578cec9f3311543db4f67865e09848004f478ea6442a79fc31d2211071e1c681c6966b028459a4f178d66447268cc6b11a3132863598ca09ae71c1c8be4199820e0662255c05b095521163b68d7289bb0c6442244db89ba1d5c26d4ef186361eac65b882e9ac3178c6b087649dbf1c0c3b94ed9824a33fa76ac7170b0a1cd275bc63b245240c2743c35b06f9396607990669ca7164c86c4e4b87ce1dca3e4c535024a152c3e48fc29bff164c8e44df586c20d7c39490870c2a1f9c8189295172d372e6e590449bbf17147db4095812a0c4a6eec16d0751362e37786f10231361e07480a69b031864226863a811703640454d75a54a07fa6b2c6fb0dda0e9a6abc2a104c92ac63898ab09a8f19ac37f4d3d8e5219da66ec233082132be2a081d69943186c13e863c84c7098c1764155840e080c084815499370d840eb4b8da47e2e3462a4c79805a073495144a18b8e219223ad2a115790f3e2508475079d31d6226853f0ac505c60b882e298db073409a82048947128c7788e5905f23b62251c4a305e20bf472944a39c960bd476a44759ffe128c17a847498d7095c175418f9bea063c0bf8dfe98cb10840164c6387d20f8c53c48c987c62322630c6fd06f9317e83c83a896a71d947db8b5298b31c1c8954ab18e3a2ac262bc3350da5312e7df82dc987f040c90e8c0c986b1ca45cb86fe98670ea4614c1130dfd305e5cb83a4980704d40164bf586b20d6c0164b9786be0d840164b8d8b8e30ca5a1d14316852e062dd8f2b005a04dc2af4b7d81423fa25bdc13d07012d9637e83a496a71c6c5cb4b4397ee172460149a99f6a26d42e489a894ef017c53b410b8216043437f47278e261c9a59dc36107492cd62de8c9a804b0094599c2db2069009616d86170d5e190c3248507165212cc01291d507ba49b41874b2d917e1022595c5b719ad2ca604a830e964b0fa49344b1b8b0a268a586cc2713a22c2e2bf8c4c95fb2bf42be858b12912bf65478585128d2be654d8aa90afe255a570c3ad13a125a63918537093a17244b492590b512b766c9820095ab19f459e4ac18b6e113c2938fcd0aca14fc560874f09c613640fc8f670bf12b062db86010bee07e47b384da95631c6c623468f8c0e1a3a4b4c5c912d12abe29a853318612a0e065876d046e498a530c71711fd26fe4798f7e92d314dc7cc495395a209ac5a24921819624763b6891c913f2d4c3b8480b95a20fa45a2473b8e3a0b943b047278e3a1c7c5bb46df8a6e2bf21a9c71d0b9214dc44f876085ff03242eb422d86a61cea05dc5270175088629a9220820714d429b8c0081f726fc2c28c34819703ec0658221020631c417f80fb019608846368ab7020631c4380822d16560fa41d787730ede2e0c46a87b907fe1c9c180872918d50bfe1ab835d22522caa116c0fb0442032c0818c711f4235645c183b1137d0886065810301f60884640822d166a0bfc1ae91d285ff032c07d8221187e032c07d8221158208b459a83e918b2040c64087010b862a0a116cd470196040c07d82211902305c3808ac1187e171c116835d18b22f8436f8b34845b032c08180fb0442320460b8b8d18b22f841d78b348443032c17f835d06ae08b407d82210b761c044908a9512ca04fc117896904022abc0da8f46844303ec06582ff045a0d741ab871312420d14380880b152a14cc4b48add155e08848b348e38c1a1a4217fc8e31afe3e5417f895325061bbc2dd8aa5226d238e53080cb05fe08b407d85bb0e02248454a85c315062abc471813f0b2e485a557ca6b07d22b7254acd7516dd298665082fe915716044554977971e25a61d78b3692cb238c4bb8adc91c70ebc4b2480ba3962c2a17fc22d01f6032c17f8fa11afe3e548c291bf25061ca40da87011016238c4b48a83188125a61f491591529238e5858a611665202e405927d18ad0bfe07d80cb045a0bfc8c287011242238c59b492196f60ebc59148e3875e29ac5b786df87d22a0a17fc0cb01f608b46ac86df05fe0ec45f0899c915716344d546df96ca2f845bd42ff96f60ec44db422d81f6040c0658c8281f7040c07d835706ba08b417f912716590bfe36f88ab05fe16ec11680fb06ba0d1437e8b1b240d22ae081822d01f60d5c59886fd05fe16ec55e834516350bfe17f822d01f60d741ab8d648dbf08b407d8357165d08b607d836506c61bf4081822d0dbe16ec45585790abe157409f81491242163422288e3253124864908d56915703ec1168969155e0d744554aaf92d21b7c2dd822d01f60d741a286fd0e06040c5cd8acf07d21c7c63385c520ae) (ReplayFast.packedGroup 6 0x38ea4c0ce35130213dc27a8e3d1c720ccc4674defa20e388a4c0c981090a38ba473c18b06320e341228def11ce1fa43f68f71107240240b3477b882a13a497b862f1c56039c41e86531c4e0ccc97985071c66453c3bd90c4a5e703bc03080d09b330384037483d907a119a00bc0ef00c236640088017083638cc97b92f30a0e4be432992fb9c4e0ccc06852f981de0184274846b0ad6159c70f8e39033e465c5c988cd1c420ccc7158e2d0426389c073907aa5ef38f41b58e2a9b334bdc71e864d1b3220dc4c8c78513214bde07784e925e6119c23286530ad6159c7138e1f1c720ccc2868b92a5e703bc0308837193a4bcc80f884d09d2143471c85db1c564bd6073851ca5e7034418a832f066638a471382490ca60a62978ce37090e38ba977c64d254a366441ed1ed0cfd20b620d882d107a407c6cc442d8a0a10b2976c18309354bae02e87ad108206a400b84a89b07020c6c152e9810602147148e3309f636d296fce3b0cb613dc2448e370e661a044468499202e119c8e6c017108d424e073832723f530ae71784cf899e4732467c4e900da38d23d2c0b10c9e0c7c3f687a511861a1434582e79f0238ca121c64f06320174121800f002e00141248e29065a0b9c17682ef07ae0cf471087ff203e32446cc806f1c6237a44678e3909f2085497248cf80ce0cb4284806d1b6a38d407784ed1856082471148c38632233c27684f91c6a38e44618005049238a4196806d25be37a2461c64f0632424c14c42e98c9e0c6497280830102003c7148e2111860a641eb832d05de1fb417487a525cf1a1436252e58632017442087ab1fee090c124878f05de38a43628d8f1f2e1a141e98f868a3302fc71a836b1c62109c28185f5097612f43428519119e437e3c78850864b38d43228319192601a46638cc51b4e13a427684eb1c6238f471c80670bde388c07a88cd1c5a384c1928e1e992700040078c928bdf142403385ef0cc70bfc068432588e2198c322806721be0e0c19290170f16429c0378179005e41e40898c34838f071c70f45ef8cda389c18c8645065e1b24714808304920c7c42087ed0f3214242ea85d90bde38d4273851f1c6612f48cf52e38162085c70f919702f2067c8538de8a1bf05dc83181110cd1334670f818919a1326671d836b9e7e193418e80e709d21ffc3fd8805203e1fc43cc8d9908d6326486f851d0826106c2e38685097a38cc1b58e38a5c338ac18e80e71c76200c167c8370f260b3c6cc52dfa15601ba5e2c4ed01c22f1485351279efe3ef402881508cc3181433045cd81ba1732366c6cd057944968929126a5bb4b7496f89d9024e274a96fc123024a293296ec947124e04ac49f52db8b7a1362438c03710e13a1696d8e85098638d296dc4c5097e38ca96cc31b21391fd607087f5229d4b5e20a8d98a5ab082c2b58168a1a313a486852d380aa1182967c04b02ad4a0e027870b0e1a1084941514f897e453a3d0c7a10a31402600a84649d4f40247534d058a6a34142d44e6b822a073a6fdcd5d216537ce7358dfb1be54b3611e8408a58b10cc90452c380fa4aca90cc45124314af6299857d0a953f0e22a92d09097212c7e152bb8562124295cce4b11a94ad637886fb0ce14ace15482baa55b407446a514d8d664532954c6fb0c7d4a9e2438640a1df1bc487752a59c4a18bc7174f598d723d620e2c829038a41c2950c6b10c752dee1408b7aa15316e422d90a91a3148d691a904aa53f186c13e8d18a53b12b426c529b866a19224acc267057924ae4ac8971025624aa94ac67d13914a4e56a8b36a513038406f8d8ca50f0ccc15d437386e20dca942c2db1afd0dce30283731ed14a0e26a846089af135c6d04b0382562c0a7adc6051eb54a06513812713f949f62c38c04a4f705cc01382aea4f31c2c3869273983219f460f526d845e06ca935c2a5057549a62c589aaa4cf03b407484929feb039c7fa442d885a12ea92fc10b005949763869259875230cc83c4d339a66446a929cdf50749492e14292418d6618f291dc0ef048148de2dc845b0ab948ce2868505195920465cb8810a463037c8d6508da11a4222916c5c521413e4638b85c31f210b9638e82e50ec94886299871d0dc6171c2bd82e4a217164c2b24d878b76442a021c0431b0d4876029855ca4370fcc1a683ca9f1314dc7c452198d62190290bc5bb0ac5483e1c48324988f0cbc72c4c218bde174a4e5cc47139615fc6104325864a0a725b2c6ef16c9481e18c92058ca645d2901c653064a21728fdc4f7220147de06a806ea3e7083407287aca3e30aa415a51ef8b7215928f4c027029d478e085814ea3b7098417151d785ea0c5c19c51d3883613bc23351d18b1e43628e6c4fb250d472e1a683cca3930ebc4b54dfb831a37ea8e3ccb7220d37ee10e8e6b1bf546f61cd84089feb0c747fa8f3ea35b0c5c1a05197821e41e28c5c503084e09428bec35500a20df28bacccf08ce45c600880171081459e27c84ed0bc541ce3559072a2b3102c3a7830c8cc319f43305155820e05ca43ec0df10f9454e2e185e4a29f139c28c514b80f6124a8a4c0550525450e5fa802d02620df289bc47b056d44ce299857d2266152a898c70311fe1b547b4512b828a165c2b0512982963ef2892d125129a161c4a3512795362af42c48956a24b16342c58a9295f32bf457c511d87ca))) (q (ReplayFast.packedGroup 6 0x82c0c184e901ca0e2c00a80230f763fcc0e487830fa201a41dc83b50456089c1b785df033e020400b42438836119a0cfc1ed0f8e3cc43ba8ce307fa0ca485040238026388c105805f02c6003400bc0c3063638aa00ac0131c4603940c1820b19863dc43be877f0936089c1da83eb1f95004e71d8013002e38c41588e250ef638d400a802282df0e2c70f401580260ac471280171c6205bc2b38e2d002a387c0cf8174802b0e2c00a416f8fe2004c15280171c6238ec1588e250ef638d40308e2f082a4bba011c4891c6d00562b580151c55005e7158013002e1fc42b38e2d00460c6c71784e50a1213f42818e391c6a38cc26d8e850436021448091388047004c1588e250ace38b418d80ef00c2034484382a51c5205bc17882471c420cec1608832802f004c2b38e2d1c76387c00b8e3910a6142471b82430716008a121c01300c203bc06883331c7a38ac3fc87ff1e7e308471a40178026159c7168017007b1d7c71e40238316212200bc01301de0184199803c8027005c71b8013090238c2009c0171c6e214c71c84871c5e090c7138e3b01de0184329841509ea119c41b901f193a213418f8e29065e004c70f8b931cb2141c71a8e331c56039c8a740139c4e38ec32980171c6e121c717841510a638e427a8467106e327441a8f71071a0a6c00988c0802f090c7138e3b01de01843f88e2f002e38d428087e91c6210540118e291b6a0cbc71681e5172638e470f84f50722480a011ce271c761fa471886530486005c71a87f11c5e018472c83351c5a38ac34184691c3e05d48cb838300463882234c3910d4a1fb441c856b08d11fa63f48017848638ec0778061002e38c428592d91c5203441218e27066a38b471580e7071220bc7bc86a48fe3121c71b8e3b090a11ec71a80171c61090e71d8e271c7a193c19391ed1c6e38ac3998681111a405c3f8920f053249ec71682430d0a230a8f6ce3b0912120471a92f71c611fa623f8e348d07092418c8e3b02f2067c70f838d052e1fa43bf88488acf0cc407780610562389471d868301a238c42b385011c6a1dee3bd801725e1159e0308e3d25ee193471a81e5091213ec71c8e371c661ccc2b3908123da1a02977ce5925de38f2341c06101de0cc406884fd1c6a142471c84e51c56039c96a87330bb6147442687fd0d060ac423d92a4a5db11f471a52d98a1603bc03090faa5ab120471b489d8ca6193c718889d1c7949ee0738e350166034c030831f053a38a41c4838d1c5a387c6da88fd09fa38f496f8e30a1bf0ccc71e80cf0ebe43162eb8e38a16f082c10690939c3e0e6c7164c29822230a26cbc7991b2e1752846c179030241f60b98e1ea0130c5c178908c848b086410a820f1c3e3884711816f048a37a20b4c4991fa640241c1839b1c3e061c0b450098cb2129c718864508d5379e27590b6988f3cd46238d9f89da38d2623c31d0bb23cd471a851d21be1b12453c1bf1c4d107634282ec855b0e0c1cd92ed1c3d068e0ec81ce80f3119c20e90a680d3020c190904280c7018c0bc838309ca01d46f481a300f201a471884f71b3e4bec71e406980c601d40d180791bd202d42728179070601a48c588af1c6638bc279907d01a238f43c58333065e405c71386a51c5101a60318075034606cc2f78e351bd202d40bc8383114e38f427984f91c6638e403481e5055a389a453c645188e19b47148e27114e41922f7c0b5017e17ba0d1c0751bd202d406081790706068c71a84e909ce13b47188e331c7a11e48c58e2f0c8a19b483e8de71c4d068e272847d1c6213d426e8e3880eb068c03a4069870605e48048e3900d243148498e30a18b01a4272851102f20e0c86284dd036543160318dbb1b3d424e1c18179201238e4272847d184206ca804c0b5018213e427a8e3d1c62462c23f86450cda11dc6f48e271c5e41f46f3c2290539364618c8e2a89bb17ac2ea4075833e01d471a84dd1c5a11fc71884f7182f059c19a8e3c80eb018c27484e709da38c47198e3d084e462c6c887290cda01d460b40799bce01e40d94de7816a02fc6dd85ef89d2139c27584ed1c5638c47198e391c7a17bc8c544dd89ba03c40d944dd89ba06ca6cfc0b50182139427b8e3d01a20cbc7148249114e0a5a26ece2302da018c0bc8383017e139423f8e3109ee38f40688333065e389c7148e2b0492137401181d903a238826c8c4eb09da38e471e80791199315e2128d9e930301946638cc521124214712802f04aa00dc01684251c5d214e03080ef090e38bc24084891c6238d420a84e91c764bdc28680d1062a0cbc1998e2910a6389a473ce37034641e2467c6531c75091602f8e2b01ce00d4037878b202e233c7138319048a424c14b8e3d070614342838e391c66379c10c82151c3e364c71048cf9c56039c01a806f0f16126427288cf0c8a4b8471e850d0a0e38e47198085210215bc2b38e1f1c6e068493d919707363884716821325b1233e1c78e330a0e326471e416789ea233c71c401591ce389c0c58167002a030418b831b063a38a47168e3d210211ac71986450d3a141c62b416780ca20d441c8f710f2a4b540b381691c46000c0588217043242147168e391bd20cc4077806d119a38ec97b8e34802b239c713818b130237a406f90890f163f4c0b38169002a02fc23249818316260427480e708ca00446c88e23002e) (q (ReplayFast.packedGroup 6 0x407c07b80271c66105c17683bd20e2090a20bce331c7a1394040801500ba1eb40d490431922407c34284150b4a090e71c85091c62196c121441589ca12a420d84171c6238bc23d84791bd2200c85343e189ca03dc013850b0a1a141c7188e391c661694838841b083908ee0718e2700ba043c71080810222005407b802707e2084c11d85670bd61f0c20a84e50a16143428387ad1c6238e471981a90b4a41c420d83c707c212a220ac23b0ace043c710821307e2038c71380810226044400a8027198e331433386450cd238c434d8e29082a175c342869d1c7238cc27a85a525d51a6e1098015005209241e38d83063e13bc3f28e33208212ec34282d08ccf1b4411d45eb847600542b38801068238aa2b3c02101a61e0c06885011c6908ee0108e3d0476034c3c185eb01a10f8634284151c5108ee71e823b0ace038c713805d021e3884040801504260b9c821901f0f5632740148bc91c62196c1c4829f91d20a7a173c4f709e638c48c58e32847738f40718e2700ba043c010864505ce1bb4394817507c208ec27284f909da38e471a8f350ba908ee71e8e2104260fc404080150052006c010802701861df43af8e390476141491985a30d5e4a8c171423b82f2084c01080d10baa176411d822b1c450f860878e2107e2038c7138111002a009c20a8e2907120f82173c6451c7a043c710821307e2038c713805d0226044400a8027198e331437f861d082a38a412483c705ce0b443458e331b0612d6014802109ca13b425a87db1c690b9e0408015208241bc27b84f305ce38c220ac3db05d90f8610983f100ba020415f83c720ca0f845a68d670d7a410a18ac7ab03921a9a071c0e3073638b4010831501a61e0c0688e350a0213fc20a4315862a38c402f810f1c42038c1cd8e2d042604440898cc7198a0e8437f8383010200543338e3d0da638d427487ab0392084c00a80270d4e0ff471483bd0d3643ca369c10f1c42038c1c1839b1c5a0c5471886671c7a008472c91bc8ccf017c1098081002a008401384f70f56072465b80230bd603446dd8e231c560b2465f82ef0d4e0ef41718e288bd738d427f8566862b038c1cd8e2d0222044c6638cc507421bfc01486670582094471e85090acd038e0898111004e331c66282af01c638c40d1c6670cde1bfa071ccc5198e044c0888027055e199471e8645021e388400a81a301c637a42f58315042a38e427f92e11c6917ae27b80f7004e1e0c71a84fb09fe38cc71c8e3b08361694233882d106238a48098dc920e2107625483bd08390c566628cc70cca038c6f48e3d09ee19140408a5681c738f427b805f0102004c7118e2b0412038c3d581c5996e32120d1ccc5198e044c0888027055e199471e802101a2068c6f4802301e238d20d1c02101a2034c6628cc70226044401382af0cca38f427b8645021e3884040801514ae008406882091c464b846dd4015804e331c662831510a61b4c71e8015055e068c70f8111022619920d1c315004207143698e3d004e214c00a82af0d8e03444278e31017a03dc0d1807b1bd2061c235d0af02ca38e42b585d51c6e17b42f580f482d723040b1816b1c7215ac2ea8e370bda1fa20d1c315038a1b4c71e802710a6005415786c70c8a213c71880c10f7a20e423590c4816738d46dd80f11c4637a40c090a6802b0d841c186d31c7a071442980bd016603dc6638cc51c560c5c18d8e291c5a1a6c1cd839d0dfe387c08b8e21034637a400982b11c4638ec0c180148347061c0d1484f90a622344274269806a09a40b1488d805219b416041c5838a213e71e86d3863a38aa190ce3920e238ca113c6d302d50716429831501ee009c0e2850b0a1a141c7188e391c66089c15783830642387c2b788c10da73dcc8404321804e214c18a8227055e331c662810f02260e841cd8e2d1ece213a113c1c50a1638c42838e330836143471c8853018203dc014801b0042331c662864508ce20c48098227077a4a648388665022e3882113c1c50c8a141c719850d1c72142c7188853062a03dc01382ed1c520c8471684050cae0e0c0bd8e1e838b0c5401381c505da089a0e2c3150042214c014801b198e331494c81c50da619963328d46838b00a41de8853062a03dc08981171c3e12ec7108e330da619143368e31038a4312429cd911c4d200e0cb8e368347200c0b1406b8302082c07b80031b46068c035484f864238a2424c4ed0652410a41ec7830a3e4344718451f8bc21e0c28f84bd0be920d63c185111c663a147b0483381060bc47fb4185830a38da3c1c0e101ca1e0a417c26105d91f1e07180df0f07388c0098de88937321471e4415807a38e200ace2509361eec3c188491c6e120424484871c6238d471792a5082a00543e348039ee21e4485347f1830e37a23f4c1831c451f1e274883c8f4b13dc27692ed1c6111ae2b7846a8ef713e4715831d01c6200c8364683871638b22b3c75f1c7111a623b8e2e8677019c0688db5066238a47138e2b0106092444e80df0f4a41ea160c50b04a1067e0cf8645094e089e71483171c55067e715841b0182119c41c87950166331c6628317214e38a4253866b0cca061c70f865720c6468a011cc991c5500560118e2d002a38f4034c64d1c75005671584e900f6004c7118061002a213c4668e390bbe4bd2011c4891c6a005e02f80131c46) (ReplayFast.packedGroup 6 0x84400a805b0166044c0618f71016238c407b8027055e0e0c01180ad118238d42b58e391c6e13fc26e41198102038c70f8211002a016c059811301863dc40588e3101ee009c19982af07060462089c0b11c62008427284f709ea38f471c83330cc502ce0da80e30162044c0e58e35036a059419881a901c6387c10880b11c6203dc01085011cb2034471180b301e21e2c6f48fd3030211aa0e5ce2b036a059419881a901c6387c1088081016238c402d801509d241220d4c0b101c6159c08941a381c6387c0408211002a016c18a41659c5a06d40588e3101c60084089833302ca139427480d11b764464711416581c602c40da81130666159c70f8211010238c402d801501ee030c7b8816f0233230471c850d02d5044e6c592b50ce21be408c40b18162044c0b78e2c8227038c70f805b02ca331466382150352389c0d18e210422005404082350f561e3c83790130cda38f4153864501620e0c07b8405077a072c36281130d0a3e042eb8320846b08540d48e27054e0084069878301a213f471a41a3822a045c0d141ff865a38ac71487c71b0506a60718e1f071a02c20b2c0b101c6387c34181651bd21394010807b01a20cd471e847f1b3d05960718e1f030e059405a90a682cb02c40718e1f02ca38d40ff81a882cb139407b80bf01c6387c3c58fd302ca11f471b85691c7238ac11a852d0ba908d63c98cb70f16405c05a84e5042a08d4713866d093508d610a86450162038c70f802107220c7c7168db51c510856014825101620e0c0718e1f004e033c15781a9871a389a058c0e31c3e016c00a80f701621394284850309fa38e47198e35043202143c187ad015a1e642b48e3708f2453c71740b181c602c47b88791035237a47158209031211e465c8e2e84131f1c85341ff89da223471e41a981621ef43cc801308fe11ec2408e231c6a38bc71b85e1107a20d20c2ccb1000a0a5a058c0e31c3e00a46638cc5041238b40c280b1017e086410582111c72388c7108013022a045c6f481ff1c4e094410a86691b7606a471e4215802a00a41288645053a365c3f641ff866207fa0c2c0e31c3e03dc0b181850fe108260718e1f002a03dc014821702c6094432281851bd206240c0847908fa388c7178e350bde00dc3c182091c4e427415488fa8413324c41f4185802612040c28e2283ff008406880e31c3e00a46638cc50432082c1088e391c46388411a8115034609420b7c0e302dd044e28485031c72169471940e38052082471e811301c60b0471840e381c6082471e83331c4e0cd4716832f1c522eac07182091c7a0ccc713805d021e388419a8e2d065e38a41e382491c561f1c0ff80cf0102005401487e51ace410482182d109de1a1410a411381c6082471e83331c4e0cbc7148e2b0f8e0cd471680cf021e38840898111198e331432286690d3638c2104c2091c55085625d8e328413082471382151bd201640878e2101c61f1c0ff8081002a0a9c17387ab196e08ee3e38c84842b038c1048e270662004c2044209841213b43d284f705ce38d471b8e310c8a11dc23f8e2f1bd238ec65c89910f25082602e87c703fe043c7108081002a1eac65b82091c5a08546f480131bdd08560ff810f1c42020400a80e3019e00a410a8e310cb6431a10ac2510c8a369a104c7c705d238ea0ffc0e3019e031c0878e21002a008405880bf042a08241098e391c4638b44668013066238f46f48e27035247ec71841a9867638ea071c02101c6389c0d480d101a607fc71e82431c660f2471180f31c5608ec28c8e3a847700840d480d10792388c6dd81ff1c7a38ac27680d3047638b40718e27021e3884040841725c90f261218e3303fe38f401081a901a2034c20b83c909f213b425a8e391c6a38ac3428c471ea5105e0ff8e3d01c6105471343c9821e388410480e31c4e07fc71e83c9082b193c71d43c981c6389c02e810f1c42020400a80210352034406987ab0f1e090c71981ff1c7a00a497384ba84870f2471881ff1c7a13cc01081a901a2034c11d8e2d01c6389c0878e21002a03dc01482510c8a090c86243c983fe38f40718e270cb60f220ffc1a90da23314663810f0222044c11d8e2d082a07fc71986450cd20f2471841ff8d321a740ff86fe882b06a436743c9804206a406880d301c6389c0878e21002a13bc8ba82091c46004c39b8de8848701740408215107e030c1c187c3080a0ef483841ff873e43220d4c0e31c4e07fc1218e2909ca01740878e21010200541e48e310a12140c2858e391c6638f410a85a5199a1a2c3d6878b035210521e4c0e31c4e07fc1218e290492139402e810f1c42020400a80f71986105c71e850d0a0e38e471982150186410c42087c3203e195432e907121020f041e4856c882f0924272810f1c420054423865b0fda360c41c8215082e38e420d85051c6507fe071810f0ace07fc6f480df1c5507fe71087831c6a13ec71984ff1c72169427e8e3d002607fc33a80131c46389c3c18e3509fa38c432d8a31044a1494627424389ca038c713810f1c4200541218215041238e4711850d0a12004c71e8e31220237a2121c4e501c6389c02e810f1c42020400a80c30f56410c3d687c3193a407c0d483e11c7a090c2818e310cb6473420bc4e508cd090e0878e210102005427280e31c4e017406187c30f5a06a41f08e3d2086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388c2f092d4802f003c71380131c46017470f818304160ac471287c71c7601841b580171c7a38b403a85df1c7201ec466407589d208ac3cd92f480bb01f40b3400f80220c640078e1f02ca0174402879925ea05dc03a907880bb1f1c1a0400f86321f1c71d80131c46082c0078e3109d24812007c16b25aa003c0098e2304160c6402e87c700c2379c71c807b017213b42738e3d1c66233428f8e2d238e214205cc31900ba3d5a007c319010a02e40078e33084e140c97a884d1ace22a414c416b8026388c2ec85df1c7205ac04290c31c6505ae0098e230bc238dc105831900ba1f1c24083411c6222143fd4167802241e20b2c0131c4600442f088e682bf38f42868e3900be1e0c272825504ba389471483171066033c08b8244822b38ac3e3850b0a0638f4719811504aa0974712864b1c5104562818e33010a142471c850b1c7a1f1c00882af022e04546f480131c461dec8de8e1e822f086410d9092822b0164042831d09ca44e484e8dc1005e107c7b641138a12094420f8e2f006e109c3fa8e32820b0ef465f406b9c56064c85b83830f8e00449458e2d07360e741ca8e1f13021e2c1ff8fd300d6058a07bc8890ffd038e8048e2880df034c03740c384be0e6415740b5802215ac70f839b02ed02ce18c87c7002232446b390a7030a05e40c4838302e502c628887c7064902b670f821719a101a630b85ca807b38a46e98e208047071c6f440218d5e0c4a00acde9016a02fc060801500ca229a00ace2b1c4637a400a8f3520bd005619983351c4e384c7164011805202c4718801109ca13d427784e91c7238cc71a84b30a4e430a008c0ad002238e40348e3d02ca00f401080e31c3e005407b80231c46082c0d14023816238c40118e271c56004c6f488cf21d501a605680688043044c0588e3101c6387c2b58e370046389c0088e39002a00841058e23002604646f491fb1c7900860718e1f0046389c1c680b11c62038c70f856b1c6e004471c801501ee008471e816502321fa42554021815a008c71380b11c62038c70f805b002a196c0109043203e359c14f4021802238e401080851c66141433140ad8022369471c4023802238e46d280111c7202cc7108117022a038c70f801501ee00840138cc7198a00f401180691c7a19940b2850d055e03441c180ad0416388c11f85d480d3041403440b7830e429a011c069016238c405b80231c7902de0718e1f016e057c0b080111c7200f40588e3100b6005407b81650a1a030c7b8816a816f01a40088e39007a02cc7108117022a038c70f801501ee009c6638cc5016e37a40098e230416041471e866502ca0abc1c184aa820b02c40118e30816f02c471880e31c3e15ac71b8069002238e401e801501ee009c08280b70416388c08c92e11c7904662868e56820b004471c8029010a000471990850a0a12cc3ca85cf097a1e6425240b780b612ac3d68105070620e400382af0c8a06f2034c0111c7200f40588e3101c6387c0108e3503ca13fc71180d1041603c46f4818100d215ac26e8e3680d302c4718801514ed00f601080d30f06034427f8e348023044c0598e21007a00441c18027016e389c19882af198a331c08b81150cca334c71480831c7a19140718e1f043202c4718856f00b6005407b802119b61eb401188391c6a20a4719818321e2388a008c0b71c4e00f419880e31c3e08640588e310ade02cc7108117022a005407b8027198e331446087bd107201a40568083010a00447148e3308da0f5c3228ca3055e1a7c1ce86fe80d302c4718856700d100f6089803c80d338f40348118807b38b40588e3101ee038c70f816f043215bc00a80ad02ca00f205bc0b71c5505960148083010a38a40b38e32816f038c70f8219016238c42b7801501ee1f1c0b28de90026388c05b8e3d02f6068e0c18cda82f7009c04180851c5238cc0bd869d21e502de3e380e31c3e08640588e310ade005432d80b682f702cc71080b11c62038c70f80f7077a0f5c71683911182075465f41658f8e05920b3c5070d3a12ea0b2c0e31c3e005410c81be816f333c8b8846c816702c471880e31c3e016c00a8081042238ac05987c70c8a02dc8588e38816f38ac0bd80210f8e198c0b28e3d01c6387c1088081016238c402d801509ca141c28687ad1c6638e441c841b0ade1192059c0e31c3e02cc713838d1c5605ec0598e27016238c40718e1f004202dc27284e902ce03446dd8de9103a388a05bce2b016e38b43e381651c7a038c70f8211010202c4718801501ee02b42b788d31c7102de0bd87c702ca38f40598e2701c6387c1088081016238c402d8015004206a483780b70346404c6e4856f1c5238e41f08662835302c471880e31c3e008427284e901a238d40788dbb1bd2384c711417b8f8e059471e80b31c4e038c70f80b11c62033c19a832f1c5a38a41c881a309ea43120b2c0b31c4e038c70f8211016238c400a865b09ee05ec71587c702ca0e440ff8e2c82f702c471880b31c4e196c0718e1f02f60e3408c417b81c6387c0598e27071a05960588e3109ee038c70f8211002a020402d87ad10721eac64e80b31c4e196c14f4119816238c40718e1f01ee0084069878301a238d427f84fb1c7205ec71940b38166044e3e38e2a8167044c0718e1f01660cac1988e291c5a0e2c0d140b3823238f404080e31c3e) (ReplayFast.packedGroup 6 0x38c400280d30cb2126a00ac015114d00360008383001a389c0118511000a003c2f780f48047004c70f8005001e37a46dd8e23103a38aa00ac0031c62003c6f484eb09da38e471e866d022500360018e31000a003c6f482a9001a388c6dd84eb00d90036007806b1bd1000e0098e1f000a003c27484f709ea38d46dd8e3d002a38e2000c0131c3e003c6f481870026387c0018105000a000c0598793196e004c70f82111c420004715800f1bd2004400692311c5100361198dd2800700040068e27004638ac0098e1f000a034c0078de900b23ddc0178003006e00d42558e2f1c4a0e0c02e40238022020c0408e291c42005e1eb81d6801b003c6f480131c3e061c00080131c3e0014069800f1bd201646618e2b01661e2c3c88793001a1df465b8e230672082c2e687f707da02047e5400da02e3f4c0098e1f000a004411990cd119600f2000ce2b000a034c0078de900b2004c70f8e2d042e00048218d670fee1e2c0068e2707220612006c0170026387c7168217001e37a402c800501a600043fb878b001a38bc011802f006a389402ec255000a031c062800f1bd200441578645005a319420f8e33072638c2011c0131c3e38b410b800f1bd2016400280d3000240ba006c00f1bd200dc02e4001802e38b40098e1f000a03140078de90022020c0428001001a38a471980231c4a095c6a18e2f00ba1e2c7e98187192d017600280d3001e37a400880b1210a36ec02e40239c5a003c6f480131c3e061c0078de9001a004c70f8217000a034c1c58268802f004c70f8e2d042e001406980c5001e37a400883830046389c0338083010a00347148e3304ba005c7178d431c4a01bc6dd8e23030209a2037c011010638a412e80851c6600140628d431c4a003400083830026387c10b80d3001e37a428880f504d20624037878b1fa611e471888c11c7217b4861406f801e37a40378004802f38ac03380811c4200341c180131c3e085c002800f1bd2004403a8dbb1c4606040b18d1f0f7607640e4801680eb0e0c0098e1f001e37a403a8fd3030e058a03ac00f1bd21e2c05840678026387c10b800f1bd20e0c8148e2a80c7095462b402380260a541d14013800a034c0078de9002205dc83c81791c56004c713839b07420e64716831b21562602009c0131c62233c7158319001e37a40098e31002205dc83c8063000a034c39b4013802200140078013015e03d423e8013802241e4002800f002636ec0d94013801e14440089079000a08e407a4005801e37a400880231c6201d471a80ad000a14242858e391c7a083c10c8e231c3e004c0578e370bb62f12009c0ad004638c400285091c72086470f801102f241e2002c0ad004638c403380131c4e38ac0078de9000a387c10b8e2d1b6a38a407880b9036d03c60118e310026389c05680051c3e085c71680671b6a38a4059878b202e4332002c0751c6a008c7188e2b0026389c18c800f1bd200440bb9079070605e4059878b202e0a5c14e80050c8a462c4578e330fea38ba059c00f1bd2082471540ad81e238a405680231c62019c71580131c4e0c640078de90f8e01640599043010a38cc28180d1065e38f408a8645192504560098e27082a246a078c0ad1c56004c7138319001e37a43e380590106410c059c00f1bd238ac0098e2700ea38d464880b11c5e008c7188479016502c601b8d9880eb02b40118e3100ce38ac0098e270632003c6f487c700b213f405880d1065e38a404180752086324407840758162008c718806709fa034419a8e2d065e38a40098e270426083403a8e211c461a9411492e2820b082c71140b19c7a008c7188e2b0026389c0078de90f8e11f405987ff190902b60118e3100ce38ac0098e270632003c6f487c709ca041408a80ad031238b46da8e29016238d408b8e3d08ee38bc01b90850f1638ec80b864f063d045e08b8e391c56004c71383190f8e003c6f48105022a02b471680231c62019c46641179c56004c71383190f8e003c6f48105022a02b471680231c62019c27584f909e238d471e8e33066a405208ac0231c624bb4058c00f1bd202fc0118e311c56004c71384e71c6602c48c5410580220412078ccb908d1008e00880f1017e008c082d07900c605da078c0131c4e233c7158319001e37a43e3873681730e0c008817902ba41f2057c1a120f1008e71580131c4e003c011407580260e24713401380260cc486f8e2c80db044c71c4013802601b47184013802638d403280ae80db004c71a80651c7638ac3e3800f1bd203442808e3d038a0b3a009c0651c561f1c0078de900b238ec06884e500da0454718836b1c7a057c2868507055e38e47198383022e02140098e1f07363bc471640138ade089c8408003002501b671d806d08e638c2036c645001e37a471587c706d638f428386c71c660e3c41b8cb724620d0c71482ef1f2901768468e22802720e43ca8d98801f38ac0078e3508fe004a00bc105039d004e718801300ba387a009c0130812004c711820b001e38d407887c71c76018497480171c4e3644329838d25be305c41f401780c203c497480131c460cc403680d11c7214043bd8e3c801f004c711800f1c4e017470f820b030601d400b8e3080eb1f1c0098e2300ea08ac3e887d51fe632dc8d69107068632147148e2d05de38f412e86591b1e0ab471040758026)) (q (ReplayFast.packedGroup 6 0x21bc39a43d78376227a1e8c5351f0616ac08d8742879b0a1490c43cb8e0a3b621e4c6b5209d0f1e3859096873345a4318439387da1d721c8c5b31bfd0e3e38e85330ae21f648b6436b887214cc092902c86831acc8db433b853e0cae25383d8864b04ac2a74321825607a218fc26b1ad90c5e1d78b94862b321c35d8c8881ab01fc02c80d521450c4664b87c115450c0e27b865b10b905060a08fbc841f083c1068dca85fb0fb40448f3d06050bc630e862105d90ba6321852b065e1b42173c5b90ab90b462e38f9a859f0d241f1837685833fb46b542ad85660a7e19882ae853316443504297808606aa0f3c7dd10d61ddc43b81e70bc909a63568f4c80d31aac034425f94ca473c554425d84d6220440492450c65094635d88e2849301743394245858a338a121cfc10477235440c886b159a0f3211ac3ed07ce2a02115c705234d08a670884c11c1d089e71f8ea8843700740138150843303ac05442178eda413a077c0ef1b6908562fa8f4f09190826101804b040107fe1f3884a83eb012c8d941e581d6029602580a483ab171474c85aa839700ac17182eb065e43020e4c5810e2e14dc79285c310da215c40687350c9a15c20e3ccf70c7d071635782db062106160a38184821f0ffc8df810f074d06fe75b922919ee40c496041b797ea0dfa0d4d2a91fb5068e31f86fb06fd068622e90b4833f185468841978ea2138a0c7d17d1915062e1548674830b0a34697417b8b6618020b8c029003e053a0b7c16f024a049c4fd416f944a048c587416982d2287c0918b0682d3049409389f2802742f4009858b0b1a2fda08bc50501a1005e00b8e5b1c9a0bc472a4065948a048c5a24013a17a004c61e405b8a4e3d72009d0bd0b123002008c01102de004c0b8803d0746019420480ef03a2075c3c081f3081635fc3a7825d210e0ac418980cb096201dc63c4011858e0d841d38729231605bc0098171007a00a400d8027211e06d424b83a300ca359486181691f7a10240e68b81046607cc15282b1081643c4068874f09161394189863d086611847a084ad022e05fc008818b00fe016c7458e811d1239ec10c80db1de1045e08b817b1816060459381271cdd05ee0bd8f2d07663e9c2518a4c82f748fc7fd8c8682e305bc009908f02ba0b1c0bd81691be63dd40e881c102e105ee0b782c7211e16842bc8013036a125c0ae8d651f7a485c243844f08aa495c3ce817b0a0e07340c281898e9e102a0c2cdf3043a192415f81851ae606240c78bbf07a22cba0c7d15120162ecc1f18b1c831335cc5dd83d1164d06160c08b8d0b9217141d98b1482df05bc6864181a22a314a009c01302120744009816f83e21022009c2c702de004c0b4d23b0811004e847816f135206d424b83a300ca05746b28fbd081208cc0f981f502d60e9c39482a50562102c068874f0a0e0c4c31e89bb030207340bd855f02d2004c2d641819352125c7a0864913923fec4e6416f82de102a0bdd08f058e16840e885bb02f505be0b782c70af2423c0da8497074601940ae8d650e8e1d343a8817b003600a461a85a11352158c22a89b1002616c44dd401390da215c009417b858e423c1d1806502ba075c6bf825d0b42158c22b8c6482e300a42598d350b4105be0b7817b02e1059e0b389c5134a15ec4d9417b89f6140c2454171874601940b88d7f0656421c0e084090816332c11990f10e9e07442718029096505c60eb802906c20e9c39488a482df3d4421083a300ca0af402a8b97074e1ca48c5849282d70d7464d4169a24a05a40b3c167180a266a0b4c9bd12da26941f4806c82cf161c4cb416582ca3a6c0c38e0882cb064c0c18e0082bf3dd42ea415d8dde1bf41d34119a382183432f411796820ecc6444115893a131c7c4406380ca018a089c3ed099504161f690f481ef113c8f740f18d66172a071c6b920e5031629b86a281831aac1709031176d02fe162834d07e60f941e540bd8afa469205ac72917120ec405a8ce881730f9457740b795ba06aa05ac6f11ab2270a059c6af05b6190a058c27b219d02be35686b5019502b63a8874f09b21384041c0ed014501d60b88d2d00df0424928406d8e0a2d62035c6b516f9019e5c6876080bb1bec37683a4809f1acc1428678807b063c0c581971be100be19a80d0804701842438b80802f005c77982f91db5005e17e82f51dad00560278c64802727244e8904d138d003e36586d10a0e190a006c4ad000b1ab4656400389aa3292000c0131c3e005c34180170706005471380131c3e003c6f4800d1c46060400080c1000a034c71580f5063a0c5c0018e3d1c5238c4253819f0c8a19ac7198ca720fe30aa00bc0131c3e003c6f4800d1c460604000800501a600447158317063638a471690a7002e1e2c4478e20802b3644000400d800238ac18d8e2d062e38a418e8e3d0632389c06080bd0026387c0078de9000638c4006878b02d202d42b78e37023238e2006c005001e37a40098e1f01a602da001c001063638b418b8e29063a38f418c8e27000a03246638cc50cda19641ca839d18a100060098e1f000a034c0078de9000202fc00180151b75000e0078e230576004c70f800f1bd20604715800d0002000c718800501a6008c7128255102a38f407b823a8047004c70f800f1bd20604715800501a642240718793196e38ac00680010006) (q (ReplayFast.packedGroup 6 0x3df427d87c10a5d183e299812b0c1e152a5d5c07d0d721b44850850b0a0223548fc848f0f62165c219883118312e5e5e083e715863d043808b970c921d3c8058c8d20a92e5e38086b9255a42825c9c8f319152e063ab855c96fb08fc2084b7386ae3dfc143881f1a5a2d7e084815096b3265c507423b87ce0fcc6ef85c5037608ea5a9c51109992c6e7f2824095bb0fb476f4a77829629dc86c4acd814216f41014ac1854e101255fc6c70d920342551c6c70f3e140c6564a9383763ce225fc26b059d0dfe469830a851b158c1bf85410a7e0a3413d802c849b061c0bf8df68453089c0c38229049a12fc2628dec950b38640c38eb294ef052c63048a9845622a431a4167a122059a3f4d0910fd11e0e848878280c34244030469fa1221a7a0f0d09103c116b684885ac8b4b42442d243a1a1220e82275d09109d50d4684883508183424406041c7a122071a0dbd091036d045e848811694e742445424015a1220052530d09118ad295e8488d42805f42440174a55a12230d2518d09119ed287e8488d86941f42449584a07a122450a0dfd091037d275e8488c78937f42446324997a12247524c8d091170126068488bf4921742445cb47dba1221f6a479d09111e52406848929891d3424495148e7a12240c2471d0911b69234e8488cca919f42447ce48b7a12222da068d09101a123368488f34805b424401648cba1223caa1e4c5330afa2f42134c3c904d22482443d0911afa36e48788b348daf1c5c299834d106e298226ac43909aa1b5436b88870c61079e900911a83c718347f641df8b86078c7c18d7110aa077c61741e383c6079c9644813869a1c6440948c384b60dda460c2db245e02ca454c267023634ba453c6ff067f424419f489f8262227684889be81c70afc07148998d5e1d62449d091259e00b4795888d88920b9a444d091028e300a442c10720f1220e6149078845308a46f5486f9c06064c74e485d830e060c70548538a661192428c6ad0b6a345a427c4bf098a397a426c869204520fe2c08f9086ff20fc1bf484b87ce0f5a423c5c507a114662998518908315fc84a483f8dfa158a41ec0a10d6a0c4a41cc533106f485476548358296318490b48338b6633ba418c57d212920be17083de905b48e452a83ed13ed20a64f283eb14b5206e1f283e713cd1f462cb81451a26355437e881b0fa120762958643065e476a2f5c32d0bd50a5e6c982968fa311ac8a184450fa1206e1ac8d5490331ac422d85b92159204622a85951f4a1d3c3a88d48901316ec2b248058dda1bbc2ca8d0e9007049495e480191322a7c2be8a928efb3fac3be8b208ff713b47fa47f7949a0f8c53940399d6a3b4c73380391d1d01fe03f80851c8d1fd60dd8aa08fe31c0c3828c1a8fdb163c27bc5b30ac9059e79585628027004c0b3405f80be13dc81f47e98b5a15822eec3e70bb91f561f38c068fa33cac89542279c7e089c72084c51d591f1e35a805a8a3b13b428e47c38166141c67647c1897a03243ce47bd87ce0f8c4fe457b9e5a31ec626857b184d1eee8c28c6e8f5b0ecc59b46258d5e189416c86488f57271c94a89d08f4b0b6c441479b85020e023c7c57d16350f561ea8e6a8f0707042088239005d1df62e48b1480c3188c31285ac808b0184022925e8ef70f8c4eb475f8eae169a3a1c7570c851cde0b7893b025625aa369ca07076224da362cf6f18991af635e86c512fa15f44b946c58afe162c5bb46bd92e22d7c2c28b6a8d4713b489c46a19e62143234fc6ff06fa043462b469b887246bc80246998de21bec33944df89be434c26c468385b218946ab46678a82053a331d2370df23462330c2a10571197e2cb80f68cbb088c2c487c88bbb14d40dd806d19fe17740ff464f8c9e22d232dc5871f0519660b489f28cab11440344653837614d440d91ca848706ec12141e184ea0a0c016408b83c2022a0b4c169133204ac4b0464f8f623e0a325c64b250204940918b108c97269449e812b12d9019603289d08c7b3cc46e7460f9ec60dda2f7cb372302320a2f5c6f10dd21bdc37e882e8bc3448c88f45df87d60f9c5754111822205da130c6fb0de21bdc37e8261194643cc33945db941e27d450783e715dd176629b85c90ae1173e1f98fb68b9b2dcc5a045b18a6e496c7c445ad8266050c01645a582da20421a8c0f306a10c861f58320896b09a425a410f86c2043a0d4c2890351164638e91e68adf03648eb456d8e2a19822b5c5031b6515a62c78ac08117084c045446b8b2e11aa1c8c76d072103be03080ee86eb16e41ba43cfa01e0f3a2b3c03123ed134627d84d083cb07e40f2452d8d562eda28fc73f0dd61bcc36586770a1643fc0e944d781da135a28cc705200514367e08b5289ff0d84619425b8e0a096a27cc701224110f6383843c89eb1c1c55f44f18036224a05dc5b501750e8629586430a1643ea075c0eb1b410c9e1d0842a86070c9c18144ef8dde43a2275c149026e2a1226ec5b50d62149c61c43998c0a19f42be839889ab10e42c38d32899716ec09f85971a4d131e2e38d60896b032c35a8f4c8883181430784408953171c1f99056894b1c5433e88fe87330e6484a449b9fbe077c8a9446d892a22bc249446b8286115c2b04469a0c247ca233c615210636a433844658e0a33fa20ec7051d99105e831890b0abd1056222855c87c3) (ReplayFast.packedGroup 6 0x165c5d54ba3974616045d24a21a33628825dbd18b09b52ebe8dc830e9757360431d86f90c361fa25cbc11b04552c8e5d785851305191e323926917f12c5e815804309292bc65788bfb0b0a267a578c58b0afa26b2563c49d23892a861f5812b08c90b962c68581135907a61f681e882b714cc2e382e51abe358c08d815b213126ae222899092bf462c1d0491ba32e0e8a463c59723f105ee2c9823d02f506b62cb81ac90bf3f24068484993520ecc3be48038b2e19cc33a86f90c42187c23b87e88f67115c02b46cf8e1a232c52a457188c643720b1cd3111a903e62e387010ee21ddc82b900b1e6221843e9820d0b224af4299909501f215c42b981631ee64b5a326c35520f2041c1be45d9829a2122275c5b9083b0e4c2af855d089216b21c9c5b90a7e232c2d6845d0ac90d2e04b80d0864f48742af42c1858225742c28b04858315f42c5895e8387111401640c3838619f438080c3064e31142ff89c90b0a0d2c56a8cfb1916063c7de8ac904ee0e4c51f83ed0fea307c465864d05810e4e7de811b19f62b243b682372252498c60f8bc70a660f9467f434b8cfa035a193c72905520d2c193832116390c9e1a592c30e520aa43f386cf12d616141938b2686970d2c96183b313610d2e1d9873325860aa44dd83278a6e1ca420e85c90df61eca190c7e70d9d09261d9893a8187070c33e8701049231cc622858101862724190822307662b5467d8ac907da4682190c1c30cfa092406189c918e631142c08717147e171c1908ad51f7a44a408d8c1f0a6635ac42a88031ae10c860e1867d0492030c06bc3b31391030e0e1867d049231cc622870109d628fc0618ad506aa1f4467d8c1f15920f241c940c3838619f42758a3f00fa05e42c087170e020fac06b9279183e165c00580c3043a4682061c59700fa06cc0d8814302660aec15282a1018600b422283270921035e1f5891b070614cc09585d91ad62f1c42a885f0f6246fc79888610f9a21dc0da81ed0642035c10f85c721aa164441b85730652459c1a584aa89d7160438b867d0e023efc56a873b183e14cc2ec9249178d0926961872905521f9c4d587e705524b0c39488c709d61f9c15492c303b21ca4380871723fe1b3c2f08aa10766092457a4aa183b21ca415486cf23fe17844c382498b8e1ca4725905711aa0fc4124859093571b3c4d548c793621b3c1d98b1c9007060c80345d987c60d2441b44eb8e52070c15487e725861b3c275893b076627ea275c72905521f9c36791ff09ce26ac401870d0b76176428f89f724ba0ea41d286f909d6465c1009217040a101c2278b67118e47c24fbc5bb0dfa242c22b8cf893572cbc4cec3b31385200e389872910062c3c58e85330b8e1ecc37d805d07520fc40ad92208f671c4c3948d3d0ce6118c35c85710f664282401c7010766261c4d889a307c60d2441c45d98b760aa4394818b0ce61be4275855f08f2485a273c4e7187616144e144e78b1a16044d842c182722e4a0e1cc41133a271c2c284e718fa0b0451d81c318b6176442a880318320ecc59b8c8b031e3ef409c827711962e4c326c445213d17662e487171e622184850864d0bb1267627385ff038522be03e835305722984016889188561242424c13900591fd629983ca8bff08f42ce87f5119a34248fc85ff179211bc45747f588064b32361c07b2565139e39484e705521f9c96186cf11ad139e16092c323fe0aa439487010fce1b3c27386c316462bc43d6c5370b92212a361d1ff0e020fac3618585136e260c1ebc5370b920f5a361d1ff0d860fc442483b30fea26da361d1ff0e2e445c0ad83b3136e260c2e481bb158d191e2c2857d1339139e4fb83b3126d10762e48537074a0ea41f8815b05c90d4e1b08ddc858324740e141d58f5a271a0e1cc6f0582070c7df89c70b1a3ef408d814b183207545e08be118b5075667d8ac307ca107462d41c3966e2c5c63e89ab038607262c08c40838701f416091850e763064620822f02f2245c48c81d90a66191c5e091bf036a316c0ea8aa125560d4c0e480e509ce1b0c0e1473b80fa04fc2cb926c8c8f0d2438a87010a661cec0ad81ab023635ac42a8f311fd2191c850473b8e7615cc3238890962f2cdc96189ab8766271a46bc9ab07662c5a124c6b9049121261d989828f8304dc0b342c198de1ccc51d82c111ae2cdc3e08c7d147633ec56183ed122e24641de8383230a212246bc733122e24641de838307d60ffc8dd87bb18fa2126380905520161ddc3b9821f044a1f8c46a90a122ce1b0c65447c18a2e0a1c67d870f06ba1d0439482a9075213c444e8a73085634f2367c3551f7a44ec5c9446b8e5219cc3678d3c858328ec5e082c108d51b3e23986ce88d711ac39482a90fce4acc03e8077138e242c1d983a9166e33ec64584f1172511ae63e8c6f18fe1c048c292b924150b0651d82c1166e3ef408d835518de1ccc1c18a3b17820f9c38087bb188211ac93089c688d72cdc48b891902f21f441da8c190ff20f246af887911ae0fdc2f285e30b22089442442c198de2f0439787330e020ecc1a489c700fa1f04301846b18320b04620446b8df2165c030846b035e05b419f42c18a6604ac16047c180fa4acc03e82bb230a01f45e0834907ce0a941508b97057a099c14186af00fa1cb46208bab0a56462c3078c190b2e232c7e684930922)))) (q (q (ReplayFast.packedGroup 6 0x243e2888aa1165e2c745938bf9121d2a860618511075e2e245ad8b9916ea4a5c5bf45e38e661444061897718721c045508b41165e2c745718b0f0c0e14cc26385c70bc60e148454aa181860ebc61a8a0b16ea14cc5504c7784ce406a632ca0b075e27ea630cb2f0b022c7262bcc190afa310224fc49f165d311e0618c350b0e2e225b7c7170e322dba61cc7170e322dd24e7c1b3020e06c2328c5210b2e197c7e681330a7e078432848038dde273c46546518dde16b415190770ca2200a60bc2d7182d30d60618b689867113c2714c3188ae01442b24c2b919610540a7802d088a059a20ac5970abe165c20a85ac9853339c87b80d097fb161c2c08bfc88ff11fc8ca4c21892612542388460983f007413a8fd696a711f421846cd8d9a0aea38ac71516a5133e03e8c3287ab467c267849082b30f540ac837c906b052c41a837d1837115c2228980980b30141f283e3148d301652f83e915a5051e0a3828704ee301260bc2a320ed051e7bf8381028e2602602c98111120df229cc0c70481017e29c805e97c341644b74ac1856a145c5604a4987da0f9c5244bd3a03625925d7c12b07d61d745508f9f23d52c5e8718b16972f0fa41f689e896a71c5c38c8b70958f2ebc1864a838d7248b24afc0c3108122be420885b875e2ab2420cae3052f0ecc4bd42078b7604fc1178207052e0802414c7010ee21dd41d78b4114b602fc57a4641818625da122c1bb048918f62ec837c8c7729bc1f28b4e8c1f29bc1f68a0a8bff2e5c1c04479a1662c9a1e1c8290786112e1f689fa86030fac307423187da0fa44f541c788964a8207cc10b02a1035e22a82308187030c07c8455034614b41c780d708aa14b478b81c7167a308422a852d25421bb418041a38512068a116c63f045a157206bc0c301ae14b422a80f887870d9c1f4882881af0ecc06b424f87d61dca118c58f213e18fc116c53f0a822f1206bc0c301f230ac06b41418d62206409b81be81af115478b80fd12aa0fa44e489cd0e02050406b899282832b1c4dd40d7939227343068f1706ce315c95086ed01ad03f622a807d0b2e229430c853f1f1503e6061823101fa43b41448b0f01f2162c06180fd0a5a10cc876828b05121aac9148617249605e41188a5b163a14cc2238ecb180a0f940a040fd8462030c61480c32212030c11880f9071e1c4c5a08b3d163a1aec30680fd038e3c5c219884110b61ee434882bf0681071e52d83ed07ca27ec5418af481fb14cc2c58d790a662cf45a086bb0b161c2c1c187011e2e03f435892a10fea1bcc37689fb182e16f466b40f9818603e4296843321da0a2c14486ab2452185c9258231161e296c58e857d0a66111c76583ed07ca27ec0a0caf507fe275a07cc231018630a4061823101f244244b540f9818608c46158c1f01f244245a08b1d227e15f40a086b324963c5c0df843302da42546b2885507e218f20a0ca5b07da0f944fd8af50bfe032a07cc0f9018608c42199109163a15f495b40f9818608c40a08b1d0afa08c45a08b1d0a6630ac89f80c3183e1c4c1c1870101fa315c07c8b2e81fb2d0430688f111ea2c042328f4519ea3b2c75f803f0786093c07e84350459050614481411a3a04c40e3441f850a406a1c7cfb10e520aa4841850b21fe494a118c3b3018618ec29684330c2e492c3558701071e11e420f89a3153206fc228807d02da2f4c320859d036208c44af8b53144919065ff87011e5a304c2e3928d234111e61b380c307d20f8c4148a7f1afe46fc060c1cd0181107e399863b018614b42198713083e1aac61c441fa41230c21c7c0c30a5a43b414586ab24521cfc385872905523ec484186b908c611e420f890b115e26ec4d889a30b9215f41c7463b876630ac5f083e907c60fac31d80c30e1617fc4aa8987183624ea31dcbe101860d9c5fb86b3050a19041f18459203618ec4c34be198562f8461a85ff134530d661a857d0bfe26c261acc470e2617fc4d88c351399315e90c84dd08a2149c24b918b2542123c03e82b1139a01741f89224988f17fc4e44c398a6615f46178ecb0c06457a5f0cc2b0e022f846098c23228a44445ff4c358a661834617c70124192f867968c2b185e1c4c1c187010ee23cc461a86bb0c1a482c67a82bf1afe2abc88a8be0986b312407c8c76830344540c085c9187530ce247918b18a24b6c26d80c9014530be79687130706311407c8c729857030c39482a91f62420c28590ff01861ca41549252985344245874c218e021dc43d48c21238244245fc4c21a2122d0260fd1091679306e35985b7042d305e52d8c1706032d0459e860d0d76296c3808ebf19ea0fc4162830115e9305e1f283ed15ea032c4fd4c05961e1cdc4fd83ed0455035e3808bf701ae0ecc4e689550d763afc67a83f1058a0c044c34c03a4fa304c2c689a297f32c045a0849d164d2fde1f483e31052032c53f4bf5a28231ca5e2c28b04f200b25d5c6ab1f312e064658baa8bf7100c1d14467a5a2119c24186790eae1d3c96890ed0c022f142fe44678cf21d5c3a792d121da18042fd847708cd066e0cd84ee8c7f18fc32086f91701068e31f81a30c32186c2ec4bb78fb62edc247463b8d663284920863b0dda043a5f0cfe9177d2f2606380cf0a5d2f1623c846697773eac2974bab8b5a394a4afc46d092603244af463b91ce28c431d4ba588aa) (q (ReplayFast.packedGroup 6 0x23ec38087770fa61cbc14885490a9630bc01f81210832184c306834e8523132c2f18b68823f047c02f873b00be15dc08f82910882030c380822f12ee1ccc1d78b0f0eee1f4c58e8b2f0e0235ac36b91c302362bd45808d7d0195110608f805f01860a5e6ac813d00fa08bc08881aa8523068c2bb811f0522013c06588288523017c08f81a3099615dc3808733075e2d0459e8b0f0c1a1ddc3ae87d3163a1c042999095102610cc57a8f170195047e2bb805f045a184408f87d103d9047e116805f0fa21844939811f0bfd04a650380271139047e3088ba50aee190411687010ee21ea414885870e3214cc33f84bd052e33fc76584190252047c3158917088231f233fc533045a15dc30886410b0e1c6439687011efa0a5c90986db18fe3b9463e4611834608b214bc701052d15de422805e870f167411e807d21c9017e061838700be21021c3c85b00bf017c41a83868ae3163c53b4387870e15c223ecb99019629bc1628b4e870f030c45780c3187206a4380847d07622e645c7838716e911f638089cd138e26c41c3c607052f14cc14b875c8523247c66f891884370ec45ad41a98346030c0d491c912f506a606183b107662b8a0d1c2891efe1bec1ac835b11ce0a4202fc22d00be06a422a81a28353017c1168d251fb606a410d835b11cd017e061847d045a0e1c061870100be16c42bb8b4f16ea0f5c5bf45ff988219f46224577845a0e1c02f85b107621c042bb89868b6316cc2c7876d0e1e413c67e85170d6e09dc14388cb1f9915de7e889ba80bf017c1fccc9307970ec4112d295138d017e27380c30e02017c1128b89044646845ba42258762017a106c70f050233f46ad82610619017e32280c30e0225ec47289cd138e270c38c860713621dcc46a87770fb246842e386e30b220834112838507160fe47a2805f0aed0e1e12585710b62030c1c3897b0796178e29a8b7e870f16c41168719076227344e3867d070e26c22d8c0c308f915c64d08c3488fb24ec1d88a0a879b2da42c5897a8793227c69641ed845a030c38081ed141628ec5128a410e32181c3ae8a2f0a660a5e1e483451e8907b611680c30e020f347968c39052e304c61a8bff086a07b42548ba683db2a64611877311aa1d143e68907120a0d5c6968517103e046c0da85c70b2246840f6886509da1afc10f8225011232ea14bc22d018630e4380875d08fa1c043ae88070e8a1fbc3228297086a030c61c838718822a9c3038571017e2eca2b8c07d06ae34b4454813108662274238848e899f2e245c78b7523862d6a1e6c3cd0e02304c2888f2d09422ffa1e6c22d1e5a030c61c87010eba0f3423ecc7f189220e41a283c8879b030c61c85110c8a1c041c38c3b188236dc1e6821d17b6148423e811b155e119223ec07d06fa06cc37886fb08fa463a21dc2871bc510d6140901a879b10e461282670bfd0e1e380875d10b214cc1e492bd068a047c0948f45106e184c3088919122e0d3e33f87850e790a5e0618c390e022e3c5ba88390a661d741a28bd0845b08b400c80c315c62114556422d845a0a5c00c42c38b3a34da14bc3eb108a0922116c3af01860a5c11680190b1e178c2d98d3684a7305c465419f8516067a05dc76d047a02ea125c78f17fe162c4d8422d81861ccc2d841df9492274c1f289ea8033178c0ef801908aa08b406188c715c508b60ef822d0033077c38585e301862ebc571801908a24584358921925420a2c37986fb0dda0f342678aac80332ebc59781df018600641e1804f193900665a08b0101862b8c58789fb0bc61c043b9875d0ee21d144318859076225ac03e8019167a2c74380875d10b214cc4188ee508660e1c2b8848e8033030c5718719168223c447a86290e021914027867f14b62c743d18533106235ac219843b086a047c968801904ce092c1a782c30c26094a5d7c0c3175e31da64ec285229a0d0464dcc9f1b8531de0618c7719330ebc64bcb890b0e2da263bc0c30b630ebc2d84c73825608aa2d8cb6914160c965ba812b10a5077e2f180c303be0c9457185b1089e231e1d88f291a1225aa2d8c32518c2077c5808b2f0bc62c740618ae30e322d0455688c708c62c9c2e185b08c8331bc33e8c728aeb165c6844325864a0fac64b4325875e19040ef870101862e643ae88070bc60ecc4bd85971a1210cc63b8dc4862f0c5c94941df818625dc2f18325161e2cbc2c38575163a2c3c2c389fb0e02077c593457581862b8c38c87010ee61d744318859076225ac03e8b1d107214cc4188387086615d4231848e864b030c4bb873301860c945d7c3eb22250c9606187010eba0ebc42c8b6914162ebc3178324974b28fc33e8a3a845b030c22a83af1082165c5d2875704590c5e06183170cfa460264bc0c32225324e0618b8f0cfa2e525d7c70117122da42c38bae972f2e5c5234c8d8b3a3482642c57d1629178e64285e30786144429380c30e0232341d78b2f163a31842504c8d8e022e245ba8651094132162f183c30a221c043bb87cb190a296c58089fb01122fe42644c858bc61c0406183af07861ddc3e5851114de282c5ad8b990112132424e8b7e8bc7178c63cc0c3121f211445745e3921e178a550c3eb1415243e78b84d72299178e39985e28ca32e242c08b748bc7178c0618977121e2a8456a8ae30ca22ab2550c67d01860c5c1d786511081) (ReplayFast.packedGroup 6 0x154638783571a5a18842a8463d8df610c2310c6fb0c3e188431e469b980205845b5468f8be2345a33fc8a30ba91936079852e8bf33dfc1be80511ebd15462a886fe8977181434d404d809a42a217fc2ff0bf1013622d85b90d6231d48c3804d02ce4a7c05180c901da12ec7c94631907a40d46dc806b04ae01542108a5713ae45e2315c7170b0223fa29ed0a91a3204cc0a18a3089bb42a422d929f051e059a191c53d19be1a3c66c83230e71016e358859d22c2114426e852700b6462c828848c828f14dc0a34619a53e0e4c91b427b8d62116c91b92bf072506de13d81b68973181c31884b90eb50b5e1b182d70c2334341ef45eb8866046c404451d925e15f449844d5926a1604498446b829204dc51844359b7226fc03543ef809e0a1435990f906190f265318f8314cd0f0609b81e082df1cdc0b789a283431bf40d043bf86ae0f22127c707049d0e5e2c384d484d316f4134437581ce147212ec3e904b908c61f2823082f71db40bd43738e7e21420e3c619038d01fe040807e869f1c043f8431787a617aa088c39702210c4629f837485e71c1c1b941198d760462024c355224d008e024802285970c7435140ff81fe0c42123caf11395051e3838720824304840a3824719f63efc8ff829084e328842c385811439091e0a3843b086a01f41238261827a017a123c1470876048409484350522083601583571a5a082e6868f86828f0c5c0a3820d02421cb4105846b123a20d4009420b828e08341ab8517103e082c3088c02841734b40a58d0c828f1934315864d0cfe24740a38261041a00ac175812100321cb40b985a10d7e1b4c77c820b048e0bcc78042478c0e1c041238a651282297c38b85331daa0efc85242478e021c641d88735129222d416588b284173be4759820b05120d3c1d88a6b07ca2d22105c1d906ce0e0476e82f7048e09c43f083ef07823b1464a81f71da239940c1820b0076222a369c7d707ca2d1c1d8897e8d7f49341f2898507622d3233fc8350c9b0c5c3264173a2aa3a1c0b9464d82420834130846a85a30b441f683e5142511ae23583ed07ca1932235c46b14be0f9c4ea446b88d60f9c1d8894288d70ec449342d194fa0f9c4f14261841a248409083571a5a083428b881f021222748ff82671fb600645b9822d0e261cd445a88b311022184222909f05a209841f686d285a300647dc86330db20b4450483ed14d90b4694883ed146e28b41688938841b0a0467d820d158206220f6ccfd1ab60a0438781ed08d50b2e30382ca8c9b27fc1d8892c8c571ca41aa82a91f7a0ea409a9078859714cc7ee8bce84c3253c1d88a6a834b356c3cd8cfd05020b2c65185eb05660694204412182420a0428b82608c2710c4377867684c30484140870f041a1e6c7bf81ed0e9e098481281e5082111ae15e8261193e4092090c1a302410e960d4909e82430d9c00c812102f2184c1c1872906aa0aa41d283a919163ef48ff87d1080631ac0ce85e318ae0aa400c87010ede1ed4190846a8b631c4c2d840b780fa02da309c121108a04843e88019187216c679688fe8243048412582658e260992090c7130032048447f85b109cd04861168713003223fc2bc84e70242353a308c91d16e517fe2ec88f3070106861ac85d9034226022f1cef911423bb22a2c3550e520aa432683a8899f14048c743218c061bec8a386328253260409443178e520aa41904265803223fa116c6fd0a8214fc44e412188ae11144c081a90c4209dc151812104c906a622b84450bb2232c8e8411f87ca0fa457a4019823e068c11681a900fa0a5c48e8018852f0a1415e4019823e068c116847d003106a60d4811e84a70f8c1d9894282433d0c89b8674823f094c18b82530242006408f891d1749094e0908019018631e448e829704a60a4214bc2810eda2b0420542538b620e1c5b941218032030c0908c9317120a5c267847d15c60f8c5a7895f00fa094c1178c35192e102438983f102b62dd2267c121052e030c5c78b990c0e324c00c8701088220d431d8c3518722dd40f68d5b0a66133c1a28fec852f0064061822d0c1e282c1f38cfd169d017e05b85bd00bd047e1f383ed0a8a19f408f41218242178c1178719018601f414b873b08120fc479683af165e2c3c0ad8b1c88fb032c23e4253a4fe2a9422b84450a82078412945e3845a006421a829106ae145c6968d0d103d15de09f85bb0401152651a83ed156d0f2e1e58a1107da29ea1e5c3e507ce2782090c121079515161f383ed178e33f456441218242216a23ecbf708332bd41f28a5a82431c3c0908441083200641d8895507ca261a220ccfd01951066106879b1ab61d3c130841103f240921a7c94f07ca260a148c291142a0f944f2429187ce0fb453f41ed8d6a0832090c019076224ec1f383ed130e33f44aa411f978233f456140fb915603ea05bc22f016d017e1178d750356029c6c98fc90ea24b1a00cc0c300be15dc08f8b9902422e3c30381ed00322b8c39d80c3171e1c045b48c470eee1dbc3a287d30f6a1fac3979173185e151431791ea83db030c08f8121171e324c5cc857700be07b46ac8b7b028e1bc437d847d08e23d6433841ed823e048402f80c3192615dc5c48701141607b47d7877116fe2d3c4268b74824315dc061811f1732017c0d180190996325c06184cb16d2068c571862911f2))) (q (ReplayFast.packedGroup 6 0x102429c8dcd05e9082e02282770ed61ce420586bb0d7e3dd407783de800b088481380130b420114143815102e60de413b828905021c3c2e8821b171a375c25188410416100408483df204e168408680290236187408584a7000a10be2ee807b09a60344239848a8437088481385a1008a0a1c0a88109021a00a40b9837902360a24140870f02421cfc30e810b085e21041ef8401094e086c002c4610fb60014334914b157d086e2d085dd20a2134c26d821a8bbb0aec337849089a701ec55f847e8437174400985a10302398c78c8f1121ae130c10d44a787e21cfc2e890270b421a5c2ee846109a612b4433899700f6129a2eec4010aae12b43ed899700f612522abcf4f0bea122a217c1210c3a1cfc11080450512409c1a780130b420a1c0a8810d02e60de408d827705021c3c1b386bb0e9e155c7cb842e8aaf0114140828902360884813801302421aec3a7861d0e7e0d3c2d0828702a204340b983790e1e0d9c20485391b9a10be324866505eb177432e4221808a0de413b82810e1e08b409c85ff088a088417a86890aba1cac3a8874b0d761bfc311884c85eb088409c804504ee17fc222822d05020a1c2bc85950aae1cac1bc870f0bc62e342e8872b0d761f843a386ff085e188c05686cb062a31ac6d58f051dfa0bd473445578442165439585790272011413b85ff045a0de41448281050e099c38785570bc71d04453884c8aaf1aec3a386ff0c46154600c888e844304e402282770bfe11141168173050e409c5398471086208842bc85570bc61c543a0855110821c444824907989a131c63d490587e21d0409c804504ee17fc222837905021c3c2e8820b171a343425883df132e1a5c03d8867091e05942888d611389178e022813904ee17fc110855708e208b4222828714e610c40b983790502099c387870102421cfc25884af0bc6210420089971a1a432403d82bf0d2e219c2e8818102ca24ec4c9810512a9178e35d874f0bc619d47a0873c8bc71ae42f1422188e21114116828703421244245807b05622f24110484190821022463cc191f06316a456ca45190e31a463d83ed0e36493a25dcbf31906321c25d8c26906f10e46134721846a415a350c2350d421dc2369c121117119762e889a91d623bdc3698eea8c3f110c3ed848e8c2711cc30e8dbe86430a0419087b511761dbc8228234894f06040b289b11346357c4e144a3948a309c6348bcd13a2197463d43f987f2372a199c3b119250c5e00c8235062a1c82165c315171a3c82110c02914e619d430f86130a0207b6257852e808b1c3c1c08f7f0dee1bc437d835919160af4022807b0a2e088415a81ed107a09bc1868ca30596129a0f6c2b50e1e0e047bf86f70de21bec1ac8c8b057a011403b86fd0a2e1aec52c88630e9e306c0f68471061a41fc218426f8e9e0c5a110c517056a3d0446388351efe1bc480680130b42322c15e807706b20d6c1c0811b04de0abc14f82210666062439e426f8a2e0ad47a0870f07023dfc37b86f10df60d64645804500f6403437e82a708e24ad416588ad02424414204843104de110c25188371515231e7bf86f1201a0e041ac8c8b057a01dc37e85170d7629643a88c1b0aba15e424082b510c64ad435c85e30e291c863938b8d00ce235446c8edf0fc6179463845e38e020a440c0891285ef3acc2f181831da1088600985a10d96174446380130b421b2c78f8ef91dba0c5439082f7044123ce00c88b8918f00643ebc315171a3c72320cba50e020a440c0822524c2190238aca45189a27445ce8bcd18f62a4c63442218e2a1f5c3c3853304422a7245ccad119122f345ce8eab184d08a626d822917e616142c68bd68bbb0ec45a78b8916fe2da42ee8a0a91572aec54c8d07156522a614884f8913f0a44390489d8d5a1e3a40dcf4110520ccc2d143178d5e0c5a11ac81b046a285a447c71305a30b4447f488b8e32432a3e6c7cd173521ee14888fe90df3dd4451840890c70a7c3d482ae90bb2b1c12088b881173c047628ef91e123a340458e648f3b1e74174485b896210c2428c9a91e35064e70c8193150a0664768413d827a49b21a8c41106a2102a426c70f1a1a3a7a168c2d118120f2a420c06f21cd082e1ab820a906f2ad45388957155225a456748318b460cd486448299b9a190c2028188903f0aec35f86cd053e1db43d447cd9902290c5e587cd18cd204e4e886a302c9089e1138a1b17422a345f182c503763a523f8c9b30b9226f23f0c957156a29c45408abd15522a4c4f34317831210440f2831706151f363818fd48f5314e420444b78aba0b9c25b87511eea10423d1c5b909c113064cb8f97005e168a165c2a700fe0344451818880ff2afc1538cad0962034202cc07f1dc23b9c7068e4f1d763a8477784c100b20844165453b9dd238547878ec11d5e330401b853a8f1f003c324473d867e192239cc76b082117ce2f9887a87131ce41c683891d491ce66b78ee28e6f217443747218e2a23fa1aac3551509063e7de818f16be46fa379c3b51142203c6fe888f1c0916c614885b08bc73acc776838d0bc50d560b983550bf1187e30f8675220a10c236bce651df215bc78043bb9e760eea019c03300620002369c38d11411afe15d829f08151aee2088b1b08151a8e62685c918d118863b68b7c834316e411682e70abe112409c81a11139) (q (ReplayFast.packedGroup 6 0x11c495a918f0d92101201ec0051f7a05cc1be86f1201a0d6c0228281050e260437d86f70dfa34b414482770e1e022c0ec88350b42004c09a8139084e11bc0ac82eb0d96102411980d10baa0cdc15881d7007a26a47838ef71d6203fc76141598312207209cc5a1081206240e0823302720bac3658159019e0cdc158846d0922110c5e44159802616841578389172a2e3c31d84a5173904e610d84af014e45da09ac6fb0de211c402c92b521de463c28082b10925022e0028fbd02e60df4378900d06b60114140828713021bec37e8d2d051209dc1b387a905c604d409c82af02b210240e0821d039e157c009865d007a414418b808a82b31ea40ac41398df61bc4238805910de463a09ac00506fa1bc480686fd0b42306c0e0856281a70b2c39e81d72595016633b879f05623d0440d840905961084326848e800b00140698059029604d4002908f008a0a242a285a1002604e4061815f07e241e463d8ab1002616842e88b8d1d62358c0c187aa82bf151409a908f07060de4140827706ce061c171815f0d960c541db8efb1e16203c41086a71d8e32542044187854a312a0afc2e302bd04e6022811b000a016409a814b0a8a423c2d08013030e100c1448b93032612ec022828900b200142a2908f02960fc4009811b04ce04e20c9c4430fb6122c8c5846f0696136a0c3c13507060a041b38f09030e3d0462541879df2061c3ff88230d4e3b140fb86d6830f359c3fc86a5076a3bb4158819282bf061c376815983121e3a09cc7130e6a22d445988810f623cc411040b58e7e1b2c0044059808a0a040028059031e09dc1bc85f902b23e5c201908f002616842a28289016a04e41d486ed0e220bd209cc5d1008a0ac409c4159a11e004c2d08545031e01141408d6507460ac47a082a5081206240af878f001e04e406187d682730d54428405980b20014069c3ff108101660cc81a1033204e4002854507060114143828104ee02ac0e586ef0dd61bb40ee81fb08063e5c0ac839f073a070c3ab855b0f1e003c2e887510eae1a243878367096e104441285f301a601ec11489a90a76016445086f31dea3a8c4388ebc8387070c2ae41fb82722e4c22281c10ab9077600281390332011414082870156072c38882890d1215140ee80c3046a07ec2e88b8d07e2375482b41dd800a04e40cc804505020a1c05581cb0e221bb43448545051209dc0ee84031f2e0bd20eec68903f5072e0228379030e41e41d482b1079e09dc3878b9314c222420ccc139000a15140228289050209dc2bc85590b2a066419786ed0e2217440ee80c317262e3411a81cb05961b2c10842cb895e2ee20eec5d104ce07741f884031f2e227436582ca83bb174419d8b8d20f20e8c7a082a50312003c3c781dc8677099c83c83a31e820a940c4878f05a10cbe002804506f20a1c1408187080641e41d482b1172602b4213861e833316542ac8579027200142a28045050e0a24140827701560664376871103f60fc42018f970ba20bd40618f7d171a08d456890570e0633840448a3c85eb0fc4133832f043a21ec5c682f4865f1744208874f0f1e003c165c2d1171a08d418a8de120ad07ee38886ed04ce41e41d18f41054a10240c4878f001e057c0fd80c3171a08d4108c3151bc235120fdc2d10595077618a8f20833301141408287015600142a283790e1e061c0ac90790752174415883cf03ba0664061881283bb3dd42038c511776123a0ccc5d10e6e26a47338e1b1da607747644187881206641d340b58186128a002c045050209dc00288890422032c31180b506f20cec3a0817302960a243878841030e1dac344900d0e721afc0f686ef03f607c4433848108621a5c1ef418788021d04395842b084a41ac0c380af0fb64b6a0c3c0130b4217440c08eff030e3ac2108c173000a052c0228277111202d41bc82890e1e0cbc10843038c46168a10dc62304350846344872b0026174420981811dfe3ac46eb842b084a3c540c3906b04220a7c4518eeb117e0e341818f1c842316f40c4840903f213820c3cf111e2a435c0c181871d9e385c11981f103f20ac47618e631e36122c775821101b214bc2729206865f00140a58045050209dc44480b502360a242bc85a10ed6403439c86bf08161bbc3768711043a121c24083f10862125c455832f0e061c1460c432f8302358c61d8bbf18a60f948c442f59ac631ea110c8c71ada2fd43b2421b8a56190c197882883db121c15d40b5808a001445b8135106a0de408d827705120a04143870f204e29cc23885a1002607b43a080cb0416086c377871107e2100421784330886295c110852b0cea1d3c15884111842087428889070e2202d42f4887710f221d43d888571e62153c39a8c3503023eda110c665157e01ec15d41ed800a20d4813870f008a0a1c13b8379026a22dc2d08a7305021b4c238873f0416086c4518f9703da295c0eb883083db1bbc23885dd0862122c03d81ec843710240c48233157e01fc33a420b88e2109495d8676800b00140228379050e08840a8810904160a241a78281043621041f882f5115a2b4217ac84107e2004c0c083f8815b02b43ed812d09b5086e1108005008a0de414381510212082c08d84a300261684022827710c605cc144828106ce086c58d8f970c820bda10dc04505120d3c00985a104ee218c0b9828106ce) (ReplayFast.packedGroup 6 0x11c402284cf092500f6002803d0502016421d807d04c1016600281a3001e00f414082670b3e1f442bc8551117100f6002843b025200ac007807d1efe00f445190ff055a011623892b4807b00140228380801f001403e800f19fa0334696803d07fe35fc8df82df008a01d48ae81b0807b00143e88059007a1a24007898b0a2e0efc3118d2d019a33f41ab873f087601f438785d100fe0fc48728401043a08e4037899707be11bc258808b0b7e219c34a850f0a221b341a7820b0e223cb45c690570eca23643f185e714720fb455e4059807a1a240078d2d000a0efc4c580cd19fa0d5c3e8843b00fa05e438783670ba201fc8728401047236b4037899707be11bc258808b00b22e347318e170776159a02cc71300b1022e22180ac80b30fc42e88689069e1cfc2df88670d2a143c288805880ff0d5c1ec83db05be364c03a81b0807b003c6968005077e262c0668cfd0fa210ec03e8579034e167c20884090e9e0fc420086cd069e11c430f82bb015601fc07a851101162e3401e872720ae35841f68a3881171c4c02cc18120ae1d946b088d51472152456e8aba801f00140078fbd0262322c13b843b005a003c67d800500fa0164002800f01161f9c03e80d30e9e06247e4840301a211bc25883030a0247e2069c6230596190c3c7842708422f24246408b800a003c7de8131191609dc21d802d000a003c7de81a7191609dc67d87e70c461044204874f1f2e100c3c7400f81a600141be843b025200ac03e800f0e9e062404586be801f034c002837d07021e6c21d812900fa003c02ccf410575003e10d84270c46192402c9287001d0166378862301160162069c005087604a4311802b00fa034c14080f91f92102c2088f971146069c1658bbb0982109c8ce40f981a60de41408005087604a4311802b0e7e01f4387874f0ed6086c210906b0e56177402282bb1f2e19ac32440d3a0360012024c2e30f1d01160d38408800b00140248d250f363ef41c0837d1a5a09dc37880ff201a034c48e8267058e0fc402280190e26092c16840d380921e6c0028381050e3ef4696837d123a1bc48068d2504ee03fc4c080d301f20b1c1f8804481f3092c389887b03260892069c6fb0de218842388abf0ce10126002891d0216423c069837905120a0413b8267000a18843b6870f025a056409c815100920d3c20583f10806034446680f90b6a04d469185c10f12045c28480090316136c313869f0e221c841258120826b042c0a880050c421db4069840b0806034407c85b5119a423c144834f04ee056409c8281025a099c08d8579024208d40af84db086604d20afc403119a1db428285fd043a309c4e88a4518d21f245e641218186223a07cc10b02a20124002876d01a6102c20188cd0c4203441f8908f05120d3c13b815902720a04143870f02fa057c245850908e617dc313874b01f21c440908235062a1d8a090c24b0241057e00280d304ee042c0ac813905120a0435b876d08161514365841100121a3a0acc0ff031d04e600283730216034c144828104ee18843b6813902a201240be840b08063e5c06888cd0916142428585030ebe17da0a8c00501a609dc07f413981a60a24140800506e6042c847811b0eda15e42c7834f082208740908ad102722fcc6138a4519060dac6264139927a26240ff89bc8243030c454410b800a247400280d304ee03fc1bc828705120a04310876d02a217e4096810902be0ac420584110ed2042c3a08b7307be10044cb8373119a05f4090848b0a1211cc09c8ad1033205cc4be41398822087408d824b0272264c49d89a312aa435c557902c8273061c1d8860e824312042f685f11a2e1a5c34a850e82170014069827701fe0a240af8769069e1db4205841107e20ac4143815100520a0431088a3005e042c2438461090a11ec41386751a461704350840b07e20562085c0050eda034c205840520d209dc07f82890ed20a1c0a8870f024204e4313872b021504e6002876d01a6102c140827701fe1da41f88139008b01140ccc6a3033104e60698289000a09dc07f876d081604841408621114600bc7cb8769069e0a1c0a880291b7e092c09c822501a60a2414081938522061e19984f8824300143b680d302be102c31088a3005e0a0413b8f9701fe0a243b483f105620a1c0a8812d06f217e423f8675030e04840c94199984e2e743628a44832704242b587cd008a136c113869b16162fcc5ce8c6912d231320c3c0290c25057e0698287000a09dc07f815102120a041bc82890c42057c5b983db07be0dcc16f8997119a05f42478473103d05ce49e87f11c8a26520afc0d3050e001413b80ff02a20424140876d06f2102c7cb90c906620aea0acc29120a904e63898289050223fc19083ca826b08ac6008a27181a0f5c5d440ff8b6606a41168d1a81a700143878f7f0dfa1bdc37886fb06b20e9448e80f900ee0af2022c235127a1fc44de897d134a194c4c4403d95522af45388723098d0016002837d0de240341ad804505023ef414389810df634b413b803d1f2e228c33f808b117e03fc06988350b42004c45c818100323c6a07fc00506fa00f46968fbd1636228c0228281050e260413b8f97011622fc14f81730de240341ad86fd06ce03fc35d8751026a157c00988f305ed04d62d081ed02cd03fe39e874f0d75022e45186fb0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x252418f91ff12861eb44a5432f84d6426c03384330db648443f6431f93920c7c4aa40c58676030c645835503be082c197835d1daa031413743558676322c4b5833b1916030c380877709f21efc2c2819503222bec4f891f5149d057e005833b0186322c1aa83b30416057c32384f882bf0cec64580c306aa0ecc645820b02bd0d561e1834f858213e20afd1f101861c043ae88071346264c21c815f213625421a5d117167641e219dc005121d0cde80d88ae86670f0c73685e0865f293c1f689f0864f0014457432391c60dfa0e1c1c3221d0c8613580891c990c5e1d883b30b0a2b62181c20b07620ecc5cb42f98e5a0b041d786bc8173318c05c42cb8c460b2a17bc53f11190bce402881085d71c1441c415b8e3a056a171c71d09510b4633e82f2858f15fc3fa4259800a096214bc04b11250a263a8878284870f9c121416983b205a208cc71b0231008e22280228503073c51c426392520f9c4ad415782ae2c02118c9ed1c962b9a108ca5314960e5c526420d8866059a0e1c3eb07c628420dbc3eb07c624b202ec70d00b901064408b4120963ee40208701086e02a41de8b2f11e22d0444b886b17f22c9c191903882af2cbc1cb8b0e815317843b9405d8e7e1abc6a940438d7240f201dcbd90b022f92005c00b00861154144800b008643b400281b7038604d42bc803a8087002c87680a900861acc78b834119420b44146805c808702a40ab90ed07fe3ff480d800b000a06dc39682bd123a010c00b91250075055e876800b0f02001480d81b7180600ee38082e32089002e054803b07fe00140db800b08aa04d478b857903a5002e00581572036300a0abc0a9007643b400281b704221acc168830c8077055c106823102ae115487680a9000a06dc3809045116a3c5c085803a8463055c2cb813482af002c796815721da00140db82f7057a06248d58230847f2d041f58a4082af02a48768005036e01f414b82b923ca074a078c157036500ee0ef87728017002c2bc813521da002c2bc80a9058e0ffc0db803b0c2a1ca42339241162e08f47fe801715f900ee87680a9058e0ffc3b6803b0d660c347f8861b050203c201dc005015243b40058579058e21140a986cb07fe06dc3148ffd162e005c96e8e93000239e47398e7d063a00ec81987de8017070c005421187fe074e0ef84f8801743b4054870b0016167410886b305d60c340e9840304c5074e3b6840f03a617c411f90ba8423001405482c707fe077c10842f7857a0624953400b8eda43b405482f70d660bac1868313193e002c1e38281038203c430d8ff085ef43b400281b7108a08c615a8b171f2a08c217ac5b3237e3cbc86c832722fd0bae3b691a882170d741ff8d7f1f2a042a118c1531df23b747328e8d05f24b720efc1df04620fac3bd405d994649046508ff100b90b4620183ff04c50ade1ff8ff085030c4c075841081530fbc0548005036e0adc876828105a208340658c0509f10b4615b8281192e0adc05490ed019600141408c0504210a0605490ed056e00140db83af05a20a0438c87010e6a0b8e45a847d0ee50b460db800501520adc87680cb075e089215bc91d01510ab6385873f0d562caa148c6b30cf10a3622c844713ad0a262dd80f108d63eb2143ca97157229f41f190ca8503132c957427788f22c3a112c419044902e605c8a5284df29441f689f284c3177c4f8422d93de392c574422b87d60f8c4ff42298b2e1fa2054c0a90d660c4c1a0804f1935089e5878f83164d08965878b2f11162b8a0eec1cf13e902a60ee8005036e0f0c05484f920360ebc1e640a9800a077405489fb14b62c04044901b02a605bc00040a98156067c05442218416162c10dc21b07d60fa44ec421b949a0fb44f74211836e13e20eec1dd041b15e409a420b84160fac1f48926841724fc1f6892883f7277c1f489f4839f0fb40e741dd800a06dc1e184f8839f0fac52941cb875e2d6a0e1c4550b1e18fa0dbd0ed003106a62c19264834f2f540448a9a834b1cfc45341a38e2e0f820d0c7db09c5029605280ed091904f609e8474833312b406841939e5e3e1a0c7c14b051a115c22281b70059061e2fa867a82e72efc5cf8bc1072e2e9a0acc4d50b1a05620afc4391eb505662c28a2882a34664608413d827a16342c08948827b25342c28a9e827314b400c413588aa18fa098c7031129033e02480cf0f3904b615082a50091031e41b8bf2815336ac82880a901560adc063801d055d04a637791d08243461c025808301461364064916e822f1cd445a87b1110230246b68c4317da469460e410b92360f6a07fcabf0ce503e604184d881eb2e8c2be85871759034e1258b0c815b1bf431e408b884e11bc174407f8a4e1ab47ae40758e7e226a033c7031ed100f690f8464801f435c4d889c913460e644e34005800a2114002803d001e110467e820d077d011656883ed148900f6002803d1f7e33ec8478045046a1f44884834f001e10ec3b88f3102521f9c02cc3151562019a022c005007a33ec7df87d1018616c201ec005007a1a243e881a300fa04f4007804504ce0a0445c80190e2615ec1684045807a001421d81290056003c03e8f7f008a0ab47bf8381000a003c02c81a504de0c4c0f2840880b3001403e800f087604a401e8f7f008a1a243e8813d11e615ec2e886cb113e1f5a022c6fb0de2) (ReplayFast.packedGroup 6 0x1ccc38188af078602ec22785970cbe3f342ba8181028614c428880830f46125c4328f4918a502a600a8075003202a4457807d203602ec133827505060aec0be82db0596283c480829f0c3a07220bec73302fa0ebc4fd8b2f15ea08ec593417d94162d3c5718b6906920c045ba40a980ea1cbc399870301520ebc4878b2f07862c3c3b988d5163a0bac1c286e2815301d43998a0b15c62da40be832480eb001403a80a9075e318405483af00ea411427c88b5117a21ac3f18b2f13f62c9c24d8b1c815301d4328832680eb1db4054801500ea08ac1444075802a02a438685b90eda01d2054c00501520d3c1318354815302a419d8355075e0cda054c00504de02a4131826f192e02a613780a9002a1ab40029045116a22cc4358f3105f213e40e58281043614d40ed86fb20010be635682db1cda0b2c6cd828316b2283c25683f11fc6169a137c0a9002a09bc002830305f20052181c01509f202ec18140a9800a0d64054835b992e098e1d7849e81530d6400a86ad000a411445a88b3110221ac79880a9075e0ec427c85db04c6406c13386330c061b640ed916a81531c4c05488fe86b300543b685b50d5a1cfc66b840b0c421b94451802f11c636ba19bc00516821c4c6048267000a0cda1aacc97064d0d3e00a8005017622ba193c00502fa13e217cc0bb05f10c862dc859708390a561708a0e8457113c11542898a4e16d422788330b1e427c3f68601085a36b426d426f8e7e1ad42da8cd70dd21b940e4422b8eda1b9c84f421f87861dca0edd22d008640e20e5c26f07d609bc1f489dc83930b6c67587c31b36265a054c22b015105f65508ae2816727ec5938b0f165e161c32d8f3703b634e200ac629000a02cc00a81ca81672c0400acc65039219f400a83af07d61ccc00c8685115e23ec47c838717122dd438085c72342444482a88650652144c234401583921ccc00c8c650082099c380890f15aa22bc5718b2f0c3a2c7410f807d02f20f0c2f082750d5e02cc67682db0f4a0aec56380ed102a47e42478f2902fa005210fc5c711e223d417191a12222219457a821f0d7233b43fd82fd14b50726632804104ce072414483eb075e0ecc603913112f217341c38581170d0a2602081c916820cec389826718c230220e4cc650082099c38081c907d60ebc1d991311ed6019c3ae8579086610e436d86051f3e0ddc08d8289192e15943e285610eae1d443778541052a10cc0f08aa30aae36ac5dd884f1cc234245f04295970a18ac5b8428989ee0e1c4b841c998ca07241a786af121e07241f3832702ae0104141827511960a5419082890b024abc20a87511f92177c16d8ac685132b6c1d88288864318741f683e7208a22cc7988320851318742ed896320ce1f0c1448414852b010413a828311961abc56f8af307620b6c14a8966864f01041338d6d0f6a22ec63090448393243c020826722623dac033857908661b640e48327050609d4465855d03821df48ec432780821c046d585d10efa399c04484c31e922942190cb2f14b62bd46768a83164d0a565638fc90ea21052118c9cf21c108b624b82bf0c8507d63279044839307241cb8581160907266428b0880e300dc03841198c3a2952062c49d1cbd02a656983e713d1010605480c3001601040028bd281530104002800b01522cdc1f58a3a81531c4c054800b008223fc0e48c6e80830104399901b018a01041ac85810b1a0c9c1d791f112e503161938119018a0fac50c4119864201f41598295064e03141f5822d147e29041aa8118818b0314190807d05660a5402083590b020c9c389857904623114380875d100e1dc43d38f5b0ada35b4219846306d2123472185310ac215740fa875706250c8602080a909cd02960528020818b00141e18327015201041d783b306b21604190835b06d603141548b5486d700ec1358a8a8077019c302803a86b71c044a2896f0eba09ac8f888071ada263a190c041064e15e41d7835b06d6031458b82a914160c84537436b8e021d74403804106b216041938aa704d635b4622435b81520c9c020857907660ebc1ad8b1706d647c44a0436b864205621adc7010eba201c18f435981520c9c80d899c864f0104193901b0b1a00144b54327800a02a45974041864e0104116801880830c9c11880a900820fac51c8a1907d60d3c82288b31e6222d444087130e0208b452083590c0e48d47dc82bf08660db4185830d0eb61d3c3ab85310ac628bc0f2881686b3411445a88971482181c3498355893a28ca020c0051602411445a8327000a02a41a782ef045a01021a7c00507850c9e27c901b01860c9a199c26b22610c8e06181cb0e020ebc3b78777186a1ed43e9843922e5092615480c48463406c118832307d60922191c0a9064e030c60184f884c3030c27c4231800a002c59b800501520c9c0618156845b001419940a981520cec0dbc23d0eda498c03e859d03624b3432b80c580fa0ae2054c33b0186322c3b6800b018a102c310841123e20fc41ff84030646149405483b3015206dc3b6800f1fce20ca054cb370e261db4380815f015220cc1318a8881531db4380815f1066170482a82611daa02a445a415f8e020d3c1608261208a22d43d8822d017a08c2062c0c50766002c0af89c6865f1eb44db415f8676322c06283b30416057c06187010eba3e7c403832f124e)) (q (ReplayFast.packedGroup 6 0x47fc155870d0e520bbc0618383061e403c18282f115461b3c44185d501de05c4424803880c7018c035883d0076030c15582bd015216ec048874f0d5e062420882b70616026c7a3802302cd024618683130136232c1968023242e120409b81f903ee00b420491bf012a3fc2035c06300821ad4189809f01320c3401d82ab057a0da419185b9119630ac193844f091242d41368109237e06641764063822e076401d82ef01861cb403184bd014202d403586cb002616847808f1f1cca0c7406c8090816b0a0c13a817d014216f435a844f1b720684244926a80c700ec08b80c30152018c0c483f1050609d411f832c80c7030c01d81170152018c1418275119602d4204832d0af20cea05ac02920f216ec3868233016a0e8c15280d109ca0792031c5bb050609d40f08991026e018a0f2c0c3005241e41d182b103ca111490b41e583ca07c442485d11e063c347338e1b1d6a332418d883a864700ec1aa423f8af20cda106c0f3186502d605a8866822f00ec13380c30e26139c8228857181208fa031c5792362083201dc8452586406c191826700fa0aec93580c306f600ec08b882b045e48f4050874d1afa0e741ca8bb7025e018a08bc7131e5a0d641ad403b8646045c117803b24790c8e03e82f906060c92155c2a11965081608382048337113c19184950556066a1b5c72905520d4c3f381e10491066e173819b0ac90da615282b481230ce4810809086971cfc44c420d84ce09d4141820d0c6d02f607a82710faa02f2182d1ff1fe20b2e15487290695089e02082670bc244c20abc5b905961124257830509c102a60028c03208a22d40ab8881076613e41b783711ada089c4cf403b800a030c0ab83ff018600ec3898735015222d201dc3ff00fa030c2bc80f503620f8c8de82b304ce00ea1aac71301861cb40098735116a1ec427c8355161e05bc4b58f7b16390d561b7835486b7030c39a88b5110235b476f8c0913f20f9c5a0928515e50d660618735116a0d541b788fe86ab1ec44408d6d0c663b7c36c83eb06e2152c511415f8c6e35b431982cf0c12182c2a3803f023a240c21f4117800a030c3148117108a1db420583ff001f057c1d9800e822f1c4c0208267000a030c01d8355250a045c13883eb093d0d5600285e0807744c401d834f80ce3dac3028439181e18ac5fd40958d5e0cfc0108095061a10c40fc84b111c6102219dc3f1066f21246e5405781360a0c03b84570292015a19ac02706be0a8462f432d9356287a17cc07d24fe165c5528457088a150417c8990864f3f3433380f6847f1c0c3ae823f250a1782192c041050609d42cb811184520444191c8cb0829044638687570ea207042a9855b1f920ffc0d78ac702220e7c0b681a51fe108a62cb828304ea0c8c3ab875103823f241ff8ac71fe2238c46582290c46022c42d432391961572181c5b9089e01f42cb865f0aba0bdc099839305f3078433042d58d5a12bc22192da852b16f404e8452850f0a4c12b88b0845707341ef41e7895e00b20d6c27505061f040f04151800a02b205ecbfd02a102de2948fc4815b02b43978733002a22bc117873b00fa247405b81ad017a02b44578015045e102403e873b123a0fc439983af186a2e240ad8b74816f005405688af123a01f439d872f0e6602dc0f380bd96022c3c5978ae3163a02f4299822b02b5079e39983af06460fa453740b7802a02b44578733123a1cec39785bd016e046c0f38b0f165e2b8c58e91df1abd08ae2e391dc83cf1ccc1d78c3514de2dd41f4885282ab02843568313206a0b54035844f166a221c25783c080d7028435683130b7a01ac0aa40ad802a247405688ae82fb0bdc4c840ad802a08bc056813f02fa15da056c0ad02ae02b41d78c97075e1c4c5b481e716b502b60568015045e06b2113c713208a23fc3c388b506de1b646b441ad8b7a02841018295081102b64578015123a0054056820706b606b2112c75d248e019a0d6c015045e1c4c39a81ad081a1d4405b811b044d06b61f887130e6a22cc79888b50eca13e43be837105f105f66c981ac815b22bc0568f4b002902b645780bb002a02b411788ae815b22bc00a85bd02fa02b40e4c1cd025e0802056c17d0812100400a813b044a02b419f86ad088608ac01681c905c21e3a056c0ad115d096612c82b4815b005411285bd027605f405690b90402025c0e6833f0392098c12e8b2c815b05f400a813b044a16f4356812f067e098c12e828700ea12bc27081f707b6022c0564287802a16f420080d1012e068212ec6ad095a140496d417d802a16f405b817d0811089e45a87b105f2089a0bec0150276089400a812f067e05f2112c8af002a16f405b88af023600540658409080a0cc412e801501963264112425d802a032c03e82b30e26411413388b518122d0412e828685f31ec41d7825d0791022e238808a85d71ab42de81d70fb64a74467429f889e16f414f8200845701ec115429f995e42d2035c233206a0b5406884ad0a4201aa14accd3206909be3758cf284c743046d782e10059072655f81c8827704ec392422b812e44ba0e4c6ad1b5e14ac87b819883032bbc574884715d905f6202832d066a36ba0b9cb29132d02a6381862902e6020e1f1877280eb0a544eb4015800a00540548075115e406c2cb865f04ea0bdc2d640758152005403a80190d5a) (q (ReplayFast.packedGroup 6 0xdac03e86cb062a17445c68e1d1e0a42fc748409f8cbe007c048800902f20e0c1dc877f0f221cec2cb807d036617445c6821925661b2c18a803b9c3a2d2c734401f8cbe1cec00f86af0b2e01f40d981af0472307c01d80558506044201dc021056603ac1cd81c10ac9007e048873b0012165c03e806f036646fc11c8219046a02642cb807d035e05b40028629171a027c133801f05260cfc0158257007610cc2b282150e8500ee381876f0f6a18d436a803b1fc2351200fc07d0b2e007c02a88a4813f02643d9833f013e15943e28757042a0ba429583a10a02123204fc445013d026630e8098812316647dd40678266050c2d681e112161a0a031c2750d05011e0a1870d0892155448585a5016900fe2dc80f90f4500ee2fa8f4f23f100be381876f0f6a35b40358b3e801300140318009008e00bc01d891d04421c0c01f83b3032a06442c58a4d13de2c1c3bb81ff0f7e2ba492a81e8807f018c023802f058200ec031891d008e00bc00482210e061dbc3da857901861cb41c18afd0a3a09ac592806b00ce35b401f8547023a1824305824711ba236c360843f05521f9425e8089162e0a6c72840638122247401d4047805e00ec0048047123a18a43b6857900c6113c19380f7009601fc14440638af216cc0208c310526009c19a814f0251011e01d8009018624740e985b30e1a352c10b403b800a011c0178c0300762cbc023803b001200bc03180c3208a22d43d888bd0fc613e405e83e501aa46fc0da886b161e3cdc59340bd949a02f452840d595d22bb405ecf85031a34e2031c0c312ba258405e90450a6a171403140bd927e256c1f284f88077011c017800901860ecc01d8947129613e41b881f4808f00bc05e92af017a011c01780090e5a0ecc105813d076615e438680c304d62c9403580670866046c16886030ac21bbc37a86fd24b2035415489c081ab0aa417240bd808e00bc00480c301aa02f406e80d914a2274c38985c504463e3206ec1dd09f1036602380c3001200bc06a844b09f103561d980bd841613e2023c02f00121cb4023813d008e00bc957857901860fa41358b250bd601aa023c0090186011c82284f9116a220452d802f0012030c1d9825323fe0c7a023c009008e0ffc8df80cb005e030c42491971e66359400886b9031214aa023c0c3008d02d615491e081531114243809f8cc200b2017c005108a00ba04ac26b00d501760288292805f0174004802f012a15e404f807d00de46fa04fc1df0af2030c381880104e2127c07a807d04d61dc43a2876f00d6019c05e87750fd61ed408d860321fa06cc11c8099069e057a04cc729055203fa04ac02f00ba0024061904509f2077c10d828103960d748ab8aca805f017404a8579005e0ffc8df915d00de0e8c15082b109d60102017c00900ba02542e887310af205e4381838303be00bc04c877d076a01f43b8877720aa3514407806f10d21efc04f8a39162a2bbc3d68b20813f0ca42c08b1315d623b44f881bb1a160fdc70384f3199a035406e81ea805f17443b9877111aa21a40178a39155629e43d68a9e805f15e40bc85810372276c53a8a9d0486428403e81bb1096342c1fa83f700de381c29884f301aa3f340178e48813315e4061870304d63dac03580670866046c16886030db215842b286ef0dfa1d447e4809f147201f40d78099189e2ef43d68c36813f15e42b086fd0dde160403e81af01322ec45fa8c2d109628aa04cc2a90f5e15d447e867280df45740d8806f035d025602e80918186411445a80090e06087a035c7030449017648e873b001201742bc822f01861c0c400849f00fa0fa413581b30236089202ec0c3208a22d443587b1110208bc39d800909f2017403580910efa084452885bd07a102461b78371208d01ae5478b430fee2a4429b806386ba2a1a02ec5d10186411445a886b0f621c4c1178179070600ec88e83b50efa203c7998dcb10420ca41f883fd1e4e083c10987511f1a3ae40c08b21161205ac5654047823e13e201dc3e9066500e635c8cac805f36ac02040238e7a190c283802e80130014004400f8e7e0462004c0230eda00ec06186210556102c48e80090d6a1abc02091b9056e003c0a9816f070639f473c80010ade1ffc6488d670d4a39dc158839b1bee39c41268b4a801f030c011876d08160fc41ff80090d6a2474113857900820a0c13384030556232c6a78433119a18dc419887f0b822342004c0230eda102c201891d0556188406880090e520aa455182b708e62b1c0c586770b6a147c3728cd68013008c48e803b018600e40a9876d08160aac310800f056e1b2c56380090b6a335c0b78d00801f008c48e803b018600e40a9876d08160ffc0b78d01069618a42da800e80731db448e840b05561c3402e85b31aa60adc137837b201e0c3402382b100d5008e01c80630e5200ec15592b323e20aa48ff804700461d3c3ab81890612337420180d10fce3db448583a91ff20812011c02305de0aa432280c30e5a0e0c16580130b42376c6ec8f011dda0c6414e8d670ffe0ce416480d91da239940fe8866804747c495982ab0b761f9c01181ac807300ec01c815301861cb400985a102de3a3201cc06300764acc01c874f2476104201cd1f12566011c15482ab0e5200e4035c8cb193e16e48bd844f02ce0d8489d40398596100c8f892b3008e) (ReplayFast.packedGroup 6 0x19e033861b24e101ee3068cf480ef321c5688c8902160c543068f551799019e0e385ad103101967e38a4480c714f4005403da1b6490a017c5330e3a171c017403b817a01ea019c4971e9100be017818d030640646b5402f8a6617946b8887902fe2bfa00fcd6b1f6606a2008c623039a0cfc0f0809b0389002686d80a507fe1e0492189fc80030014004908f168a0044017803b211e00241f1800107fe2f32000c3eb06e20f8c1b7908f05de007c0048409179a46fc8ff83150d96458c0e681f103e60b7473f8e831cea000418d82b1108600cc6fc403b800a00248478b45005e00240089285211e0352017c011211e0014055401180222474847801f000a002403280090022423c017876d08160ffc208821d07e2001438187770eba1dc43df8f9f0eea2f345a282cf1192099c15f830b010e07bc522402fa11e002400f802f000a0192017d08f001200443b6801f000a1c0c03b802f23fe1d747cf803d00761c0c3ae8f9f0eee1f4c03d80670c5e0b3c4c48a17058e2ed201dc009000a1c0c3ae8f9f007a007c1c18063012a01ea017c005003e01dc84780110eda00241c18c2700f600bc069803a805f00bc135806280f725b44fe82c7163d018e57c806280ef007c008908f000a00242c782f5168a1c0c3ae8f9f15a209ac1678bcc80c7214c12f405796220b3c5d4403d96222ea425f8a9a80772d14381875d1f3e1ddc3e9803b0c5e456a008c011003e423c2d08013000a002438180570ba22e340318ecf007a004c063803a807b30fc2de87770fa61f643ee803d134a30040c1871d0ae500f61e8803d031a26f2031c21d211e004c5c687030125015e84785a100260014023c1530c9617445c68e8a8023423c008801f0012015c03d80630e5216e40028335089e01dc615804702cd018e031807b8e0601663b988d500b1018e381877311aa2e34394833500c64acc182807b10b9018e15487290c52018c0e083f10ece1ae433986991ffe317c27882b480c71f9c39483350552001403b88cb005a0a4c02382b90abe121c2b1405780220024381877311aa016400f82a90e5216ec19a87e701ea01dc05a8991119622140f692168023007c004805700c60042049d00b18f5018e03183f101261c0c8298b8d01dd024e30e873f0e520aa492e86fd0e1a13fc35685b9000a45ec049809880c71ab42dc84090a723dd412088d30419004602b801f00121c0c031835d07fe46fc8ae81891aca00441d38773171a14ac38888d51a55018e004801f00ae02a45c6806307e21c0c3b988d501df2ac43b2406381520014381875d100e03bc35780630382102429c8f7511a6008413382831856232c01484b305d2180c6b28635110a48aa077c0a9000a06240e080ef025a2d941d19079110a009c067856281df1c0c3ae88070df2180c6b288850ac610cc4a9863481531b0c04c4057803e0024054805707fe100c38685bb0e7e1ab4433829f089e04dc17540578012007c38680a907fe100c1f8873f0e062e3402b82a1073a0e540778111034a1bfc19681370c06485c219848712b204c2077cb8d0eee1f8c2dd8caf1196052422b8209101208742bc85e5187a462462a40578e061dcc46a873f01de015c03188cb01f1018e1af806281f30cb40f69217026e0aec19f802d00f6041c06840ef8c5203e427780ef02221c3412c40f58fce27da054c0a901fe1ab40028703171a055422787770fc6102410e80f502ba0e8c6b29183011601d40964117895a4b6a07fc73f0e1a1ca430e8883222d02a638187770fc62e340c48409043a02a402b80f507460a8408b832c81eb16ec83c88850a82045c2af40a98b7603d4002862901fe46fc0e6919703e2057400892170abe044414380a881ff03fc07c8d650259045e2bc85e518f504460a48457242d041e25884451f5103e62dd8ff920f222142a080f881ff16ec1d18b651ff2221407ccb67242d03d639482a90c3a06242048233157e061c65640ef8e221d92075c6ad019212b429184de81171ab404584af0861037617b899108ba05242b2407785521ca400d807708ae317c15c86fd244d011e1b081070169007e00f8047047a001406cc91d00fa16740db82310365019e2a691b50a662f7a023c01f000a0024033908f008e0ffc91e9164815700244054047a11e01f4002800901aa02ac5988047163e2bdc0ad8bf10f7903561f18bcc817b1ef457b83eb142d02ae58883e3175102960528a5d07ca2bda052c3e907c62a02033c01f258600148478009184e321c5a286050e062ac4626857b00cd0246117813a80e3058c2c840678a6647f442940618b8e3512023cb31221a2c4201dc7030ede1d743da8859168a45cc613401f908a007c004817907060ee43bf87910e7600ec181809102f2011c1b586cb062a01f45c685d11e0a01cc70e404780c2019c357859700fa11140458229014900ee00f800902f20e0c1dc877f0f2202f401d809102f2011c365831500fa113c5c685d11e2601c470e40478b72050c02384030fb6165c0cd404785521ebc88b8b650dee067402382e680771cec00f8143015602f4048800902f20e0c1dc877f0f224b0c365831500fa2e342e8803a817b1cec00f80612586165c03e806f237e02f415d82a1025a1d5c20a40bd8a7e1554452409f8ea2103200fc01f012200240bc838307721dfc3c8809f02f2)))) (q (q (ReplayFast.packedGroup 6 0x3762dd80dc82bf16ec0c7407780ee04b20aec01516890036363800c82271bf40c940b98e061d12024c105045a044a01bc44f0a4e163c02480b91fde36b417f4031806200dc72e415b859e00045a84093812629c20abc27f1b3905563038130813302642ca859713a102662cb8098829f069c0448b028277265c1ec409381262e4209ac2d3020104b607c812d075a01a44e1412d80d2001459740f980d203e40008b88823b001457140f981f200045ba40f981f201dc3448579000204740178b68823b244403bc11d00ee04a6002811e82472afc833411f800205444b2411d800a0004571800101f204741d98b9c823b0bcc07c800116d22dd457185890b8e1c746a081190f62060c74b411997de350207cc00112f502ce04c89d080d30264034876913a10266002811880d3001400088af0ed201a403bc001173901a63b483b1075a016e0028b44808304940918ad6802b026452d807715ea00545878b2700b61c040008ae307e60d344628b4100d22cbc24f804080d31c04593809914b601dc57a800115c60fcc1a688c51682047c02d82ad1fa227ea020c6170d561c4c02080f900d21cd204cc07715ea016c00a809916820064000811915c6013c42283f3093e463204ccd2900b501de02d8099168201dc1428e6c80ef01dc02d80991682185c3558015161e2c9c29a800115c60ab438c8b2f093e010439a8139086609dc42a8f3110d2076a03bc0770165030e32a800a8167005424f83c313f6016c5878b2700022b8c38c80b3116a1cd496281388167296c380901c813300543808685003201dc24f800115c61c6439a88b50132296c065901d13f5026603b8015093e1a1400c800115c61c6439a88bd0fc622d443587b100b601540594077908a0462034c4330271011e169840107b9010629a8076802b016c023809900820a1404c83c3002a01a4597862b1639005604c80c3002a2cdc054c455027102660568b37008e000408c83ef040d01a602d80470016046413c828b0025011e023805b815a2cda023c0a900b6011c08c405b88b6047403481190132016a08ec0a90232013422d86b10b72164c0a182f70c32028e8c380a3232200fa054cb1d165e2c9c38b845b027220fc0548511092e3e4a08cc001115d0426025810903ee053a088d2931689037e06f82cd006a21ca087c0051612043c0008b63075a35dc4cd410f982a00045b183af000a2c2206ac0d51689036e0a9814f021a1572046c0db0f420232085cd031a021d62056c0010159041e8968b4482031ad43ed8295086903fe38f83f3249d010e2e2913d0086351207ccdfb1bbd03d64cb807481df171c1d5859081d700748f440e5800217ba06cc7850d01035e11980d0819f0524465403d807a436c4fe40c78a6e17246474055850a0152060ca05011229a205cc74f032d02d600081508157095c0028292815316048c9409b932e0f6a04cc27d0d6216e40ab85ad09b9024e135800515c9021e2c780f68107149c6194077916a22cc4358f3103b501be28086d08003001400040598d66186c13e85ca80af0a140044055907a002a004d219001500060048001083e015a000c057108a016402b817900020e0c02a806f18de310448c8beb190615ec60c80c30e261cd429987bb24de372c45a8f8f1f1a068c19484ed0f62145410781010955015602b800905f2016402b800900fa0af42cb807d04ea0152037cfb500ad0166004805700b2015c004830300023ed46208b371476320c60c812b018644ca02cc5bd014208bc91e8d7d04060ffc09781d680af002402b82850d6634a40df8ca124960da43768341021e0bb202bc001211e075464140138b66164c5c088cb089a1572004c013108a004c48e800900261db4061872d2352077c02b871301a623fa02bc0130012035c3b680c3000220b427c87010002235c8d48b230b0a0cbc49b40498a4e16d4419828901d6175a023c5b7027e116c88540098026021c06b8009047a0362004c0d7008e247400440478e16012201dd0511b560af2004d08f18b200243b68ab10076042c62689d1168a321c6138bcd191214cc6a0834903c500ee847852d21da10cc13391a918b21ddc3e987450fd6192c02b91b50075004e02c806f00ee004c8478047010501de05c81cf00ee07ea023c0470af60982041c0c30106139c27c40838172073c0fd91bf1afe0304085406f80b200046374059802601640378b1c80ef46fc6bf80c1019501be38980c30b02171c6e5928b1f19016600983b300b2423c38980c300de0fa403b89b1008e15ec47f4077818618aa037caa70e26030c38083830b02171c39a8dcb1e663e347c788b50652083c07284f901060fac3e740598026030c0008ac3166e0fa43158c408027004c8478c7a80931ca46fa82a90c2a3ec428f92588027423c5a28087211e004c024872904921f9c154835317890126383927500920c543b988d50b223132024c07d0a5a43b430b86ab088e09e45e2816d009246fc0e68109171a01bc0d58579043a024a024c12d0bf60122023c59701fa04d47ec87e7033e185413c86ce80271c1c02c8013021602941c7807680271c2c39f852d21da185c355845104f206fc00980cf0e520aa427f40138b42004c8df81cd008d016622a852d0216029402c87291bea3e6415486150e92497202cc70700b1021e84780011905) (q (ReplayFast.packedGroup 6 0xb401880a1019612bc16a833f16a500c600e844f004e02bc0158149026e1e8c0f380cb020202bc87b830e8057052422780af016e16e40158031230e00ce02e80f4806302840fb818d0195009e00e844f24fe15a404385270ae201fc09b80c10212063200ec44f003a163c0438035213e0bdc35a87c705ae15040138296803b00c435886b50d5a007405a800b003213e4002882c803b00c435a86b1171a00cc4e88c830e06011401b8579003a03da01bc77310ee00da00ec0310d5a1ac4019844f0d6a16e42ae86fd0226184400e80eb0156145a019cb8d00021c9c01886b50d62007c22785b90b2e197c0a181450aba0bdc6b9803d0a621ddc3b887dd1e6216ac0da88e907e21d92018c03b00622e340028d730066055a013c14d0b72176401382d7014500ce2dc844f003e165c32f81430642157416b8531007a00cc01f403b8076113c78b403b8b72048440c40318e2602d4380803b0016006439a885700620014094865f06420b5c416875c806300c400280408063165c01840418b7205f4028403b889e009c190852d025100de0328c7a80631864026401f8062007c179908f0d1235dc2cd89bb006e2db400283ad162500de4dd8c530e3a00c434485790b8e00dc3ec880d11b221e401d8764806f171c5bf8c0b155e3e6a00fc0310ed200140188d77003e00bc4b5401f806235dc000804100621a242ca8d7700f200dc00f802f1351007e38f80310d1215e400f810f136a058408c401f80621a242bc876b02de49dc00f898707c605c200fc00724ee14cc38f8347003e09a44c6843900e6484c038851907e20fa435c860712963e844dc4079806235dc07d89b680e71b8c6ae91c280bb148408b4041805e25d200fc001003e00c6634816d000a2c9a00fc6890b2a166c6bb803102b200140208579201a1c4400f8037805e269a00fc5330a962154430801f0b8e357c2b9838b01f1007e51c801f136900c6002803113e5007e00f8168806b00dc04340318d1235dc2ca859b12d62c1c597801f1625009e01381d10319005e63d85831899001e0cb82bb000e1d3415e825500021afa003c073197a03cc944801705de034c0398dd1006237943368dbd091e1914387802f214e1e2c3c6849920b6474c0de8dc70826001c941808f19c900c6387831d067a1ffc648802f214d005e15180d300e603cc3aa870b0e9a1c2438687530e1e038400b866d1ba2379418e84ed006a35448a4910300ba00c46d88ce509c6042c072887d098a0234056814e806b00d4384870f02ba0c74385870d10fa32c417d826b0f2a320c60c87990e26432c1ba401781e6038494482a301a601cc322870b0e1e37446de86e1091e13a435c843322921e5c6a8803519621e2c3c684990ef2474c6e3928300f235ec00b80df1a7e09ca070c07319790366056895281a73654039c74d054e01cc0c8847310bd01e634e8f9480e703cc0398cab1b1a123c6c284e901c21914387802f00f2429c209800708361e346c4905b25063354047c70b0e1a1c3c15182bd22924b4c17784bd011d01ce06986450e161c24387802f01ca01cc05680d90f25034e15487090e1e191438580d301ce054c07240e781e632d407387090d022e743fe87ff0e121c3c0ae83470e1a309c385874d032220ac1a18c4d05de062a069c0f30eaa1c2438680d3058615ea079c2bd0e9a104420580f30332000415d825506620abc37084fd01a106663a68350832f01f40c8419587162f9a0c9cb8d016a1eea0c8c70f005e1c2c384811f13a1054e38780ac824b054c79b401f824a007a0c7c53309e906361b1882e8317320c5228953060103c64e780f0830f070c47f418396de23fa0c0c02f016505fe002817d805e02620b9c00502e600bc6bb89ac82e705cc0028b1882e7321c00083af16e1020604087fa82e31c0c1714127805e049a0b7c02f13310106020865882db00049474169875a2de2020c16900820eb4499415993320eb45b040ab860e02aa0abc02f13a1016e1b3805a82a741747b24151813203da090c45b0d624a842968141038e048209ec6ad095a09742954081800a000404088f5075e23ea062c1530e1a478a040c0810ed22492042c7c30d5e0b6c0b94081818a249400286891aee04f4040802f0b2a2372040c08112d6021484788ef02ae23aa040c085010216bc43688590d52239209ecd77005e237a062c915121a423c47b89090d1215e404085c90dbe0312093c6890b3e25aa07dc005005d03162cf88e0818316f435692db09c602740f3402f81820eb41d8805b0d1215e40628b1d0b2a00bc58740c581820eb41d8805b0ed22cba060c17901f102a683a831281172e446388c5d01fe2f0a03bc05b15c201da020c92b0082280409389e880c7110c045403b8bca0fc410e90108017002c422806280173cb400280630002002c2c0803a809b16e417b804d08b61ac40a180a28017018c2bc80a90016115413c80fd0516232c30a8f8a815300040a88005152900ee59783af0075018e00c824b016a01a400280fb255e018c2bc800b0e5a0fa41f5813d02b209f4147832c80c74abc1d78001133a0c5c3158972807700ec6bb8b8a8077165c0a88b8309961154054806316f209ec6a6807d050a00ec2ba8b57170e0f5406080c482d7160c28d405188b60134331805101b7036c2b241638b8a1fca005c6630015) (ReplayFast.packedGroup 6 0x1cc0bb8d0502ca02cc10380cd18b201d4026805107d23d22001c18d0006029c04d83650181006600780cb0022035c10082090406063400c80ed01d2009402380cf021a150c2118429091d011e00780cb0022280c1e98209008e017e0e4801a808f009c19f82e90a5619ac15d4025801e032c00880d70811006600780cb014e026c00ac6fd00c62402008d0f707be0f7437d929a801f247400f800f002200cc00a800f008a00648df80308033016424e80250012181c38180470dba0d1481c83db0fba0fc446c8dde802b003c599801880230b6c68a83dd0df60212007c045004a00243818001002a057400880330c0e003c02f40798b8a00c401a871f068e14d47d192c880bf00cc0188347008f016424e808f00d500462e281b50d5e0b6c00888c11f42125c35c8d0b0fba23643b0871b008e020a008c0110109005600081cd036a0d5c0c2805f002a33aa02fc079006600c404688d510d63f7c02f805a811b0094004860706ae377c02c83f107b20afc0af81250069017e24e8d0b1f9e017a023cb290245006600c8acd008e101c3ed8630804b00940278082804b3c5c012864500ee00cc3068ca1051a239c1f8808d057e488c34840798d6a16f4050818518da02c421a85210a5230a4471903480a721a4798861d008a01ac02984970a561ae42c8406f88e61e7a032c5330a990086033803b017e019200bc005123a005c08d8769191a01e200bc29901260a6400d903702f5001e00b800709061a32003c069004211540048703002e1444219800b0906115c22284770a5e499c022806b003e200c00580590b8604540198537000e00c40b580b3154a01547ea84cd007e1e940154021802e13f4280867505520082029c0451e4a01aa010c01b00a612140104053802e13f4280867500a6156c0a2813f02660a8c61540218906005c280802120c613ec22a80090866105c6788757195a00140ae80330c0e406c133813107d60152010c483035d005e4888069008a24442198455002e020c0048605000a044401580d907d204c200bc005122211540048457090601a4219815d002e135c04186050e06015403583eb02624444133802100ed005e196800b0a222f24035806f0e7618940598077002e03ba034c84500d1024e1c8801a811f1c7406340638c46018a046c365045500260048c82802f002400b408b80120352043c009020d020e0048c8680ff0024052403d801200f203cc0090c9501de004831480eb00240814073801248fa038c009124501ae0048c4c80cf00245bb406580122ed202fc009187901760048b5c80b700245ee405980122fca02bc00917d101560048a4480a30024588404d80122a6a025c009157901160048c7a808300245d0403f80122f3201dc009155100de0048a0c806b0024613403380123222018c009173900ae0048ad08037002403b4015867e0212009c07d045e06ac02f801b02ed00260028015000200cc000872d030201f4004800b08aa165c2ba849109fa0e1c03e864d21c900260008b69000200ac0048733027210cc08e83eb18e5002601581d90e5a060403e8009051609e40098267006214b421980350e020fac095825b1a7646d2018c02b03b21cb40c0807d00120a2c13c8013006200d6015800100ae291c597871307da432a018c00100560764396818100fa0024145827900260fac018402b800200ac6324013847a167400980f0805700540158001006702d45c7402b80021cb402a8181123a00ac0658c05000200ac48e873b0063325c132402b800201f406180550d560a2c0df812f00bd00561d78014801f073405086b5206a02a409a4007800e003a013c007034900760038b2a8033001c25a400b92220014005817d0039002e00c800b0251006602d8018803b1ac40058027089e16e42ae80f701b61be422f401982ae002e0158027003a007c000844f0b72165c32f81450aba046c29880310d621ad435681df0016077c6b987770ee21d143ae87dd0eea1fac00c8035006600dc1bb834702b500de049826b0c5a13d4554403380d6025401980930e462aa201acb2f13fa2bdc8118b1e80671d74403877100d602540498acf068e12e200ccc81167228f45e182451589002e05a800b0032060a018c031000200cc05a8067230100c6019865f028a00ac0138701089e050c018803f092e00740ef85b90b2e1574298801f0efa3d22019c01d0cbe0514013802b003e00040198b2f13fa2bdc11d8ae48067009c227865f028600c401f8497003a05140ef85b90b2e1574298801f0e0e3d240158b8c806316e4227832100b2165c2ae85310cbe05140158027003a00040c98031006602d4389800b0032061a019cd73003e1c9c05e87cd01161ddc30387dd1e8a16ac82b83c5179900c6015844f00b2197c0a285b90b2e157437c8531004e007416c862517721ae424b81931ae6007c01880bd1e9100c600f85a90fba2364850402b806600c401540338e9e1ad435682888063149c2dc82c28057021c2dc80830096163c0138005064d009e41a8027005e0542013c1410296113c93f8023823e055a00ec01d004e00ac22780af016e16e42b183110df2150401881670046028401980ca8047461c03a82e1004500c62dc844f0ac61bf418880af016e0a5404e8521230e034416f813a8057113c00e8027026e052401580dd019e))) (q (ReplayFast.packedGroup 5 0xd604487771a8a415c08282fd0f960fec34580810991009602d805700ba0b8c0204019803601a400c8083002e1c6c03b80251ae600d40098d44806b01cc00f402d80d60184022402581fa000a00ec00b0005006604180031a9a002430280171ae6004c03580010ee205740188147003d005e00187d10035005602585c70075000e0018013800a00360ae808b07d60fa401280548007000c0098015001a011401a87050eee1f4c0358d6b023634b40434013807e00d4382800d008a011c07f801e801b000c07d80bb0165000e0008005006a057400b800300d20114357870500620d1c38f8019003d000e00b80350e0a01643bb87d30e8a1fac002815d008600bc00180b3007e003400480d9059e046c04380010025003601a80590e0a1ddc3e98017000a05740218003007e0004018871f0e8a1fbc1f9921b01c60032001c00300aa0144035401780b200d401980170012309400e800501b10076002801d00b200cc01a801700123094133802c803b01640198035002e002461282670e0a1dcc46a808300ee017c03d83f1057e456200bc033006a1c1400280170682013c00e401782ba00d438287770fa61dbc3dc87450fde1fac3ae802b00ca020c00080630062099c05f834706ee00e401f8017001d0196015860d04a20afc162803f1afe01ac0c7803080c700d4968843300d614cc84a854d002e15ea02fc08300ee373a028c12b00c901360ca86e2808f00040184043886610e42968008801f000c00780ca807301540188035010e0fac1a388c2805b0a4480d8022803314d400c8f44804f0554019401d857e020c01c80328007009c3558741003a00b40138003039a06fa01cc07700f500b6005800f000200a200cc7770fba0062014c0fb0051009e000803100120094013826b07d2003c000802d068e0eb41bb80b30236004a016c009004a0fa43f580b88053081c0594027804e057200ac91d00160052013c0cd003500560578014804b003c01540198c061b540214003800600d4022800f0022001462c801907d200aa00cc01f001e032c00087770ee21f4c3ee8f310d5202cc117809f07e2171489e81630a1a125c01c40158b7a000c0da8011001e007c00a804b021e0fa4039806c802b003c0658001039a06d4008800518b2007c2e28035006201e479b871f0c060eb43ee80b311b202443b086b904c50046002815c801b00ac0ae83e90ec5000e8df800f0196063400180c90022082481d8015001e032c006872b00be0cfc0168027084604f2008c22f0035000e8df800f0196004400f80d704060804104811b0032125c2688003012e03a42e984b30052109c210848d0af2) (q (ReplayFast.packedGroup 4 0x35cc00f86af0026014c3b8400d8b9e019a004c0030016007c00380010032005c019800f02ba1edc0048607001a0f8c01f400d8e0e00343ae400f806601cc03f815d0e0e1d143b880250fde21a424e8f230041001e001800b000d003603580310a6e10f2003c017001a003c003801920ce1ae400b815d0e0e0004393802c801f004c019801702ba1c1c3b8886900d6007c4d78058800f009c007801d002e00f4003803300361bb437780010e4e0044004806b008a01c4015803100aa016406c85c700690046001845502fe3e2a003c027003a003c00c80030022001c5d58045005600241358017007a000402c877311aa01ac038803100aa444437182fd07f60202003c01900062eac0088027003a005c007803d000201ac022802b00aa0164250824f004613342bc807d10ee10cc24a8009000600ec2cb807d0866001c8728b25043a012c00a85e6804f005c383815c8037000c0058039001e006c01386b70e9e3f2400c806f132e0622013c041086600ac00b8d73001200f4013800904d60572013c019004e187402c804900a90106000801b0006010401dc1790075010600b80030aea008a01dc09900fa124487284fd0c9900e600c80031f320064001800f007209e41458615002e1d043ab86391196059c7c58597018900e600c8fc30005) (ReplayFast.packedGroup 3 0xc6bb80010012001c343800301f635dc0008069000a00243448579136225ec4e1893b226a14cc42a88611e62171c0264005800a002c117812c800b000c813800d000a423c005822f02ea08dc10e86890af2403407c86f1222a358c1f885d106563a9a006c71b0e3a05ca002c003001608bc10e80090e0e1a242bc8005005e04b407c898707c6468400483ad1361002e39c80028013000c0028126800f2444001c069000e00fc00b8003003200245d58d73003e01cc0058001000e003c03f877311aa003429b884b0b9e00a401b400f800600640048bab002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39101 : (runProg 6 (evenMask 217) (s39101,get4 s39101 0) p39101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h88 h94 h96 h100 h107 h109 h116 h120 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39101 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z701 u94 94),Z4956,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 Z1581 96),(R Z5759 u107 107),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2506,Z6761,Z2506,Z2506⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),Z5233,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1853 100),Z5858,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7141,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4541 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1101 u54 54),(R (R Z5370 u56 56) u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2013 71),(R Z6162 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7728 u88 88) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z551,(R Z4818 u109 109),Z551,Z551⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5486 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2248,(R Z6500 u88 88),Z2248,Z2248⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z765,Z5014,Z765,Z765⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨(R u84 Z945 84),(R Z5279 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1888,Z5960,Z1888,Z1888⟩,⟨Z2766,Z7224,Z2766,Z2766⟩⟩,⟨⟨Z450,Z4714,Z450,Z450⟩,⟨(R u7 Z1143 7),(R Z5390 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),Z6240,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3033 57),(R Z7852 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z579,Z4864,Z579,Z579⟩,⟨Z1387,Z5540,Z1387,Z1387⟩,⟨(R Z2291 u107 107),Z6584,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z806 u79 79),(R (R Z5051 u56 56) u120 120),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2611,Z6911,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,Z5299,Z1025,Z1025⟩,⟨Z1928,Z6028,Z1928,Z1928⟩,⟨(R u63 Z2842 63),Z7389,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z480,Z4769,Z480,Z480⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5412 u56 56) u120 120),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z618,Z4884,Z618,Z618⟩,⟨Z1455,(R (R Z5574 u56 56) u120 120),Z1455,Z1455⟩,⟨Z2401,Z6652,Z2401,Z2401⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z5211,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1763,Z1763⟩,⟨Z2637,(R Z7029 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z341 7),Z4023,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,Z5323,Z1067,Z1067⟩,⟨Z1975,Z6089,Z1975,Z1975⟩,⟨(R u121 Z2949 121),(R Z7585 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z503,(R Z4791 u109 109),Z503,Z503⟩,⟨(R u121 Z1277 121),(R Z5465 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z6432,Z2186,Z2186⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨Z1499,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1499,Z1499⟩,⟨Z2472,Z6705,Z2472,Z2472⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z707 7),Z4962,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R Z5764 u109 109),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨(R u57 Z2515 57),Z6790,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,⟨(R u84 Z905 84),Z5264,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1862 100),(R (R Z5869 u56 56) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2732,Z7163,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z418 65),(R Z4595 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,Z5375,Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6180,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7792 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z555,Z4824,Z555,Z555⟩,⟨(R u28 Z1346 28),(R (R Z5491 u56 56) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2255,(R Z6510 u88 88),Z2255,Z2255⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z782 u32 32),(R Z5022 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5789 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u69 69),Z3833,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z952 84),(R Z5283 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨Z2771,Z7266,Z2771,Z2771⟩⟩,⟨⟨Z458,Z4735,Z458,Z458⟩,⟨(R u7 Z1149 7),(R Z5395 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z6260,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z590,(R Z4869 u107 107),Z590,Z590⟩,⟨(R Z1391 u92 92),Z5549,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6608,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z5194,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1743,Z1743⟩,⟨Z2617,Z6929,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z322 71),Z3876,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1038,(R (R Z5304 u56 56) u120 120),Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),Z6036,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,(R Z7395 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z484,(R Z4775 u107 107),Z484,Z484⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R Z6360 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3197 126)⟩,⟨⟨Z624,(R (R Z4895 u56 56) u120 120),Z624,Z624⟩,⟨Z1464,(R (R Z5581 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u63 Z2413 63),(R Z6668 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z873,Z5215,Z873,Z873⟩,⟨(R Z1789 u36 36),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,Z7035,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),(R Z4222 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1073 u69 69),Z5330,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1984 7),Z6104,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7624,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z518,Z4795,Z518,Z518⟩,⟨(R u28 Z1290 28),(R (R Z5470 u56 56) u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,Z6448,Z2196,Z2196⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z675 u46 46),Z4937,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1518 62),Z5736,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6713,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z716 7),Z4973,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z5770,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨(R u57 Z2524 57),Z6858,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z271,Z3799,Z271,Z271⟩,⟨Z910,(R Z5269 u109 109),Z910,Z910⟩,⟨(R (R u100 Z1868 100) u116 116),Z5902,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7171,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4638 u56 56) u109 109) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),Z5380,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨Z3018,Z7812,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z562 28),Z4855,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨Z2280,(R Z6520 u88 88),Z2280,Z2280⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z797,(R Z5031 u109 109),Z797,Z797⟩,⟨Z1706,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1706,Z1706⟩,⟨(R Z2581 u54 54),Z6894,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),(R Z5288 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1909,Z6004,Z1909,Z1909⟩,⟨(R u126 Z2815 126),Z7287,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z469,(R Z4742 u107 107),Z469,Z469⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4873 u56 56) u107 107) u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1404 28),(R Z5554 u107 107),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2321 u61 61),(R Z6622 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z830 1),(R Z5200 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1750 100),(R Z5819 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2622,(R Z6969 u116 116),Z2622,Z2622⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3880,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1049,(R (R Z5310 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1954,Z6052,Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7484 u116 116),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z488,Z4779,Z488,Z488⟩,⟨(R u57 Z1254 57),Z5429,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,(R Z6394 u116 116),Z2166,Z2166⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z4901 u56 56) u120 120),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1472 u61 61),Z5713,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R Z6682 u116 116),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3739,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z886 u20 20),Z5220,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u100 Z1794 100),Z5841,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2660 u116 116),(R Z7051 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4301 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,Z5334,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7639 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4803,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u28 Z1300 28),(R Z5476 u107 107),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2210,Z6468,Z2210,Z2210⟩,Z3318⟩,⟨⟨Z679,(R Z4943 u107 107),Z679,Z679⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨Z2493,Z6731,Z2493,Z2493⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z723 7),(R (R Z5009 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),(R Z6879 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3805,Z289,Z289⟩,⟨(R Z940 u20 20),(R (R Z5274 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1876,Z5930,Z1876,Z1876⟩,⟨Z2757,Z7185,Z2757,Z2757⟩⟩,⟨⟨Z436,(R (R Z4683 u56 56) u120 120),Z436,Z436⟩,⟨(R u7 Z1135 7),(R Z5385 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6224,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3022 57),Z7837,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z573,(R Z4860 u109 109),Z573,Z573⟩,⟨Z1381,(R (R Z5503 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2284,(R Z6532 u88 88),Z2284,Z2284⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z801 96),(R (R Z5039 u56 56) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1729,(R Z5798 u107 107),Z1729,Z1729⟩,⟨Z2605,Z6898,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z310 7),Z3861,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5294,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6016,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2825,Z7304,Z2825,Z2825⟩⟩,⟨⟨Z476,Z4747,Z476,Z476⟩,⟨(R (R Z1203 u20 20) u32 32),Z5406,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2097 57),Z6292,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z603,(R Z4879 u109 109),Z603,Z603⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5562 u109 109),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u126 Z2391 126),Z6640,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z5204,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),(R Z5824 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2631,(R Z6988 u88 88),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z337 7),Z3885,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,(R Z5318 u107 107),Z1056,Z1056⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z7518 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z492,Z4784,Z492,Z492⟩,⟨(R u121 Z1270 121),Z5460,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨(R Z1495 u94 94),(R Z5720 u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,(R Z6694 u116 116),Z2454,Z2454⟩,Z3486⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3760,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z894 84),Z5228,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1846 100),Z5848,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2664 u116 116),(R Z7116 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4357 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z5363,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6144,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7683 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨Z1322,(R Z5481 u109 109),Z1322,Z1322⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨(R u63 Z1571 63),(R Z5755 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2502,Z6747,Z2502,Z2502⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z702 u94 94),(R Z4957 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 Z1584 96),(R Z5761 u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2507,(R Z6762 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),Z5258,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1855 100),(R (R Z5860 u56 56) u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7144,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z404 1),Z4569,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1102 u54 54),Z5371,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2016 71),(R Z6164 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7730 u88 88) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4820,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨Z2249,(R Z6504 u88 88),Z2249,Z2249⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,Z5016,Z771,Z771⟩,⟨(R u65 Z1694 65),(R (R Z5783 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6886,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3824,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z947 84),(R Z5280 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨Z2767,Z7235,Z2767,Z2767⟩⟩,⟨⟨Z452,(R (R Z4721 u56 56) u120 120),Z452,Z452⟩,⟨(R u7 Z1145 7),(R Z5391 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z6244,Z2058,Z2058⟩,(R u57 Z3034 57)⟩,⟨⟨Z581,(R (R Z4865 u56 56) u120 120),Z581,Z581⟩,⟨(R Z1388 u92 92),(R Z5542 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2308,Z6592,Z2308,Z2308⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z5052,Z811,Z811⟩,⟨(R u100 Z1739 100),(R Z5807 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2612 u116 116),Z6912,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3873,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,(R (R Z5300 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1931,Z6029,Z1931,Z1931⟩,⟨(R u63 Z2843 63),Z7392,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z481,Z4770,Z481,Z481⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5413,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6348,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R u62 Z3190 62)⟩,⟨⟨Z620,(R (R Z4886 u56 56) u120 120),Z620,Z620⟩,⟨Z1458,Z5575,Z1458,Z1458⟩,⟨Z2402,Z6656,Z2402,Z2402⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z5212,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5830 u109 109),Z1765,Z1765⟩,⟨Z2651,Z7031,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1070 u69 69),(R (R Z5324 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z7601,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z514,Z4792,Z514,Z514⟩,⟨(R u121 Z1279 121),Z5466,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6436,Z2187,Z2187⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z658,Z4933,Z658,Z658⟩,⟨(R u62 Z1507 62),(R Z5730 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6708,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z710 7),(R (R Z4963 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨(R u57 Z2516 57),(R Z6791 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z268,Z3787,Z268,Z268⟩,⟨(R u84 Z906 84),(R (R Z5265 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5878,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2735,Z7167,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R Z4603 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5376,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2022 71),Z6184,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7793,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4849,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1347 28),Z5492,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2258,(R Z6512 u88 88),Z2258,Z2258⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z783 u32 32),(R Z5024 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1701 65),(R (R Z5790 u107 107) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2563,(R Z6890 u88 88),Z2563,Z2563⟩⟩,⟨⟨(R Z298 u69 69),Z3835,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z958,(R Z5285 u109 109),Z958,Z958⟩,⟨Z1898,(R Z5986 u88 88),Z1898,Z1898⟩,⟨(R u126 Z2803 126),Z7267,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨(R u71 Z1167 71),Z5397,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6264,Z2071,Z2071⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R Z593 u92 92),(R Z4870 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5551 u107 107) u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6612,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),Z5197,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R Z5812 u107 107),Z1744,Z1744⟩,⟨Z2618,Z6955,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z6040,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7475,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z485,(R Z4776 u109 109),Z485,Z485⟩,⟨(R u57 Z1245 57),Z5426,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),Z6368,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3198 126)⟩,⟨⟨Z625,Z4896,Z625,Z625⟩,⟨(R Z1469 u61 61),Z5582,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2415 63),Z6672,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3735,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨(R Z1790 u36 36),Z5838,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z7038,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z4255,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1074 u69 69),(R Z5331 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1986 7),Z6108,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7627,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,(R (R Z4796 u56 56) u120 120),Z519,Z519⟩,⟨(R u28 Z1291 28),Z5471,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,(R Z6452 u88 88),Z2198,Z2198⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R Z676 u46 46),Z4938,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1519 62),(R (R Z5740 u56 56) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2485,Z6723,Z2485,Z2485⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),Z4975,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5771 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2525 57),Z6869,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨Z915,Z5270,Z915,Z915⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5910 u88 88),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7172 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5382 u107 107) u109 109),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2032,Z6208,Z2032,Z2032⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7816,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4856 u56 56) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1359,Z5499,Z1359,Z1359⟩,⟨Z2281,(R Z6524 u88 88),Z2281,Z2281⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z798 96),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1712,(R (R Z5794 u107 107) u109 109),Z1712,Z1712⟩,⟨(R Z2582 u54 54),Z6895,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R Z5289 u56 56) u109 109) u120 120),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6008,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2816 126),(R Z7288 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z470,(R Z4743 u109 109),Z470,Z470⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6280,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z598 u92 92),(R Z4874 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1410 28),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2386 126),Z6628,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z833,Z5201,Z833,Z833⟩,⟨(R u100 Z1751 100),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2623,Z6978,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1051,Z5313,Z1051,Z1051⟩,⟨Z1955,Z6056,Z1955,Z1955⟩,⟨(R Z2877 u127 127),(R Z7486 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z489,Z4780,Z489,Z489⟩,⟨Z1256,Z5454,Z1256,Z1256⟩,⟨Z2167,Z6400,Z2167,Z2167⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4921,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1484,(R (R Z5714 u56 56) u120 120),Z1484,Z1484⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6688,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3756,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z887 u20 20),Z5225,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1797 100),(R (R Z5844 u56 56) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2661 u116 116),(R Z7093 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4302 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1078,Z5335,Z1078,Z1078⟩,⟨(R u7 Z1993 7),Z6124,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z7641 u88 88) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4804 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u28 Z1302 28),(R Z5477 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,Z3319⟩,⟨⟨Z680,(R Z4944 u109 109),Z680,Z680⟩,⟨(R u63 Z1566 63),(R (R Z5750 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2495,Z6733,Z2495,Z2495⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5777,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6881 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨(R Z941 u20 20),Z5275,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1877,Z5942,Z1877,Z1877⟩,⟨Z2758,Z7199,Z2758,Z2758⟩⟩,⟨⟨Z440,(R (R Z4699 u56 56) u120 120),Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5386 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R Z6228 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7849 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z574,Z4861,Z574,Z574⟩,⟨Z1384,Z5504,Z1384,Z1384⟩,⟨(R u100 Z2285 100),Z6572,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z802,(R (R Z5044 u56 56) u120 120),Z802,Z802⟩,⟨Z1730,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1730,Z1730⟩,⟨(R Z2607 u116 116),(R Z6899 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3862,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R Z5295 u56 56) u120 120),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R (R Z1923 u69 69) u109 109),Z6020,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u63 Z2836 63),Z7329,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z477,(R (R Z4748 u56 56) u120 120),Z477,Z477⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5408,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u57 Z2099 57),Z6304,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z609,(R (R (R Z4880 u56 56) u109 109) u120 120),Z609,Z609⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6644,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z5205 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1755,Z1755⟩,⟨Z2632,(R (R Z6990 u88 88) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z4009,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,Z5320,Z1058,Z1058⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R (R Z7520 u88 88) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4785,Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R Z5461 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z6420,Z2180,Z2180⟩,(R u63 Z3229 63)⟩,⟨⟨Z653,(R Z4928 u107 107),Z653,Z653⟩,⟨(R Z1496 u94 94),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,(R Z6696 u116 116),Z2459,Z2459⟩,Z3488⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3762,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z895,Z5229,Z895,Z895⟩,⟨(R u100 Z1848 100),(R (R Z5850 u56 56) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,(R Z7124 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4359 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1087,(R Z5364 u107 107),Z1087,Z1087⟩,⟨(R u71 Z2007 71),Z6148,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7684,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4810 u56 56) u120 120),Z547,Z547⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5482 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2243,(R Z6486 u116 116),Z2243,Z2243⟩,Z3323⟩,⟨⟨Z691,(R (R Z4949 u56 56) u120 120),Z691,Z691⟩,⟨(R u63 Z1572 63),(R Z5756 u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2503,Z6749,Z2503,Z2503⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5762 u109 109),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),(R Z5259 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1857 100),(R (R Z5863 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2719,Z7158,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4577 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1108,(R Z5373 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6168,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7731 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,Z4822,Z553,Z553⟩,⟨(R u28 Z1342 28),Z5489,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2252,(R Z6506 u88 88),Z2252,Z2252⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z773,(R (R Z5018 u56 56) u120 120),Z773,Z773⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6887,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3825,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z948 84),(R Z5281 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,Z5972,Z1894,Z1894⟩,⟨Z2769,Z7261,Z2769,Z2769⟩⟩,⟨⟨Z453,(R (R Z4723 u56 56) u120 120),Z453,Z453⟩,⟨(R u7 Z1146 7),(R Z5393 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),Z6248,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z583,Z4866,Z583,Z583⟩,⟨(R Z1389 u92 92),Z5544,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R Z6596 u116 116),Z2310,Z2310⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R (R Z5054 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6914,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z5301,Z1032,Z1032⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z7393 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z482,Z4773,Z482,Z482⟩,⟨Z1235,(R (R Z5415 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2145,Z6352,Z2145,Z2145⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z621,Z4887,Z621,Z621⟩,⟨Z1459,Z5577,Z1459,Z1459⟩,⟨(R u63 Z2404 63),Z6664,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,(R Z5213 u107 107),Z859,Z859⟩,⟨(R Z1787 u36 36),(R (R (R Z5832 u56 56) u109 109) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z7032 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4039 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1071,Z5325,Z1071,Z1071⟩,⟨Z1977,(R Z6094 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7602,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z515,Z4793,Z515,Z515⟩,⟨(R u121 Z1280 121),Z5467,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z663,(R (R Z4934 u56 56) u120 120),Z663,Z663⟩,⟨(R u62 Z1509 62),Z5733,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6710 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z713 7),Z4964,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5766 u109 109),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u57 Z2518 57),Z6815,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3793,Z269,Z269⟩,⟨Z907,Z5266,Z907,Z907⟩,⟨(R u100 Z1866 100),Z5890,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2738,(R Z7168 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z422 65),(R Z4623 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5378,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2023 71),Z6188,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4851 u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1349 28),Z5495,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,(R Z6514 u88 88),Z2261,Z2261⟩,Z3352⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,(R Z5025 u107 107),Z795,Z795⟩,⟨(R u65 Z1703 65),(R (R Z5791 u107 107) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2564,Z6892,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z302 7),Z3837,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z961,(R Z5286 u109 109),Z961,Z961⟩,⟨Z1900,(R Z5988 u88 88),Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z7278,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z461,Z4737,Z461,Z461⟩,⟨(R u71 Z1169 71),Z5399,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2074 100),Z6268,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3071⟩,⟨⟨(R Z595 u92 92),(R Z4871 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1397 28),(R Z5552 u107 107),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6616,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),Z5198,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1746,Z1746⟩,⟨Z2619,(R Z6957 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R (R Z5307 u56 56) u120 120),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z6044,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7476,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z486,Z4777,Z486,Z486⟩,⟨(R u57 Z1248 57),Z5427,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),Z6380,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3200 126)⟩,⟨⟨Z631,(R (R Z4898 u56 56) u120 120),Z631,Z631⟩,⟨(R Z1470 u61 61),(R (R Z5584 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2417 63),Z6676,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3458⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3737,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z884,Z5218,Z884,Z884⟩,⟨Z1791,Z5839,Z1791,Z1791⟩,⟨Z2658,Z7049,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),(R Z4277 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1075 u69 69),(R Z5332 u109 109),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1987 7),Z6112,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7628 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z522,Z4797,Z522,Z522⟩,⟨Z1293,(R (R Z5473 u107 107) u109 109),Z1293,Z1293⟩,⟨Z2200,Z6460,Z2200,Z2200⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R Z677 u46 46),Z4941,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1520 62),Z5743,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z720 7),(R (R Z4976 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6875,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z3801,Z287,Z287⟩,⟨Z917,Z5271,Z917,Z917⟩,⟨(R (R u100 Z1870 100) u116 116),Z5918,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2749,Z7176,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z430 65),Z4667,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R Z5383 u107 107),Z1129,Z1129⟩,⟨Z2045,Z6212,Z2045,Z2045⟩,⟨(R u57 Z3020 57),Z7827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4857,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1378,(R (R Z5500 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u100 Z2282 100),(R (R Z6526 u88 88) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z799,Z5036,Z799,Z799⟩,⟨Z1717,(R Z5796 u107 107),Z1717,Z1717⟩,⟨(R Z2585 u54 54),Z6896,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R Z5290 u109 109),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1920 u69 69),Z6010,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2818 126),(R Z7290 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨(R u71 Z1175 71),Z5404,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6284,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3092 u64 64)⟩,⟨⟨Z599,(R Z4876 u109 109),Z599,Z599⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5557 u107 107),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u126 Z2388 126),Z6632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),(R Z5821 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2629,(R Z6980 u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z335 7),Z3882,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,Z5316,Z1053,Z1053⟩,⟨Z1957,(R Z6058 u88 88),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7508,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z490,(R (R Z4781 u56 56) u120 120),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5455 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4922,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1485,Z5715,Z1485,Z1485⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6689,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3473⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3758,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z891 84),(R Z5226 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),Z5845,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),Z7094,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4303 u56 56) u120 120),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1079,(R (R Z5337 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6128 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z7664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4805 u109 109),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1305,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1305,Z1305⟩,⟨Z2213,Z6476,Z2213,Z2213⟩,Z3320⟩,⟨⟨Z682,Z4945,Z682,Z682⟩,⟨(R u63 Z1568 63),(R (R Z5753 u107 107) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2500,Z6744,Z2500,Z2500⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R Z5012 u107 107),Z758,Z758⟩,⟨(R u1 Z1674 1),Z5779,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),Z6882,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,⟨(R Z942 u20 20),(R (R Z5277 u107 107) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z5950,Z1879,Z1879⟩,⟨Z2761,(R Z7200 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z446,(R (R Z4709 u56 56) u120 120),Z446,Z446⟩,⟨(R u7 Z1139 7),(R (R (R Z5387 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6232,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7850,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z576,Z4862,Z576,Z576⟩,⟨Z1385,(R (R Z5506 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u100 Z2286 100),Z6576,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z803 96),Z5045,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1732,(R Z5800 u107 107),Z1732,Z1732⟩,⟨(R Z2608 u116 116),Z6900,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z5296,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨Z1924,(R Z6022 u116 116),Z1924,Z1924⟩,⟨(R u63 Z2839 63),Z7340,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z478,Z4749,Z478,Z478⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5409 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2102 57),(R Z6308 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z612,(R Z4881 u109 109),Z612,Z612⟩,⟨Z1447,Z5567,Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6646 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5826 u109 109),Z1756,Z1756⟩,⟨Z2633,(R Z7014 u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z339 7),Z4011,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,Z5321,Z1060,Z1060⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R Z7562 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4789,Z499,Z499⟩,⟨(R u121 Z1274 121),Z5462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,(R u63 Z3230 63)⟩,⟨⟨Z654,(R Z4929 u109 109),Z654,Z654⟩,⟨(R Z1497 u94 94),(R Z5723 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,Z6700,Z2461,Z2461⟩,Z3489⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3763,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z897,Z5231,Z897,Z897⟩,⟨(R u100 Z1849 100),(R (R Z5854 u56 56) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2668,(R (R Z7126 u88 88) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z395 1),(R Z4390 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1088,Z5367,Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6152,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7686,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5484 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2245,(R Z6488 u116 116),Z2245,Z2245⟩,Z3324⟩,⟨⟨Z693,Z4950,Z693,Z693⟩,⟨(R Z1574 u32 32),(R Z5757 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2504,Z6752,Z2504,Z2504⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z704 u94 94),Z4960,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 Z1642 96),(R Z5763 u109 109),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2512 57),Z6776,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨(R u84 Z904 84),(R Z5260 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1859 100),(R (R Z5866 u56 56) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2731,Z7160,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4579 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1109,(R Z5374 u109 109),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7791,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4823 u56 56) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1344 28),Z5490,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2254,(R Z6508 u88 88),Z2254,Z2254⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z779 u32 32),Z5019,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z6888,Z2556,Z2556⟩⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z950 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨Z2770,Z7262,Z2770,Z2770⟩⟩,⟨⟨Z456,Z4734,Z456,Z456⟩,⟨(R u7 Z1148 7),(R (R (R Z5394 u56 56) u109 109) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),(R Z6252 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z3048 121)⟩,⟨⟨Z585,(R (R Z4868 u107 107) u109 109),Z585,Z585⟩,⟨(R Z1390 u92 92),(R (R Z5548 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z6600,Z2313,Z2313⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z5193,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),(R Z5809 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2614,Z6926,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1034,Z5303,Z1034,Z1034⟩,⟨(R (R Z1945 u46 46) u54 54),Z6032,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2863,Z7394,Z2863,Z2863⟩⟩,⟨⟨Z483,Z4774,Z483,Z483⟩,⟨(R u57 Z1239 57),Z5421,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6356,Z2151,Z2151⟩,(R u126 Z3195 126)⟩,⟨⟨Z623,(R (R Z4891 u56 56) u120 120),Z623,Z623⟩,⟨Z1461,(R (R Z5578 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u63 Z2407 63),(R Z6666 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R Z5214 u109 109),Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z5833 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,(R Z7034 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),(R Z4221 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1072 u69 69),Z5329,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1981 7),Z6100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7620,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z517,Z4794,Z517,Z517⟩,⟨Z1288,Z5469,Z1288,Z1288⟩,⟨Z2194,(R Z6444 u116 116),Z2194,Z2194⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z664,Z4935,Z664,Z664⟩,⟨(R u62 Z1510 62),(R (R Z5735 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6712 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z714 7),Z4972,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5769,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u57 Z2522 57),Z6857,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z270,Z3795,Z270,Z270⟩,⟨Z909,(R Z5268 u107 107),Z909,Z909⟩,⟨(R (R u100 Z1867 100) u116 116),Z5898,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7170 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5379 u56 56) u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2024,(R Z6192 u88 88),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7809,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4854,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1352,(R (R Z5496 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u100 Z2279 100),(R Z6516 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u96 Z796 96),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1704 65),(R (R Z5792 u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6893,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z303 7),Z3840,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z969,(R Z5287 u109 109),Z969,Z969⟩,⟨Z1903,Z5996,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z7284,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z467,Z4741,Z467,Z467⟩,⟨(R u71 Z1171 71),(R (R Z5400 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z6272,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z596 u92 92),(R Z4872 u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1398 28),(R Z5553 u107 107),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6620,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3692,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z828 1),(R Z5199 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1749 100),(R Z5818 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2620,Z6968,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),Z3879,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1047,Z5308,Z1047,Z1047⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R (R Z2875 u120 120) u127 127),Z7483,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z487,Z4778,Z487,Z487⟩,⟨(R u57 Z1250 57),(R (R Z5428 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2162 u46 46),Z6392,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4899,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1471 u61 61),(R Z5708 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z6680,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3738,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z885 u20 20),(R (R Z5219 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1792 100),(R (R Z5840 u56 56) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2659,Z7050,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),(R Z4279 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1076,Z5333,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6116,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7631,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4802,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1299 28),(R Z5475 u107 107),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2207,Z6464,Z2207,Z2207⟩,Z3317⟩,⟨⟨(R Z678 u46 46),Z4942,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1521 u32 32),(R (R Z5744 u56 56) u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2489,Z6726,Z2489,Z2489⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z722 7),Z4977,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5775,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6878,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨(R Z938 u20 20),Z5273,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5926,Z1871,Z1871⟩,⟨Z2755,Z7179,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4681 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5384 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),Z6216,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3021 57),Z7834,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4859 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨(R u100 Z2283 100),(R (R Z6528 u88 88) u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z800 96),Z5038,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1718,(R Z5797 u107 107),Z1718,Z1718⟩,⟨(R Z2586 u54 54),Z6897,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z308 7),Z3860,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5292,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6012,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R Z2821 u120 120),Z7291,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z473,Z4745,Z473,Z473⟩,⟨(R Z1177 u88 88),(R (R Z5405 u56 56) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2095 57),(R Z6288 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3118 u116 116)⟩,⟨⟨Z602,(R Z4877 u109 109),Z602,Z602⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5559 u109 109),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u126 Z2390 126),Z6636,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),(R Z5823 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2630,(R Z6987 u88 88),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z336 7),Z3883,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,Z5317,Z1054,Z1054⟩,⟨Z1963,(R Z6060 u88 88),Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z7510 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z491,Z4782,Z491,Z491⟩,⟨(R u121 Z1268 121),Z5457,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,(R Z6408 u88 88),Z2175,Z2175⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4923,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1487,(R Z5718 u107 107),Z1487,Z1487⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),Z6692,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3759,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z892 84),(R Z5227 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1845 100),(R (R Z5847 u56 56) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2663 u116 116),(R Z7105 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,Z4343,Z387,Z387⟩,⟨Z1081,Z5338,Z1081,Z1081⟩,⟨(R u7 Z1996 7),Z6136,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z7682,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4807,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1313,(R Z5479 u107 107),Z1313,Z1313⟩,⟨Z2214,Z6480,Z2214,Z2214⟩,Z3321⟩,⟨⟨Z683,Z4946,Z683,Z683⟩,⟨(R u63 Z1569 63),(R Z5754 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2501,(R Z6746 u116 116),Z2501,Z2501⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z762,(R Z5013 u109 109),Z762,Z762⟩,⟨(R u65 Z1689 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,⟨Z943,(R Z5278 u107 107),Z943,Z943⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨Z2764,Z7223,Z2764,Z2764⟩⟩,⟨⟨Z447,(R (R Z4711 u56 56) u120 120),Z447,Z447⟩,⟨(R u7 Z1141 7),(R Z5388 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6236,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7851 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z577,Z4863,Z577,Z577⟩,⟨Z1386,(R (R Z5539 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u100 Z2288 100),Z6580,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z804 96),(R (R Z5048 u56 56) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1734 u36 36),(R Z5803 u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2610 u116 116),Z6909,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1925,(R Z6024 u116 116),Z1925,Z1925⟩,⟨(R u63 Z2840 63),Z7367,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z479,Z4768,Z479,Z479⟩,⟨(R (R Z1206 u32 32) u56 56),Z5410,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2117 121),Z6316,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z615,Z4883,Z615,Z615⟩,⟨Z1452,(R (R Z5569 u56 56) u120 120),Z1452,Z1452⟩,⟨(R Z2396 u109 109),(R Z6648 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),Z5208,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z5828 u109 109),Z1758,Z1758⟩,⟨Z2635,(R Z7025 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z340 7),(R Z4019 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,Z5322,Z1064,Z1064⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),Z7565,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z500,(R Z4790 u107 107),Z500,Z500⟩,⟨(R u121 Z1276 121),(R Z5464 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,(R u63 Z3231 63)⟩,⟨⟨Z655,Z4930,Z655,Z655⟩,⟨(R Z1498 u94 94),(R Z5728 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,(R Z6704 u116 116),Z2463,Z2463⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,(R (R Z5232 u56 56) u120 120),Z899,Z899⟩,⟨(R u100 Z1851 100),(R (R Z5857 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z7127 u88 88),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1098 u54 54),Z5369,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2012 71),Z6160,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),(R Z7727 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4816,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1339 u94 94),(R (R (R Z5485 u56 56) u109 109) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2246,Z6492,Z2246,Z2246⟩,Z3325⟩,⟨⟨(R Z699 u94 94),Z4952,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1580 96),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2505,Z6760,Z2505,Z2505⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39101 ok39101)
