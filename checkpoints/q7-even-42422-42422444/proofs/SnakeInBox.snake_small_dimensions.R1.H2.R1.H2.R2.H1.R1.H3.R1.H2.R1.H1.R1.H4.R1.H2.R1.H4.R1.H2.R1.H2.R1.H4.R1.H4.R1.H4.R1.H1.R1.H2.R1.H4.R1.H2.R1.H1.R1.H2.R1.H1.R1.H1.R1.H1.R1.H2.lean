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
private def s32180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 1053942375477100598) (lf 15100813469) (lf 15100813469)) (node (lf 15503777987) (lf 134706147213416) (lf 15503777987) (lf 15503777987)) (lf 1630361895557480490)) (node (node (lf 614411) (lf 810731501850624024) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1117019159478976602) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 1071941381092343834) (lf 14027448523) (lf 14027448523)) (lf 2007221)) (node (node (lf 14161191059) (lf 8264979100320919928860) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 134699570495500) (lf 12282388643) (lf 12282388643)) (lf 999917878626533526) (lf 3260685)) (node (node (lf 88520954929301) (lf 125355869110316) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 1130514568285077542) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 9150639002936354357302) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (lf 15906676909)) (node (node (lf 918828892453732493) (lf 102264782405656) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396644407632502292496) (lf 130849266532400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121032793)) (node (node (lf 117108257235091) (lf 9150611967044938924060) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566636692) (lf 1130488178931875862) (lf 134152566636692) (lf 134152566636692)) (lf 15101272277) (lf 3326231)) (node (node (lf 85232590957989897477251082) (lf 8264979113515059462196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1130534359763107882) (lf 1597507) (lf 1597507)) (lf 13134604255219359170628) (lf 3178833))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 128655343566906) (lf 12148121765) (lf 12148121765)) (node (lf 128656686547147) (lf 882782499758440460) (lf 128656686547147) (lf 128656686547147)) (lf 1076488969238724782)) (node (node (lf 1695889) (lf 1116976278525394968) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1130488177992351752) (lf 1433647) (lf 1433647)) (lf 14295916691) (lf 1941725)) (node (node (lf 7822230220957885309074) (lf 7527091331768779194412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 1130494776270176282) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101305037) (lf 3162407)) (node (node (lf 10478020867438799912972) (lf 1026919677798596660) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55530505150531) (lf 1130514569895690302) (lf 55530505150531) (lf 55530505150531)) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 1237127) (lf 9150287705672744402968) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 8634103163766457532500) (lf 12282355879) (lf 12282355879)) (node (lf 8117504253868195217548) (lf 8781623037976501747732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023603)) (node (node (lf 9731940489) (lf 774704903854850076) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 666609718516678668) (lf 16040583343) (lf 16040583343)) (lf 9003002017000365523092) (lf 3227907)) (node (node (lf 13745439023113) (lf 8633995055385167888428) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455804051498) (lf 1130514567882424352) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1585320401457315920) (lf 3260721)) (node (node (lf 6375596059) (lf 9150639001836842729524) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 134703462809670) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846534) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 1008894837687255184) (lf 8486511180285328752694) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14564335815) (lf 8781316786604770230280) (lf 14564335815) (lf 14564335815)) (lf 131407411962027)) (node (node (lf 81000833945388945089052676) (lf 8633886957998994522136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 8486529217773582450784) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 972867686445547556) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1130493676355878932) (lf 1482805) (lf 1482805)) (lf 1108007568218308758) (lf 3211535)) (node (node (lf 7969714099905612644488) (lf 9150638997438796218412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309039) (lf 137999850209318) (lf 4228309039) (lf 4228309039)) (lf 15772459235) (lf 3211591))) (node (node (node (lf 1597587) (lf 810731504870522904) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 9150539925943575281722) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 7969660049559096819724) (lf 58829979607107) (lf 58829979607107)) (lf 7449960551)) (node (node (lf 253969) (lf 8633995044390051610648) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 137998105485324) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 8781623064364780814404) (lf 123709085573325) (lf 123709085573325)) (lf 140754200461528)) (node (node (lf 86321931657349) (lf 136349911810076) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 1130496975025029142) (lf 3691307031) (lf 3691307031)) (lf 16711950553) (lf 3375389)) (node (node (lf 102265051635858) (lf 7822338320538517733428) (lf 102265051635858) (lf 102265051635858)) (node (lf 5033746499) (lf 138001997414448) (lf 5033746499) (lf 5033746499)) (lf 13134604255219358924836) (lf 3293521))) (node (node (node (lf 13221568645) (lf 15301640203) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 9150539935839179931724) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 675621314945531924) (lf 44535388921925) (lf 44535388921925)) (lf 811091)) (node (node (lf 113261375783046) (lf 8486529178191163850776) (lf 113261375783046) (lf 113261375783046)) (node (lf 7449485359) (lf 134699301601288) (lf 7449485359) (lf 7449485359)) (lf 48933972369477) (lf 7449862207)) (node (node (lf 1237015) (lf 8412535047308448284716) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1130511268944838682) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738461) (lf 3309863)) (node (node (lf 88521223348365) (lf 1116991671688183860) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 138001460822078) (lf 13758931139) (lf 13758931139)) (lf 65428391780423) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 7527046284777389129752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9150621005030519259220) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 720658410730946582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859795)) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (node (lf 167129056133136) (lf 1130488178260787212) (lf 167129056133136) (lf 167129056133136)) (lf 16577716441) (lf 3318163)) (node (node (lf 48930482233367) (lf 8634031084182186917932) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 137999715532836) (lf 105015911276715) (lf 105015911276715)) (lf 123710025179345) (lf 3424565)) (node (node (lf 1318945) (lf 8633913996089433210934) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130522267282505802) (lf 1630279) (lf 1630279)) (lf 1108016365720617126) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8486529194683838267446) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 5534689831825006821388) (lf 14564237449) (lf 14564237449)) (lf 9224444023324234498218)) (node (node (lf 112711552868493) (lf 7822239225953552613400) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 8781559997477323096102) (lf 16040714439) (lf 16040714439)) (lf 2040055)) (node (node (lf 46732801122323) (lf 8412670146501176623132) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074917) (lf 1130507970007253012) (lf 4094074917) (lf 4094074917)) (lf 66526426865689) (lf 3326223)) (node (node (lf 1269787) (lf 819754094268170292) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1130511270018580522) (lf 12819292335) (lf 12819292335)) (lf 15504007363) (lf 3342663))) (node (node (node (lf 872488965) (lf 1026904284635267083) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 123157785346106) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 7231799293808627335180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449927727)) (node (node (lf 647179) (lf 8265096191712208519192) (lf 647179) (lf 647179)) (node (lf 11068316686594672508964) (lf 16845283376) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 123709085556881) (lf 8781623067663315697738) (lf 123709085556881) (lf 123709085556881)) (lf 2105595)) (node (node (lf 117108257235077) (lf 810742496966901804) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 1130514567211335702) (lf 105015642841255) (lf 105015642841255)) (lf 52232909840411) (lf 3178785)) (node (node (lf 12483518610) (lf 954862083089530932) (lf 12483518610) (lf 12483518610)) (node (lf 15235326147) (lf 138002668585008) (lf 15235326147) (lf 15235326147)) (lf 1099008066820260004) (lf 3424597))) (node (node (node (lf 11074183301) (lf 6641530511643681980440) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 126457528238156) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 8781388850795878055956) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023669)) (node (node (lf 3288473613) (lf 9150620972045170425880) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1130514566271811592) (lf 4228243495) (lf 4228243495)) (lf 12544308436063486623812) (lf 210014103650366)) (node (node (lf 10256632915856673923078) (lf 9150404810258172526636) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120606745) (lf 1130522264061280282) (lf 8120606745) (lf 8120606745)) (lf 6376087583) (lf 3244331)) (node (node (lf 990878240020267148) (lf 123157382692916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 1130517868833275972) (lf 125907840311491) (lf 125907840311491)) (lf 108203214755541699262988326) (lf 3424613))) (node (node (node (lf 1188963496839159814) (lf 8412490000317058220056) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11141415048) (lf 1035951066443415642) (lf 11141415048) (lf 11141415048)) (node (lf 6376005711) (lf 7674728322658879438870) (lf 6376005711) (lf 6376005711)) (lf 2007157)) (node (node (lf 1543675923) (lf 7822230220953321111580) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1130496974353940492) (lf 3959857203) (lf 3959857203)) (lf 14967005383) (lf 3211529)) (node (node (lf 2214797333) (lf 1053936877918961708) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998013082) (lf 1130525563267301412) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123709890896033) (lf 3277113)) (node (node (lf 53328528777233) (lf 112162400469046) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468229558850871302) (lf 1130534361910591562) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 197920146923622) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8634112154473037873206) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 6124985642184786214924) (lf 114362498449544) (lf 114362498449544)) (lf 15906726117)) (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810658) (lf 136354475212896) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412365) (lf 8781623050071129653290) (lf 53331750412365) (lf 53331750412365)) (lf 2023607)) (node (node (lf 46732801187861) (lf 1035913683048022044) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1130525562193559572) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 3211543)) (node (node (lf 50031738740763) (lf 100067638165556) (lf 50031738740763) (lf 50031738740763)) (node (lf 2097342) (lf 1130522265135022122) (lf 2097342) (lf 2097342)) (lf 8634112179769926238370) (lf 3293515))) (node (node (node (lf 1409392645) (lf 12080021511) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 9150611983537613340730) (lf 12148056227) (lf 12148056227)) (node (lf 129206509461699) (lf 7969714092754625363980) (lf 129206509461699) (lf 129206509461699)) (lf 131407344877774)) (node (node (lf 647215) (lf 9150539907251877609496) (lf 647215) (lf 647215)) (node (lf 129753983303844) (lf 138003608412254) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107603027) (lf 1071978764487688286) (lf 6107603027) (lf 6107603027)) (lf 2105581)) (node (node (lf 117110136348821) (lf 8633886968994110799916) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 137998776467478) (lf 135802505322663) (lf 135802505322663)) (lf 1558297154224209946) (lf 3326241)) (node (node (lf 15944730714125) (lf 8634031088580233429044) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 16845176880) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 3391835))) (node (node (node (lf 188423) (lf 702645110793535512) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 1117009263874228308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 1071938082557001748) (lf 112713566560397) (lf 112713566560397)) (lf 2007219)) (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1130525561388253192) (lf 12819226795) (lf 12819226795)) (lf 117112149942421) (lf 3162371)) (node (node (lf 12282159251) (lf 8486340038001930223660) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1130496975696117792) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3522861)) (node (node (lf 4228128799) (lf 9150611980239078457396) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 1130514570432561222) (lf 13758931077) (lf 13758931077)) (lf 135805726941383) (lf 3424615))) (node (node (node (lf 1253513) (lf 9150359763266782461976) (lf 1253513) (lf 1253513)) (node (lf 32438747504683) (lf 15301640282) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 7969714100451206758426) (lf 7449731147) (lf 7449731147)) (lf 958517)) (node (node (lf 5570256915) (lf 98966515908636) (lf 5570256915) (lf 5570256915)) (node (lf 12550840499) (lf 1130512367516958732) (lf 12550840499) (lf 12550840499)) (lf 14966907031) (lf 3326217)) (node (node (lf 2214797321) (lf 8634085127377715462188) (lf 2214797321) (lf 2214797321)) (node (lf 4094124061) (lf 137999849750566) (lf 4094124061) (lf 4094124061)) (lf 9445746397715736690848) (lf 3522875)) (node (node (lf 10625756950164884619280) (lf 8486457137089800208438) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 1130534362313244752) (lf 15503777987) (lf 15503777987)) (lf 61030076604459) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 12214550582) (lf 10805780625) (lf 10805780625)) (node (lf 14027382981) (lf 138004682096744) (lf 14027382981) (lf 14027382981)) (lf 131407546245291)) (node (node (lf 1155085) (lf 8264952076524132401176) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 15704342618) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 882793494874718240) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 10403111059) (lf 8412553052910864777244) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1130534357749841932) (lf 12282388627) (lf 12282388627)) (lf 1108007568621060246) (lf 3293453)) (node (node (lf 88520954929289) (lf 126455380754476) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341815) (lf 1130517866820010022) (lf 4228341815) (lf 4228341815)) (lf 7181492323) (lf 3547567))) (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 7305577262904345001996) (lf 50032947060803) (lf 50032947060803)) (lf 15906480301)) (node (node (lf 918828892453707908) (lf 9150422813661565763608) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 8781623061066245931070) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 13872496543863466164312)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1130491477466808342) (lf 1499191) (lf 1499191)) (lf 123709622493337) (lf 3195163)) (node (node (lf 85232590957988797898440714) (lf 8486340042399976734772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4765294659) (lf 138001460478000) (lf 4765294659) (lf 4765294659)) (lf 13134604255219359170596) (lf 3211601))) (node (node (node (lf 9463472261) (lf 1053944576446644282) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 9150639005135377612858) (lf 11611185285) (lf 11611185285)) (node (lf 128656552321218) (lf 972854492306014220) (lf 128656552321218) (lf 128656552321218)) (lf 974965)) (node (node (lf 1433735) (lf 8412724187497681911832) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1130491476527284232) (lf 3288719403) (lf 3288719403)) (lf 1728707) (lf 1153058959936815324)) (node (node (lf 7822230218758660702340) (lf 7822239236948668891180) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 1130496975293464602) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101304989) (lf 3211559)) (node (node (lf 88521223397525) (lf 1035926877187555380) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 1130517868430622782) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616103) (lf 3375457))) (node (node (node (lf 1368199) (lf 6641602569237720039448) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 125358553464916) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 1071938082557460500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056419)) (node (node (lf 10805715085) (lf 8412490002516081475612) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842879504) (lf 1103463281961631756) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003002018649834291348) (lf 3252619)) (node (node (lf 1677910037) (lf 112161729380396) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455804051482) (lf 1130534359092019232) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1585320401457315872) (lf 3309873)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 138001997692998) (lf 125907840311429) (lf 125907840311429)) (lf 1108016365720846502) (lf 3359083)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 8634085132875273601078) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 675614717875765256) (lf 14027382921) (lf 14027382921)) (lf 131407411765419)) (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 8634103170363527299168) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 8191210143922015158310) (lf 14966972619) (lf 14966972619)) (lf 974951)) (node (node (lf 14161240211) (lf 9150422815860589019164) (lf 14161240211) (lf 14161240211)) (node (lf 4094074931) (lf 1130494775867523092) (lf 4094074931) (lf 4094074931)) (lf 1777753) (lf 3244303)) (node (node (lf 972861642219094152) (lf 136350985551916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11732412989545260630046) (lf 1130534359494672422) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789635) (lf 3227975))) (node (node (node (lf 1597603) (lf 1008889885857349639) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1053944574500356154) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8191020978444014092300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960527)) (node (node (lf 385041) (lf 112160387203096) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 137999045009434) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1071964470836527172) (lf 15101206735) (lf 15101206735)) (lf 2056427)) (node (node (lf 99516339658901) (lf 6715425585324827770924) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307680295) (lf 137998776008726) (lf 34638307680295) (lf 34638307680295)) (lf 15101272217) (lf 3440925)) (node (node (lf 10470252690) (lf 8265060178308352278580) (lf 10470252690) (lf 10470252690)) (node (lf 13356277955) (lf 134703730999344) (lf 13356277955) (lf 13356277955)) (lf 130307497681061) (lf 3342673))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1117004865827717196) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 7969687075554907602964) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 1187857) (lf 8634103130781108699160) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 137997836484616) (lf 3154468903) (lf 3154468903)) (lf 48933972369429) (lf 210014640652382)) (node (node (lf 84022336846697872777953286) (lf 8486322023603420708908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421721) (lf 1130512368456482842) (lf 3691421721) (lf 3691421721)) (lf 1826911) (lf 3326247)) (node (node (lf 720662262378037388) (lf 8412724202890844700724) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295802051) (lf 1130534361105285182) (lf 14295802051) (lf 14295802051)) (lf 65428391780391) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 7822194189957278826520) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11141415048) (lf 128657088397396) (lf 11141415048) (lf 11141415048)) (node (lf 1695823) (lf 8191102048734865047574) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 14027071633) (lf 9150359765465805717532) (lf 14027071633) (lf 14027071633)) (node (lf 167129056116752) (lf 1130491476795719692) (lf 167129056116752) (lf 167129056116752)) (lf 14967054487) (lf 3350935)) (node (node (lf 1677910025) (lf 116559775957036) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 1130507971080994852) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179297) (lf 3473717)) (node (node (lf 53328528793629) (lf 102266795671606) (lf 53328528793629) (lf 53328528793629)) (node (lf 1468216364241534982) (lf 1130525565817438282) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 9076870067985174806694) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 8634103147273783115830) (lf 3422904355) (lf 3422904355)) (node (lf 14564335753) (lf 5682263784414951669772) (lf 14564335753) (lf 14564335753)) (lf 9224444023324234301610)) (node (node (lf 95118293049477) (lf 8264961083723387158552) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 9150621011627589025888) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 93465468076074) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 29139004497941) (lf 8486457122796149047324) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074901) (lf 1130512368053829652) (lf 4094074901) (lf 4094074901)) (lf 66526963769369) (lf 3178773)) (node (node (lf 32437673631771) (lf 8264961099116549947444) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015844192430) (lf 1130512369530224682) (lf 105015844192430) (lf 105015844192430)) (lf 15504007331) (lf 3195211))) (node (node (node (lf 1409359877) (lf 94564040146951) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9150593969139103825978) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 7453160222693544607756) (lf 113813212455107) (lf 113813212455107)) (lf 13503516619794991923246)) (node (node (lf 253959) (lf 8412670144302153367576) (lf 253959) (lf 253959)) (node (lf 11068316684945203691532) (lf 138001460928574) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206673) (lf 1071967769371410506) (lf 15101206673) (lf 15101206673)) (lf 2056429)) (node (node (lf 117110136316053) (lf 8264952087519248678956) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841239) (lf 1130517865746268182) (lf 105015642841239) (lf 105015642841239)) (lf 50033349713947) (lf 3244321)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 138003205521456) (lf 13624729795) (lf 13624729795)) (lf 1099004218327990436) (lf 3473749))) (node (node (node (lf 13221666949) (lf 6715317487938654404632) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 9150621000632472748108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920055308) (lf 747678908983590932) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056437)) (node (node (lf 5435957261) (lf 128653061865496) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1130517864806744072) (lf 7449468967) (lf 7449468967)) (lf 12544308436063486623764) (lf 17249018081)) (node (node (lf 10256632915856606773254) (lf 837764094731173932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 171527438237720) (lf 1130525562596212762) (lf 171527438237720) (lf 171527438237720)) (lf 15101321423) (lf 3260715)) (node (node (lf 990879889489035404) (lf 9150593965840568942644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 1130525565414785092) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 3457381))) (node (node (node (lf 1122437) (lf 8486276976612030644248) (lf 1122437) (lf 1122437)) (node (lf 1360008) (lf 15033172058) (lf 1360008) (lf 1360008)) (node (lf 7449747535) (lf 7674755344256643710998) (lf 7449747535) (lf 7449747535)) (lf 991349)) (node (node (lf 1812111379) (lf 810733700873879580) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 134699570036748) (lf 3959873587) (lf 3959873587)) (lf 14967005335) (lf 3227913)) (node (node (lf 1677893641) (lf 11543461932) (lf 1677893641) (lf 1677893641)) (node (lf 1126002723126591642) (lf 134701181108260) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 141302345375905) (lf 3309881)) (node (node (lf 10625473221738958618640) (lf 9150503894947532996662) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736546106338197510) (lf 1130522267685158992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 197920146923620) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 6272559594774731063308) (lf 118760544960648) (lf 118760544960648)) (lf 15906726093)) (node (node (lf 774704907479523460) (lf 837753099614896152) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 126459138850916) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 53331750395921) (lf 1071950177185366058) (lf 53331750395921) (lf 53331750395921)) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 10469720092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 134700107366420) (lf 134152566751396) (lf 134152566751396)) (lf 1843417) (lf 3227927)) (node (node (lf 50031738707987) (lf 9150404814656219037748) (lf 50031738707987) (lf 50031738707987)) (node (lf 17181425824) (lf 1130525563669954602) (lf 17181425824) (lf 17181425824)) (lf 1876069) (lf 3342667))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 8634112156672061128762) (lf 15369281699) (lf 15369281699)) (node (lf 1053955576194228418) (lf 738667311682322444) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407344877742)) (node (node (lf 81605370723245044590002182) (lf 1026904284635807768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983303820) (lf 1130480481410842632) (lf 129753983303820) (lf 129753983303820)) (lf 6107586579) (lf 2105565)) (node (node (lf 117110136283269) (lf 98967589650476) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 1130534358420930582) (lf 135802505322647) (lf 135802505322647)) (lf 1558295504352788506) (lf 3178789)) (node (node (lf 18143888187405) (lf 116560312827956) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 138004682096688) (lf 15235375299) (lf 15235375299)) (lf 61029942616163) (lf 3440987))) (node (node (node (lf 319495) (lf 8412417942723020161048) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8486511196778003169364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8781505944386189901844) (lf 114912724033677) (lf 114912724033677)) (lf 2056439)) (node (node (lf 3288604689) (lf 6715389547731715719196) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 134699302060040) (lf 16040452267) (lf 16040452267)) (lf 9003002018649834406084) (lf 3187075)) (node (node (lf 819738705199775878) (lf 8633913990591875072044) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 33539064422427) (lf 137999447097376) (lf 33539064422427) (lf 33539064422427)) (lf 53332690018337) (lf 3178801)) (node (node (lf 6375612447) (lf 126455917625396) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 1130517868967493702) (lf 15369674949) (lf 15369674949)) (lf 135805726941351) (lf 3457383))) (node (node (node (lf 106507) (lf 6862999526919656341528) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 1117018059967332442) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 8191075029336124031002) (lf 6375989319) (lf 6375989319)) (lf 2040053)) (node (node (lf 10134659219) (lf 9150395794262824747036) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1130514566540247052) (lf 12148170915) (lf 12148170915)) (lf 16577716375) (lf 3178765)) (node (node (lf 48930482233353) (lf 123156845821996) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074925) (lf 1130507971215212582) (lf 4094074925) (lf 4094074925)) (lf 9445746396616225063072) (lf 3162431)) (node (node (lf 10805813401) (lf 8634031089679745056822) (lf 10805813401) (lf 10805813401)) (node (lf 1695943) (lf 1130534362850115672) (lf 1695943) (lf 1695943)) (lf 58830516477995) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 1116992771199811638) (lf 15100813465) (lf 15100813465)) (node (lf 14564253893) (lf 5460866824533992112136) (lf 14564253893) (lf 14564253893)) (lf 130307900137643)) (node (node (lf 42334217805837) (lf 8412526029114077249560) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1117021358502264922) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 765702103586127908) (lf 14966989007) (lf 14966989007)) (lf 991351)) (node (node (lf 12013723795) (lf 8486340029205837201436) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1130485979774369812) (lf 12550824099) (lf 12550824099)) (lf 1108004269683425430) (lf 3326221)) (node (node (lf 119307817394325) (lf 9150620983040286703660) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341807) (lf 1130522264866586662) (lf 4228341807) (lf 4228341807)) (lf 7181459491) (lf 3195205))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 9150503897146556252218) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 7453151215494289850380) (lf 58829979623499) (lf 58829979623499)) (lf 1067481769849749676)) (node (node (lf 139275) (lf 8412634115505134338072) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791060496) (lf 1071961172301643838) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 1153058410315284696)) (node (node (lf 117108525670547) (lf 128653330300956) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309031) (lf 1130493676490096662) (lf 4228309031) (lf 4228309031)) (lf 16711885013) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 102266661453876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 138001863180336) (lf 5033730115) (lf 5033730115)) (lf 107598678058756990325784612) (lf 3244369))) (node (node (node (lf 10000343173) (lf 13690830855) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 136351925076026) (lf 15369347237) (lf 15369347237)) (node (lf 128656686538946) (lf 8781623033578455236620) (lf 128656686538946) (lf 128656686538946)) (lf 974947)) (node (node (lf 1695879) (lf 8486511163792654336024) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1130493675550572552) (lf 3288719399) (lf 3288719399)) (lf 1728659) (lf 7986864191)) (node (node (lf 7822230220957683957892) (lf 819749696221659180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 137999044444186) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832804045) (lf 3227943)) (node (node (lf 88521223397517) (lf 1053941275965472820) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1130522266477199422) (lf 55531042021381) (lf 55531042021381)) (lf 65427989127207) (lf 3408225))) (node (node (node (lf 1630343) (lf 6715389545532692463640) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 9150611997831264501844) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 6272586621870053474326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056403)) (node (node (lf 14026940557) (lf 8486276978811053899804) (lf 14026940557) (lf 14026940557)) (node (lf 167129056133164) (lf 1130484879725854732) (lf 167129056133164) (lf 167129056133164)) (lf 14564352151) (lf 3285391)) (node (node (lf 18143619768329) (lf 9150503889449974857772) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455803985946) (lf 1130494776941264932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1585320401054597152) (lf 3326257)) (node (node (lf 6375596055) (lf 837769592289312822) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1130534361642156102) (lf 125908377182341) (lf 125908377182341)) (lf 1071983720075411622) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 720650714149552136) (lf 14564253833) (lf 14564253833)) (lf 129207851638955)) (node (node (lf 95118293082253) (lf 9150395792063801491480) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 7453376409769309945894) (lf 16040714443) (lf 16040714443)) (lf 974903)) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 1130496974890811412) (lf 3557187621) (lf 3557187621)) (lf 66526963769429) (lf 3260687)) (node (node (lf 972865490711134344) (lf 6863008549512073887796) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325111) (lf 138000118186026) (lf 12819325111) (lf 12819325111)) (lf 15369789603) (lf 3260743))) (node (node (node (lf 873787397950718084) (lf 1008889885857349643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 12482986042) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 666609717644263436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960495)) (node (node (lf 647185) (lf 9150503878454858579992) (lf 647185) (lf 647185)) (node (lf 33538393350181) (lf 137999716098084) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206733) (lf 909835983359918150) (lf 15101206733) (lf 15101206733)) (lf 2056379)) (node (node (lf 117108525703317) (lf 6862999537914772619308) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (lf 16711884953) (lf 3490077)) (node (node (lf 12483526811) (lf 112162266251316) (lf 12483526811) (lf 12483526811)) (node (lf 13624713411) (lf 138002265882672) (lf 13624713411) (lf 13624713411)) (lf 130307497435301) (lf 3375445))) (node (node (node (lf 11074117765) (lf 15704342535) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 8486511192379956658252) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 7969714097152671875092) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1130507969201946632) (lf 4228243499) (lf 4228243499)) (lf 46734814781461) (lf 210014640652350)) (node (node (lf 10256524826167014998022) (lf 8633895976193365557292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120623157) (lf 1130514567479771162) (lf 8120623157) (lf 8120623157)) (lf 6510338139) (lf 3162411)) (node (node (lf 990879889489084564) (lf 8486511179185817124916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369543875) (lf 1130512371275055172) (lf 15369543875) (lf 15369543875)) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 1188959098322862084) (lf 774702704831594520) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1360036) (lf 9150639019429028773972) (lf 1360036) (lf 1360036)) (node (lf 5436465227) (lf 8191210135125922136086) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 936836693155217544) (lf 6715425576528734748700) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1466419) (lf 1130493675819008012) (lf 1466419) (lf 1466419)) (lf 14564253847) (lf 3514795)) (node (node (lf 48929945346057) (lf 9150539918246993887276) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998078634) (lf 1130512369127571492) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123710025113761) (lf 3522869)) (node (node (lf 53328528793625) (lf 8486421108292781178934) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106338197510) (lf 134703731245130) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66527500755045) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 125356540198966) (lf 6644129827) (lf 6644129827)) (node (lf 118761216065732) (lf 5903624713299868942348) (lf 118761216065732) (lf 118761216065732)) (lf 9224435015574619766954)) (node (node (lf 112710479093893) (lf 8412535036313332006936) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 882798992432857130) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023655)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 1130514567077117972) (lf 3557072917) (lf 3557072917)) (lf 15101272277) (lf 3195157)) (node (node (lf 50031738724379) (lf 8412535051706494795828) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248542881) (lf 1130514568553513002) (lf 17248542881) (lf 17248542881)) (lf 15772442819) (lf 3244363))) (node (node (node (lf 2483101701) (lf 94567060422700) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8634103149472806371386) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509478091) (lf 7674521151578461880332) (lf 129206509478091) (lf 129206509478091)) (lf 131407411994831)) (node (node (lf 385055) (lf 8486457120597125791768) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 138001997799494) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 8781623070961850581072) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056413)) (node (node (lf 99516339626117) (lf 8412526040109193527340) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 1130522263792844822) (lf 100617327796375) (lf 100617327796375)) (lf 1558297154224275530) (lf 3277089)) (node (node (lf 18143888236565) (lf 8412670159695316156468) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 138003608223792) (lf 14161600707) (lf 14161600707)) (lf 9003074083391570215076) (lf 3490133))) (node (node (node (lf 13221798021) (lf 6862891440528599253016) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 9150639015030982262860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 765693307493105684) (lf 114912724082885) (lf 114912724082885)) (lf 2007267)) (node (node (lf 2214731785) (lf 9150638986443679940632) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1103500665089097736) (lf 7449600047) (lf 7449600047)) (lf 12544308434414017740820) (lf 2105593)) (node (node (lf 10268893331) (lf 8264979109117012951084) (lf 10268893331) (lf 10268893331)) (node (lf 171531867439156) (lf 137999044902938) (lf 171531867439156) (lf 171531867439156)) (lf 15034212558) (lf 3309867)) (node (node (lf 2214846491) (lf 8634103146174271488052) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 134703328591940) (lf 14295867589) (lf 14295867589)) (lf 131407143526567) (lf 3506533))) (node (node (node (lf 10268844169) (lf 8633850929201975492632) (lf 10268844169) (lf 10268844169)) (node (lf 1343624) (lf 1117015860944044122) (lf 1343624) (lf 1343624)) (node (lf 5302214727) (lf 8781623039076013375510) (lf 5302214727) (lf 5302214727)) (lf 958565)) (node (node (lf 1812127763) (lf 8264952078723155656732) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 137998104920076) (lf 3959840787) (lf 3959840787)) (lf 14161600663) (lf 3260681)) (node (node (lf 48929945329673) (lf 1116987273641672748) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124085) (lf 1130534359360454692) (lf 4094124085) (lf 4094124085)) (lf 9445746397716005191888) (lf 3359035)) (node (node (lf 87046200935750735069642768) (lf 8265096208204882935862) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893165251) (lf 1130525566220091472) (lf 13893165251) (lf 13893165251)) (lf 1925227) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 9150620988537844842550) (lf 15235063971) (lf 15235063971)) (node (lf 118761216065672) (lf 666609713886167052) (lf 118761216065672) (lf 118761216065672)) (lf 15906726061)) (node (node (lf 918820095555379332) (lf 8412553050711841521688) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 128658162139236) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396644407632502292496) (lf 1071975465952673840) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147497)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566751380) (lf 137998642249748) (lf 134152566751380) (lf 134152566751380)) (lf 2040025) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 7822257255745224917044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181425824) (lf 134701583761450) (lf 17181425824) (lf 17181425824)) (lf 55531981545509) (lf 3457357))) (node (node (node (lf 2483200005) (lf 1116991672695062580) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263389532354) (lf 765688909446594572) (lf 113263389532354) (lf 113263389532354)) (lf 131407344681134)) (node (node (lf 1187975) (lf 1053925882802683928) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 1130484879457419272) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1745107) (lf 2007277)) (node (node (lf 6641530511650192507012) (lf 9150395803058917769260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 1130491477735243802) (lf 135801968320663) (lf 135801968320663)) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 10478020867438799962132) (lf 9150539922645040398388) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8338874188302428700867) (lf 1130511271360757822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273482279) (lf 3473755))) (node (node (node (lf 581639) (lf 8486204919017992585240) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 123159530176596) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 7674755343157132083220) (lf 121509793800333) (lf 121509793800333)) (lf 2023651)) (node (node (lf 5436088337) (lf 6862963500321660567580) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 137997836943368) (lf 12819226791) (lf 12819226791)) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1130507970812559392) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3211569)) (node (node (lf 2080595991) (lf 9150620987438333214772) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 1130522267014070342) (lf 14295801989) (lf 14295801989)) (lf 131407143297191) (lf 3178857))) (node (node (node (lf 221195) (lf 7527082313574408159256) (lf 221195) (lf 221195)) (node (lf 32438747488291) (lf 1053968763756265562) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 765696606027989018) (lf 7449731143) (lf 7449731143)) (lf 2007269)) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1130517865075179532) (lf 12148170899) (lf 12148170899)) (lf 16577519767) (lf 3195149)) (node (node (lf 5972959257) (lf 9150593961442522431532) (lf 5972959257) (lf 5972959257)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (lf 1859683) (lf 3244351)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503843527) (lf 138003608305758) (lf 15503843527) (lf 15503843527)) (lf 1630363545429098570) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 8412724203990356328502) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 666607518621007880) (lf 13356277897) (lf 13356277897)) (lf 131407411962059)) (node (node (lf 80999653353768227677749252) (lf 8486313005409049673752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 16643981402) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 90166933192740) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 14161207443) (lf 8633913981795782049820) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1130488178797658132) (lf 12550824083) (lf 12550824083)) (lf 1108007568620961942) (lf 3162383)) (node (node (lf 720660063086346376) (lf 128654404042796) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341791) (lf 1130525563401519142) (lf 4228341791) (lf 4228341791)) (lf 15504023779) (lf 3162439))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 7674512144379207122956) (lf 58829979639883) (lf 58829979639883)) (lf 1957999)) (node (node (lf 139271) (lf 8486421091800106762264) (lf 139271) (lf 139271)) (node (lf 33538393350187) (lf 136355146301546) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448525) (lf 909834883848290372) (lf 14027448525) (lf 14027448525)) (lf 140754200477940)) (node (node (lf 117110136283283) (lf 9150638988642703196188) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 1130494776001740822) (lf 4228309015) (lf 4228309015)) (lf 14564368537) (lf 3293467)) (node (node (lf 102814874558611) (lf 9150422829054728552500) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 134703462531120) (lf 6644342851) (lf 6644342851)) (lf 13134604253569890156580) (lf 3260753))) (node (node (node (lf 11074084997) (lf 15301640199) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 116561923440716) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1071933684510949388) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1130496974085505032) (lf 4228259887) (lf 4228259887)) (lf 1744981) (lf 7986733119)) (node (node (lf 7822230220957885309060) (lf 8264961094718503436332) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 1130507970409906202) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832803997) (lf 3260711)) (node (node (lf 86322065875085) (lf 12080332852) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 1130525565012131902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273252903) (lf 3440993))) (node (node (node (lf 1122313) (lf 6862963498122637312024) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 8191075027137100775446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056371)) (node (node (lf 10805715081) (lf 8633850931400998748188) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 1130485979237498892) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14967054535) (lf 3293443)) (node (node (lf 2214797335) (lf 8265096202707324796972) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 1130496975964553252) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123710025212065) (lf 3391797)) (node (node (lf 6375858207) (lf 8486340043499488362550) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1130517869235929162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108012517094375590) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 882780300735184904) (lf 14027366537) (lf 14027366537)) (lf 9224444023324234498250)) (node (node (lf 112710479126669) (lf 7527091320773662916632) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 9150612004428334268512) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 909818391173873702) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 137998641790996) (lf 3557187605) (lf 3557187605)) (lf 53332287332377) (lf 3293455)) (node (node (lf 972865490711117960) (lf 7822239241346715402292) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325103) (lf 1130507971483648042) (lf 12819325103) (lf 12819325103)) (lf 15772475619) (lf 3293511))) (node (node (node (lf 1089541) (lf 1026904284635267079) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1116994970223067194) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 8781316788803793485836) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7449927759)) (node (node (lf 253963) (lf 954846689926742040) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 137999850315814) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8781560015069509140550) (lf 14027432081) (lf 14027432081)) (lf 25502318652)) (node (node (lf 99516071190661) (lf 7822230229749414133804) (lf 99516071190661) (lf 99516071190661)) (node (lf 65425170161703) (lf 1130512368188047382) (lf 65425170161703) (lf 65425170161703)) (lf 52232909905947) (lf 3522845)) (node (node (lf 102265051635858) (lf 9150503893848021368884) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 134704133701680) (lf 14161584323) (lf 14161584323)) (lf 1099008066820260036) (lf 3391829))) (node (node (node (lf 13221601413) (lf 6346382606463792283672) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 9150593979034708475980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 738671709728833556) (lf 44535388872717) (lf 44535388872717)) (lf 13651122103079349665842)) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1130512367248523272) (lf 7449468971) (lf 7449468971)) (lf 48933972254741) (lf 210014640521278)) (node (node (lf 10256632912558071889926) (lf 100067101294636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120623129) (lf 1130517866014703642) (lf 8120623129) (lf 8120623129)) (lf 6376087631) (lf 3195179)) (node (node (lf 990879889489084556) (lf 8634085131775761973300) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 1130514570298343492) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798886) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 8264916047727113371672) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11141415048) (lf 136353669906516) (lf 11141415048) (lf 11141415048)) (node (lf 5436465223) (lf 7453367393773962166294) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450)) (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1130494775330652172) (lf 3691421747) (lf 3691421747)) (lf 16577667223) (lf 3178761)) (node (node (lf 5972893719) (lf 1008900880974168108) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078618) (lf 1130514568150859812) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123709890961569) (lf 3178809)) (node (node (lf 53328528777241) (lf 8633995060882726027318) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468229558381068294) (lf 138002266128458) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 197919140266084) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 6051198665889813790732) (lf 972891882010476680) (lf 972891882010476680)) (lf 9224444022773874507946)) (node (node (lf 112711552835717) (lf 8633895965198249279512) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 9150639026026098540640) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 972870984980430890) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 46732801155093) (lf 9150539909450900865052) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 1130517865612050452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1777877) (lf 3162391)) (node (node (lf 50029859659795) (lf 8486322028001467220020) (lf 50029859659795) (lf 50029859659795)) (node (lf 1556640) (lf 1130517867088445482) (lf 1556640) (lf 1556640)) (lf 15772442787) (lf 3260747))) (node (node (node (lf 4630585349) (lf 1116987274648551468) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 125356808634426) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 7969687071156861091852) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994799)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 138002266234954) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 999913473465630800) (lf 1728595) (lf 1728595)) (lf 2105589)) (node (node (lf 117108525670533) (lf 8486313016404165951532) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1130525562327777302) (lf 105015642742935) (lf 105015642742935)) (lf 1558297154224275482) (lf 3293473)) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 16442523696) (lf 15235342531) (lf 15235342531)) (lf 1099008066820014244) (lf 3359067))) (node (node (node (lf 73735) (lf 7822122132363240767512) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 136353133035596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 81370840170516) (lf 114912724082829) (lf 114912724082829)) (lf 2007251)) (node (node (lf 3288473609) (lf 136349643374616) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1130522262853320712) (lf 11745452199) (lf 11745452199)) (lf 12544308436063486509076) (lf 2105569)) (node (node (lf 12282175639) (lf 8412553061706957799468) (lf 12282175639) (lf 12282175639)) (node (lf 171531867439128) (lf 1130534358689366042) (lf 171531867439128) (lf 171531867439128)) (lf 1843297) (lf 3457325)) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1130534361507938372) (lf 15369609413) (lf 15369609413)) (lf 127008828350631) (lf 3359079))) (node (node (node (lf 1187977) (lf 94568200896536) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 1053967664244621402) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 999881587628425238) (lf 6375989323) (lf 6375989323)) (lf 958549)) (node (node (lf 3422773267) (lf 8412526031313100505116) (lf 3422773267) (lf 3422773267)) (node (lf 12282405043) (lf 1130507969470382092) (lf 12282405043) (lf 12282405043)) (lf 16577716423) (lf 3293449)) (node (node (lf 5972893717) (lf 8412724198492798189612) (lf 5972893717) (lf 5972893717)) (node (lf 4094124077) (lf 1130496976098770982) (lf 4094124077) (lf 4094124077)) (lf 8302034753247350751392) (lf 3391803)) (node (node (lf 10625756950164884652048) (lf 8412670160794827784246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630403) (lf 134704133898320) (lf 1630403) (lf 1630403)) (lf 61030076801099) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 7010429357724455305228) (lf 118761216049288) (lf 118761216049288)) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 8633913979596758794264) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 9150639028225121796196) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1513254010252525584) (lf 122052770775088) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 8121147481)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 1130534358286712852) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1777817) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 837768492777685044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2097312) (lf 138000118644778) (lf 2097312) (lf 2097312)) (lf 57731139018789) (lf 3490125))) (node (node (node (lf 4630683653) (lf 12214255623) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 9150620990736868098106) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576194228418) (lf 76972793659404) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407076245678)) (node (node (lf 1433745) (lf 10201284632) (lf 1433745) (lf 1433745)) (node (lf 129753983254668) (lf 1130485978969063432) (lf 129753983254668) (lf 129753983254668)) (lf 14295916739) (lf 2007261)) (node (node (lf 7822122132367603810436) (lf 6863008545114027376684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 1130493676758532122) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305045) (lf 3227941)) (node (node (lf 10478020865789331144716) (lf 1008905279020679220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 1130512370872401982) (lf 1613893) (lf 1613893)) (lf 65428391796839) (lf 3490139))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 9150593983432754987092) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 972858890352525332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023635)) (node (node (lf 5436219409) (lf 7822194192156302082076) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1130534357481406472) (lf 16040452263) (lf 16040452263)) (lf 9002984002601856041108) (lf 3219847)) (node (node (lf 18143619768341) (lf 9150422824656682041388) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 1130512368859136032) (lf 32439015923739) (lf 32439015923739)) (lf 53332287299617) (lf 3244337)) (node (node (lf 4228112411) (lf 128654940913716) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 1130525565549002822) (lf 15369543813) (lf 15369543813)) (lf 135805189808295) (lf 3228009))) (node (node (node (lf 352267) (lf 7822230218754297856024) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 15435874394) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 882790196339834906) (lf 7449862223) (lf 7449862223)) (lf 2007253)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1130525561656688652) (lf 12550856883) (lf 12550856883)) (lf 1108007568621060294) (lf 3244301)) (node (node (lf 5972893705) (lf 8634103141776224976940) (lf 5972893705) (lf 5972893705)) (node (lf 4094009373) (lf 1130512369261789222) (lf 4094009373) (lf 4094009373)) (lf 6913040483) (lf 3309887)) (node (node (lf 10805813393) (lf 1026920777310224438) (lf 10805813393) (lf 10805813393)) (node (lf 1892551) (lf 1130534363252768862) (lf 1892551) (lf 1892551)) (lf 1630363545429098538) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p32180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360e1d2819f08561c943f787969b0307cc05d8d7f9ac61cc26bcc6ad0359357e358839e9a9f199c32d806100c60d146ab496181f6056a4a9c71d0fde1d1a41ac0d71067052c034827f8e2e08b640686ee8073064c5d086ad045a254c355897104fe20cc01c807f0cca196c41a80bf018e2eec6b08d5f17f22d8c6708bff1ab6359c06b8adf0826102c27f4835906a064c6a78ba0906b1ac41cf8b3b12c2064c5d086ad045a254c355897104fe20d4419803900fe199432d8bbb1ac22fe46a8cce101d60324241850892c308b416e839117160ca44a2422d832608b45d0435590421fda116c22d007201fc4b08bff1a9e02fc06382c105ba2e2c5dd805b06a9353e03f80390d5a0e4c19183371716016c10882cb04a61d0436d875b1776353c171496180fe08b401c86ad1ab625841c98323066e2e2c02d82110596094c3a286e30e1602ec6a7c0cb00c22eec6b080d101ae2fe45818adf00860324253809e92c3356c35580c705820b746b48b8b17762d5c02d8d670a623584068896117e133d622b844092c3110439dcbf908ae2c0a211c0df17f108ce07780f51aa108b61198bff1676016401c822d017e031c16082d917762e8403f83559abe35845b1829999c22fe2116c23317fe2cec01c8d4f13021ab435586670cb60e041c98323068a018c132825d05322e8439d8b5701ea08c411683a1084633d45f8422d8e321b7c36e87170db61bec07a807f00b208b40178019041e2dd4028804d04d22c7c5818adf019a06e4043423180b2054a116c0590e2e1c6436d86df0ede1b744b0824f06aa08c45ba822d0031258633383091a1e0d4c134816b15bd08c6127835504622dd2211cb570d5a1aac21483a90846256c5f28961032a123c4738d2101910d561a98355126e05bc2f68cc48e77016435686670ca606c400d80ef01fa2c7c18e8163049e052c5ba8717062a1b6c3b7835284672cec02c80391a9e1ab433386531ab635e4040853116ae06c40c9801b004e03bc07e8ba1163e35fc1c9832302a60c7438b824f0db62dd439d820f062a00f41194d7f8d5a06b401c80bf018e0b045dd8d5f1ace2d8c06881c5160535f638f821104a635ee37487489af3152c35586650cb635de5f88d759a2214226b9c2dd068935c641187e5902a1f926b6c74901761ba43874d698d5a35a20c9c6ad0d5602ce16c829c80732eec356819307260c8c05a80af01521ac435582e3073e1d6c3ae86db0dbe1d043c386fd1ada0a746b58ba117fe12142458bf917e202cc5c58337167607745ab81ad0386071458f8b03089600e404540b3816a02cc6b7c21104a535b619180b7016a02cc6b68b5703ba078459d8bff066e2e2c27c825317ca005c1f54d6d9ada35ac2aa8bfe8327031c16e82d91ad62e2c5dd8ba117fe08442aa80b5015e02a46b682e316ae1d6c0ea86db16c61d3410082810332064c4704d6d8d5a06b40d8820102062d8c0eb8b3a9ad71ab40f281e116762d5c6b4c1030361359e1718d6581761d6c6b1c80d0e0d358635580df05c61d6c36d8707017611b42378d589abf1ab406d82e30eb61d8436d86e50e0e1cd405d8d5b17fe15542ab81f70366357c0d68b569abf06cc0da81b7163e2c0c6aec04b0135356e355847b08ee35665f28d1117e1355e35680c3072535563568d53817e0e4a662c6850d9a33143514d4f8d66198c32985af0d56261c4b983d7079a353c4b14d519a922d5a6a7c443084a2fc26a5c6b50cca194c6a54d4d8492343a6a5c3db09b5352635681b09a8f199c32d83449a8b198c32d85e29a871ab41c942238cfe0f542a284da84430884111866e9a4315246904d4184060e7a376c6ed101534fe03c82729a7b07bc2b1407580ea080c0c64d3b82ae0d1269cc195037934de34286ce8ecf20543b34d35825634ce34082f7063934c610e802c9a5f1a343674cf78cfe12f428c8547025a13723b4c6af19ee1da2696c6911a4f147436a8d268ff71fec327472b8e561ec640387b09a5703ac1cf4d298f5a1ede41087b69a4f19ec3524d25900e1da2691c02700521662690c1ff011e073a68fc2d9052d347616b829a8f8f201440387c69a3719f42d786c109b5086e10d821906e534661b783730432345e16c829a9a2b13e4278810c9a27150410445078766141a688c48907661112687c681063534360c080fb0279294652b85ed14a1342e1738d098e8220343ad43738d5a0dca683c0c10aa91dee406877a9a0b03041044d038f1a34063f7871c99ff0be418d4cfd818a00b267dc6750b5233e635787d119ef201c40b421d843608743374cf589161112679c493019133c62a0846499df197433485028d531b543544ced88da1282675c0e70306082256ccce115b133a607d813e99cf150423445298a521aa2672c3eb093a338e3c38573901a1e82283c48908791406283865f0a0115c62b985710d852b66568853115b1159e10486d70ace1b0a22ac3ad08a933862b68cdf890a155222ac45519bb120421e4cdb8a921b0a66cc42519af14d466ac6af0f6e334e410881099a3087c14b4ccf90061f3e40a87ce8eaf1abc3ab87f51031333633286571997188c2a086c28a7b153c29e84790d953326212853a998f177465d44b3895612cc0644cc59002330e410881e9983042c0d54cbf897e13040164cbd8a4e222a65dc21f05ae099a351c6730d45) (ReplayFast.packedGroup 6 0xc8c19b8b29001236c41578ac704d22d9a6cfc31b1b06064c57882dd0d6a1acc3568393066e357c5948d9f03ca35e40e18b9b03f608045868ce10aaa058c5cb848b08ca2e5422588aa9b6f11cc23f8b9719c22e6a6dac0ef01ea35245a14db3969634445a64db180b2035c0b580bb0e0e1c2c36d86e30dde1c6c6d7c0690006052a6d6c0df08e6359a6d5c08705c636a637e8da7901e1d726d2c4810191368e60180ba926f24dc05d4d5d8ffe1c6a601c71b15bf1ffc38549378e1a0f46680814a86370b7401c831b15be018c00586b10d5a0e4c064839f066e36541e882a3126d2b4e3748762926f11ac35686ab126e02a405a8d9f1b420b8c3ad86db0fd62b3c247848b15a6077459885f9148206645414ad3969a2d2c2fc86330b822d52567cabd16a607945904abd83ba078459b493788d60c8c3558937168a2e3459580f5157a34442478bad176a17e4562c53115052af602c8ba904d22b2c5dc816b0b82052c38b871d0db61b94377878d00de24e600383ec926f20d42358009126e120c1348718926f035c134826515822b3c38c8add09022b642e08a7e80130b2435582e31ace1d6c004805900ba1b6c5948b2f0e9a344414185f9166120d603e807f16851c6606f80d715a50f4610b804d0d66199c33286630ca6027c584831d021a093c67e83d10b5d0c6e16e8adf00c6002c35986b10d5a199c32982b918060e4c1918337063600e41cf80c91b2a2c2441a8719126e0c543338665021a2c3c5828b070592077455e49378d5624e41328629126d2af603e846b00b203d46b380df01ae2b143328663157a2c5c02184810906027c67e845b07791c6659f8d5d0e3120d641a8d5d1b3e0a946d0cb4503ba2caa6cfcb4303ba2ca26aecb2503ba2cfa41ac6b305721ac41cf8b090cce194c18d8d5d106a2cfc38cc07d0e3135765a28b6916562c3c07a8ac4961307246ae4ac580b20c540b18353029636743b74835854a2d0c594805901ea2b1404d802f0096010c5868835158d2b160e481fb161a0c540b1888a8e3311ac35982b90cce19945b48b25167e2d9c02c80f5158a027c04d8447039204345848cfd02c60e84219814b16de1c642fc86df0f2610b2562c059005e012c0218b09158a20d60b188349b3b203438b4d9b80d2365e05d8d639ac61bba392c7ef0e49300e16e86ad04ba0e4a56fc6ad0d562b7a005c6b30d5a1aac0058c030e760b7415c8adf843e0a8239dcc0316ea2e2c106805b00160a8c35986ad0e7602a405a8bbb05720b646c783928e772eec6018b8b0e76002c15186b30d5a1aac332865b05720b641508023004e35245ab807d1b2e362406d80df01ae2d8c5fc8adf19c2104c0648d99890613fa6cbc6ad05b21aac15080230e7611ac0644d89858a016c6b34d8581761c1c36d875b1ac30a8c171422d845a1d026abc1dd0295300e6c28d8916c636545ab8d570646002c5dd8c0315be035c02b82b517420b0c03f873b05460e446a78d6101921b6c23587411ace35bc0ee8b8b066e2cea6cac1c51af1358606b875b05c5355e6c2800b1776300c56f80d700ae36245b182b517420b0c15186ad1aae0e4c16e8b8b04220b8c3ad875f0db61b8c3a086f304a60ca459d8d6102b603ec58f8d91806605cc0344d6180ae05740c0806900662c7a601cd8500162eec15a8ba1058601fc15182691716084402d8c031ac21d043a486db0dd21d6c3c782e3015a037c5fc840f08162f5c5f283a31b21358602d825304aa0ca42e38b3b17ca35a427c840b16ae2ffc5fc81e11ac1364e1c880c89b23171c1f64d8f864636361718d0904a5362e40687409b1307a46af4d87901e1c8a6c2c00b1b071acc35686ab05760afc16c82328e77002c35986ad0d5602fc01c82bb05330afc119c219054100e635880e3073d002e0c98ba10072357c5dd82a91606038c0c98ba11abe2eec161803905522c0c1528b75009a01fc04d809f03922c7c0e28b57046606cc005423397761ad4359817702e62fec56f841308222fe422f80df19c9002e01c81931742357c5dd82a916060a945ba804d0136072458f809f058601fc079823300162cec02c81dd1b0a052c38d86e30e1602ec6728d5b17e22ffc2368298801708cc01c81931742357c5dd82a916060a945ba804d0136027c22382c300fe002c6728bf10a622ffc6708bf90e7611b41d4805d07d635de3c38d6b8db61e8424f4ce5888e1aac688845908ae2f945eb8bf900ba11bc1d181a317fe122c2aa855719c91e5e4068786834711bc02e81e101761c2c371878b07d5002e5dd82a91606072458f80f3058601fc355800b17e2344422c845717ca2fe402e846f03462ffc0f0819f084702ec391880f0e11068e3558d11091615542b5841480172eec1548b0303922c7c0798447058601fc355842317f211b40058d6b17fe35dc3cb86e50e4a068c13d81fb117935de03f842b07521cee27c8be48017067c39187250dbe1b9438487970176002c2154423888e338422d8bff17ae356c0f08d828467357c5dd842317e2037c5fc8ce117fe08cc2988b3b1776035c56f8183117d108e39d8d4f072203245dd848108451cee01c819317421ab43558393018e2eec22082a901be1cea119c54b0152029c0c98ba100fe1aac332865b029208cc6c2814b0e321b7c391819f0a6235da6c2c6ad06460ca41c982dd1715)) (q (ReplayFast.packedGroup 6 0x2c05382b5106a373437487191b591ba63748ad9890233d2374c2c90d5628ec37480db01ae2b0c5608ad115b217e453e4a3b88f211f45ec46e99a8a1ab435586e916fe2d2c5ec8aed0bf21d1451d8a7d0dc606645c846e99b9e2bb43a4862b0dd22b443c78dbc9b9f1ab43558b41170217e41d48a3b14fa0fb40cc86eb8f2202ec37587108c571d043a486db0dd21bbc3c7862a9b9b0c6c15a8d450cb6198c2f58d69001602941648b7717262b1c23e80d7127203946e680c719ea2e541d483ed0f0e1e3c36d86e90dde1d24036800504a937366b48b43106a0184356839301920c8c242825917361d140f08dcb8dc62e4638580ba856b1ab435582d9053a0ad413549398e320b24356883516862e4c563847d14fe28f40cc86a581761c1c38586db0dc61bbc3c5862b927201b2053c31b1a8a196c33185eb1ad2002c05282c90d5a1aac03c80a71a8e212c5518a7f147a18ac3528411174a0b645a18b93172206641d180bb07da1c2c6e4c7ff0f151a9e358865b0ca61a9c552834f0722286a5d2cd690d5a0e4c19182e90eb61b6c3838741017609645d246a58d621ab4355865b0ca61a94552826d1b920b6415a829c9b932e7c3508b989a8f351432d86630bd60b2435a86b10cca194c6d6840f0826136c35288cf1a8e299c552875b0a221b6c5c2874115d9371e57683ed1b8b1d243e0878e9b5b351432d86630bd622a26a3c6ad0d562a8c51e827b05cd351602d805d16fd22a603f82c90d5a1aac4548473154629fc51e827b05ce1d6c36d87070e8202ec5768ba583322d02454cb8317b62bb423e8d46814f038418d865b0cc617ac00580a50592029c05680db01be22a45d28d4517062f6c5768d478e921ba43c783f09a8b1aac2428ce119ea2d842fc8aa2974b01845d2848519c2032416c8b58974b01843568b9717062f6c16c839301920c8c245825917ce1d241d486e90f1e0fb2454c0df014e0b2435686ab177222a45d28b9717060b645eec25504160a825d2c6650cb62e925dcc0df014e0b24332865b11522bb45c18ba5882613fa576c21104a922a606f80ad014e1d043a486db0dd21f743c783f117b6104c5ee8be30dcb1a842f840a58636002c5bc805b05a636b45768ba5014a032c3728d691b8a2d145c6821104e635145d880dd16b6060c4548bb5177209543a486e90f1e351c1f88ba89a8f2de45dc86ab0cc6196c6888bad0bc617e42988a7c915335a403082d300b6199c454878f0dd21d246d08255064617340ad8ba901f634526a2c043042235a45a282d31a8a1d0c3a486df0dd2351c3c78bb5090a36b402d8cf5175a13e45d48dc38b9a36f26a2c2d300b635126a3cdad0e9e1e4c6a38cf5175a17e42988283085e0a8c223809e99eb1aac67a4dbf82d6052a372c31b16f2002c5768dc5171a08445958ba501520b4c02d8d5f065236541298b450e8e03d4372871d02a536f61d483f2974b2bb418d8b790016370c6e28b8d1b7a2e946df4dbd84220b4c02d8d451ad22d146d682d300b61d143a486e30dd21c2c3c780bb1b7a07845ad8bb519c222a45d84dc58d5a1aac16c829d056a09b26e1c6ad0d5601f403f8b45171a352416c8dc1804e0a826dfcb2b1b5a0b4c02d80bb0e161b8c3a283291b43016c35686ab04a635bc1058b8d1aa30b641504ba59b7a36845b3cd9516b52bb60058dad06362de4169805b0d5a360c57a819300f62e345b38ba51aa202ec1c980c71b7a2d6c5768b2b1b4207946bc8bb51b7308042aa4aed84220b4c02d8d691b722d145d481e10b9a2ed412a8ce115da2ec26dec1d503ae2d146b48b2a9b7335a45a281e109f22ed26a8c21105a6016c38586e30e8a351612a8bb98b862ee25d2caf506362de400586b10cb6194c06980cd17622b2c6a286a71772104c2e18bb30d422a925b3c31b00162d9c5d88b791b06064c5c6821105a6016c19182530e8a1b8c38587430dbe1e4c57a807b1b5a199c32d8ba50176033c5ad8d51068936b6355847908fa364e5d68d11175135466b48b4500c2360c0c98b8d15ea01ec67080eb176a364c6a3c47f0902120c5d68ba90bf20ea42988430974b351c6b48b4503c207545da8ce116b52d9e5bc8d8303262e3410882d300b60c8c12987450dc61c2c57a807b01a611cc05d8d471ad22d140f08bb515db1d24374878f115311cc02d84f9175217341f8431b80161ad435986b10d5a1aac16e831b1b062d9c5768393066e09941cf8ba515ea2cac6d081e51af2070c5da81fb04022c3c670855502c62ec42458bad08ca17e422588a8974b2e9415486ab130618a44c34ba58d620e7c3558ae703ba2ba46bc81c303f62b940b188cf0c52234a576c00b16ce0b3c03f831b1b06064c16e80630d5a357c1c98323066e09945d28db915ce35441528aed04d22aec6d8847308fe2bf46708afe9aa32b9c02c82cf00fe199432d8dad1aa22bf26dcc00908d611cc23f80c901d6081c2aa8bf4974b0b3c03f8af5165601645d28ce11762034c23980bb1b721c2456586df04d21d3c5b482ab041e0a0c6ddc62913052e9659582cf00fe2ed423f8db9174a2b2a6dcc059006203346dbc16b1b352e9635986650cc6196c329826916d216c45dc82ab1302167c5d284070a11002603f82a901a200226cfcd1117bd2d9e18d8d830326002c5c68af11b3e357c068807b05920b743568db70726) (ReplayFast.packedGroup 6 0x196c171875f0ffe1d145cf8d6f1682179c35586410c5e124c6f24b9f9a8a2ddc5c982590b8e2e7a6f3c00500d937960f08b869bc7124c2aa4de180120b8435586ad0726377e132863a9b6b01645cd8db503ca054a6eec3a90031029e23d8477014d376e07086a69b9f03f46a4462f8d5619042358d6687a30f4402d870d0e8e02ec317825a9b9b15a42824dc78d562e546888b929b730b6435686ab053a0a8c6c44d4380b635bc12c85cd1725334e05d8be3909a35ba5c4c7ff0e892ce65948b0d158e2abe0b0814a95471ccc4f3c7ff0de522f602d8db88db717e45c045bf82ca07ca079c6ab08f211f4053cb811a222dfa052c0590176300c0a940098636002c05280a7001203cc5c086ab1a222dfc23e8b2700b237341648d5f15a2031c16c8cd316ee01fc6a340f381e6029c00580a505920c6c35586670cc6196c02d834515a2031c16c85bf1a2211142f583a10db62cbc594847d0b9a371a36dc6ab1a220ca436d8b930b9a286a36dc05b05921ab46b787410db61d6c36f80df01a225c42e689e704f60b922dfc31b014e196c33383450012002c59883290b7d1b7e16482e88b7f198c32d85e30b7e2fba2ddc8210ee903ce053831b01e616ec5f18b288b7703cc00480a70636002c35586630cb61b7c68885eb0b762f8c5bb45bb8d563444333865b068a350c16c85bb17251b7e5f18b9481e70024053800b014a0b2418d86ab0cce196c03f83451abe35540798b311702016410883291ade1d0c36f874f05060a8c15282a916de2bec584804d01362c540fd8dda81e70c6c053865b0012002c35586631a2217ac07945bb8b9a0ca450c40f38cb6199c1a285bb117a0ca407949718d5634442208af908ae2f6a45ec6ab17022e246888b7f0b822a8a2a8c21106bf0a0c3a78da705cd03ce35586630cb6178c59c85c3154500261af800b08f2029c052831b0d56199c32d83451abe355456880c705b22abc59485f901e600245738d95164222f415182a5164a013404d82010aaa2cdc2988551140122f60408dce8aa31aac333865303f6072445e831d06962712079c00b014e0c6c6af8ad105b22abc59485f9018e029435580f31af236541008d8315ce15541548b370aa225c2079c0a90016029c18d8ad105b22abc59485f906be11e404080a5059203cc5904ddb82c6225a557c31b014e2b4416c865b0cce0d141af800b0652198c32d85e30b7617e45cf85bf8b86286a2ddc6ab143d0d7e0058479014e029418d86ad0d56198c32d8aaf164e2f8c5bb85f91abe2b440638cd300122bbc6ca85e317122d045518a83148216fc2dd853306be0d6c3fb4db9806601a2669c1dd03ca2d045c38db91af12f8e16c8ad18d5a199c32d83450725029e18d86ad0d562b4405345cb970217345ec40a7814e0c6c2e58be319a62e026d4cda90115376640786fc99a70c6c00586ab1a22334a6e6c0df01a22e0c56c8aee97c7002c05385cb0d56170c5f18d1117dd2f8e00585cd0b862f8a079c21100b61aac54180f31bb12b161918d6e8dc71aac5a08b4d0b9a34445a545cb9ad2029c18d800b0b962d042e18b548b97002c37180a70636172c2fc8ac5170e13e4669cb7f0b822e222e5c00b0dc635a441a80a7014a0e042e585cd1b9a373c1538dd7156a13e455c47f78c9e1abc66987f69bb31c1c3a680bb03320a1a6ebcdd30d9d37563398d371ba71abc669881e9ba32f6c27c8bf49b9f08442fc82c905061d3436d875b05c90d5632783550f99373600586e30bf22b163558ac48dc735a441a80a700160294164831b0d562ddc5a1805b0b9a2e4c68884f90dc62e545cd84791b5b07846a3c0bb0e0e03ce36d875b05d1029e6b4800b014a0b2418d86ab014e344427c80f31a8e2ddc5cd8b43172a11fc0cfc0810dc6016c27c8b9b03c2359c27c8b9b0a620784040805b033e02ec371c0df01ae2e5c2058ac6833f0a8c040805b0e121c2c36f86e30e461e4c3a2825904aa0c8c00980171aaa067c21581b3088e02140508af09a8f1ab43558ad185b20a741508a7d846e09b2079c0a709f235a400580a505920c6c0798ad10bf2351c5a08a7d170d351e03f805b04222bb4141874315bf203c3a74a7d80160c6c05280a701e62b442fc86ab0cc6196c29885e314f92b4603f84f90d5634446b48b4d17022fac0f0847f1b12037c06b8be708162b42426cadf0e891fb6100839e81e713e46b482c901e611e42fc86330fda1b8c3a2884d170e33d602d8aec909b1aac4268a8315da14c45a040f385520a94151807f09f21aac6888d6905922bec5a68b8116de2fac02d8aed009a11fc0f087430e8a1b7c37187230e161fb405d863301be09ec5f386ab1a2235a45a682c901ca026c27c81b317d611fc0f080bb033a036c0798b6116122c525dccce1073d2e960ea81b701760224575c707101a1bea374c04f013d1a9e021809a856b1ab453f8a3d032a248a053c31b1a8a196c33185eb1ad2002c05282c90d5a029c6c18193106a0ad45788b771726034423e86e9158e01e453f8a3d119e1a9c5d246e9806218ac03682550dde005c36d878707d90ad66b480a71b060c6c32d86630bd6002c05282c9056a1ba45758bb90552260a5dccd4515de2be455d8aed08fa18aa575c0791a8d1ba606d80d701a22bac55d8ce117710ad66d680df01a22bf2053c31b0cb6198c2f58d69014a))) (q (q (ReplayFast.packedGroup 6 0x110406680310192111c04482c115d5398623d853100fa1ad435986ab1cbe1234220844500560e841d684691cc6038c73280c905b62e5a72fc0570d561ab45ca8be715820b6c06c8e5e974b11ec1f4853100fa015c3558e61092e121c7348b9516b2395c22080d50062111c5d28e6b858e2e32734c4870cc6196c3558ac105b637b2730c47b0a6201f435a86b30d561ab4730848d0882111401583a1075a11a40418e631cca395c733c2db0541399603e81a381b2068a731c6ab0d5a0b0416382a11719398602b86ab0d5a2d845ca80d515820b6c72fc2a1170208641688b6f96de385605d80351c2939766fd8ba89cb72bfc56c8bf49cb32c0c56c8bf89c432f1c5e18af70a62388272bcb9b15e22e5c2988ad9172939562148e389c6b38d45c74e538d922e82728c7110175393e59b85311661393659d84791661392e6e38479174139166fb8e449ab31aac6ac4e498d562efc5e38d110a622f02723cdc70a622e6a722cb8f059e2f2a71ace351741390e22384409c8305840354e3f82c2053271ec05702ca053271dc03500d92e7e01e8b9f16ad38e62fc84309c6f1b245f84e358d922e6a6fbc2cd1bed38c671880ba9c6738c43648bd69c631c1c40686ef00ae07b2717c1ed17a538b62228b949c5715742b94e2986fe1fda6fdc6ab1bf510a6166835d002a005c0d28429050d389e3648bb48d4b015c3524abf82ca2afa51dca3b17ca11d45f84e258e0e02ea711c6f30ffe1d7c1744e2195b22f0270fc05700e138766fe82c7171d36ce355847708f636ca70dc6ab08ee11ec5e08d11177d386670c82d305aa2dea70ccb8b05a22f2a6cfcd9f17d5385e05d8e158e0e2034377806c865f0cbc19587f69c2717e45154d6d9ada0952708c16b1065383e12c8e0d9a120ba23fcc8150ff2193a705cad1178d381602b8e049c130d741c54e0793ce1d7a6cbcd9700e1381601a80689c07059406a82c5106538062dc86409bff015c0354d758cb61aac332807f010235d45ca4dfd859a0b0c5d14dfb8bba19020d7c03100662bbc0d78b0a9bf3015c01b806a814f1aac0534df785aa2e826fac55d094520ce02b8daf0f821d241298013000a20ca6d7c0570dee1c7c6d74d5b88fe356a426c84d04b135fe05d8d7f03f12da65d1832d16551d563e0875484671aac3568b6904662e326f8cb5706ba2e826e7c1df00fa373a6f0c21905751e463c087909b9f0e2c0ce877f0f821c9a575caeb017515ce05d84a30ae61c1a6b1cb8d06ba2e8a6afcaa303e52c1e02b80cd010e01ac57ec9e70dfd2b361ae8280958701fc140417582ea05b45824ac18d561ab44e24777902a1dda55fc05701aa075c0f9814b1aba1cca555c78b07d91c163d587810e091c0e3aa87c10e05271610f82d70541210e0f4839a900b1abc401881510251ee66b1806a8f5f1ebc591817b157d1ebe0b6816915851dd61d483ea8ddb1bb43da475d902a1ee238ac80710091c3e38780ba8e272d1c6b48b2c8d4f2c846e78b048aa320543d7403d82be00f46ef8b451bc22d04162805b0856360c0048deb0d561ab46a7803907260324191848d090e2d345a7808101be15441718b430ebe0a843ff820b0e8a094a0b9c7ff0e8a35ba01ec03d02e6057a329c20107390bd6143874f101e1d7417441738546064c6ef8b43168a0a941548b3f15d201340048deb0d561ab401c809b10861ac41cf81fb02e6227a01ec6670cb61aac0af8deb007a35a417a834504ca18ec0044173813e1ad43598b0901922c1c246848702e605dc22f8ac108222d4201ec03d0eea2084408837715561aba1b2cbc108f22f2a13cc6ab0d5a09e217ac6ad1bd60e4a13cc29f004e352201ec03d0702057a0f6c03700d9057e3588398807b0ddc1b1836505ea0bcc17882790079046e584839e807b0a8c38a803d1bbe2b040af811b15d20aa45a2415f95fa0a8c6af8b4505522ba435386530cce1aac584831d03f6222208dc04301c2027c22386a700be37ac03f86530cce1aac356811b16420e4c064833708d6129c5a08b4f00b635bc3a487c10e1e1ea40af8b3d16120804004831d139e124c4e2854d16a5057e06e80bb03da127208dc163160e2c240b38b3c807b0a8c5a38acd1ad22cb46fa8af701c21a9c0d781c516222d740af8d69165a038435381c516ba075c0d78b1100b2052c38b871d101a1fbc3898747023635bc01e8b7b04d22daa38ac6ad1be22d1c6b48b2d1bee2d740d88d9501fa2bdc58880cd02c21c526fbcd69165a03540b287159be6015c03486f1101e1c5408d8af71beb0aa45d1411b8d5a06bc588811b036606b20d7c6ad035d37ce356803100662bdc58881af81fa071c0d74df19bbe0a8c5a282a9054a2ba459f804d0ca6199c35886ab073e00e4584809b160e0c740fd8173111137ae17080089bbf35a4333865b0d561ab400482e10726377c1a24d4585e60e0c1b14b0981c62c2240fc821103e34da5cfcb430bf22d3257ec0e71abd1e663558719892618f2215c6ad00120b841c981931bc200241708d4f0cce196c3558323068a10ac248863c885735a441a8de51a8a2e7c06580ad01a2037c6f58def091a121c249871917062bf45a78bf517ce2f6c6b78043013e0ea42988749088e1f043cc842a9bdf198c32d86ab1bdb179c3204deb972e37a624380c89bcb0b0c1628b76973f35146b488350cc6) (ReplayFast.packedGroup 6 0x2fac2998ab9018a01f402b8bf501b211b40cb82c105be0b8416d8bb5170e2f1c5cd821103be02ec384870b101e1ffc3a787451ace0a1c6b782a70bf60cba0cbc1971c5914be23680571b79066e02b83ec832f00e45f58bf501b2015c35680c109222f7c1d4819b178e0e4c1918197173614bc05a8abd066e2e1c5da854f9c1a35ba297c03917d60364062807d00ae153c236852e8a9f0b0c5da41978d5a0e4c1918bf501b201f402b86ab15820a845c3820b04322dc401a806d0dde203436c8019032e334a0cdc039018211b406c80c500fa015c0ef819b17360b34297c0bb0e0e1c24406880f0f421d3c24f8447084a1124225828517a62bfc195c2a30dd1066e02b86ab0d5a2b041508b8704320b4470a8b70807301f40f0803905820b7c170819b1c922e8c5bd8aeb1791066e0cd849700720b6c16f82c1018e14bc29881e1018a01f4355832b1a222b6422283a10b7a1d3402b86ab0c7216e4555854f16fd2aae02b847b1b9617123a6c0d7019a2bd22e2c057155516f629881e100fa015c72b8dc7019a00c423d8e1686570b6c16f82c100ae2adc5ca8bad1702035c1088bef15d62f642018bcf006e01b4377880d0e821d345768253050217142de832b1ad70a9c3fb4aeb81ae11ec2e386a48a9f084435586390b72153c6b6419b80720b8416080c70a621aac0cd8e4917822f0c22283a11cc9066e01c82df0582031c297853103c2031403e80570d56066c5758d110882111422383ad1ad62ec45ed8bd101ae11ec7184d6b83c201f402b80d908e22e9605d8d6b0e0d2bae02b8ab717ce2eb45c080d908e2084405d8d6d0e0e1c24385880d101e1ffc3ad874f0e8a0b9c1438253054e160c19740398d5600e413ec4870c7900e6355863d007209f429881e100fa1ab4235848d178239e45f383931c9e036419180f5014a0b0c5d6427d8a620784355863d00fa11ac2468d88807300e42438e0b0192018c0328dee83471aac35682a100462e9201cc6ab1cfa066c16680390a620784062807d00ae1aac7278be701ea036423880bb0e0e1c24385880d101e1ffc37787a10e461d3c3c58745033a068c32085b91bba2f646fd8b81065a084412d41a397ce03640608aeb04fa0a020cdc53103c201f4355819b0346123401284448073018401c84870192382e1c086b101d60e725d2c6b30d561ab414e82a101920864739403980c2031435a86b30d56068c16680390a62078403e80570d562f9c06c847101761c2c3ff878b0e8a2e9432085b91bba2f646fd8aed17013776238805707e12e9603e853117ce03640f0805708e202ec38587ff0f161c24407874f0e461c1c40687a10dde03042488bd915d60a0413e819d15f700541f54aeb80ae379a13ec1b30d6a1acc151827d01360284027845e84fb2f9c2388afb010a153424e41a38a62078403e819b1ce2371c7308ba483372f9c2388e5e818b06640cd827d018a068c06182e11bba2f1a0d1cb370d5a068c5e383930646382c5608bb51736035c0b582c31b5e1d8e3e0876305d1068e35586ad06ba37745cd8023054103160ca819900fa015c06281a3092e398c16082e105b638845c78e1b1746033401882a915d6021a731c1a3090e38b6355863c8347031403e86b50d661aac716848d088211141d083ad08d2020c73182c105c238840d18e489cc71aac73e8e2d818a14c413e819900fa1ab47278bc117ce0b841c9847106462b445608bad172a383e1618db0818b14c435586ad06ba398c0118025018603141508e2c84fb066c0cc80570d561ab4030827d1bba2f1c170839306460cdc5c38e6f090e19042dc8e0f176939be17086ad07260c8c02b86b50d661aac5fa80d919a600e45f54cd397ea01f42368e6f19a62e6a737cbf508da01f46dc8bb49bbb01f435986ab0d5a0d745cd8ac105b60a7473882a1170e2fac105821905a22dc401a8ddd17ea121c73a4ddd80ae1aac06c846d1ada02ec2dc87090c82203c24886dd1bba2f7a13ec06100ae1aac35685311cc609f472482e107260c8c19b8e6f090e3a043208d110b722e045d68e0f81ae0b147074e6f80c2398c13e8e4905c214c40cc807d0d6a1acc3558e6f1cf200e62468441088a03241d6803908d139e65f384711cf539be13e80611cc614c40cc8e6f1c8e11c47388be684fb01847318531033606540cc807d00ae1aac1f4847b1cf239fc24b84871d0238845e080cd0062110422284470742022437f86fd0ffe203c3708709003209f405d4e81890e198c32d86ab0d5a0b841c98641066e179a73fc1990a62018473183e908f639e403e86b50d661aac73d848d088211141d083ad08d2020c73f82c105c239947104e7f8d5601f40cc853108f639ec73ec48d0c7939ee02b86ad17822f9c17080d907260c8c19b8b8119a70b2c6694e798d5639bc2438e69171e39de170863c9cdf018435a86b30d5639bc24684411ce211145c783ad05c211a401c80c89cdf01f46c4c6ab0d5a2e545e08be705b22b0414e80d917020a8c6c48bac9cc714c40cc807d0d661aac356835d1cc6391c56082db053a0a8410582191ce22f6473784831ceb0324739c0e5057d39c635686ab05b60a84015848d088939be02b86ab17b22f9c5c0849101b211c416886411cdb16e46b64e6386ba14c40ca819900fa015c35583e908f62e94730849701d6121c7348b951cae)) (q (ReplayFast.packedGroup 6 0x30c5b684f909ce2da45928bb39ac20a7a592c70b0ffe1d14383880d0dde015c105821904a60cb471d8b2496d3015c5b48bb3165605b40a84b6d8e161ffc3a28707101a1d6c37782d500ae1aac3568ba916fa0a8c14f8027041608641298b6d06460cb47028b2f02ba056a5bec2d505c5008e35a86b10d661aac356829d05420a8c0118219057e2df424785550192068c27380e30af52df6383880d0eb60b541718ba896c70b5403e81df00ae02ec38587ff0e8a1e2c1f48aef1702172c12a801707e52bbe03e80570eeb02ec38587ff0f161dd255fc2d500fa077c02b80bb0e161ffc3c58b9516ee2afc5c984f915dd2afe02b8dc293d300e417a83810cce196c35586ad17422fc45608b8b16fa28ec236842709f22fe41a48b3b19c203d41968b6313d2065455f4b7d97422b045c583811c32077c03e805701761c2c3ff878b16de2f9427c819716752dbe1d48ad980ae0faa17ac1df00fa015c2498ad915820b7c6fd8b9316de0bd43c587ff0e1639ac05d4ad98926077c5818ad916de13e42738aeb16ee2e645948b7582da2dc6196883296df2dbc5ec8b9308da39a45ed4b6f87d211d42378b951cd22f9a581c2c705a22de256cc49303be01f402b86ab01761c2c3ff878b0e8a0bd45818b9315b20b6c7004b038926077c03e84f915d62ddc577c19716512bae35582db0c792b6602b86ab0d5a2dfc5c982db17b90bd602b877503db0fa45ca8e691cbd065e07a832d014900e601c819703da0bd456c8009178d2b66575807d03be0d7456c4aeb819a036472d4ad997fe0b3c3558d1117be11f43528aab8d561ab43148a408b8b110c223849e85eb00e40cb8bff0d5607b46888bdf08fa01f45cd8ac1170e0b4c2e685c505ea2f1c0ef8aaa8b8b065c2e24aab8d5634443528bde83db065c0f685c581ae2ed20f6c19717d607b45e3803900110bd602b86ab0d5a2b0416c8193170e0a841c982a305a6082c19182530e8220343ad82e3176907b60cb803917fe11e403e81df00ae07b45da42b58bee1fda0f6c2d51a8d065e01c8197056a07b455582f5019a036418d8e2085eb0ad401c819703da2aac57c82cf1ab6078403e80570d5602ec383870b101a1ffc37d87a10f160c6c5d18e4905ea2f0c2e28e209557078403e8aef0d922aaa55cc4af01912aae6ad82cd00ae02ec38587ff0f161c1c40687a10df61aac6888be517760bd43558e5917f2171615484811c862baa0f6c19715b200e40cb85c515722be435580c7088a0eb41d082c11a22356c0f0807d00ae02ec383880d0dde2bfc55585cd03da2df255cc6ab018e11141d082c11a22356c0f0807d00ae2ae405d8aef819a03643648e5895731b2438587ff0f16356c02b83eb17c917160cb8ad9056a00e455c8af9059e1aac0cb8d111ab6078403e805701761c1c385880d0ffe1e8457f87450f161aac2a682f515de12042208445004a0e8406485c5096218a454a4aff80122efa577c2cf00ae1ab45c18bc3042217341c9832304b52ae601c8197056a078403e835d0d922ae406680d91cb12ae65c58211059a1aac6ad805701761c1c384880d101e1bbc3a7828117762bd415483ad1606116422142f580ae1aac2a683eb093a0e842238442856b00e417a82b50b7b2b0418d8b8e856b00e417a8af91ab6078403e85bd056a0b0416c8e4916f62e8c2e680d70d490ad62de803905ea2be40cb8aef056a128616482d316f10ad635586ad054200ac2218447088a120414e82a30cb6344433185eb1ab6078403e805701761c1c40686fb0f422bac55c80990a9a0ad42508b830b9a2f6a57cc00b179516f617a86ab032e344401c8d5b03c201f402b8ba116ee2e3c16985bd15de372c57c45bd80722e845bb82d31c8e065c35580c7088a0e8473285bc95f31d1416986ad07260c8c6a142f5832e0bd406382c115f22b6606b80d90e9a2b645d84af980721aac0cb8445075a356c0f0807d00ae38cc05d4af580ae07b45eb42f5832e00e457782f51582394a577c6ab0d5a032c06b80cd01b2395c1508023019212045d842f580720e0470c81971ab6078403e805701761c1c40686fb0d920bd2575c03101152ae65778af90b9a1a9217ac07d0d561ab45d0829d05420a8c015821908862dd42238ce5006a022c58141978a62065c17a8531007238da0cbc0390a622fc40cb8b95059e356c0f0807d00ae2bac55c80ba95d700e42988bf1032e2e5416786ad0e161ffc3a28e3717820e4c19180c506362e020cbc0390a622fc46ad81e100fa065c55cc0d717590bd66f58bc0832f015c35586ad15820a845c0821905a62dba062c0571add00e603e80570d56031401c81971a2212342208e71088a2f7c2238b9b07420eb45e9803705ea2fd456c8aff019a1b6416082df176a2e1c1548211050201b455bc9e70ea11b662468e2c85eb01f402b80d908de0bd416082e1178e077c70b42f588de036435586410b72127c671819a832f00e4062807d00ae2fac0cb86d905820b7c17082db176a2e1c5e38b9b01ae08440ef8ab717be2ae421382f49573015c05d8707101a100c3778e2e956f11d46b685c717f91b660cb848700722fac062807d00ce1ab45da81a317361b640ef8abd178e0e4c19b82728db30b0c06b86ab0c8216e402b832f17be37ec5c3821115da35b43a284270ffe1d44143432f81ae11d435241978072) (ReplayFast.packedGroup 6 0x38f438b871d101a1fbc398875303ea06541434aab833200e41ad855500462aac5928af908e60c6c5d182c90b912c9632d86ad0cca0b7c44f8bbf07260cdc57fc51b0a092aae0118aab15f211cc0048afd9c32172256cc0bb18060532555c35b0d562aac160863c9557008c1ad81990d561c445df85c91a2211b45e047118d5639da2e4c1990072008c03e8057177e13e42738b2d178a07740b68d96833300e41ad8555004601f402b81990b9210b457c831b08fa2e8c2b4843b059207540bd806b81761c1c385880d0ffe1bbc3c5806b000e0faa2e4c19906b6008c01c807d00ae172457c847d115212843c587ff0e1602ec0ea8009087517261ad83e903321c442e484750072155401186ab14820b845e18bc1095a1102520c3e91bdd1c46331865b0d560b046f64569978615a45e245c983320fa41ad807d00ae172410ac0bb0e0e1c2c40687ff0dde1e2c10a83ea8b93008c01c81d51bde0b8421dcbc319c22d720ccc03906b615542ab802300fa015c237843b1582172457c831b171e0b3c25187a50f561ffc3c0878b0e220fc405d81991555172616f8a40887711bc01c835b0aaa155c011807d00ae2acc57c84a10b92066405d89390875172655585c8956711bc02b8a4105c216f41f583a1075227a45e04aa9866e0e4a551cac10aaa196c3568665172e2e3c2b48393066e1412520c46f0d56190424ec5b9093922a623e83e900ae22a41d083a913d2172c1f849e98d5611124b8cd4f019122a623e8ad88b9311f424ec5bd07e110ee23e83e90d561c1c385880d0ffe1e843c5849d07d60fc422383a10876172a2dec787101a1e84251435b804600e4247849315fe008c01c8493090a0d6c0048bc286b7008c01c849315f2122c235854b00fa015c35586ad0b7a0b3c454831b17822acc2fc8a4103320d6c05d870b0ffe1e2c29785c91bad22a601c8493090a008c57c85bd059e122c247846b00fa064402b86630cb61aac35685eb115217e449c80bb03322902454c057175a172c45449398e161ffc3c58b6e8b7b00e424980230b7a00e4249848500462be4245848f08d6031c0c886630cb61aac35685eb032e0a7415182f503322aac37dc6ad14790bd6250807d00ae2bbc6b38bac832f015c0338b8d16ee173449c40238072008c061c0d501ae03645ad8ce11761008e011835d0186065c17a44298d5611cc57e8d5885eb1aac01c848b088a0eb46888bcd0aaa155c220844704ee064435a86b30d5a2ea417a897117b6020c1548ce105762d7c0e781b711b90bd601b805700da1bcc3ff87a50949065e0cb80390186122c01186ab08fa11bc17a8afd0d56122c22283ad0aaa110425682cd00ae2e0c5e8803700da1bbc406874113d10bd635580390916155422084ad17f1065e01c80c3091615542ab86ab088a0eb41d08441088e344401182cd03be01f402b80bb0e0e1c2c40687ff0df61e843c58ad9179a00dc5d4849d12e20aa404540c38046077c01c8057018611ac2aa8557032e0bd45ec84f909ce2cc45f480f502da053438b880d0e6210a444f8bf108e62f9c67081f916c1227e16f8dfa88532cc41668b7117010bd601c80230186065c1ae846d084e11ac2aa83810a961ac435586ad05ea139c1ce820519c2227c554816d17e50bd61c086b117b6084e670839c832f11ac2aa855703be015c23a846f17ce33842b48b6117d205ec0388aa303f1030e01182cd03be00e403e805701761c24385880f0ffe1c8c3a787930e360bd4061821317b213e459880f509ce05340b68be881870bd401182cd00fa077c02b80bb0e161ffc38d80390852065c061842d8d562bf20cbc05717ca10b427380f5029a05b45fd40c3807210a401182cd00fa077c02b80bb0e161ffc38d86ab018608440cb842d155b1b1431c4aa99ba22cca362c0571cd910b65f284f91675065e0ef807d032d10a6247849317c90bd601182cd00fa077c02b80bb0e12203c391874f0f260bd4109807d03be015c05d870b0ffe1e2c383880d0dde0a140cd85c117dd0a1602b8215800e01b2109c35d059a077c03e8533085217e42168287050a111c009820f042a084c15186c5033a06cc1bf80850fee2aa45568af5809a028a17ac0390d562bd417a8bf109262bf616f863c95eb008c166807d03be015c05d870b0ffe1d1417a8b8113d30c946b742f580460b3403e81df00ae02ec38587ff0f161c24407874f0e4610a456c40f3890a124c5fc402383be00e403e86ab0d5a008c2108d1109161104222844700560eb407982f51ce20a7c15189e91ab22ea45e68473006e25c46d48b7c93d311f42378bd71cb22bd401b8afd01150bd6355848b0aaa11042108dc708de12b45cb40f389161aac22283ad07420094688838100ae03cc5608e711c3202ec383870b101a1ffc377878b15ea2b645b68b7e81e7122c35584450742108402b8dc715b21e2c3ff870b01760b0436c8df68047077c01c82f513d2008c23e8a3b08e611e472584f917ce2b047268ce101e60cb45b08e031759008e4f482d503be00e403e805701761c2c3ff878b0e36008c5608b9516de2afe5c984f9165203d4273814d02da2e62011c9e900722afc5b1803903be0b5403e805701761c2c3ff871b0046030e02b8b7f09f22c9c07a84e7029a05b45c2402385aa015c05d870b0ffe1c6c383880d0eb60e0435586ad0046)))) (q (q (q (ReplayFast.packedGroup 6 0x1aac356863d05b6371c0cb8d1109f22f045c0834916620d7419689e4832f11b423784731ab21aac23586390cc6196c2f340c38d56364a01cc0c30012030c01c802300fa015c35681971582391419581df01761c2c3ff871b03321b245168b5f06ba2afa0ccc0c3032e2b04722807d00ae008c01c832b03be02ec384880f0e461c1c40686ef032208ca0cbc0c30072008c0cb819903be07740d08afc8333030c70c807d00ae02ec383880d0eb60ba40cc432b8d562be45df8b8f1a221712140c0571acd08ce6f8835a832f198c32d819717c906660618039004601f402b8ba317522eec25081df05aa2b0405d8b790e161ffc38d80f99c4e03de27c84e716d1030e01c807d03221ab406182e107260c8c07b80f9158210b419b849309222b3c5978e0f172503e607b87110d5a0b841c9832300fa015c249849116fe2f7c16281e11b7202ec5f18b9281ef2ea42488710818700e4011807d00ae1aac35680c303322b042168e1d092612342488afd156a2f645ef8bbf172602ec1ae87091456203c2fd86c70e461d3c0d2801301f203dc6b58280833300e40cc81df03ba2bf45df81a189f22cb20ccc03901860664011807d00ae1aac1198bbf16f6344457582c517822e3c05d82110e121b1440786410e461e4c05f8d6705460aa41528af716d6013404f809b088e06cc217827b034108ce01c80c3058e0caa0ccc07d00ae124c2488afd16fe2efc1688d46818701f43558ba31752077c2488aeb113e2e345bc8b0304222ab201cc0230cc6196c1f480c300720c6c39d81978bd6065a01cc0c30072008c02b819903be2bf457c8555032e155c24e4199818606645608e45004600e403e80570d5602ec3838709101a203c3d0879304662be45c78b5b093e390c5e04233818606645608e4500fa015c05d8709101e1c8c383880d0f421bbc01c823306ba0d6a119cba109461b242ab855517350666061803907d2008c03e80570cc6196c70c85eb033208cc05d41998e161ffc3c581988de72e8c7138bba818700e43558e77007210b406181df15fa15542ab8ab2818701f402b80c31bfa08522e5c07d00ae37f405d870b0ffe1e2c384880f0e4609dc0118d6315f60692061c0c30b962c0c1628b7a8b97030c195c07d05eb015c6a340c397462e34738832a8073008c35580c3158200e418d82f503be2bf457c8b8f091617165e085f915050bd601180c3158200e418d8e4500fa015c35580bb0e0e1c24385880d101e1ffc37787230f160bd41ad835d15f22a0c31483f086b7008c03e805706b512863568d6314590bd63558b8f17422a0c3648629173614bc2458b948073030c06386ad092600e457e8aa9157900e624980c3018e0fa432d86ad0cca00e41c983370a1103165ca8b29075236d4390879107d500e624680c700fa015c35580c51bfa00e2062c48d01862b04063807d00ae1aac5c78b8d058e00e605d80390b7218ea061c3e90046198c32d80c30bd60314119c1df15f2065e3558a830c5229fa062c0c30012030c0cb80c504ee01f402b80bb07d2196c33185eb05ea08cc5c38b7b1716122c1ae89390b961bea17ac277032e08cc3cc8b7a846701f402b80bb0e12203c3918707101a1bbc011819103ea01b42e6800315f237c40d241979c32128439d40c58d56031c3568191092e030c062829d05420a8c015807d00ae02ec383870b101a1ffc3d0878b032e0bd45b78bf0832f1aac2e240c587d2196c33185eb032e2e82061c0c700ae1ab424980c3016a078457e8b87176a0e4c19180c50a9e2e6a062c0c70d561ab4150829d04160a8c6c640c3846609dc0618de505962de2061c233018e1ab406183930646123403e805701761c2c3ff874515de03145c042338d5a031c061848d00fa015c3558b6105420a7410c82a316c608cc1628b65006a01b437987ff0ebe0baa119c0c700ae2eb411983a9006a2db603686ef101a1e1c1f54b638d56031c3568b61053a0a8c02b80bb0e161ffc3a28d67018e1ab41c983231b422de25b0c057171a2ddc1628d4681871234063807d00ae1aac35680c316c60a8410c832b16f62e8c5b582c51c290cae03e805716062d82061c48d018201f402b8dfd01761c1c40687a1093e030c2238bc11746112c2248d6715ee0cac5de4b63891a01f402b8b8d171e0b1c5b0c0c301752bfe57f8554957f015c55f4b5f8d561ab45ef8b9b17fe34441ae8e1317d52d6e1d48e38964b1bbc0384afd83be07845e340398e161ffc3c58709101e1c8c297819b00722f02426c84d01752aae1658d6e8f5f2fd43648bf88f331b245c54753842228ac0d081a5050217ec36380f901ee38a2398c80f0f25066602b81988b931aac238846d1b3d0d96192825a86b70694001806c83eb015c05d8707101a1bbc03680051ad907b6027809c83330fa41f583f107420ea44f485cb17e1030e02b87090e16203c3ff87230f160fac01cc1df004601f400a83a9034a0d740f640238072030c01c81f500460b743cc831a804707d4560819906b6008c3558bbf1746344444f8e1d06ca17220fac1f50e62189c004473183ea189c0cc80230d562efc57e8d1106c907d61ad802315f21c440fa45698d622ee20fac03900460d6c2aa8aab0332155c03e80670d562dec5df8bc3174615a421d8d1109f22bac6708de50f5e07545e08b2d171e172421380f50422) (ReplayFast.packedGroup 6 0x28ec011803d00ae03cc04080bb0e161ffc38d8153033217e471f8b1e8333015c71f8b0c82a70f4459d40f380ae2e545988b1500fe058456c40af87d2029c0118e19015e35a40a982330dd6065c0794153814e386405786ad036203f407780270cb635a436d83e90cca054c57f80a71c3202bc6b4819883430a8c14041998cca196c1f4850882a71aac35680c705421712057c3e90cb6198c2f58a3b00462d5c5a68b410b9a02bc1c386fa815f17340408023168a035c02b83251099029e0d0842d0346068401186ad05ea35a46bc81b1036603f471682db014e02bc0f181d904661bac5958b0516522c8c27380331b2a2cd4573817505522c1a053c1a103460bd46b486db0d5a06c407e8e2d05b603bc5818057014e054c5bb8b2716162e0403f8161029a1c5c38e880d0fde1bbc38681990175054e0d086ab0c72068405381a305ea35a436d86ad036203f471682db01de2c0c02b85b90b7a2bb403f82110e921b143e086f70e3e0664598832d02a50666358846d04260662053c1a103460bd46b486db0d5a06c407e8e2d05b62c0c02b870916ee06bc5938b0b170e01fc0b080a71b351c260d081a305ea35a436d86ad036203f471682db160616f439d87230e111cee35586388e47084403f80570b721b1457684770e922cdc58c87c1065a05846d746f3965e1bcc58945bd961a1bcc59442f59606008c5a28b4d16962d0406b82f509f2139c5908b5103c62dd217ac02301022d1406b823316a636cc17a41a3834210b40d083e90b7a35a437586db0d5a06c407e8b0314820b6c0d1871197021c265988b150de70cb40b088328dd7008c32d866503c607641198b230aaa15ac28246db81aa035c5b3874c83470ea423a808116061ab40d880fd01de35a402b80bb0e0e1c24385880d101e1ffc37786dd0e361d140d186db164e38fc58546db8d5a06c407e80ef1ad2015c108801900662c141968d6e83471ab40d880fd1ad22c3459481a316ed16f60d08023169a0ea423a8023168a035c36d85550b7a146c5a845bd8aaa155c011805707d61e1c2de880d169e1bbc670807102f62cf236dc02308ea020416380d700ae08cc6a3462f9bfa38745c6419983322e0c5998b170347058445e41a1892606846b4865b0cca124428441a18046124c11984870332124423580c1018e015c5a28b4d169e2d2c1638081034606842238449089616e45a48ae9009e027c151862e8b97015c59d8ba11716078c1968d7d0b95031636480c48db31ab40d880fd01de35a4011803d00ae020423c85f916ee2c345948161065a052c38e87ef0e1a02ec06a80cd16b2365457846c780462e7a2fdc07f014903ce0638023007a1aac356848501e6122c5a78be7036217e401382a1172d17162358023007a015c2e2807f01761c2c3ff871b0b9617e45c08b310b922c522e5c05716762c7c2e48b8a8b8b11ac063805700ce0d245bb8b2901020cb405d8c031671065e35680c70d5606c401382a101fa03bc6b48023007a171424581970a9f078c59d8b3107a317e459441979bee03642358023007a015c1e8854f00fe02ec38587ff0e36065c02b85cd16762c7c2e4c32d155d0f4606c846b018e015c0d08bf117020d2459883d1162917161f486ad018e1aac0d88027054237dc01480d9092e11ac01180570466125422184471c6a01fc5d243d180fe0844196816107a1153e5d085cd16ed128624586c916a512762e38b54885f38fc58b43ed806639021adc7970ddd0cae01186ab0d5a2d1c1958b8e8693008c35586ad169a2e54195cdc1036108ce0f181e7166e35a45a941a38102015c5d241a180ae0204375852e8047008c0cfc0cb01ae03640af8bb100120b8424389708333036406b8bb08047057c004802302be1aac2358e76818b1aac6cf40398d62084c5ff402382be00240af802300721aac35682e1072603141618199033e121c320826502be0b8401c86ad0726008c06282c30332067c03e80570ad236b45c3419f864601f45c18337166603d40ee80a48333008c06282c302be1ab407cc2e107260c8c02b854e818b057c35682e107260c8c1c080230072015c0cc84870db203e40cf8dfb066e2a8c0628b92833f008c01c815f05c2066424380f90d5619042dc86d9172a1ab41c9832300fa064402b86630cb62ddc2b485e71bca21340cf8ace83331ab41c9832300ae1aac5cb8ac103260a845c182a304160b146c641978db62e2a07bcd85053d008e01180f7001103e616c81a281ef008c01c8bb100fa015c35586ad090e0b840d183930c822e3419185b901ee39745bc856905962ed40f0884c81ef0b8436c8bad090e1aac32085b900ae0fa41d48e8107da2cac3c3880d02d62c92011c02300fa015c5d181df01ee2eec16a80bb0e121c2c40787ff0e461d3c3c9871b032e2ea406180f9158239545c640f997462eec0ef80f916f1065e5d181df00fa015c07b8bbb05aa02ec38587ff0f1600e40cc8ac1032d06665dd8bb10de6121445440f79746077c01c8bb1090e03dc56082df032e397207bc0391762121c5d181df1562008c03e80570d561ab45818b7901761c24385880f0ffe1c8c3a7871b03322ea40618aeb01ee2e346b18753176906665d181df00722ec41f48e69032f172c5c64039807211ac237847308da3564214871108e611bc2368d590b9211ac01186670cb6)) (q (ReplayFast.packedGroup 6 0x204c35745c990221aba2e2c8190d5d16f640b86ae8b6f1ff432740198dce00622dac6e1003116ce36e801880d3035402b80688b630d740ef82cd071516be02d8aaa8ad303d402c8d568a9f19ec35445338cfa16c218fc681063d138e0318cc689c31aac308426780c6099a1b7c6ad06dd137633f84dc89bf1aac30a415b80c2056a26dc67d0b5d128633e85b6893b19f42d9443b8cfa16d2217c67f09c510b633f84de885319fc26d43ed8cfe13821e8c6ab0c250e1e355861686e31aac307431d8d020c72190c68106410db6356837086cb1ab41b643498d0233fa195c0631975008e0118ad68637008c56542f580462b1a14cc02315750a060118adc84f30b846f440699abe01a20c0c061030225820fac5950059026e071809d013607d4104423380c2060c0ad4039864a00e2109c6d7073107f66d3874e83eb1b5c66541af8c46117a038c0d700e1068e6ae877c83431f043bf419f81ae384201cc2d100b6077c01c8e0883331aec1cc4197865220ca0bac7810f3505ce01483e682c3009c0d8415380560f9a07cc3ff0a0903de29987f681e7016c1b240c58d661aac3568299053902ee38680ba818714ac2bd40af89060322053c485019100f624880c8807305cc3be4023807a008c0618038807b00e46ef803900461ab416e8393066e2b0401e8acf01ee1b1a011c0390d561ab401180a71ad206c40148445018e2b42053c0a70047008c0628038804700f405480b50072008c02b86ab0d5a2d045a280af03260b6415082a30726082c6c740af804600f405480b500721ab436380f9168500f601c803d015e030e061831a815f00f435586ad01e606c40148445018e02ba079c03d014f00e40118b41168a0b140538008807b067c01c803d158203cc6ef802316860b0c5a240f3807200f435682dd00c6015c35880f31af206c4077839f03fe03242358153017601fc040834882a700e435682dd07260c8c02b87070e1620343ff86ef0e3636fc01c86ad05ba0e4c19b802300ae364435340f3807200f435682dd07260cdc1918ac100462d34363883516422d146d8846b08ea227c5a5403d833e00e4333865b0d5a00f4160839301e635a41a240f380462d041628b44807b00e401e80c59bd602be6b48ad1007100f60118b45169a2d0401e847708da2d4c2b48b4e807b008c5a680810072015c35680bb1b721c2c3638b430ffe0b843a28ac5072500e601180570d561ab401c8b470e2635a40d886db004e00a407780fd007a2f042228443018e11ac24684810916111c19582a11c8a2f1c03f81e502a602ea01ec02300721c4c5a386ad036203f458881610db637cc01e8081015e2dec5608b8f0c5e17e457c80c501e607945e380f7892610b2079c0571b3503162358475113e2efa057c081004600e43898b470d5a06c407e8b1102c235e40d986db1be622f4378880f0dfa02bc0f281d7178e2d7421d8d9515ee112c04440af8072008c3898b470d5a06c407e8b1102c21b6c45e86ef101a1c5c0778057029900e601180570d5600e468880af158218bc06180c5015202dc0ec8233091615544f484410dd60e842238d6916962cf42b683eb1aee2d3a062c6ab1a22108401186ad01e635645a581b10052111424580c481e71aac02b86ad01ee03cc0d886db005203bc07e8445088611ac240848b088e054c6ba80ba82a7015c383870b101a1ffc3d0871b093e10bc59940f38046015c07940f78046015c6b480f3968a20d45ab80d708fa02ec38587ff0f1603cc4f483a107d503ce01184a116ad030e246842c815f1aac01c8d110046015c05780a9016e08cc24589e90dd60e841d68d6916922d2c01b8b6c815f2c0c35580391a22108401186ad015e030c5a58b7f01ae35a40d880fd0de502be01c8b03014e1aac35680af036200a422281970902122c3d740af9606029c210802300ae2d5c5a28b410dc611f406b81f50c56003c12a40a78d5634440118057091a39c44f48029075a35245a48b4516962d045a1803701ae01b4377880d0e8212745764039804600f4053803915821b1c6b4854f014e00e456086c70d5a06c407e86db1ad237dc05780570d6203cc5988b15172a00cc0b0807f01ee02ec23584291ab62f9c1098bea81ef015c3dc40f3814e00e456086c70d5a06c407e86db1ad237dc02b86b1010203cc05d847708f211b45ff821317f103ce011803d1582054c02b8707101a1bbc07985f907da2c32079c707101a1bbc02b83ed163d00e605780a700461ad435986ad1c3203cc6b48d79036203f401c81e303b208cc5978b311646123c2aa8ce11b2a139c0fe8b3308ca2b9c59a844b02ea22aa01cc0a7015e386407986ad036203f436d8d690e22029c70c80af01e603dc0cc847708f211b401c8bf8833309e404086ad036203f407786db1ad2015c05d870b0ffe1c6c0cc80810341066602b8b2b161e17245bc40f78d5a06c407e80ef1ad21b642e540f380462d5c3638b45169a2d2c5a0808108f203cc0f1823309f22c82079c0d70046015c35586ad01761c1c385880d0ffe1bbc3ad874501e62c841968253041603da079c0d70d561ab40798027176503ce032802300ae03cc7028069167e00bc01b8219005a0eac5a440f380ca015c0ae815b0646379c12940af814e008c01e80af15821b1c6b486db0a9e37dc36386ad036203f40778d6907d2) (ReplayFast.packedGroup 6 0x30d42248c308897112c2268c70976b31b41948c8a97672d342b14bb1895a15ea5d6c3830f712ea61e185a097471bac26845b789a61bac2db4ba18a9211925cfc0790a3e0ffc20d4b9b80f206325ccc379172f0654308870b1a891dae36c876a972b14fc28a8ae89727184437e81be971f16042d14b8d8a1e2e2e25c84d2970f10943004b858b8a1b642d04b838dc217fa5c0c27b15632ac42ff47eb8fd60f425bfcdd30d991ee61bb87b896fb153429b46ed8dda134a5bdc4b915772aec2de4b7996221342402c673100906e60dc8c3896ef18a42e5882316c91ee613d87b896eb0894113866e96df19bc113837296db11e45b5c3a90b9a0fca5b4c12f06412d9e1b581a896cb1a2c3664b6384320a5a5b0c81f10012d7e1fb802c96ab01845aa4b5d8b02169a5adc32b04dd2d6622584491841206640c83ea82db30a40b68c1096af0e1c30d843c96ab01942804b5381d6038c613435f8bf20d7a381c2a90e052d4602881428e07021c3818ac2969f17741334b4d8df6183a5a5c2d9019103d630d84e081e303c407a8c1295b3016456c4b4980aa00b25a3c0c1017e18f25a2c62301220aea141c2c3041e0a941414b4388fa17041f94b4183ae368c0a84b3f86d6347a59ec5ff16770e0413b8364967319143654b37871a0bfc1b24b358a9202640e94b3388921582598ccc30d9514b6296854e90870e044214b2f840a0e7a596c57f0b452cae3e785a29653158c37d8826964f1ec44124b258482343a591c12b06392c86099831c963f14fc4f441478a7e10a20a0c1470036050258cc3d709b52c5e1ed84da962b039425a4b138b421c6c3f34b118dd6183a587c54d0ac52c3610286d70af52c2e2a887cf0b4219242684b0785f20c7a582c2f906392c0e2c482450a652bfe34c850895fb0bdc56e4afb8d320d0a57cc3db15ef12f42164af187b610ba577c24906412bb636b857495d701e40c74ae9897a1372573c52108512b7634c815706852b5e36b86810d852b4614883728ca71b5c3294acf8d760e7a566c7c50ac12b2e1ed8d1a958f03f40d545398a9a14e2562c51f158301e420f4abf89722af63dd8abb8f62134a3d1c6fd0c21185630a87a2956f09041a44ab584822032559c58d0b1600b2558c6c70b912abe2578464955b19443614aab8a4215d2551c29109c1201640286a295070a441b24a4185f20d921b3c2f106cd28ee040807f1457160430049e98dae1b0a29dc4b90a75279616c836b072525c602d878f1b9235ec5c8800f04a9258604084790e2124e607180c8917b0fcc1ad806c915303ac053489f80b21cec6818230909b0b1c1c54835806e208606b806c903b163c1b8481b8e1e06841c5481986b637fa40bc043013908ce0818232902b188c2334579864e052a2bbc5790d7615da409c15b09d6063a2ecc0fd038606a21afc2a506bd07d62cb81f48ba7174c2ec866e876f166433743b5876e0ed433748118f220faa116c22d04a9203e39187bb0a691f6e0ea87da901b0bdc68748078ed20c5a3ffcd8b0fe51ff637c86a909451fee30d84de8feb162426d47f3864a16ba3f8c0610191033606680311bfd1c4e10782830e2608d23f7c13f028e03fc68747eb8c7e18f42c784de8fd3145c25e82228fc70e8c1f547e18dde387a3efc06104f11f6e01881b700d11ee63dc83608fb309543ebc01707e51f4e24987ae8fa30cec199866e8f970b142e186328f930b8467947c1865215a23dfc2f106c11ee62dd85c88f6b0b142e18d0b04a91ebe170863e8f571ae41cf479f824608e401647598b8e1d6467a479d818e0e4a3cdc0fb02b51e66170803c8f2733e42d3478b804e041418e824e8f0f279c70f478588de1c423c1c61d05751d3e171874f0ebd1e0607582088eff09fc6ff477d956e01b21afc07f041e0d7a3bcc3b1075e19ba389c7130ea11dce30786fb0ac1026e02581c901351dc60ae8e1e868f1a641a0433f867e19841a3476d84b21d666e283f28ea71a841ab474f93ce01b2038c05700e10d7e161835e80f701ec6d5474d80b635b23a4c05b10990cbe040832e8c570174315474580fe2b323a0c4711be91cfe16382e88e7b02045ad473b88ee36f239ac5491a251cbe3568d188e5b075c701419b88de066a294c67b0a5101b602b806c80df015c03745a58cea16922d3c6750b4d067603e819c84a7016c129408b80f6022a141c07f0505069603e81a487df01741f7408780f6021a1f5c05d07d50fce02e83f287e301741f8425780b6095a12dc05b04b5095602d825484b3016c12c414d80b205320a7c059029d054602c8150829701640a5408980f6022218bc679062d135e33b84d689ab19dc26a44d38cee134a143c07f050d10c6040843089a319dc26845a98cea16a22d0c6750b41168e33a85a28e47201c3fd471d900e1f6238dc8070fa1172e40a85ca8b6b1ffc2da47178ffe1f7a389c7ff0e7d1c464068e248e1b20343f5470b8f061de2384c7830ed91c1e3c187588dfb1e0c39746fb8f961f22379c7cb0f7d1bae3e587b48dcf1f2c3cf46e38f961cb2370c7f50fd11b763fa87da8db71fd43ce46d98fea1f4a363c8210fc51b1641087d68d5f1e043f946a98f021eaa353c7c10fe119963e087e08c9f1f043b9462f8fde1dc230bc7ef0e6916ce40785b28c2b203c3c24613901e1cf2308c81d0d5d183e40d86ae8b97))) (q (q (ReplayFast.packedGroup 6 0x238a74fcccf0d453a363268e8c9d3b0bfc5ee4e9b87020db274cc66b06c93a5e2de8e8d9a4a1c6c18b8e8d0b4d3a561df83ec9d27163411d85329d230a3415e4e8f8d2a19ba746c3bf021e0fb23f3ce4b15251c763f3871d0b9d37b66f68d369ae335c45b24ba39c9635c474047d597461f52745c22f12c93a261a788849d0f0f0c5bc4cdb8d5a336a742c1e90aed3a0e30787f70dd60c3c2694e818c521a2c3654e7f89722de273ec34d128d39ee1e18b0a9c870e341328e42967712e42c086850cee372c2a687bb0f7a1bcc39186e1104e0bb45158b3b1a6d39b61bd8e6c9c0719dc6e58e0319a939e62de871b061e39d65e887f69ce701e420e4e71810a0702737c19106d939b61178e289cd7194432a85e09cd309dc5154e658cca1e3a731c64d062d38de71b87d49cc3346c59b4e5f8a1a273272ec69706892de633b8b789cb72cdc1c68d789cb30e3c0644df19be20c5a72bc62913b935e668d8d789cab0d344fb4e53869a250a4a6c34d1299393e2e286e11c9539361a689409c97160c31485fc98f31c6c63c4e4985de0c5a723c2ff071a0dba722c38d1c871a5c6bc4757810a1d5a026c04d013938ee71d831697bf17b45ef4e4184ca179a71fc245057138ee32684d49c73039404e4e378dd6135a1ddc3bb0b3138d613a8e33902e0afa4f7c34d13dd38c615f881704e538be1c683989c5b2c4426b443f8766122421f4e298b02389e67c85a297cf16045f34d779aee1402712cdd119893886222848108d1232e1a888ca8f8f158c3e386a29c3b00a42224e1b869a285270cc0fd02792766339867513b138562a283d504460fb4293813c9c27009c01482a1018e1112566c75d159938460c881ce9c1f130c0164e0b89ae134418a8bd09c13055c40c45a5933e0de4479435586aa1692703c227043214ca701c4b90a1a372c6f7cdef0f7538061be89289bfb13140164dfb869a27f26fbc6690cba13fa36dc3d70db537d61a18df3820606aa6f8c64d09a537be3d8831309a537966f28a84957b372c25c850d157937b61c08de783220dba55fcabf1b95379666a8dca9bbf091415f4ddd8a9a29fa6e8c62913b5372e25c85349b8f00b41838d29898a19ba29dc4b90a7634a42684dc581f60d126e1c4c502b22bfa6e0ca970a9a2a126dfc0df17490d9e1ba83669b7b12bc0764db9925204645374db58ce619dc4de490186ea0df44804db3869a281a6d7ca9714170d345054b4180b22d026d6c37506fa24226d5c5cb10062f4a6d4c8f906f226926d3c2450941368e40186a29b4307a41cb49fb869a27ea6cfc34d11fd365e1ec84689b2b1434287888c810f0b1c043479f848e1e7a3c5c0fb0f1501ee068807a9b271acc04d4d9181be0ba244fc1e5113d067e162819e9a730de469c4cf58c3a33d20d2c1e103492f7633f8bdc8af3078c2bc4745859a1d123a0c0dd0e81363e06d873e8e7b11d439e473b80ba1cea601c53f15cd2d3e2a48c028da70b7c5a745298da614a2668c2d719a13636026824e9b1317343154d858cda0dca6c0c2db019135f61c08d2e856708bc15947578eae0aca6bcc2ff068135de5e581809aeb145c21448198a3e1402035c06b0002004440c4d6f8e2200441f54d6d8cd6179a6b5c5890c3214ca5abcb5709c135a606b862a9ac70be41b74d6187460fba6afc0e5014118ae45e862a9ab701440a24c7987862d720ddc37d06fe24f20dcc1bb037231e26acc53f09b9355e46688ab078622da6a7c55f0945254e05c80b704a6254c0a8481781c2205a6a4c66f0ef235162c9802c9a8714344024d1d86e60e4a68dc21f1a39346616883250e910f1e020859f078d344e24585549a17186c2ca843706e133fe34a85e08c77085c13346398c72031c31d4cf585220ae2679c9e904111d562e6875499cb15240e94ce38a8a0fb2669c1c5013930de25c84d0969b2d342b241bb837606d461b4ccb89b6331e33483ec9977171c16280db12e20fcc008801717dd322e196872c98e308341294c6d80ca0184334865d0a1130e6108874c85970b2c67a4c358b0e14ca2f4c6690cba14122f2c5e90cba1792618c6850d95300e311809908d12ffe11785a8917b005c00288bc97fb18843614bfb9c0e0b9a5fcc25b12a608c2598c06300be09ca3e1cb310f851a4e3498d2697eb01940318bf38b0e179a5f8c60b0c1a1782426c1d910992fbe162874c832f05ac0cb462b8c560952554c2a105fe0dba3aac2d304a91c9e31a858f0bc11c0e16e8aa88e03030405f8640833b07646c0408786ba0aa4043819d0006004c38140878e4e1c943aa87010e8a001404341a58a620692381c2c30e052fae02c81e50e1d2fa60f1823096ab146c2ba8b5509652f9e2e286e10bf92f9637087bc92232f945f3885b022e24425f3c113023222ca5f2c88511ee04544da4be38d5a1b0a5efc6870d452f7625e8bdb8d3219ba5ecc5810b412f5e2fe8d710d95002e355800b05c218ea5e9c6850d452f4632484cd0b4d114e1bf8452979f1b045e6c1cf039a012c04f46db8b0e136a229c0850b8a1b6c2294bcb8d3213fa5e4c6bb0d7210d42324bc78b022c4c2fe45358a9a14d25e2c62301320aea5e1c3cd07be00b20b9c01b02e52f0602780a28d1f1a3c6934bbf84820ada5dec37f0b9508b6116806c977701e413a4bad8cee0bcc5d64bb98afe19d43fb444b8896) (ReplayFast.packedGroup 6 0x208c36382b31daa283c75b8a92856334b4158898a85670bbc3468722856339a43dd82b305fe0bb469686751d7a0dec11785cb0c22172441187090f6e0c5c087811705622a1451088d50a9a2df469781fb07020e6c35d8dee856308bc33a837b0b8a1b643088709062e2f440d985810f661fdc346868b140a0ac474d85f916710ace73487bb1a5a19d415989e1150a0dec2a685cb0b92208c3db8b7d0322391c1b78d7d14410ace6968675036616041598b3704ee346c1e2837b0b96172469d88230d8e3b5415843c59c8e064459b827713922df43de86e10bfe391472b42b38b0234b433a81b31d7a0dec11785cb0c2217242e28d3b10461c243db86c70db23b5415882771b9e2814177868d1cea0c5a158c22f0cea0dec2e286d916ba0f1430887071cda0acc15880d101121bfc38b85f09d7b34b44f14eb1821e2bae28f8aea9cdf0ffc20a4d3b8cea3ba43d9822f13911f9e34c8d3a8f7734b454c8d2d1cd20be45918e6f06921cbc0c88b7d0f761ec43f388d69cdf34b45434e699a5a29ba726ca0d069a2742714c0790835333e06f8eb08f6719d43d949bf8d46333c5c7496f937e0dec4b74e21804e3b8a708c09519c937be0c881cc96532ca43674dcf8a9a0d941b983810322375c32385369673153433b85cb1b9e208c59c4c799c2231e26f2c22b1a1d373e2a685cb0b92208c3db86c70da22df42ff83811cdd1f0e3e185629b0b16042ff4b6f8d5a2dbc68b4cf999f22f625c1c5c50b022e0a66cc3d9083133561fa83bc99930f547694ab9894e2ae263cc62d1dc91ece63c85bc8a7710941e18c370a761ecc0c886e11cd20dca599c6751cd92b3633a8e289587140c282848f0aa92af64fe8a75869e22da52ac4c307ee0ef2529c2f9164503de69680f705f235323f3c7e7171911062458440949f092424e4a4d898619ba505c481088120962a684b905f2143450587bb104a2df469b81910702358a505c7b10fce134a4fdccd51dc927ce3db85368fcf043c18e462d8f761ec461b45f787be127224dc3d708bd0f8e2e588230da103de07b89c701ee0f8c4f144998b0e2cf21f1c3e301ee27440d989df0bee26b441d819d884a143425c854d1b962af44f986f30eba20e424c849b104e1f1469b8c310ac618b40b8819c8bef3bd44dd44f1822e2e3207bc3e30bee2a1c07b837b12fa13c44b2475187fe1072278cedb131103de3a889fb14aa142c25c86790b92330c30786f30fce2df407b860f0de62df40c88a0b05fe0dcc68d8eff0b921b1c33e86ad159a1a64529866f09e229323f3cef50b921b1c30786f3149e29d42128cd903221f9c2a58a4c94ab19e42e48cc30c1e1bcc54b850f11aa2df42a6819114aa288469783811d89295617f869906e6346c69d49fb8ea219e430786eb0972134c0878e7f077e172466186f313f62a645be81911c420bfc07bc0f7141710946e549fb9cfe183c37d8a9714aa37942a68b328ea33bd433c8f0114bd17de2fb89fa8b6b083c2da8751158527ee75d8ece8bef0f8c4fd8a0b199236142fb8dcf084a380a6e7c37b1299361672381911bdd332650581b306b2143425c86790c1e17241a686eb0de6330c2698b7d0d0a15340888dd70d960b546e74b3d87fe33fa505cec91415293677f83ff0d2a179c27f8d1b1b09282e75e86790b921b1c30786f3141612e417f8e47166e064468d8cc9159a29342c38a478d2e291a566cb770c52160c59e4a0b9d76282a523c3ff0bcd27ee5238acd1dea393478189fa9c9b291c5668ef51c9a3c0e21286791d360dec4b54e4d85fe19e44b4837b0d0a15346eb838106ca346c1a34a479dea291a566cef514b927ce2a68acd0a6917de1bd8e4c81ef19e452a89f31d361a342a682ef01ee17dc3654f0194da3ba45244e219dfe1cbc68b843b003a1b047104ee5897214da53aca4f1dfa29d46648a969c4307340e880e3013d37be25c850d1bde2df2636c4b919912df625c8b7c9633092c25045eb8d121a1c4fc43e38c3e0f8c77f8b1887c7187c1f18c6d16310f8e2a4861f003e02541f18e2089e31a542aa84f1092617aa636c1a70b1a162c67e8c6d1dc93bfe335858d1a2d3bf653a84b914bd3bee77083649df3018402f818a9def0d344324ef587b635d2779c34f11013bc62f385e104c618f2777c2f91ddb04e418e4eeb9dd6222a636c55518d93bae1a789989dd3109474d4ee79dc20dba772cee1005a3b8e0d38d169dc30c14183802c9dbf34447564e219c42119a76ec24b09393afe1a68ebe9db719e42128e9b06f6262a6bac4bd0a8e35d276cc4bd1ae93b5e67b88c09a931a546a44ed58b0618a459e8b649ba7374c36545258a4a153a737c2771cdd3b4e2a3812d0a4e10ba768c69704ca161c2f14ecf869a280a766c1e91d970e041cb4ec986f625ea763c1c5072d3b160fd83968db7187c36d4ec3869a253a74dc5c90f6e1714370854d0a7214d40c886490c8e18046eb82771d353b0613485e49d7f0d444494ebd869a2832751c2ff1d453aee1c68d79966e1a646bc4d498d5a00b41828d489d7308bc67d4eb78d2e396a75ac38d07353ace0c88e469d630b246b34eaf838606aa756c15b0a113aae2a68dd69d3b1ab474e4e9786f608bc74b4ea99a4a3a9e32583169d4b0dec4754ea39af20d92589c5811c9617b45894d1786e6345c1b7489586a22252750c37d06f6)) (q (ReplayFast.packedGroup 6 0x1a6452642f58c5a372a14cc31b05ea0a62622c6951a5105860b0829697b7069c09181d097af0aa4622442b84f60d8217ac19308560aa417a4bb1875a00b24aac37b06ea25525d2c14d001a1c423dfc3750f7d2e8603081071c1d2dbe336831c96771b3c69789c0957b19e46da4a8b8cd617a4591831d0246056a53bc2e10c8129ce17b8bda94c313140864a13875627fa503c6991a512806091802c93ff0bec17e802c89df0c044ff44e589de1394337418782aa061a4ffc303005927de34c84c5060619ba4f9c547197e00b409284dc8da31b445b28a810a9a2a4a4eac0991741273e0ab833e93831a2c50e406b80ba01aa07fc0ff020219ba4cdc303068120562a48814804b00944cac2911789009614885890c3a137c270848d129a10f40128e5906da3b1c15d49778f5e0e5a2a1c54313d1253604682ba92930dec75c48cb87ee1072461c34b11ad22560ad8504911317b44ed483b930a08bc4ee45fd8b0217f2100c0f70dae080475a48298a3639ba370c7bd1a1d158e28d8bb08963262c11789e2895303dc1e2c6d70fd90e264f985c88617262c1bd89e2818712b406142b3896212a406442b186a2230a0cec54709b903de0ce80f7056234b4547830b033a03dc1588a8b12ee34b454786730566272c1bd834d0b96171450388230dc20e3476a8ea30d2e2a22185c2f905fe36cc4e542b3833a0ac407b8d2d151e3aec5918a07069e230a158c0f7033a0ac418589d5056634b454f8cf711950c2e77782b381ee067415882b31d76284a159c0f71a5a06741588a9f14c229dc412834d13a90ac61598cf701ee0c2c17f82f9056206743fc42b381ee0c2c17f82f905da0ac40ce86850ce60e242b184b91052265441d82b31c050c2e75d83c501ee0c2c158819d19ee1fe241dc94906f62652185cebb0562067407b830b106f2854414c34d13ad1fe63fc889513291fe61a68e888ac739544da438993fe0d344e0430b81ee06741588b2307120c2c1a7882511650e264fb882513fd0c2e4ff834f11750ac60ce8d2d01ee2a820cecd2d06160be417f819d056236bc4e742b18ac61fe41588547033a0c2c17f82ed0cda0e2473e47f99a5a067418582f913a619b4158854712fa0bb41c442b18562067418582ff05f239322b1c19d06160be44e8419d861606742b187f905fe20a23fcc5630ff2067418582ff1a5a28841a58cf711a920a64a6834d157a28023fcc30b033a0ac42b182ff069a287a2b1c30b05f2277c0cec30b05fe0bb43368837033a158c4cd8cf71051158e0ce883706160bfc2b1850d1bf5158e0ce883706160bfc76188891d9d06760ce883706160bfc17c8307133233dc7798cf7098e0d3c28b8562833b20dc18582f9107a20dc18582f905da29cc2c086750d0a271c4dd84b90ff2200c0fd854d036626ec41d819d16de26b2539c83706160be417f8eea940b110476f483d8a1a26ea41bc83d0562151c2c0830b05fe0bb43368d2d1336254441b89750a9a1a343f48965084a2e8c5eb8a051309266e2a38388907b0c2c17c8d2d13920bfc4cd883d0562151c2c0854d0d1a1fa44d78425174627745eb8a058c4e278418383050cd6198409b802d0f7710042f043898b0219d474b430b9d760c2c67b8a0507123afc3dd4a05871234b454c496f8d2a19bc2dbc5911a8914de1c08de70a6d0c2e1c48a9506160ac43dd8389140a16da185c2b10f760e2418545b79d7639f2185c6850b0219d452e830b14e612e4741430b86120c2c189896f097216da4dcc59304be179a3ddc7bb071227424c4c511118d1eee3dd83891d762c8c506834f118d1eee1c48d2d13a63bb415843898f7626241c489b90a26143459d854d174a21d467b8968974b1a1433a822f06f6375c2de860f07021c6c379836f032214dc32486a10b452cee3dd89b90a1a144c1c48a05167633dc75d8e5296773aec77b4b138c9a14da502c67514092af62a6837b069a37541c08d79143d26e61c489890f7622241a68ebb129d22262a6867506f622240f48bb28e731aa439c48898a9a0dec7658dd490530d4477b43898f760f141c485130a1a20a44448cf7137120a64c487bb078a0e24289850d0a1638842b18cf71375158e43f88290cfe151c25e8ae90fd210a409b887d077e0f2c2128b131a92221a1c4c3c50712277a29dc4b9084f200c400875d198637b429b4389871233dc3dd83c51d763baa1c4c9890f760f1475d89991dd607ec2a689bb107620e455e8b3b0a76109c5b788031002202c3ae8cc30df62df469b85630ac207541c480dd17492dbe2a48bdf13b6147c1ff8079083610741df845b18f12ce61a7888a957b26ec29d89ac940b1a8473649899d761eec1e28ecf138d1eee1e28d2d05621eec33f84bd0a8e19d42a689e3131206444c5822f06f616f430786f3140a14da4c4c67506de0dcc5b7838104ee1a0c34a86cf1bae208c1bd87e5131226143148d84941f152c5d94a058c923a323ddc2b11a5a0f144e487bb1d7628123ddc34b1dad0f1677682b10f760f124f0c51715d11ef611c824700591eee4128ebb1646280c1a788be8e0f1a5c13286ff8b220fe42f343c585623aec5918abc85670ad459c42b181ee34b45508d2d0f760ac454b897d13a60acc1bd82ff141e1a3417685810cea3bf43fb42b39a5a0ac44be87bb13a60dec54b85810cea3bf42e585c90b7a) (q (ReplayFast.packedGroup 6 0x13e46084f639c3e30125b8cc1102da2dc27b0cc2d1ebf36442e0846f0ebe37241f84f5d983a0b2406f8c2d0ec60a163c786f7050a2d0a711ce2300d93d6e2e683a308fa0fca7accd0f1a663d5e028813e8da31b3434286d09737147c5cd45d18a1a250a2dfc57f0ba1035606a85be92cf18ec13a487992ce21e27aac4fd0cdd3d4e2778afa9ea31a642814f4f9e9e3d4446f811711b13d460898115125d3d3e435884f0232218a62ec54908bd11367a78c5d089a309a7a7c44f089230927a6c1d702a1353e2378d4e9e6f01541f3404f809e19f433f8f3680a7014c0a24f37875a3cda76fc4491dbd01be68086f500dd1c16382849e98d700541f54bb598d62ed2593cb27186d3d2e10283969e930efc73f4f0d87ae3c320dcc673176506de0dc81b69a730f6c76c47a38f4634e26f7cdef10452f9e33a8be69e8f198433585e09e8b09941394f43977a208a6efc6211bbd3d06335849c9e7f10442504d6d8cc235b279ecc170b3e308279cc61f09b53cc609081550a32062a74fce9f17b13cbe35b839e9c830b8427046578cae26f2464c9e31e4e29ba328c6550ca20ffc72047ed8bda233a338c88913ad195e1e189ae89970fec282441d81b2035c5d743558916124c1b8430f9e72195c79783550fda045c79e81170996133c285830f083a0c54798441d8cfa1074464430f8ce20c3c33e88cc9e7b19ec46b4f3b85be09ca3f6c67b0d02278c340867b1b2a1adc28887ed11053ce6797867f0d023cec0bb8f2f0cae142c33e867f0ce222cc20e88b510bb0c4c79c485785222cda1aac1771e5e1a044458f2f0cae0d5408c867f116d0d5633f86810cfa2444285867b0ce2215c4308851099e132c20e885d061f1a1c2bf8315061e0d525aac6bf0d6e2d540644f3b82ee21fa798c31319f53cbe03c8273021e142c7978079031e080c35b8f3101920b741cc4f398afe0c547134f3788b20f9a22dc45b03d93cd608c89ae970b15fc5c24f2d892213fa32bc50b0cf61a04796841d0cae3cdc33d867f14dd2d562a98b548caf19f479a85110cae233252dca5b0a2622d279bcf3713c5231628685111189245e48b811711f5195e79a85ed0cad262628689889e6f19ec79346578a22233a20ecf2f0cfa1954328867f0cae0ffc2f085e70a0a13fc13282df0926056c00d8029019201dc20e841b15720f9a796c6a11e5a19ec4948079021e142c7954f358cfa19fc799ca630bda299a798c6510cae0fec27f848508393cbe328865700c201942824f2d8cf619fc3408a6f0232278a795c1fb031d3ca613082729e4f045c46b48d191a2045c4ee4d6581be3592792c0ff00592c2e5858da297eb2fd41a04f23848a3c8631085329e3f039c1044f1d8a8a0f842144db59b6a00b2633c1dd03aa07846334f1b81ae3bba5fdcbfb1c093c6625e869902ae1412763c54d186136be2a38ec68087010c6d74f17972a14fc28a8f1580a610a2789c38305e60d82788c15703153c3e2498e769e1b187c2504cb38a8e0fb2168c32505a132be24283970adb15b42aa42d185a20962656c5c712e11db62e382d10ed931f603f807d18f9324634a89b90dfe00b2647c47d1b113236132826c989b15142174c4b9896323c65685cd1965312e6258c8d0b823242625c5c70b8632ba0dbcc29189606dc6264f0b804e04f2784c0ff02793c1e5ba82969e0b0aa416182e29e072dd468f4f01875211d41f94eff8a42356277ec34d11153bde5698d8e9de70cdc1cb4d65859235946c84eef85860ba2776c2f700a20c724b8c97107e6004400b874c8ac311fc23985609cfb186473e4eeb87321ae415c45d18bda1742774c15703193b8e06b874e82a701540a9824e9dbf11b424f4edd80aa093a76dc9ff005a047c18e4ed780f23932769c675100a19147134ecb8266149c2164ec9827234ca4b3c96710de1434435487992da25f4287887892cf144c28889669d8f32fc2144cc58c4e3312762c24910193b0e26285049d7f0cac1364b1580aa2ec222bc45716292e0e33a8b829ad30b146b44d999152366275ec293051203da75cc0eb1b49385e02b8e16878f11241e34eb7865216ba74dc47b0fc5029e074805f014d3a5e16b80c89d1b11d41d483ea844f0a7414b822706e13a260f28230960718745814e7d8b12138258bc6190b122c5a73ac6f51bfd39be2c78aa29cdb10841b84c6b864e0c94635453b8a9a14ea734c66b0cba0d12376c6ed0d45395e04e82be998f1884663843a9b4f2a8c1488e98954718745514aa985b62dd45544d938d7a364a6c8c2c91b21067e194819e902b026440a4b2f8c42369a11fc621047d276633c89d8926f016449b44638dae2cba230c4630d82118272ac2c70e1e2b4c39f4e53808e34c2726c3ff0a3e1072722c6750b95388608a8aba9c0f136c7498bc29c0703ac6f44dfb8a4635626f7c3790b951cae25c811509a61cac69c4ded80f2055c28f818a97eb0c0c180869717ea161c3838bc31dba13ba5b0cb6117a5379e2a68d2e811b023415f4dcf82b217a26dac4ef140d36ce32f8661021918b6770802d023a069c262862c9b5f038404f4d7d8b160f4c26d408781a2021a6bcc66b0cba0d0a6a4c25d045135162ed866e9a7712e426a4d298d2e179a11fc58d047e14ca5a8ce070541074e0e981cf01fa2d4263cc02d034e3b9a526c4c3077918b60aa810c8637) (ReplayFast.packedGroup 6 0x18bc2b481f306a60df45c94013985a004c01e8c2304d2305c1e38c27002a05420c1c327182100560098269182e09646108041007a308c1d181fd185a0f1c613805d0e2e307c28580151822060c0ad823301de041c609807d195e30ac27f8e9b0d2a1e2419585b3041e306a00ac327002907f612c801304c200f46118c2d04d2305c1e38c2700be30841d18f7e82a3104c6144015802a307201ecc1d002600f412c8717183e05441638c2108d6123c24184891856309c6128461089a079c04088451b7d05460098269182e1c5c60f82c701ce017c0648e9704c2306c11982a5041e304c17281fd0e8900f60098717183e30b4608803d18561d646148151064e082a0a8c0130eb230a438b8c1f0ede36740f1832702de054201ec0130e2e307c01e82578d9230ba105c16f0ea500f600980e700be0b7c01e401385a230a4009840d1845004e1688c290eb230ac2088c210416306461680e700be171c1d1847b07e61e3c6e48d7b0f4a0b2c60d82db002630443f88e03091a309c6128c1d01be3b7a009cc19185a171c1688c29082230841d18759185611ec1f9878f1af61e34680832904ae004c74442d18416306461680e700be096461082d1184e121c1698c2307461c3460d8b4b05b6307c45487f11856304423d832d0ed91c3660c8c2d05a6308c2e382590dcb3084165874b0f223582169ce6505a3082c61680e700be1b9461184911b02306c064820b18320b8460f8c1d01be0c9439f8d090b5d09662088c29185a103c2038c270dca308a105cc2d183230bc2e182d3168630a460e86a10be21f746c5870d05a2095412c8c1f041617d43da4b43985a104c2068c271686308a732c40b184d1c5e16e80e700be09a460b8c2d0e2e03246118e65090e309c1e3c3c70dca3da2732cc2f168617046138413090230a461286a11d1a39942f84f7f9c063d9c617471780be039c16e80c90906309c2478c2b08d6307406f8bf90d42156425187a50e2e17cc13484071e793df62048c269b031244073805f1b012fe62068c288f33171c2e18c230f3230ba12cc0df184e02ac065805f0596096460d83250652307c6088b4b0fbe120c6178ccf1845003e0f18059065a003c5c880a51712004c12d400f801a003c5fc4d9185ba364460c4f7b83ae07647b1cc11066e307a5fdc15d02ca056c608470185860a945fd461583ca07840ed8c1118263054119861518090fae16e8ae515c6009c08483eb0cde281c34a826687d703bc013814905ba018c32e85d504ce0c8c7bd814f0e4234043c886f51ec6308c6e187c90e02181c1f54f638922032403b80cb1ec53dee608816f02ce05ac6148c15180a1d64073803d0a113de63cb8d9d1ef20c8c19b8c1102d605427bcc4e30656308c7bbc5b907e103b603b80ec9eeb13e46154e2b88e238aa7b9c19718313dc62fa82a0974b1e943d08d5d1749388e19183371c4630420d4c1b303513dbe0ec82c70e210d6e1f9835b1c3d3d3603f82cd172131c61628c1c98d708341708c2e96931de45a44b4180c62b945718e051bfe305c0178217006e00b43bc8c2092a705fc3f1475980be039c2088c21081a104c6118c27074611bc6168b430926032416082db05be306c3ac8c188fc713ac61446af8b8e30b230acc1d01be00d403686ef0f2e3d74617848d07d73a34612420d88f61abc6154015841a30640b783eb002a02e416182c70592306c60f8c2f1d1a0fc461285b90c16123453b43eb80c61e343c88d010df23d340a78151182a000c05481e303ca37fc60f8c2b180a0b7407380a70f9230b45a18c26802b083460c816f0c2a301406b8e050dde36740a78151002a02dc1f5461582de185423780df07d600445a08c150dca30b230acc270c2a11f423d8c2f18560b7c35746158fc6103c610420d82de0b14194820d18e2254c3a3874b1a021e44635814e878f0e8c2378b430b3e307406f87950b8e306416f8f6f091a309476f8615078d3dbe073805f01913dae06c806c8f2b1e541f946e581ce017c37283a9184a2d0c7b5848d1ede171c60c82df01913dbe23783f0968730bc7af8c1c8dcb3dbc61785c116861e3c33286e49edf11bc1f58f6b81ce017c3c78d7b1ed637243d2846f092630ac2ac8c1d1edb037c2514f6b81920b0416d82df1836306410885c704a93da6614841118413d9e2e08f3d16861e5673285ee8e7b0ea439e87951b922d0a711c1670ad11d3602d8e510e9a05d400b8430987301fc61c4e0d80fe020460d8c2509022d2a667cc2d0b9a11f42098c290d4217c43ee87971b16333a6c8ce0d0ebe3642706c5cd08fa37245c48ccf87e61f2e00b87548d5f11bc0538c26853702a42e182cb0e961abc3da85f50bf23444612420b8b860b1402d820b001e005c002821118360b6414d82a105460dac1738c130ebe37244f38b4300da308c60287cb185611fc0f08d168f97019416c848f014e2d2c61380e708e6333c0ea8c148f6b0b143e5847308fe309c61587b5000a084460d82d9014e388c60247b58b860b147068254853b170c1628d1700fe01f40078c1b18261ed412a836b05b20a8c3a5829d0d5e18ce2fa86329a2f0b1402d874d0e1e359c10582110d4e0a8c60d8633167e347c2fa83691a2d127e05b8c271ebe308c1d984890a0e111422385f5093e1f2c35387a8845b0004007822c833f067c6084f6583c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69212cc1cb185e036c60c85cd04b1072e0ba863f15c62b940818105020e03cc60f82d5039630942dc85d304b2308a0e5c6070c16072c33742d582ea18f212cc02102ea032406580db1832040c609801508ea25c40ea8c15002618ac60241cb867634720bac0db1832072c12c8c1b08d6016c0818c1300fa00541d28c23091e12242488c2b184a30bc0f0853112c217e472886ef02ea0b521d2c0db1832072c12c8c1b08d6016c0818c1300fa00541d28c2f092612346158c2503c21dd21d2c21108d6040c60980150eaa17343a58c390f2207842188c2b0752122c61241cb81b6040c16681cb180a035c60e41cb982603746138481184a12146158531090630bc00981cb0bca004c60a8c1901ba309c2418c230b9a24640f884ab14e1096623580db1832040c609801504b207840ea8c2b182a124c2478013185e308c6c48c0484b311ac06d8c1900b6040c609807d002a02ec3878b911ca21c946bd8dc902ea096461783a50912308c2e687cb086311ac1f943a58206304c03e801508d6036c60c805b01761c94728817504b230bc5c88dc901de009c612843105420d640d283a488633094617846b00fa005402d8e5102ea2e444f38dc90bea0b5429883a59856123c5b58c2285ab11ac21883a9074a308c6108407080a30140d4c1a91c3d096623580ef004e1244249848d184630ac6128531034a0ea416a40f381b6306402d8103182601f4082801501de009c1c081df01e60b3435287250b6211ac2488493091a39446118c2b184a05d429881a507520d7412c84308b6303cc16681031826077c1c080db183201f40838105002a009c5728ae30e5216e42e98c230e62306c2d886090bea182c6158c2508f614c43a6473183be0054014821106ba30e416584750e86309456f84450bea0a1a304c5b10c1213ec33747298c7e03ca38fc7291ea91a960798015059a1d841748c1c859b008406580dd0192121c61340f3804230bc07980cb01ba0b3406442598bea16c460d40f3985e040c60981df01b6306402d807d002a19043878b911af6372412c8c230b9a0fcc00b80f284b313e412c425b8fae096a320c105020611fc23e8c2b1a2a308a2d8c36f0541068638781a10b610b36613848504b1036e0ac8107020a009c5728ae304ce036c61180f18bae177c33740db95c62b940838105004e099c2ea8c2f0b72040c609801501e2036c6028641059a078461584851eba309a320c47d01de009c06e8c27090212146128c2b185a0ea429883f30e7a1e2460d8d870e62069416ac43106b23dc2166cae315ca175406d8c05185e11f42dc807d0d49036e617847d00ba01f40098c15183a075406d870f04172b4c36f40f195c62b940838105004e099c2ea8c2f004203240788c0502a203a461340f1804203240658ae315ca041c082802704ce1754617847d0b72040c609807d002a1a9401080c903aa30547ae8b52802b009c5728ae305821cfc3208c2f002a099c0788c11020a041c2ea40f1858200841058641185e009c39f801504ce18d406480b501de03c403b8c0502d60532078c2c1004e1cfc00a82670b720b3461180b90e421e441f840ab984e2d4c0748c15180a059470f401586060c8c3208c2f04161cfc05a80ab01de2b945718c1d05860b1c60d8c1f0c120cdc19c866f1822042c60980f1180a004c1348c15185a059c00a40f182d603c2166c73f0e8a0c0c1668c1f066e0b5438f4759806a1dfc0a542d5982213141f5810c859b0c0c1058ae515c60b541668c2f1836182450347458e7e009c369871e8417082c38fcc2f0c830b2460e433d8e3e08c2105c73f058203bc013820b0922124c2468c2318563094320826706460cf46088e890e3f340c746433d804e1cfc160864104ce2b945718103020e0cf419b8c1f15521c7a320c20b0922308c2468c250752124c615873f017203bc014801b00422b9457185b907e61e246c3864106b23b840d285d50216304a320c20b0b721234612849318561244611873f058203bc01382a118360b3460f83930e060c8c44f8c1084170b0401386410542082a320c2c100421cfc014801b15ca2b8c77084c50c8217562ea8d448e7f31c460c4729891a181c22241a982fe30a2078c367029501a60b281d701de000c07881a900d11c7e1668c1a8e2f11cc16a8b908e1b03742528d4f184512962af80dd094a111c283444d81ba125c612844d19d91b2603f82a51acd193e6fc8c20874705a461440dd81b203741d145b38d5e18aa2b4cb7505410f1e06d80d7074730540098c0485cb1b7c6174015982e15a438f864f0ea630a420684130822308c6138c211e7a0e8c00a82e486cf340437a8e1e86af05ac60242e588de1e52169c4711c2d0b460b58c10853711fc60e82c901b61d8c5f542598d9230aa119c4031841083e03280c916960b7460d8c19183a01fc108879901ae0a6c5f7420b98360b0c60e41fd98420e8c7b341519ec2307200ac151183e005461781f38b8230b200acc1d08de01dc0098c1500be00543d387c9185615747b641518826309c01ec05d002630540eb816708de0374193801502a21c7c6ae81a10c9e1ccc7a6835706a607e40f983110aba07f403e803c83fb06fc3948cc30b760d9c1c582d5186105460098c1503ae01740a5800d007b02ec1638c1c802b004c60a80dd02ce075c5708d010c2e) (ReplayFast.packedGroup 6 0x2ac60980db00220c8c013810718320b741338ae315ca042c08485d513ca306c03f8c2f0b7202a460881e500de308c02c801501de008456c8e5102a21e44613873b184a059c75c8c148023041c60c80db05ba02a460881e500de308c0558c130216042400a80ef004e2b945718e890e421e4408280a500fe02040088c1b184a0fcc1b585b9138a099c30683390cdd04160378c23059a041206dc0bb01b5041661781f30209036e60f80ef0152304406d81e5002a02940a68256820f041c60e414d805201fc0408c1b029a3092083c0a91822079400a80ef078e041c6028013182a05d4617814f0307059c56c414f804e01fc0408c1b184a053c3058e6682eb0f1c0548c1103ca01bc61180150b9a25c20a7c0ab182602a460880ef06b20dac60f832d1d12068c4264107878e041a0a6c48d0c161112083c0a9182200540f28196815702a460880ab18320ca460e8107015630640378c2301523044010814d08d611bc10680c916a630143968c14829b30741e380a91822077403e801501de0292083c3c7020e30bc0558c19015206446d98c1100de308c17082db183e306c196814d08f611bc6158c271bc613146e64107815630640548c1103ba01bc61180150b9a11f40ba8c1d078e053c1968107183d05d60378c23015630642e680a9182205d4194810482eb02a460880ab18320ca40a7c06f184611f40548c1103ba005403e80591ca21e443878d7b015630642e6825a820b01bc61180a9182203bc01080cb01ba03246138485090230ac44f8c24815702ac05dc3c7183902ae0c880ab017602a4608810505ae0b7460d8c1f064e0532082c07d015230440ee8015032202ac05d80ef004e099c19180a4817701bc61180a9004e11f461782df04ce0c0c53040ab832202a4037810502ea309c0c880bb05ba053c0548c1103ba03bc01084871c06032460a80ab01d21bbc6028d9d1c7905d660e819101760b740a780a91822077403e806f1846016400a846f1a8d053e03780a9059a04120a6c0a9182201f40ee801500b2068205dcc1f032201bc61180a90042041416f80bb08d611bc0648b531b42305205dc0a900de064408282df059a30440ee807d00b2005407780bb1a02036c11841059b663d1c2f08669021901be0a7806f01b6307a037cae315ca01bc0828c1904c6177c2eb814f064600a400d8021004e371c1c9410785b2307460d83c7187104160548c110652053a037c0a9182203bc0838c270812102c602816d00de02dc056814d04fe05d2037c107184e102c6028403184200dc20480a902da3044077810518560794037814c820b30740c18107184e102c6028c2d0152304401083c7020a075c0f18c15183e2d4c3e4820f185d041e262814f064602a4608801515ca2b8c0ea8c2b09ce13dc0838c0502da07840f181dd183e304c0848c1d0cde27942be8c1b180a30a406e849715c230b420f8e1f077e1bdc569866505ce0a9c15285bd0e361a842d385f283c3075461584e70152041c602816d01ba304407783670299041e0ea8c2b09ce30a40548c1101de004c2038107182a30840eb855f029a1c8435484a50899075606e80a91822016400a81e508e204146028013020e30545d28740820b02a4608801501de07540a6810515b1075605482d08307053c19180a91822009c0638267065230620a7c0a9029e340437a8183180a30740d2816d080a20d461041a5878e387a0bac409080605d20c1c14f0e421aa4009840b080e103460a8c27184230a42af870d089905d60b6864e800b20840028252829f02a4608817503ca075c6158c150026053c60240f381e630ba0a7c0a9182203bc273816d029d05d60548c1101de052c1ab8107802610341d18c14820b34040008e7481b7060c054c01501de00a45728ae3020604140838c1300fa036c0548175185e0b8416d82df183a307c60d8c19078e0d7402d81d5184613e4615871f184a069423b842283ab036c0ba8c2f05be30641708c1f05b6306c3f980db02ea30bc16f8c1900b6040c60982e1183e0b6c60d835d042230741e380a9018e01f400a80290e862e2456f8b91050e11d42fa81d482eb05d460e41d5888a30920bac175180a015c0818c13078e02a403e80150c821c3c56981cb878e1b7a0bac0db02ea306416e8013072d05d605480db0206304c03e801502ea30ac23f83a5078e30e460d82d91a32307a0bac641078e02a40ba8c1f0152040c609807d09f2308c2e68d1882eb0f1c14e8c2c8153036c06380bf0206304c00a8021015202dc0f081d503be30ac60a8c1f0f92004c16e8c2f180a30640798c8f184503ce1078c2c81b7008406d8c1902ea032406581cb185e096461282d5182a03ac60e80f3093e30b2079c02102ea032416a8c1516a6072c6178c1d08e6032c0798c1f01b630640818c1300fa10c468b42d585aa308c0e58c2f067611fc7ba4431839630bc06d83a518310cee0818c1303aa036c60c81cb185e0cec1d2c5c318590cee06d8c1900b6040c609807d002a00840ba80c901961c3c3538259184a072c61780290c66111216ac1cb185e00840ba80c90196036c60c8103182600542e6847d05aa30540ea897085ab032c0098c8f180909660e58c2f08f200840ba80c9019603cc60f80db1832016c0818c1300fa041400a80ef04b2308c0ac8d15072630ac1ac81e10846)) (q (ReplayFast.packedGroup 6 0x13e4615847108fe11dc6138c2f184a369470f87df05b61bbc60f87ff1835008601e80b7004100f601c8c190d5e30741628013180a0f1c3154021804201840578475007a3092057cc1d0072306416283c700c71abc4b8403d807a309c6d28c1d007230641628013180a0f1c6478c2f185a0b6c2e38c1b05961d2c6c587910dde0fbc00388208043307401c8c190026008201ecc1d007230641628013180a0f1c23785b2807300f416f8c2f183a02bc613847305ae306c03f82dd183e0b0403183c7002630140588c17042e3d84611803918560ffc05640398026301402b800f03ce0b4c388802f0f4200e206dc0ad185502be01e8c1d05820b5c60d82dd183e031c1e380af01b61d6c77740db80fe0f1c0098c0500ae1c447b781e7182a15b461540af85be30bc16b8c1b002630141e3847d1846100c05740b1806a0a943a740af984220d437b8ad31ddd00f601e80b1184500f601e8c2700c602ba058c03d184e018c6168c1d078e004c60280c9090e30bc1058284807b018c60e83c70026301402b8c2d019211ac05880db18463d7c6178107092612341338c2b184a0c8c0778081007a304419b8e55183d00f619e8e8d000600f2058cc2d01620ff461140b18b72004c6028c1d078e3d7c617848d0c6a3094297878f15a63c6c1758c1b0546346a02ecbfb1829016e2ac87fd1ed500f63c886f91ed500e601683ab0766308476f8c248027307401e8c27081600f461380e9078e004c60a805f001e308c02e805b016230bc24380c905be0b6c1708c191836307c16581d90e8e185c0fb81b3035600e460940b1984600f46138c2d0162103c0fe40b1807a309c1348ccf1831016e01e8c27184601742ab805a80bb03a4616805f0b8e170460c8c2f05be37a202dcc2300b6304401e8c2701d2017c058805d00fe02044258c1b184a12040648e9705b61792058c0e900be11ac23e80c9185e0b7c16d8c191836103c372405d802630540588c1f03b20b1c02e80e9078e017c7b7875b0dbe30bc24380c905be25c460c40b180ba03a41e38013182a017c70687df185e0b2423e814b0eb61c440ed8cdf1855016e0098397002630540eb803d184e03a41e38c2d00be383402d8c1918e2171c1948ccf18d61d2202dc05f01d238340098c1505ba029c0648c2b090e0a6c617403d8026305402d8c19016230440eb816701ba00f461140dd878e004c60a80dd03f21ccc39b8d5d15a63bbc6c782eb0dbe306c60f82a3185e087c2718b3f1c46304a06ec013182a157c5fc403d80b630640098c15016230440b381d704d2305c1e38c2d00be3d7c01e8c2f183e03742ae8c2b00ee1f2206ec46f03f21ce47b640b18026305402d8c19001e042403c815b1ef60cdc60f82c71b1e03743b28c230d5211bc7b6405b985a004c60a82c500b6304408480b11846052c3b286a90e823dd20a5c3c705d102c6162846f0b8e3db43d28dc917121f6202dc2c5078e30b40098c1503ae016c611846f1959016e0a58bf90162004c60a81d7058a016c1e3805f1c5630ac03b814d08e611b46178c250f92129460f8ef70f510536162805b0ae502c60098c1503ae0b1402d83c7016210346148169174a3db20a5c013182a075c616855d0abe30ac614814b0162139c65d8c228297004c60a855f1852075c162805b078e10341748c230f0a1d6a085c3c703f1037660a80dd092e13b427c8c29185615dc0be8471105a20ac6bf4109802630542ae855f0fc630aa083cc2f092630ac02e80dd08d6085c10f8c1718360b0c36480ef0c29036e60e83c7092212246178c2501b6085c10f8c1706be306a06dc489184a02042478c2b092230bc1e3800f04ce03bc06d8c050026305414d8ef3182103be0f281e71ec5036e02b8081059211ac6df8e1716b200bc1d58cfc815b139c614848f00c6015c60e84f9182205b40d289e7015a032405dc067185902b606e82dd05ae0b7c60f8c1b185e078c03f871680d330740bc8f7b06460f1c0078ecd183e0cdc19c833118222d04377838d1b3a01a40a540ab8f0e1d7a035c7011835019e03586f50c5e019c05f817f12ce0c8c3a9406b819601aa036c0cb00d902a616283c7001e279c5c48e1f000a05740b6832302b5029660881e316e101be60d8b67182501ae0bf8e1e8043067c60240158c3a0afa008cc05015a02dc05c801100c63dca008cc1d182a301400884b31bc5004616f82e11832322c60f400f805201bc611800f08d611ec23a846f18563094613843d095a344a007c00f002230ac0108c2f029a036c0548c11002a03bc0358c1503ae060a035c06f184601ac60c8c1d002630143578d6880430084007c06b183201bc61180a91822005405d80a5185e17340078c1f05b2307460d8d910596309c3a5879116da3d6c6128455184102960358c190152304400a80ef05c20b6c60f8c1b03c60cb42fd406b80d60b5c60d807f002a30741e380a918220b7460f81e301de02940c18c14814b004c602806b05be30bc0088c2b00de308c7ae8ce1184d01ae0088c2b0156304c08581090152304400a80ef004e2b9457180db004230bc2ea814d04ce0c8c05281e307d6307a010c06b004104160b58e1e80d701bc0a88c228043004461580db015230440108c271152121460a80c903ae03a4602816500de308c00a806a81b7008406580dd0192121461340118176) (ReplayFast.packedGroup 6 0x19e3138e7c80c709ec179838306ee0d82030c3771341017630e829109bd016e11e8e9080af0584582803d81fa3aba01cc67713f500be31189d4804319ac32e8340802f18841228c3480270b84064401180be10444f9400f801e324c1558c86801f0abc1548c84801b18e431f848d09bd001604a8c78800711643744001800230741638c1f0586306c1648c2f058a306405c80b50026301400180210026301400b8c1101960412001cf790ddd000600b8c110042032c0098c05000202dc001800d16a5000e0098c1504e6005c6088013180a059460e80050002000c61180210196003c60b82170da630bc05581ca801f005c6088013180a059460e80210196381403586f715a6307400280010006308c01080cb09c60b92006c00d1ee500160008323000a306400784711856000c61180b7002e304401080cb0026301441984e702d9003e00b8c110042004c6028b53182a1cb460e400d8006308c0098c0508e211cc6158c2f0bba02b2002c003184600840098c0504ca001460a8b5308e2036a002c01300d23012001c01718220084009846f08fa11ec6138b53185e00446154001802e30440098c0502d6005c6088003015e008400180610dee2b4c00b8c1103ba304c0008c1d0026301400780051e36306a002c1ff16cd000e00080051832003460e8017182200840658013180a015c6cd802f000600dc01a89371842305c191805a801b003c03f807d1836304c1b581b0800b004c6028017182205ac0008017182200840658013180a015c5708c1d00c21bbc37a86f7000a185c5698c1505c6075c06a871106fe01f45c940059b16367400b8c110042003c0ff8eb70f8201ba000cc1d0042032c0098c0500ae005c6088c1f03c600045c88b890e221bbc0068c19065a0012006c039002e304460f81e30026301402b80210196000438886ef001a308401e802f006a305c02dc217004202fc05e8013180a003c13385b9005a2ec41d58c25065e308a01ec0171822307c0f18013180a015c01080cb000236da006c013180a00dc02d40018072307c00b8c11004202f40098c05001e01fc0408001001a306c612803d182e086458a8c2100b61bbc6ce816b0af1016e01080cb0026301400780a51bfe2d4c02e403d983e004c6028017182205ac0098c05001a005c60881e30042032c19387588073307c01c800d00020c8c00b8c11007a1bbc6ce8be8807b004c602806d004100e600b8c1103c6004c60283231b62307200bc017184613e461584ed1852004c6028c1d0072306405487330f4a00f461384710ab23db201ec017184613e461584ed185230740098c05004203ac60a817b03b6156c0854017983a00e460c82c5007a1bbc3cb8d8b0d5e095400b83ee807b004c60280210196003c01e877102b500f60098c05183a00e460c802101960c8c01e8c2b09d606a201ec2c500263014010847b007a076c60a8b531ed6001400388110e9500f601080cb00c500e660e80210196004c6028057001e00e40ad8699066e0cd460f82c7007a308c02d86ef1682254c0bc8c2b182a11ec0778b53042a00047b5405b807a308c0098c05183a003c01c815b066e307c16380210196015c3cb8c2d00b6019c61484eb185611ec0778d6e80b7003c132815a807b004c602800f0072056c19a802115ca2b8c27684f5185203c405d40398042032c05f80bd002630140078ae515c6055c01e8c2309da13d427e84f91852088461582670da61004617802d08fe00bc02d8038807b057401080cb002630143f0879702ae00f46158013004202fc05885b912cd02c623d879707e100f601080bf0026003c5728ae309e613ec409822116a6099c2378f7680732d4c0c7402181ba0084611803d091e30ac0f28039182101860098c05034a307201ec0b1183e037401e8021184601940098c05007230440f28c2b0f9203ca01cc061184e00f40108c230072306460e8013180a13b427c8c291856156405487a51ed902c606e80210162308a06ec0e9183600f40108c2300ca307401c8c19058a004c60283c700ae03745c88081184a122406482db185e041c2dc822c820f00e460c83a5109503a601e8c1d007230641628013180a0f1c02b807f172203760098c05183a00e460c8061184e279c0528c210042308c20280a8814b00dc7b54061807a00846118065183a00e460c82c5002630141e380570906029406482db183601fc06e8b9113ce018206ec0a50042308c032848301920b8460f80b183ce3d9461540af83ae3052052cc2f0042308c60e80391832004c60283c7081202a43af86de807b00846118065183a00e460c82c5002630141e3846b007a02bc052816d183e2d2c60d80b1184e03746178403184200dc6ff86ef185a362c2e182ca816302c46158c1d0072306416283c70026301401e80af014a307c0108c2300ca11cc3e48c2e81bb02c46158c1d0072306416283c70026301401e80af014a307c0108c2300ca1f22058cc1d0072306416283c70026301401e80af014a307c0108c2300ca11c423f8477184e30bc61282e11b4902be0108c23015e30ac2388f7c815f00842738c22807b008461180650026301460e80391832003c01e815b064613e4615847108fe11dc6138c2f184a369416d8c1b0b5e362c3778061906a08ca01ec021184601940098c05183a00e460c83c702ba))) (q (q (ReplayFast.packedGroup 6 0x58e0b58163180d1a9627783448c9f08ac596445b9662116a24dcb310935112e598844a86372cc418d43f396620fca07ccb3101f11166598845887572cc41d5429b96620a6a1b3cb3106cd09e6598827886bf2cc41af425b9662096a097cb31025d0536598814c820b2cc408240dd96620372054cb310151054659881508b6f2cc42db4641966225ba0b6cb3102d9067e598819e800b2cc4002463396622d22317cb311629004e59880128c5b2cc47a9462b96622d5230bcb31156518565988dc68c132cc46d74607966232422fdcb311df517e65988d988bef2cc476d40e9966203a22f9cb3118f1178e598862c8bc32cc45d845df966239622eacb3113e5173e59889fe85672cc415944ef966213ba2e6cb311571171e59887bc8b872cc477045c196623b9a2dfcb31178516ce5988b4a8b632cc449c457b966222a22bccb310f3d032659880c889672cc4259402d966200b22bbcb31197d07e611781f88ae72cc459a8b4f1d722052142c3c3050a191432387d50b4115b673d8da28ac7144411642bd8c46026415e455f85e61a24391455d85223a6402e455b8cde07d659881f48ab3047c1e7cb310dc1019e13b806683bb0f3c0ee453186d606b2297cb31026a28020bccc0b02f231a20b3c16b02ce303227dc61b0a822b5a18fc4fb063d13f63468383165108ce1bc823289f719b41f644f98132188c15f44f782722dbc65944f38a7e2aaa271c29506e51366750893506fe23da251c8e906fa24ea0ebc37706f223aa099c52702663be4590866d0946075a252c37109be0b6c783433b85b20cea0ebc2591db60f2c0eb44a385f62c8224fc61f07c21514665442f8a8e10ba24dc67f01fe136414d449386062b72246c4731ac911266548449196112061c689c488ff19d433b8a64889732fc1f6431b863636d21f9c279085907961bc83f283af32fc76540f981f2130c6fe417b889605ec619844f18e505260a481d718ce079463d447d88e6128a080c1011ab5117622e81ec88f701742468aa288f3274c0ec8a3288ef0de41ba88fa88eb0d444eb447186a22222236c2910f0511ae120832088b7116476c86c1097a19fc35584df16ea295413c44598b2a165c13c405f995632542fc8ca6808b017c0228f2488af0dd446e4455815a217c08c888a889b330c165443b878638dc5d44431851e165c6a4442380f2105a204c4c1027908a62cb8228880b1a2c2a686ce880707bc287872a880319d467c43f38972065401c8abb0ab6052a08ac11510050fc628f8ee887df020c15b43eb8a1a2e2a1e3c15717350eae277802d0b2e2f721d2c48d08790e8e0878dec871305640864197832a065a1afc4ef06bd0d9e11b824300590d7e34c8d731ea50d7625e8146822b15445c5411386ba245c08a811313790d7645c886102322232052c0a511ad0d5e54c850f14dd0cf64eb8e1b15410ac615889ca8677198432c86670cda15a2197cdad1b510cb633586610cce19b45ba89c51cce178a194c90111ea24041bc89a084f30484098802c84b703ac13c41e38d16078a0e5c1cb04b503e634a80f881df0c0c07740db8492036a068c0d11e090bae34385be810f077c04342598a4e09620b2c05f02c902d634a80b48533360c14c42e98a323c62172c6950dfd0b8e240845685af145c57c41098392042216ac6190fe90b4e25e8f1685a31aac32d86630c72179c2488e7702bd0396072845a859b017c72942cb9a6e2cea162c6770ed10b0e3398daa8037006c3c542af8d0229ca061c54101850aa62a08562854b038c0f641ab99ee06aa14ec0e319a50a6e0288d30850f150430f84ad09350a161e1850d161509fe2a3812d0a4e2bc212dc0f70c46336a12cc13107ba10b212bc6771575095633b8b7a84a70f2c2144233832a0e22118c2451e1908b633b8e2084430ffc34a84bd09fd087e33e8bfc842b01e41ff86951c9a3bc42438cfe8423081c2bd420f8c4238fa106c1d506560d92105c11909ad07f61178b2c83f3168c3b581d883ef0d3450d41f3954a18a4553412f9db604bc69941e38b0618a42e741e189be0dc416d863e83bb151421441db8a0a03ec44a41d985e20dd418b41d585ba099a0e5c61b19b504ae0958aea835308bc3e787671d4e168a0d2c6790a1e045c0d28679022e201a0d2c64d1575068e6f186d7073d068605785991a46007409e419f9ea22f2c0ac8b5e832f34dc41187770eba2c4c1b1418386fe0de44af406580ca284a0bfc6771c5905ee2258c6e82eb0074013813e82db04d409185b682d31b5c5f1416581ce2d2a0b0c50719ba105a025c1cf009607320a8c1011c1d053e1308391139d05361fb8699097a19fc1ee840709de0a0479887e7044200b20a5c3790f45042e0258e388213038c025809c81f3147c07c41078a9a1f0a082cab3093903ce30e8291057903c628f8e28816304d405840ef871a391c081834281d3381c7498ab317862c6206ec9ff063d036e7a08d4c81ab1274335831e8197161c2fb40bd9dda203205dc3ff016d02e63238aba816f09942f240b58b221eea058c24d160d02be014801f027902b60568115022e23e2056c915022626ea055c8c514b502a624580c8801f003c61f8c3b054a30f2052c9290226278a040c6b9073101fe72585830e3901f625e8f1c80df0dfc3ab406d87aa3132035c621087501a632e865f1595) (ReplayFast.packedGroup 6 0x93633f824c8ad3253c1bb89ea89eb253c1bf88fe893f127c19044a5986e271a251c4a30b1612461bf88f887cb0dfc1bd88ee87730dfc73f40ff81fe04fa100c3db0949006e00d83b907b6035416a849107ca0f6c16a8b2f0402276c2b483db05aa3ce432e84f481ab092406a44a18dd21284214458b86120dec25144a58a42300c37484a1897e13043a143e586120ee400d8699097a0f6c28b82d71a72300c36085470e560f9439c420192760dfc1bb88f904022692248ced10d2e09945f984911cee2fd221fc6731d050ee600d84a509420ebc38b85870c723b144ef89db1376222c6e885110a360a1c39b8ba31962152c21f844307722f2a2b4c6730b921b1c2b48e4b1d8a1cda2b4cec513bd129600d83af09421c5c2c386390e1a1a841848351116e234c314851b078a050422a8c608943006c1d785870d3212841248245094a24ec3a084f593be276c2c18629127619cc5bb8ab1070209ec75189a4894b006c250824504920ebc38b85870d3213d438683510b06234a250c01b1d8a006c3a484a50b16198c334801b0c4203a40ac84a107be0ebc34c867d06be1ccc2b4820e8e93006c1d784a50afa1c5c2c386990ce613d44ef893b13b63744380874186ee0dfc4d280f711f11c06335857d0b922ac466186c704f63b544d244f58ce61a94386835111a621dc3148b7715620e0413d8ea31141129600d867d0a661acc34c849d07be0f34277866f096e27dc2df825d1e1a0ebc221880d077e3c8c38b85870c72129427a874118961cdc38087479312297428988b68e6f26b44ef8425138d1c063528b790e011a961bd8375094603dc4ae44a58036127433e85330d6627dc2df825d0d320f7c1e686a4875f1a6433e86ab0b1218646b582d50e6e3c8c74987430c5e18cc1d782ff09491d166ee8a908b0f161c37a4743849608ec016473b8aee1cea143c3d7095a0a1c16a8d1108291ba624e84a10cd21ba206ac49d01aa162c2c6813a8e831c344ed47338c4208fc79087330cba03ba39fc0bf018e12d239ecd2b09691cee13c8dfa8e73145c56147378cfa1aac2c489f68e6716fc30b84da8e630f6c293872a8997147c26543e581f604f402883e48e5b013415d472b9afa136c334858d07e50f96250853307ca185a24fc10f02fd0f866be83e1093e136c2c6827880fb146403e47299e6200b2392c85b114a021443847219782010c20f471f884a393a38ec37d0232095a2ebcd2313ed06f61bf81bc8ac70f2c2ea4561817a04f2113c22707a111d66a080c887e319fc33786b509b90cd633683350a1104ee09d83f088e319a42eb8508817b3c5426e401b803617b409780bd0a3611d4467856314ce2e541ae83cb0ac211c22b1c5ed078a248c2b188ce817b04bc00d85ed0ce62a4438b88cf0e3a144c53384bd0a2e1c7c49181ef06a2222455a880d017a260c11c837f141e067a38fcec908e1158e1a88889156a260c1bf8563097229fa38ec12f003617b4548850d0e2e233c339835111122ad46998983021e29fc25c882515760ddc51e471782ae147c03c814f00ea3ba406483fb1c1215ec7394711879600b2108c4b304220322387c35110bd1c361a888ce8e030d4445b46ff85fe0e346fa8e4684ab27440cbc351118d006e00d86990a36095448f84750dfe14fc25e8ed913c20b4c1e584ef0ac2275c09e837d004e0564077819f068628dc2a581968dff233448f851b0d320d444eb82f7101a02f46998ab51eb208e40a8819f13020564077854b06fe0d0c51b8197832e29e2318c3fb1ce50eae35583aa8ac3049c32041978702065a23ac51b00f2081477443b5876a106a1f8c12700590b961a888b284ab0f1400d41eb88ea233200dca8d003607ac69a88cd0a2634cc087813914c6095451b882514f1095655a898106ee095453c41eb93ae07ac03c801b03e307ec1f841eb86a22332097c26505ca1a5c32886f507fe02ec331866b0b1e164c0108f0f1cee121c6e18cfd00e609c4319841880372a34350812f03e2275c00d8a9b123e2ad44c0837f108e21241ac83230dfe07aa0f8c2ff06a223341c68adc83d719cc6ea8bb30c1e172c0f581f10df6208c61885610c62206a00dc349048e2ad434082ff0d5a1a5c132834500360f3c2db83b51a5104be48f8a37025e1c0434b82650e0e3d1403c8073119a13bc1a8834513ae2ad4406801b0c811c0654d8a8d153a19cc37f8def1d011bd61328a46825f247c37a89d71a66203405e82f70d022a3451b86ab04720c6c2ca81f5025e049c4668a63080629e237aca8d0d3a1a841a888cd00f21bfc37a866b0a3e3ba456e81e907022ca237ac07904e61bfc03c826104ba1bd413a82430d32147c0ab8ded00ea054426580c88deb28dc1bc898119a21bd237fc54d14f11bd633986f509c21ae45d988431ba91bd633986271e8630c2320c5c7101905b658282f91a1e08e41238ab70d021ab40a886f50c8205b42c78127023e1b7a37ac1511d1d1ba636084288dcb130c32046e1840e0e7a36fc2f91a1e091c3978b0501fa04fa369c5df0bf51b261c081988d5f354c10445158a2a0d72353c0990a92073a31ac2630725122631a863701910fbe31a8727091220721f6c22f03b10d862d882b6863f0904687839908d60e7c1768381021e07a41b081c104ee0fba126c4bd0c8105ae1f6831f098212fc126823d0059)) (q (ReplayFast.packedGroup 6 0x19424b84af169a07a40c680c9072e09cc1c7870280cb147c03c8ac11ce61dfc03285f78bee009c1e746318a3e129c318441f8a3e01e420f86718e7e191a250c17501c9107e03c8ac10efe0f9a1aec46301a90af6535896b00c6289a06ac01b057a035439542bd81aa1cca116c34d0ce1035606a84f70e3a006c39c835d0e8e06e406a801b0ce6107c50f83e1142a16043ad822d0c4e2ac413b84a104820af2250ca1f01ee253c13d89ea883f03540dc835d0e8e0d3c46988cd063e107c1ff875b1156189c5f3876108420f242c88a4c86bb0f1406a422d8036287c50a841f13e106e60ba801b03723bf444c41b980360d3c1a8899882eb092468780db8cd60bec17e85bf149d035607281b901b60f6c06a40db837203945778d4d01b605d417e85be8373006c38680e5045a06e42908b9505a60d7409383cb094106e60dc878587c21d5e1a7831f8fda23320dcc0e5045a006c0dc850b097a1a541ff81db0ece0c720dcc22d00360c7c3ab8a0d03de06e42a582218a2e08823abc34f063d157e3408241156e2c9419682b8863f08b400d88990eca1aec18f422d81ca006c339822d0a161d1c36d86d7063e14445358a630bda16042de8a6702da1a541ff8a270ece157c18e84b703b50c7e072867310be234c46685ed0c1e172446786e30b7605b44508063063e21da116c71d0eae006c3c28899045a12e4501478581ca19cc1a788d3119a17b42c085bd119e05b4450855f097222fa3abc01b0e191c7653a878c8e1b217c1a788fe8db727f428888988ab3156458245b79dae1d4c39f83ff093e16dc13e8cfe8bdf3b5c07283ff0ea603c439f849f07ce09f405a44a18b9e0f3a24fc24716d1114e1208bba883f0f0c3d9822b093d00662f78665003103960728103003626642318b3881cb0394081837d08c61c3a072c34d00361c3420f81030a42039429f8b0c8197092c06540c38dae0814061441f80360394350845287af1d5c46c837711dd06de3c2850d0a262242081c0e502060f5c1ed841f003606dc4cc441f820612841ebc10301ca006c36d8999083e0f5c5628b38883f1b6c4e881030036107c25180170f41107e00d89991376143407286730b7a1ec41a7888b00f2147c20f83bf09491b6e00d86db0e391e861228ddf041e1e7e40b8b5a8e3b006c38e874f869a1cc6506850d13f91c76072801b08a70d342298351077e2b1444c445393fa23fc105c11902fd040e072801b0416114c4cc810307aa06de1a78cbd1582222a081c45301ca19c40db8103041506de4e885130e39040e47c80e50036145c25e869507fe1d4476b88950a0a076c40b810319d606da380ca8d0bda2a422c5c5271581114e2c5837d08a5162e1a6858b041619cc00d8a1f0b7a1c6c07283511132149c56083bf0f3e2d72105c20b03ef07dc338420b81ca082c00d870113311c7676b888a8e033b5c59c420b803620dc350801b04161b6e1be8d9e8417006c33985bd069a1ec44fe88ff0e3a167c105461f924617b448f44a180360f6c1a6872b0a4e1cc436084a083ef006c0fb85ed1c35114e00d8d9e88a3264c286898e87c3006c50a85ed1435039622984510c3e006c07283e10e710396229845107ae3ce478684ad0db6039400d822b0ce6128c3a7893b13be276c6e887008e9f367c1a6871d8ce628344fe850d0e391b9e3a7892a88a711443f4845288a3039425184970ce6183c37387a1127626b447c80850e6e11423d0c0e50ce6006c1a684a30c1e1b9c24b894f11fe27c450f808508a21094501445381ca125c3d0867308a60d3449d89ad13ae1e9c4dd44538036285400d8673129e1e3447f845313e11e9e22988f881cb03943d2c01b01f3118c39c40e581ca03e23d1c37d11fd039659780e51bbd03e607c85170f4a275c3d188888f4b03e428b801b1c3617b40fb87a399be088207cc0f90f43006c41b83d98f4222244cc869507b22ce23d0c5ed00360d3450d872b0ea71a541ec463b87fe02d467f85e902aa0d9c5dd40f98e7e006c3a9874700f209d41398243046e18ec07c815504fa02d41b34753803620dc39f827d0ea622244cc83ff016a0d3c4458bbb01e205cc1b3475380360d343c688ff0e561d4c3cfc22b17751e6647f834d11f10f661ff80f113720f241ec802d02aa03e23cac83d13a11e4600d878d0a1a28323c7c18f01f606323c6c01b13f91e2e28b8af689bb15dc129813d005a0f2c22542538a4e1374293825304f11e265208ebd01911e1e2058ec08d0f007411b8e568c8f259c13945eb8c8e1a2434385eb13da3a1c5084785912614444fa477f8a3e232a3bac77511ca0de44ac477586fe0ddc48247719cbe26da3b6ca090a1a27e227bc13909ee0c743b5c3dd0796173a3b4c76906ee0dd44954769927e0dec4c647658d2a0ffc28b84bd03b627823b0c765048e08e43b047678cda0bf444a47659a1e0c8409a85ce8eb71a541ff89b9016a3d1c3ad476387862d340bf81e91d611d862e7875b8a5e0c723acc0bf0411114e1e184528c6b09b41a486348eaf0dfc1bc892c8e2301e434a84bd07fe3cc412c80f113721c423aacbbb0ff11d4e339871d82320df42de871d1a4a398a390cd5f0e411d3e1bd837f11d91cb639682b88e9b038c15d474b8c4e3b1a3a4c01b0e551d061a689a48e731cac399c34d16711cae4cc870d86a222622c5c01b106d) (ReplayFast.packedGroup 6 0x11634083211a1e199c330866b05f6203413a804500ee0d2404d826d01aa13e408282b9138a1abc19540d584da1a041908d0f0cce198433582fb101a09d402280730cda0d2430f87ef0e821ae43b580d507f20ae45f883bc820b1ae408440db993a0a9c64c409b9a1e1984693880d01b6086c27b847f0d020c84333866b05f609d4022807300ee0bf4336834907ee13ec2858411077a09b42108cd1020a099c0ea82df072e02040ad81e901361384284854b083e006427e441f801e107c4c541058cc219b413181051e8d086e13a807304351e3600c876689fb13f45d18781952628fc4c28377176513f65108a4309fa2a5a20fc68517a61f1c4018777083d110e2198442857b0af4402476793162a9c5228a23175a29ba15ec691083e0af41bb83eb14590416244810483cb0d3c4f58a0d140627f40f288fe8d2325ec4b58abf12e518ee23f81030b9216ec20f8747057a143c46b421b9a1e0c8440684fb0a2e1fba09ac1350d021a4431d866f0386086c0a847638cc219b43b0c5550a111d6e668871d05be0e1a0ebc981142a298c54e8bad146d042630e810881730de405c418383ae060c485432d8d0a0cb44024757892a03223a9c6891a850cee19d8a208e9334143ce83968e83075438682668887281401484428e671aac2c7872f988a1b94016425b873e096c1cc472b82be360c6aa804c865b0cb44df835c807b00f46b1471d96c6137c1c980808e3309cc31a864703aa1b5c386433b953e249c5218719150905ee0bd890f144a2594525827b032a3192084c081073e042419d82b68e3319d45cc470d8eb20e5a380c43704fd1b862ef8d1f00260e1a357c2630d5e03243ce80808d5f1224131881d08720322352c00d09c11a7621c83708c8707d4270463b8daa0e7a2b8c5710f0105e66418c7f18821f6c60740cf819e35fa0b3c16702f100ce0198031000118d613981d5073118c614c83988c3f0e7c35783988c2f1b5c370461587261d641cf45fd8cd60ef22fcc27b12d917de07584b48bd7343c18e805119d117861ff86950ece1414687831d098a3d5a21dc57f0875015627c8bc5169e00bc10c8055075a18bc2f98e12817302e440245d18bd620122dac5d1128d12ee2a58e84859f2e84280423d897628ec2fe8a2b059e16d2096c12d0bc209e206ec23d01b917be31185cd08bd1786182828d0b8f2b1c1b9442f877e043c21745b790fe14344414585826e049430b455f969e17840174559802e09143108ebf057111564a18b8b128902b622a80ad116d13ee330876707ee173a27ac0c70bf111f617c855888e3197423843358cc20cd2142c50d0509037e06f847c83530dec0d443e586ee0f92268c6ab09f511fe339847e86770da419d44cd8cf22172260c6ad0c2901fe314807e8173190c05c404985ee3d62008c0490021064e0c98f02842b164410a432d865a0dfc1bb8906865b256c1bc88e681ab2adc59282410d02035419644a18c46024415f432d84ea0cb440b8bbe88a71a541ff84bd0a2e225221fc12b180509f6342827c857b0af44fe441f92f62a545068063146104ee09d85c706410f3e2be866b1bca168a13fc5cf0bed09f600c880482eb19b426084bf079d04ae1ee83cb027615dc77f40e587fe1a5425e81db15ed007e1bb837b1349006600f817501ca04ac03c81b9078a00620dcc24504e9006600f817501ca095c00c412b8372007a032c37b007f0dd41a88866803f01940fb8065003e006401f83c50c3d019600f801900361e941e2806502da040a032c2410dae18d41cc401f803201941f0827f003e095c3a4807904f9007e032827f00360f84095801e84ff006400d80e509ea23fc1bc8ab713d5019600d8065083e01e421f801901ca187c01fc37906fe09fc2f6803e887f07ec323827305ba0e5a20fc065087e006403c841f04ae09f6139826304f9095e07b8256887f039400c845302060be41a48b05158e1cba215c90d06fe258a1d3c91506fe25aa13ec51f1dae09f431d435d86ba240c1bf895686bb0ddc1bc88e280cb01943ab427f86f20dfc51e8ab713050196032873284af1a94116c9a506ee24ea032c68100ca095c1168019069e21dc1bb88a084af2adc07b422d8abe11ac59286b9065a0e7c0e48bbe803f1d841fc801f00521a543ad86070986044613181058e323ab2081c10312120ddc474410386f20dfc4ae40d58c46157a032c019069e217c1bc837f11422adc43b403f946e2adc4c04019803603541ae8065143e006450a85810856040c4cc8cf70036285433989fd0f22183c2e286110dd61b64384869d1c1610fc266859f1cc500661ae801b00ca287c06a8175020609fc398801b04fe27f40ba89990b3620fc42086730c1e184437587090d3a07ec08284d109a610fc01f8111074e16142c18018820b09fc4fe8175133201e4326851f15d61e3c087812902fe0c5c1df822b0209019603280d519ee03541ae8257085608b400d8673106e1a841a689d113761d4c76b89ad092e1d8a215c0650256035220fcb2305fa16da095c1fb0255095e06a806503f605d403c827f06ba19cc350834d13be26ec2e485bb0a3e2bac3c7810f01d2095c35c86210c9a0e6c07b874112760e04215406586ba035407284a100ca04cc2f7406581ca0354099835d09421c04799850d01ca035403c801b0ce6127c28f841f0c62)))) (q (q (q (ReplayFast.packedGroup 6 0x5440cf800b07ee1de408480a70829036e0a480450472091c05a80590246021c1c881070482347c1c086990d26092409c83190d02049c0b381790cd216641fb8779033e152c20a8497057a18e4120824908fe2d844c58a9903e6036c3b94179808a021c11c8247016a01640918391020e049c18c817882cf01140438239048e02d402c81230722041c09383190d0207d418d4149808a08e412380b500b2048c0438391020e0e0409c86930632092412086810292006c4c5800b063607d40f9847f0da2208c2e583771489002e35581f30015052628580450472091c05a80590246021c1c8810707021a6409c86930632043c124822b024e059c1a2826902f207d42cc83f7063e05220bcc6810635059e28583810d0213ac27684e503ea0eec31c81b1029234842e6875682930e9c34286a3100620043e7855119860a7a093c6ab0c720022083c3ff0dea09942f285910b1e33f431e4087816a1a6402c8123008a0c641a0826907321ac40848045016a1a6418c834107321ac40408059072e17641208b0903d209941308cd104d209441a18123048e092411c86810a1613b427281270b321de420c8497016a1a4c022824900b204e423f81b30482021c00d81f306921a2c08340878c7205240f98ca51902326c62380871941052634286a3100a200c404880b0f9e1b7437d83cf0aca075c0f18a88824f16543218cfd0c7d016602c80b5007b0e3401e410984721a043208633076902e621b87fa80b302d402283190d32049c02485eb098a01642858ac280b3011412480b50d320c6409385eb068a0994024834304d2090411c82471a4e01645848299098a0abc23f810901720d7410d40b9879e1b6440485c503062f7c3ba4059809200a41af8297098a1a64340839f0d721ac42eb8ac300520d7c26280fd021e142c0bc85cd021231f405c80590fa6155424583d080b32bfc1fd87af18ee327c65b8cb900b2052424641098036042205cc167118e153444d8859118202e445741798a1600a41af84c508fe028c0b981810a96139c20c849702f2006c0c187731531060657f850707f61faa09ac51707960fdc20d41058b2a0e1a06ac59505b502d608281810d5a01141208319047214bc07b8595026a1a0412381510cde1a0c091815b016a08341fb8139049200f41c081e50a02152c6838de31a26342c1c3837106d62f3c0f480d5057b1d1c1ab40d581aa2ca454c41e581ee16541fb841f149a10e40f285de853f0b7c59687450d9d075e51a837712fd060602282410472041429783f7027202d412483b90a9e2a2c0eb82bd072e07241ab82bd05ea18e40f9829f193a32640c08bd712a10af63cd879d057906061cb8ca303020c9c63a42f585ea1c7405f80c70dc202040f042bd8aaa14020ebc3b9020a04e40228249048208e429783f7151608ac1aa874700320fdc5e988030f9e075c08782bc877301141238241047204142978139024602d418c82490d02142c28e83b90816347c3ce87af0ece165417a838688171474285815107320204358840b0cba1d9c17a82db86e2137c16d871c85eb108421b8a9914de2a8452b8a8707860bd2205c66f03ea1d9a1dcc50b008a090411c81050a5e04e4124835500322f4c40187cf07721974205441f882209ca205c50b00322f4c40187cf07ee043c11582bd03af29341df85a903ad0af600c8bd3100615443bb868508420af21dcc045048208e41aa824702a2041429783f702720c6412483b90f361e743b043b980321a041cc86b10cde0f3c0eb43558d020114123823902a20c64082812303ea1aac337857907ee02d427b810f0492090411583550f361e7468f87af070e03d421085550a02142c3c28bd30ba2200c3e785510d220b7c1bb8b2d14790d561fb8397010206040ff83550a0215546f1869c86ab0e5c0c083f7021e142c2748355082218bc3ad827286ab08ac1de8439086e12d420c82690f0a2f4c2e888030f9e15442b482df176a2cb43a240b5808a04142bc8123063208e4123868107f202d20f2c07704e502d60a886070d2a1ccc08880b4807b00f41cb4105808a0c6411c8241048e07940b68127027e17ac36f80fd06e6358c16c81050e3201dc064820907f60e7c2f485010d720d521abc35711ad0b7e5318b8b14f104160f28045048e049c09f80fd1ac60c641b982d904821b7c0b682390492142c28e871900ee376c20980c904120e7c5e482df0f0a04144c542df88fe043c16f83a794ae2a84552843b14dd0b7e3428bd3100620141d3842b0ada26045de891e820b295c0828aa102770f0c5374127808a091c11c8151024e04ec28b83b907ee1aec1cf8d05054f15546bb41e5808a091c11c83190492090430f86bb077217ac0f285e1027e00a430f86d50d761ae43a4871900ee376c2aa82090a020e5c20584070f5e347c234843d07a20b7c31d82a683cb187c022824904721aec1dc83190bd6091c120868103c9100e0c1844d0b9107960a887490c3e1b5428586b1021e1554201840d0a121a540f244038e3209cc238872e83cb079415343b9824e04ec1e58ed886932a04549854d0f01041e543810715310c7e1e485cd08310b7e00c810883cb11fc08481e5063d0a9e081821b858604220bcc1671aae05e2084c92914de2a1c52288d708062a62082c92914de0ee454340d58f0a2d8204dc34f07c1) (ReplayFast.packedGroup 6 0x2714790823f1aa2008214fc4bd0a321a640ab8ac2853b0e441c68b50852f0e346a8427f857e0a941cf40a38ab2028c005816b04fe35ac14b829d02fe03dc3b482c2853b09fc14b873104fe028c6b580f700160a5c3b48180852f028c77a82968533200c12b85ca852f05ac00580a304fe35ac07b834d02f109fe1e280a284df19f435586190a8509263108c34848f0f7c1e685f28483151c0358585198d08e64b4897912b60dd46a1422d894a26ea0bcc22d02f1018603089328437021449942158f1e014a106c93106fe23ca0f2c37d06ea23f20ebc37d06f6236a0c4c52707e5028e0518621057e083c00b879e82f326ec4e88753133103c60ba88f4819706dc1a785b6814705e4005816b0946028c1618bbb069a1b6a051c00b02f2028c47c893b135a02145dd8141015a0002051c0a3019603c20c2c17b0a22060e0c1837d06f6237a0c1c92f06fe23c20c0c16b058505e60bc817f8a16041a0bdc17b06fa0dec427417b90c60dfc428417586fe05d20bcc00b02d6128c161417586fa24ca0b9c34d13e105be1ed85210dd105b634a84c082d735ac00c4167949202144b6415b8d56156a0a4c5d3083504fe2e684688277146457b4139859e13fa095c817053a0622091c4350191047e10e83b681bb04e40b583dd07960374016411b87862e12088c2d50031042614885c6820f0f6c37441058cea1e4a081c13b14ad03fe30785c50dd61b642d386490afe135453440f195ea376c05080a304de02fc00e826681b700b40a880fb0a0503561e4802c816b163c59e40a79716135c1e18a4a813729b42fc8a28810f197c32e83bc80bf19b42fe40598b8a05fc5bc86d917a1015e1d983f503c101263938554808b12b430d8ce6807b19d4713400d8e7a1052005c00b08c6002c0068d33023e203417b8ab500f21a6428f8ee915fa2c241ca863102110036005800d093e09fc10a83f700f21dfc07883c90ce100360058079001a2adc5298b05007a0e3459b8e470526012402b8df3031900f6005800d05f211f4015816d041a34fa006c00b001a34cc08f880d0472127c016800d156a002c03c803d00160034022870700f2016435c80811a820e4406483f5087204142438e7280b3165405c84df0d4a0ecc1d6873f082d0116005800d1a66047c4068239093e00b4005800d1a6606144068239156a1c1c2ca839f072e1ae468f83910d49003602c800b063a127c13f802b00f2003435c8081008a18d2006c05900160c74190846b093e09fc03c800d007b3344139400d81aa0ecc2ca84e1007a3cec006403d8cc21654022803c80b3017c18c800b093e09fc014802b0d561a0437283f702a2147c02c86b901020e7c3ce82a680b30904005849f04fe1654015807901aa1c041d68059082d017e5dd800a80b31cfc14b86a4809306141cb400b801601246998321063a091c02c404980160f1402f800b0c2e1b5c1cc8391019212cc02485410206154c576404980be026c024800b0dae021c1cc83910966185c064824902e6040c05a409b8016021c11c80a680bf002c1e2800b010e08e40538319048e092412086170dae04fc07e80db07320e7c02f86ad0dbe0dcc1c785df09a212cc0b9809b016b0fec20a409b881a15ac2b78ad70c0a180c24a405f8016021c11c80a70492036c294847f0dae0e641cf838104d2091c09f80290482185c3ce801300be10441f3840f080e1cd42f28aed0a96100c1cc83810169017e00586d7010e0e641cf83931bd6185c3ce8013048208e468f80a7049214a4123813f01fa00a408d83190bd61a0407f81070a361114088846100be07cc19d817b013605bc46b409b996a112452b405f88c2006404d88d31aae017a088c4ad0c4a15c204dc09b069e1b6a083c0ff00161b5c04383990c2e1e7400982410472347c05382490a5211fc1c08247027e00a418c85eb020e060c28d8b5719de152c6eb868d1381040e28d800a8137040c04d82c2820f021c0058239014e1b5c1cc83810482185c3ce80131a3e091c09f8029063217ac28d8b5719de152c05a40ff80161b5c04380db0732185c3ce80130f0e20a206dc087048e002c11c80a7027e03f412083190492185c06d86df06de0dcc26882930bbe12cc0b9841907fa1c6206dc087048e002c11c80a7027e03f412086d706320e6468f8d1d05ba09ca05ac1031ba9029e29f812b02ea2b9a043c00b0d02343c33686670cc219ac17d843f078a03fc039827480b3146c27d40458f3a19ac33083f91e8e3bc431b83928017002c18e82fd008a34cc12385cf160a0fdc02c879d01690166022823904820924123800b1a660c7458285cf05fa13ec043866107ee19ac33680a700b2036c053826707ee0e5c20f81ff149a110c06440598cd6016406dc0c7016b056c3b140a787ee179c01e811119fd021e3308d270a2e11fc1fb866b014e021c1c08d1f0f3a036c6b687af020e00640c181f30b92330c3668b650d1a2872043cd270a2e021c3c640a78cc2349c28b850b07ee19ac11580b51a3e1e7406d8d6d0f5e029c083c6430d72185206dc2dd072502d669385170a1608ac04380a7865a1d9a043c70d07ee00f402cc29700b100f62f3872704d233443ad839701720eb42fb8418801702d401e800a80b30204352400b80b2048c05a8693008a0c6412382390d021a640438391020e052406d801b0c82)) (q (ReplayFast.packedGroup 6 0xa63cc80cb04fe03e4065837906fe08440a286ab0082090c11b81970b1e077409a867f0092114c014816c843f04d439c41dd8b1e0dfc1bc8bd31002330c0ee4197808208dc12185770c3a265c4d1834f0522065c443413580f204d2108c14512761874020822b165a1b644048bd30b72090c11b857713a2144c445807904a63cc44d2819903ea0a441c786a4831b085410184b4819703e4020822b1da633ec01e83bf0afe032c1df818d0d0a19cc4e689c31d560e040cc8ed88197032c5cf877083bb274449d89a515461d2c4e341978e5a350435d8252826b19fc25e81351e621a5410e82590059063628b8b9f01c9053612e87e6822b053428a410b861a00f2083c11517a502862c786f480ff26341bc88ec80930ca4289810702dd0106024801b0046010400587548093010400580230092275c1be891e80931a1405080230082087c00588050092002c14f883680930ac428988cc808301043508bbb00fe012410f8c8d1c6a1b043b2407f853201fc085837d121901fe0cb807904d6094414c810b06fa06344918925050a01fa085c0a10092065c03c826b04a2010414c86850a16087c1a6810b053e286a085c6730b7a1c6c2e486c5170a0bac59683bf07d20c3420b8bb9096e10b4214810b03731b0415f41978082065c2898299043e06e41be885e837319cc2e48cc30a26233c5c283bf117e3b6436484048277095c71a827504da020440b82b709020caa024c00b09460a64050821f069a0d4409d81b904220774132894116661a541ff8221009227ba108c34d042208bc4b142118ce616f401e8d250c9615fc18b83a313d906e63398869111e16f41178c8d0e362cb4453413b80820a64285834d042204ec0ee872104ca23fc0dc894e8277084405086730b7a1c6c69280410532142c10f834d054e04ec14f894a82772e141df894f12e61c7c34c82e9130e141c09d42a7845e2ffc01e83bf0c960c5c14ec10f15ed084614c80410a160d441a6829d0e4208446468864842308bc0dc803d0422214a14ec6730b7a1c6c0fe419781420a645dd81968533010414c8bbb0a26002c4454299801602844e8421382fa05dc0e04041842601040c680188083084c10f804106fa24341be827f0d0a063449282991d3e09dc1df82b90d823b6214ccbd310061f9449285810c020a16212891a8083002c4d68bd31006084c00580a104fe0a8c0c6804084ff002c251421385862eec00d821284e308bc76942578c3a38d210ac51f0429087e5dd821f04ae0df438742578142084c00d87470585087e005802313ae002c0508213003605120c6c00b043d02860508241040a1b5c75a80790a5606347a5870303bb01e413840a184821b5c05083990c2e0e7c1c6839103ba12ac36b83990a36154c1fd85750a021b043818e3083fb233c0fe88768143008c120801b101a036c0a0825709b2244413f83510e4a000430b80a084ff26d444285110585095e120880d0946090440680db01f60d44646801b0ce616f438d88b711560f0c08d8bff10e503ee00d86730586183c2de86e30e3603ec43e887f02362ea444382118afa1bd207dc51102fa05dc49789a91ce223c206dc5210a7e1b5c34c851505a62ba41e5813d004e03ec06d835f0aa60842120c00b01f108f65dd8738843f128c67a832e842b01e45758215173d084e005873883bb16cc1b041b9845e021461d418f82f60d3c1a886e680c3255403040b98b2a02e20c4c4bf03b904ee22d813a829b053417441818bda13320bfc257094501fe345807e80230f2c008417582ea24720b7c85106f221ea0a2c145135905ae1df844a820f0df41ba8854816719fc05940418f9e277c5ec8b8f008219cc1e0810706b2274441c89df0fca1d7439b89c7047a14d20a2c9d1050a26ea083c32f0b9502ce355861d163d028e34c8159098a2b0a021c6271cd900ee25e81888047008c02183db0482008c0218d6b001605ac0b781070a1600ea021c0231ad6028c0218621165e083c11f829d048e0a9a021c0a3028a35ac1c680b31776008c005816b0d3609d41e28043001e21e401d41459ad6008c329800b177605ac3a3803b8ce60a645e94023814600ec1c6800b02d6008c1ed8107165e142c0c04023804605145dd8746828b028c01d8d6b001605ac16d8621053a0ae201dc14502fe05141ed8d6b0146002c0b5867317a6200c59782cf007505160a280230e8e051428580a3001601e40ab8f110926014c15e4145828a35ac005816b043e09d40408e33055505160518d6b001605ac03c81b904e239840c0406b828a063a01dc2af0b95008e011850b020e028c2c38d6b0146084c1c686d70076188415c8d510b1a09fc035403b8016028c6b580230a16084c23181410c720e340b5859b01661c840078f4f18c6000462a8c4f18ae0b2401d8dbb0e25008e0b7802285b70e340c0c2af0585008e6b580a30cfa008c29581810c420b6c15c82f507222d4217ac6d7073a057c2b7820719e5060600580a304260e341578180843f09d40408f3e80471b5c6b580a305ea188416d82b9057e205c011821f04fe0664035858d1aa10bd66b5800b02d6118c155c26d0e42346c15542df8a7e391c6608d59017a386216dc6d71c5d0b3e35682ff071a3a8c32e8bdc8557050464b8c891886317c1558f4e857b35e424e42af87ae0f941be8456854f) (ReplayFast.packedGroup 6 0x2760c48237013a188c062814101c60e5c1cf8f2f071a0e4409386bb01ce18fc0648091168a3544685836713ee183455740e7848606b4073836709de047e262838881cf10cc1e485ee81c7188c12182370eb2341431f80e30732066435886b701ce0244075846908ca0eb431781590c59039e68287590d32159c3f883430c5a0cfc1fb833481c708dc1c68209168a039c6a882731a160cdc1988367098a14c408640c58fd202760c48243046e006c2cd809d01ea1acc35c86bd0d821874040839f0412039c2bb827306720cc4337811f03420ec4225409d8312006c07a8189048608dc00d85770d3202741cb839f0702049c35d80c50f9a1b64661880917a6142c34f819f0a961b3a062c67f048608ac2d1816b0afa3c2204ec243013a1d641218237057603142bb867f0a2e067c6838566813b038c04e418988c601e45dd8f29053e1a640ab851f1bda060c03a81010311065612e8a7c831f0984136416b845608dc121816b0b5106361e583668313132c0644145808208ac1978ed281eb002c3a38bd3100605143e780f4830701e40f840f586a20b0c1888313165a03d445a4179815205e40c140a98c46185c36b851b0151060e005801b02122f4c161880310021f94661832f13b60bfc42b8ed513bd05e6311801b02f2142c3a386170dae02a62a084ad07320e7c2ba83910aa602a20bcc67517a6200c38a85bd062215443e78b2d0b463914324837d0626134c48940a9815216c4678416f8a360324315855307f6067c6fb866d0635023630e81f5002a023415c83bd039210e42d9839682d3158c304406d8446102403641538aee094a09cc549012a365a094c1a706e5042e21b802c81f3002c0094029886e0f242ca8a54802700a400c80130e7207ec03c80f90c3a2eec11b8243072e09cc57581d5023a163c1b380570a3e1a5459e81a3027103e62cd801300521ce403c8cf703ee03e41ec802881f32e7c0a98274805f026430d82bf0a9200bc0e9402980260f14014873880ef06242ea4029802633dc014814500520d34398834d0d0a27f42b689f0805300a400981fb00ed03d63428bd3100a1bb440183110c922caa03bc5490132073c0b4839680531ce400983c5002633dc00981fb005201dc575810f028a19d41a685b506f608bc067c5bd1d5200f203bc029002607ec5e988031d62042c0a240298e7200a4664801280531ce40618013005207ec39c40298e72004c2a480cf0052017e0d3811d039900a60678397071e004c094816f005207d430d83c900ee00b407c82950d4900a639c801302de152409480cf005233940e6808f034e07d407c80f502f225da014c0cf002604a40b785490c3604740fa80f502f2060c014843708ce071c1b7805700bd060e0098549071e0324047813e82f3186c21a848718b9033e5758397002604a40b78013023a07d4067416f8e7205bc57541759c3a06c20b7c739021e004c07b839707260b740b7801301ee1d3c0bc416f802603dc03c826b0d0a2f4c1158803137e277c0d48238821715441a681a908a9015e1fc805680ef01dc085402f83fe2f1414580c9086a129c017416993ca2f1209ac65b155903d668580f5052a00b207cc48901f104a60948e108217023c6de41098b6e144428989b281f3186c07a83711d7a048a067c39305b20b8407a40cb929a177a014c18d0be5004e005801307b200a205cc10b177102d611b82788027004c3f4802880ff183c37986110e161bf42e58823032a08cc0a583630a7a06fc0f38385019d004e0058013032e078c065401380260904065834d0369004e005807f01f2078c014807f01f2142c00981b700f202d41488cf50172090c1b385c302aa04240c540b5836e002c228867503ae172c2e2860f0f8a1b6437586f3016a2ffc11783bf165a077207cc07f002600a430d800b17a6200c400875d198603e4161813502ea060c25c816d0cd614ea07cc61b052233d405c8b4504861b4c2fd8435070233141e8407f802600a430d854101f205a4231800b028201fc1878b1a80ff00a416180c3031d004e005801302de01fc0f1c34d0f2901fe005807f036e2eec115803d19f615fc1df81dd973e1db20b7c0130052186c0058bd3100620043e7875d198607741a6834f05860ca40b78bbb0456168c2be864902da16920eec68500fe2012009c0290dae150430d86ab13d20e6430b86550f3a004c2d980f4836b002c4ef8685137e08ac005823c81971cc406541978052002c06187388197002c06582c2831b0a542fd40f98d56188c2a089e90cb2195407c41738946172a0b6cec7008614d209ac20d06fa08341bd88e081f30a44541847b168a177a03fc1e500fd032e3d18998809323e44e389bb0092274205ac8db128e250c4a280498a1a0fac5be81b5161d00a62cd800b009200a40b94049935a00a601480cb069a006439c83e1009202d2065c0290032032c4448739016b01e405a8e4d0e22121c0c640cb91121ce4024c2050e220852014c799008208ac014804906fa0d341a88acd19f600f444b83bf0afe2e7c50c4049808208ac3cc802913be2b341bc8241028a08ac5c787cd19861b14363804913b62694356821e809318a40f18e4b16ca1094192899080531e64020822b0ce600a41be834d06a23b4c67d803d0b7a142c1df83c30c9615fc6928317021e2bdc4488b9f13f1))) (q (q (ReplayFast.packedGroup 6 0x372c4608975045e069205bc10300e902ce34980b70e2e004406a80b281eb2a5c46a8dc11a7a249a059c0b30cea07cc2e5882301ea145c25e800b0332028c2b089e081ab02dc00886750b96208c05981f30d3212f428b80d502d20c0412e834101eb0e0436840f185760afc10c8296816f1fa405b40cf93a625f41178478816f033c05b80bd85fe0e347238df315f502de05b80a1097a1a6433f80bd0a2e028c5618333066e056c121807304d502f625e86990d5619fc0c9851701462b0c19987d102b6165405e807307ba1b040b083d10f5e378c79640b7833202da067c67f0d3212f4067851701aa05a201fc301007d035609b83dd1965034621c83cb19a902e600580b8819f1aac180825d043a2dd411440578c36015c21b83bc818b27245408a2f12ea15fc0fc40b9878a036a05bc517097a3b6405e83cb0c5a05641d540b384ca1bd405d82210b1e3c3c01040ad80220c2a055c3751489027623b89a706fa242a030c061127a0ddc4d3406186f60dd44af405380c201e4005814f030637b41e3851f0406028c064805307f638242bd8416811b19d408d89ae810319d473c40778afe02e203ac6750b8a16f436c87b113c6382c53740619bda04c4090806080db1aec1cd406181020ba41fb802c807f08dc218403d8cea171436c8b2d0166277201cc67500722e144c240398cea25245c289dc8023002c03a801100c201b401f83c5030a19d401c835102fa05dc288892f11e226c4307814b0dc6267475981bc807300fc03a850b078a01840368011030a1b5c33a8323007a0d4c428888110fe1dbc25c80fb0ef6150425682a90aea081c2a585530192375401c82330582077c1c5403d807e01d41e2806100da00440c2869f003619d430785bd0dd600f44368f4f10d612e405984d5061a1674391403d8cea171436c801b045e2524059803d165a133c2be86f5116901d605b83c5007d0186036803f00220f142cd8076807f002c01f806d00221a6c030810910f20dec117801b016600f40c0857d0dea02aa030c06113a200fc030801100da01d400d8bd31006154440586fb058602341bb809d1c8e06443ae89bb16fa271a046c92f011a24c204ec99d133e02365c68171161d01d600d887f110201d45e984b90a9a02b203ac86310f60ddc1614061807e01b4008801b06a20234435886d05860c4c083403f80da004433a803f00c21a7c03a809d01e223d4441860f0dc61fa4109821b1355027600d86750a2605ec440854d0b7a1fa46e9871b0082189c11580bb165a221a03ac0610d3e00fc0368011003619d41a8817b00ea21b4437854d0b7a374c38d86270fd202ec020864f10e501d6285801b045e252405983bf0539018601f806d0022006c03a8061018a027449888d90d0a15340f787c6818b03c4161409d807e006c008806d00ea1244161407586a201860bd82c2807f01b40088547007e142c03084bd15d210a405e8125018a0efc036801100360f2c1d582cf00e9018601f806d002202742858547003612f45748429017a04941df83cb07560b3c4ef840106ee0184289887a813b142c00d837b045e252421780b2807f004400d809d17a60b0c40187cf127601b4008801b06a200fc72181fc813b151c33f80110036027417f8e4701ee069c5e988030f9e1a6425e8e9d02b615f409b8e950b41027600d809c819b099472e40c590c6144c499407586a200fc200887480db002c231806c80a30144127406d830601b4062850b0d32055c0a780751bda01e456180a30192040402983fb0082173420b40c5830602de00d8bd31006004433a8172816719d406740ad85fe109a04ec01f0585011625685410c36117c02284210106335c25d81c080ef0b4c5ca813d004e093c03b408d86f609c2040c301029901b600d8115053d011e313881c8023002c00886d70312006c30b819507320f1402386230c3a0104026829700da0504056832318ae315400080d10ebe279c5c485af18a609a419b8c071892058c066406d8036004436b839907020e340238623078a05142858041048608ac1c881950aee051c1df84b30b5213cc3e6854b103d011e00886d707320e441e281950c2e0324023869704ca0fbc14b83fd0e5a02dc2f3854105a219544f4404780220f140c4801b008e050436b8399032a185c03682970c721cb4004854113d202b458d406d80220f140c4801b008e050430b86d707320e44064838d032a01b4020826d057e150466682b3086a0cdc1988097035a06bc08680d480db1aac00886d707320e440ca8617048605ba023c6d7078a0e640ca867f016614fc58f8297026a0a046c182b9008e09a403640778fd20102008c12f002101b62bb88170a8a38541ea844b06063712008c07700da13e40c4801b032a09d407a8547011a1ae430e8081073e0a5c15b80931b260044225408d85720afc049857702d20044659840d024a07240e3802d072e391c0468d5080db01dc0208623057e025c04882b90312065413a818f02f215142bb84dd00da0f542098ce3035e03f47238123054101de04e81890b3608dc12180c50a9202645e28077005e074c0ff829707321ac435b85d70286157c1b381d1024e104c79485cc824f130c2af869909ea032475e81b080ef090c11b80770132152431183d5169e04fc2098f28818b027400d818901ea090c11b851702d1) (ReplayFast.packedGroup 6 0x275a03ec07d0127000439c409181ae0a0c01a877c811b002c4d9808d000227d41a5852d1161023652f800113ea0d3400589b2811302ac4f1408386d63542040c0d30e0a022203fcb1d16361b0a009c001002501ee6dc89e280ef188c2e681390abd01d634683831d55010e2a68dcb0086374a039cb271bcd007600e8f0a80cb000419e405d8cca17c202cca2300262852029c1ff0191005600a81bb11f5008e1228022809b000407c40458bbe0dba01ecad10cd60172019c3ff0d2a076a017c80310021d74661816c8003002c00040058e9a1cb2000c02f078a00bc00086d70c2e0e641c88033000a00f4020804d046e090c6c1816e807b02a40004033846200f2002c02f08c602e429481130dae0e641c6839f03d22af400289211472052c53d402f800200cc0178039848a00fa017c053005d00ce00080330c42091434c83af01d208fc0c78038804713e4011403f9e1a008a01ec6210dae083c1cc86170d0e2c0c14b4039841e03bc150402f800a1a4c010c1eb1541006e29f85230e7615dc1e98428800300bc231802f078a008401c8041005e000433e824b04761a6405c86ff0282146c1d7801b0d6616b42d589f706361d0c3368a550882067a00dc0e9035a00f2000c04115ea006c00284d90586036c01f8141122214443928000807300bc01c8045004200bc1e280050d0a131c00d86730aae136448882c30a221a64442882f1062216c45d86ff09722274178807e808b00bc01c8021005e001405c803f85ca26d201ec303023d00e628d8286805f014c0178255004100be017802100361a641d780531cb600e4342803d137605fc6a1403d8d0a0d440328d43116d00e602986990cfa1fa425e83db1a720b5c28b80231aea1ad405780a3053500be0108053000a07aa010c0210d26278a010c693005e161c349802f075e19e475d8061004100ce349802f800a2a82014c58315610086552898b154e3aec0f985831702291200ac1bb1d4900462ca81a703ea0d9c04980f2800b002c008869313c6001400a80210d2600441ba8029071a2912014c37d06260dd41888693054600441cb8a4505fe391c72181f30c7238040e181c5068e316462d8c5100020b1c134807b00663022010c00b00221a4c4f180150022001442b8693015500560028693001602b2002c005078a1a4c38b800b0022029400880050d26005436b8399071a0e7c0f48381001619d430785bd0b921b8c69285bb148a278c0ec87bf045609dc15b8083038224a200ac6930e2e002c00889e3014a00840088ebb0d260052010c69300221c5c010800b0149008605080bd0022002c0028693004219d430785bd0dc63494017851b0052278c4948097131608bc04880ff03b20efc2648045145d00a633a860f0dc600e401e80c5077e20ec25c8029011a011447d40298d1601da010c717000a1a4c00580110a420b7c4f180158cea16f4692898b045e07645224005802a00140598717002219d401086930b7a1c6c0148e43191a08ac01f8a6f00b205dc2678b5d11a9016633a85bd0e362f44087800b00b23a1c1df80730cae045c45640738a9202642b9881503a2031c0ba403f845619d42de8d25001611e403980750a1e00fc6ca40758cea16f4692860f0dd6002c5c58df1139101ce4de81d9145100a600880150d260084059871706ae00a400588c88053002c03a80b7007a08ac27c81028043005400280b30e2e002c008869300e6232413280f70b3619d42de8d250c1e1bac005802f0042020428580288103135c32b83c31d1637c2014c0bb0ca20b44014407394de01cc468857f0d16278c18a808080e729bc06a84b1007900fe0ec88a2805f26f451483ed12d9005600280b30e2e004400a802f007e1a5c13287071e8a323440b807306ce13bc4cd80cd01e233ac3d5403f80221c5c0598005002a00bc005869302260244115813a805f00fc3478e430b3619d42e5860f0b921f1437586c7005e002c089850b0176189c07a80a70136361201fc00b0d26044c01f40b7812e29ba00ac0050166008400a402f8dea194433180298e0e1a5c00586f501760ffc64686690cd6164c6e78edd059a0522010c2650e0e1bd405d83ff0b2600847348b471cee05643ef8cfd00e6336200ac717001600443498113028218e40f9801506ae318200ac0110e2e1a4c0f9863900160504089850b14de025c631400581661c5c00580110d2600141ab80b6800b02cc34980110e2e002c33a860f0df6028400280151172296452f817102ee2c3a00acf2713c5001605980150d2600440058717005e19d40678005077e01d407f80e313c5001659b829505260e342a4861b0052001409f40cf94de033c06ac357012f278c33a85bd1a4a183c37580750b3e37c201fc4b101210056059871700221a4c00a800b022600fa048c675007a03fc53783c314a100fe33a860f0dd629bc1ab80a6802b028400a800b0d321bfc0a0802901aa00fc1cf83970d760e440d685cd012203245e480e704da025c19b833114c200b2048c09101d9035630d800b022619d42e58823072e0e041c886d10c4e0352067c6750b7a3494067860f0dd600f40628b8b1b2a038e1178878802b028468287590c36002c08986990dfe050431f8d0b01aa038c13a82b902ca128400a87f1012e18b206ac67514de089c30785bd0842278c3798d25019e)) (q (ReplayFast.packedGroup 6 0xfc125823b003608ac01b82d5077e00e4339837d02320b145888e3a806f008c0d9869b006601e401f824b0476006c01b80398046000401c892b13a21a141bf8d42806f000401181b30d3600cc03c803f049608ec00d837d009d008e00080230f31006e102852b003600da011c01900460004020c04d1429008e000869b004600cc1e2804101ee1da40008041078a33dc027c73104f9010603c81fb0c3203a408e818680330d3400c400d834e02643118bc5001a01da01accd7056a374a003c00702b500c600385428057001c0e5401380e602a2007cd2d150e00ac00589c6800f01ac13980070d6e09d410b80010c69001e0208adb00de107400782a300ba01045fb8013180217745f084190b72002470f86ef0de21e5c6ec8f0103362fb41d08007009e01c4580401385920b9c3af89e70012387a007c25f00ba010403786bf0cfa1adc33d867f0d7a1a04045800f0bba2fdc60082c908e600d45b98edd1b1a01440188bd5160211a403f80651dc6113c0408013010900d601a867b0d020284164867d0cfe3b8c41082ad045e1be45508a630d521a146a180de801f01bc045841d04be017402085b90cfa1a045fb8be11cd610642378627077e3b7445e8b73006a208437786f10f2e184c7808bed009e020c5ce800f01222f1c11a408b80822b6a043c013096101765db80418d6e098c02e804107fa11d2041c60b1a350176037805d15922ebc20c8ba708de03642dc800906b6387c1d0800707521bc45d58dd9009e2bcc038c67d0cfe1a0412f82751dba3cdc15184470115017604185b90cfa19ec340800900ca01c4009805d0ded020e0418ad50a3e0102041c06f0a161d42037c2750d6e0e7c1cc80eb00de0004139821705ba099c7358483019101be35b825a80d701e40204059890a123c73940418d02002433e867b00e6235a013c02716f900ee18284e2806f1e3c035403380120122016cd7d04f2163426d849b0a6500ae0008ece804f2f945c34021800a023200fc47b0c3a0a44065401d8a92186c62e8469012a042a004c00906960d3c696801e801305740374005801600241ed80050002149400e80f90142230c02c401d80120f6c002800b0a4a0082006cde1057d002676c878b1aea001435d8001006e1454005801d015618d2002c0051db21fa428b878b0012003409086bb097a3b2c12c8cf717760e7c1b38d0d07ee021c282400d9416141c21140098fd200340158008801b001401d80050f163b6422c80a507ee1aec28a85170fd20032004c61d0b2e009a002c02d0066002467b87e900021aec30e839f054a0014236828b072500ce019806d005b00241e584bd04b2278409081f5005a002430e83cb0fd2009a019c0090c3a0f2c25e825919ee1fa4152819913c204843c182bf043200b2013c28f015d00260198f4b0fd233dc25e8259015a02d400083db0066010428b854f02660274059802713b200247758277044a0934041833b03e62e0a059c1530d8202cc15c40b58a2e33dc3f480ad00660f2c25e82590b8217ec6f9828d025a054c09581b881671b0415f82a1017e1172056c033079612f412c80ad0bf608640cc8152815b00241e584bd04b2145c33f80b3043a00b413c8155015a062a059ccf7031a055409081ad1b65020e50b8a8f14f601d451c403399ee1fa400080b301061e7401940838796020c059c0b3079602d405b881902aa0d9a05bcb950a2e15542428e72816b0f2c05a40b38166101c1e58237097a096439440b380021fa467b83fb00660f2c041c4bd04b2170c059815304f200b43608155021a020c15c40b3897a09641e585c3004e0a340d583728067354c0f685b3056d00263f48001001233dc3958bba8013145c00086ad0d56057c3ce865b097a199c33183f1006629dc00440af89c20e9426f40ad880e104476140ab9e3e2b3a054c01f118601ba02bc3c900ad029e2a683e2814b12fc06840a38a8e0372050c01913c5026e33a8610806f145c0724031806200dc620408582ce021479a4077851201da04bc00b1331024e2448e6e80e7000407c87f880df002c0008999000201bc6968351144501be00088988093012446b402f809200bc29488d68093002c049402f8016000439c8529005e0004511402f8a520d3c1a5801f8016278a00cc019127601244d2806f1376271c04b8673000226641c182f30f72277c00f89d10f2a00ba00fc673138e006449d8049134a00044cc838305e61ee44ef801f012e09bc5cb88f8805f162430c8685005e01cc04d86a2803301244d2809700de02844ef80190002024c4cc801708c60e0c3ca8e2481432c0c04b4049812e01244ef80a1048a33d2050c0a1012e01244ef85890c3201bc4dd89c7097200044cc826f0d1227443ca802f0d4604441df822d0f5a330c3db816c814302840378795094623e404b89bb138e00044cc86890146200c3518f490221028e49d86731779012603786730bea006405087950002266434486a31006012449d80f7177a23e2024c0a100de1e542fa80190002266434486a310161bec401875d0aa2025c01180488143118c049409b877e044203ec289071e0db2017c4b9005d01be04b807d01360104122809b11f201f44d6893b008208ac339823b049615dc1ed82d513be01bc13b827b05ae145c4d28acb0cd6171a04dccf7012501f603e80978026) (q (ReplayFast.packedGroup 5 0x2847248038803f018400f8014804714940028517097a0b5c57b819d00320efc0058015004601dc2bf80870209008e28b8b950442008c02c85548047149400582d70025008603b8023007d000e00f86190d5a00c4010801f0006069c074402380e200a200ec60f0de60072010c0090041007e00080390032003400f822f06f6008c177834b062e0124087801a80470064006837b0e12026a010ccf70091007e0508a53006500360068036803b15f432280428007000c027805d001a00440058abd003a0dec01b401d801e003407b80010c1e172437586f3198613c402481fb00da0e042a68dcb014e0b2c21080468023002c0504007806e02841bd8b7e8007003407b803b0006030400381cd00962f340a8803300ae178a003c1fb0065000e00680f70022014c0e7804b000e0b8c001808f01c210f41d983ad082e002428f8048800700ec001809f008a0c1c00e4007801a03dc0088053039a012c0e7803b003e03840108151001a03dc00887eb06d2012c003805f0065001e00381f503c20dc42ed82728043003407b801100a60e5a00fc00d01ee027c022866d00ae170a008cebd06e60db43358e40801b0f14007800d002200fc00f800d00ba00847238038804301ac212854d004a00642c086750d1a008c32682ed0a6a0dbc3798381104e379a00fc00d132a00aa008c29115a20db4335801e801b017401280190cea000401080a1002200fc2c0800d007e153401c868d05de008e0358425101e12e4002804e802315340c8861d052200442ae8da70842189c29c86f3104e1b2c345805500ed0046008801e804300040d3819105f202c401080231505008602d854d007e00e401388230eba3b94010806e804f009400c858105f2379c035838106ca09dc0518027009d0086212853918da008202ac94d012500ae01586a700fa0e542e68054804b009400b8076804b2cbc01285b900e200fc2c1823f048e16fc1c0807f04ee35c42ff406f800a01ba02dc6230a9202640588bdb00b6157c25384af0f1216cc5e2402f88c600ba02bc59500ad01fe183812880330064550407b8032022203cc01900f501de00c8aa480c30064030401580320052039c0191b7101c600c81f280df0064524406b8032295a032c0191251017600c8a9880a30064522404f803229ba026c7b7198614dc697404180320d2c23188d6807f006455340398032288a01bc0191315008e0fa801e803701e428f8f2a8033002c00c80010082000434d803300f2006c3f483db0a4e2c5c2c5841b0906080403c873f0c7a1264323401b800227f4000802300361a8408883bf012e0df4105401b804606cc34d803300f2) (ReplayFast.packedGroup 4 0x1a5a0014000800b014201ec1be837b001a0192000c04f0cee001c02e85c90f6e0024001800100721a34007854d0972372c5be804d08420644176803d006a00fa004c051009e19dc003805d002601d40074007800e00240618048800f0004005804f01420044003802f00ba187433b803905de1a3400a800e800f013c33b86110e12002c05080090006012402880070032021c0ec810f003601e2003c04f0cee0044005800300a2000401c868d0c221c2c1c18f1300ce001a008c06b009e00fc00b80190f66004400580868023002c00e806b007e013c00b80190f6608ac008401d80d600fc027801700321ecc11586770b96208c03b8071003a00a41c082771dd5005e01f804f0cee007c10780170041007e02786770c221c2c01b80010072018c0018050803b01dc0388b648027000401c401184922eec00940038022000c2544015897200743fb4011802a004400080410071005602e8011000200e41778005009e01cc18480150cf21a342de8d25003e003c30786eb0972153469d8035077e0b5401f402184ee0082002c0230a2e14940028d391a961b04034802d006500160058004803f007c0128018800b1494002801f13b20064011810f000216f46928025810e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32180 : (runProg 6 (evenMask 217) (s32180,get4 s32180 0) p32180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z800 96),(R Z5484 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u107 Z1805 107),(R Z6710 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4791 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5830 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z7397 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4972,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z6094 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2237 107),Z3376⟩,⟨⟨Z573,(R (R Z5300 u56 56) u120 120),Z573,Z573⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,(R u57 Z2512 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5504,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z297 u69 69),(R (R Z4823 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),(R (R Z5860 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2054 u56 56),(R (R Z7732 u88 88) u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u28 Z3091 28)⟩,⟨⟨Z470,Z5045,Z470,Z470⟩,⟨(R (R Z1340 u92 92) u94 94),Z6172,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u100 Z2279 100),Z3430⟩,⟨⟨Z623,Z5333,Z623,Z623⟩,⟨Z1659,Z6492,Z1659,Z1659⟩,(R Z2581 u54 54),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4359 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R (R Z5581 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z7014 u116 116),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z322 71),(R Z4881 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5968,Z1129,Z1129⟩,(R u121 Z2119 121),(R u126 Z3207 126)⟩,⟨⟨Z489,Z5211,Z489,Z489⟩,⟨(R Z1389 u92 92),Z6244,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2388 126),Z3498⟩,⟨⟨(R Z678 u46 46),(R Z5391 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1718,Z6580,Z1718,Z1718⟩,Z2619,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4749,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5775,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1972,Z7169,Z1972,Z1972⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),(R Z4929 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z6029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2187,Z3321⟩,⟨⟨Z548,Z5264,Z548,Z548⟩,⟨(R Z1469 u61 61),Z6328,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2475 u46 46) u64 64),Z3548⟩,⟨⟨(R u7 Z720 7),Z5413,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z6646 u116 116),Z1755,Z1755⟩,(R Z2660 u116 116),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z806 u79 79),Z5489,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1849 100),Z6747,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2758⟩,⟨⟨Z269,Z4795,Z269,Z269⟩,⟨Z1051,Z5838,Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z7562 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4976 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6116,Z1288,Z1288⟩,(R u107 Z2241 107),Z3384⟩,⟨⟨Z594,Z5308,Z594,Z594⟩,⟨(R u63 Z1571 63),(R Z6444 u116 116),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u121 Z2538 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5549,Z859,Z859⟩,⟨Z1888,Z6897,Z1888,Z1888⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z304 7),Z4855,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5878,Z1079,Z1079⟩,⟨Z2058,Z7814,Z2058,Z2058⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z477,(R (R Z5054 u56 56) u120 120),Z477,Z477⟩,⟨(R u28 Z1349 28),Z6188,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2285 100),Z3451⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5363,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z6508 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2586 u54 54),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4683 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5715,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,(R Z7051 u116 116),Z1925,Z1925⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4889,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1139 7),(R Z5986 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2138,(R u63 Z3231 63)⟩,⟨⟨Z493,Z5216,Z493,Z493⟩,⟨Z1393,Z6264,Z1393,Z1393⟩,(R u126 Z2394 126),Z3505⟩,⟨⟨Z689,(R Z5395 u109 109),Z689,Z689⟩,⟨(R u100 Z1739 100),(R Z6596 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2630,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4773,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5781,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,(R Z7200 u116 116),Z1976,Z1976⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4934 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6040,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,(R u107 Z2221 107),Z3326⟩,⟨⟨Z553,Z5273,Z553,Z553⟩,⟨Z1484,(R Z6360 u88 88),Z1484,Z1484⟩,Z2485,Z3566⟩,⟨⟨Z758,Z5427,Z758,Z758⟩,⟨Z1765,Z6660,Z1765,Z1765⟩,(R Z2664 u116 116),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z6884,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2767⟩,⟨⟨Z289,Z4803,Z289,Z289⟩,⟨Z1058,(R (R Z5844 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z7622,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z450,Z5015,Z450,Z450⟩,⟨(R u28 Z1299 28),Z6136,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2258,Z3390⟩,⟨⟨Z599,(R Z5319 u109 109),Z599,Z599⟩,⟨(R u96 Z1584 96),Z6464,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2547 121),Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R (R Z5569 u56 56) u120 120),Z884,Z884⟩,⟨Z1897,Z6909,Z1897,Z1897⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z310 7),Z4861,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1098 u54 54),(R Z5910 u88 88),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2071,Z7839,Z2071,Z2071⟩,(R u126 Z3195 126)⟩,⟨⟨Z481,(R Z5200 u109 109),Z481,Z481⟩,⟨Z1378,Z6212,Z1378,Z1378⟩,Z2310,Z3469⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5374 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1695 65),(R Z6516 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2608 u116 116),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5744 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z7094,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z337 7),Z4896,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z6008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2157 u46 46),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z518 u43 43),Z5220,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 Z1410 28),Z6280,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u63 Z2417 63),Z3521⟩,⟨⟨(R Z703 u94 94),(R (R Z5400 u56 56) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,Z6612,Z1744,Z1744⟩,Z2637,Z3778⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4778,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5818 u109 109),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z7267,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2965⟩,⟨⟨(R u1 Z389 1),Z4942,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2226 107),Z3352⟩,⟨⟨(R u28 Z558 28),(R Z5288 u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1497 u94 94),Z6392,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2495,Z3585⟩,⟨⟨Z773,(R (R Z5461 u56 56) u120 120),Z773,Z773⟩,⟨(R (R Z1790 u36 36) u43 43),Z6672,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5499,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6888,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u126 Z2803 126)⟩,⟨⟨Z293,(R (R Z4810 u56 56) u120 120),Z293,Z293⟩,⟨Z1071,(R (R Z5850 u56 56) u120 120),Z1071,Z1071⟩,⟨Z2032,Z7684,Z2032,Z2032⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z459,(R Z5031 u109 109),Z459,Z459⟩,⟨Z1322,Z6160,Z1322,Z1322⟩,(R u107 Z2272 107),Z3424⟩,⟨⟨Z615,(R (R Z5324 u56 56) u120 120),Z615,Z615⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z6480,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,Z2556,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4301 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5575,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1909,Z6942,Z1909,Z1909⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u7 Z316 7),Z4866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5942,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2089 57),(R Z7852 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z485,Z5204,Z485,Z485⟩,⟨Z1385,(R Z6228 u116 116),Z1385,Z1385⟩,(R (R Z2319 u46 46) u61 61),Z3475⟩,⟨⟨Z657,Z5378,Z657,Z657⟩,⟨(R u65 Z1703 65),(R (R Z6528 u88 88) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4743 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5766 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R Z7127 u88 88),Z1957,Z1957⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z6020,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2171,Z3317⟩,⟨⟨(R u107 Z535 107),Z5230,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1447,Z6304,Z1447,Z1447⟩,Z2459,Z3534⟩,⟨⟨(R u7 Z713 7),Z5406,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),Z6632,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2656,Z3787⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4782,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1025,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z7303,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z405 1),(R (R Z4949 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z6076,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u107 Z2233 107),Z3359⟩,⟨⟨(R u28 Z563 28),Z5294,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1510 62),(R Z6408 u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2505,Z3596⟩,⟨⟨(R Z783 u32 32),Z5468,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1794 100),Z6688,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2735,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z801 96),(R (R (R Z5485 u56 56) u109 109) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1845 100),(R Z6712 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2749⟩,⟨⟨Z247,Z4792,Z247,Z247⟩,⟨Z1046,(R (R (R Z5832 u56 56) u109 109) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z7466 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),Z4973,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z6100,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2238 107),Z3378⟩,⟨⟨Z577,(R (R Z5304 u56 56) u120 120),Z577,Z577⟩,⟨(R u63 Z1566 63),Z6432,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2518 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5506 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6894,Z1876,Z1876⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z298 u69 69),Z4824,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,(R (R Z5863 u56 56) u120 120),Z1076,Z1076⟩,⟨(R (R Z2055 u36 36) u56 56),Z7793,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R Z3092 u64 64)⟩,⟨⟨Z472,(R (R Z5048 u56 56) u120 120),Z472,Z472⟩,⟨Z1341,Z6176,Z1341,Z1341⟩,Z2281,Z3443⟩,⟨⟨Z624,Z5335,Z624,Z624⟩,⟨(R u1 Z1663 1),(R Z6500 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2582 u54 54),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4406,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5582,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z7032 u116 116),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z328 71),Z4883,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5972,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z490,Z5212,Z490,Z490⟩,⟨(R Z1390 u92 92),Z6248,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2390 126),Z3500⟩,⟨⟨Z679,(R Z5392 u109 109),Z679,Z679⟩,⟨Z1729,Z6584,Z1729,Z1729⟩,Z2620,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4768,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5776 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1973,(R Z7172 u116 116),Z1973,Z1973⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z362 71),Z4931,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6030,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2188,Z3322⟩,⟨⟨(R u28 Z549 28),(R (R Z5265 u56 56) u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1470 u61 61),Z6348,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2477 u46 46) u64 64),Z3550⟩,⟨⟨(R u7 Z722 7),(R (R Z5415 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z6648 u116 116),Z1757,Z1757⟩,(R Z2661 u116 116),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,Z5490,Z811,Z811⟩,⟨(R u100 Z1851 100),(R Z6762 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2761⟩,⟨⟨Z270,(R (R Z4796 u56 56) u120 120),Z270,Z270⟩,⟨Z1053,Z5839,Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z7602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4977,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1289 28),Z6120,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2242,Z3385⟩,⟨⟨(R Z596 u92 92),(R (R Z5310 u56 56) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1574 u32 32),Z6448,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2541 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4021,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5562 u109 109),Z864,Z864⟩,⟨Z1893,Z6898,Z1893,Z1893⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z305 7),(R (R Z4856 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5890,Z1082,Z1082⟩,⟨(R u100 Z2061 100),(R Z7817 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z478,Z5193,Z478,Z478⟩,⟨Z1352,(R Z6192 u88 88),Z1352,Z1352⟩,(R u100 Z2286 100),Z3454⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5366,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1689 65),(R Z6510 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2593,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4699 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5730 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z7064,Z1928,Z1928⟩,(R u57 Z2946 57)⟩,⟨⟨Z334,Z4890,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5988 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2140,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z514,Z5217,Z514,Z514⟩,⟨(R u28 Z1397 28),Z6268,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2401,Z3506⟩,⟨⟨(R Z699 u94 94),Z5397,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1740 100),Z6600,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2631,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4774,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R Z5783 u56 56) u120 120),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1977,Z7224,Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),Z4935,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6044,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,(R u107 Z2222 107),Z3328⟩,⟨⟨(R u28 Z554 28),(R (R Z5274 u56 56) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1487,Z6368,Z1487,Z1487⟩,Z2487,Z3568⟩,⟨⟨Z762,(R (R Z5428 u56 56) u120 120),Z762,Z762⟩,⟨(R (R Z1787 u36 36) u43 43),Z6664,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2665,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z5495,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1862 100),Z6885,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2769⟩,⟨⟨Z290,Z4806,Z290,Z290⟩,⟨Z1064,Z5845,Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R (R Z7641 u88 88) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z452,Z5016,Z452,Z452⟩,⟨(R u28 Z1300 28),Z6144,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2261,Z3412⟩,⟨⟨Z602,Z5320,Z602,Z602⟩,⟨(R (R Z1605 u79 79) u127 127),Z6468,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u121 Z2548 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5570,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,Z6911,Z1898,Z1898⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z311 7),Z4862,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1101 u54 54),Z5918,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2074 100),(R Z7842 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z3197 126)⟩,⟨⟨Z482,Z5201,Z482,Z482⟩,⟨Z1379,Z6216,Z1379,Z1379⟩,Z2313,Z3471⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z6520 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2610 u116 116),Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z5745,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7105 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4898 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z6012,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2159 u46 46),(R u126 Z3302 126)⟩,⟨⟨(R Z519 u43 43),(R Z5227 u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z6284,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R u107 Z2432 107),Z3522⟩,⟨⟨(R Z704 u94 94),Z5401,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,Z6620,Z1746,Z1746⟩,Z2651,Z3780⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4779,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z7278,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z392 1),(R Z4944 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z6058 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2228 107),Z3353⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1498 u94 94),(R Z6394 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2500,Z3586⟩,⟨⟨(R Z779 u32 32),Z5462,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1791 u43 43),Z6676,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z5500 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6889,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z294 u69 69),(R Z4818 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5854 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2045,(R Z7687 u116 116),Z2045,Z2045⟩,Z3071⟩,⟨⟨Z461,(R (R (R Z5033 u56 56) u109 109) u120 120),Z461,Z461⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6162 u116 116),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u107 (R u100 Z2273 100) 107),Z3425⟩,⟨⟨Z618,Z5325,Z618,Z618⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6484,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2560,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4303 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5577,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1918 u109 109),(R Z6957 u116 116),(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z4877 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5956,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u57 Z2102 57),(R u126 Z3202 126)⟩,⟨⟨Z486,(R (R Z5205 u56 56) u120 120),Z486,Z486⟩,⟨Z1386,Z6232,Z1386,Z1386⟩,(R (R Z2320 u46 46) u61 61),Z3488⟩,⟨⟨Z663,(R (R Z5379 u56 56) u120 120),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z6532 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2614,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5769,Z943,Z943⟩,⟨Z1963,Z7144,Z1963,Z1963⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z342 7),Z4922,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z6022 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2183,Z3318⟩,⟨⟨(R Z540 u79 79),Z5231,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1455,(R Z6308 u88 88),Z1455,Z1455⟩,Z2461,Z3545⟩,⟨⟨(R u7 Z714 7),(R (R Z5409 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),Z6636,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2657,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4785,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5826 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z7304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z415 65),Z4950,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6080,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u107 Z2234 107),Z3372⟩,⟨⟨Z564,(R (R Z5295 u56 56) u120 120),Z564,Z564⟩,⟨(R u62 Z1518 62),Z6416,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2506,Z3606⟩,⟨⟨(R u96 Z796 96),Z5469,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6700,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,Z2738,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z803 96),(R Z5486 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1846 100),Z6713,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2755⟩,⟨⟨Z267,Z4793,Z267,Z267⟩,⟨Z1047,(R Z5833 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z7510 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4974,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6104,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 Z2239 107),Z3380⟩,⟨⟨Z585,Z5305,Z585,Z585⟩,⟨(R u63 Z1568 63),Z6436,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 Z2525 57),Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5540,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6895,Z1879,Z1879⟩,(R Z2821 u120 120)⟩,⟨⟨(R u7 Z302 7),Z4853,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5866 u56 56) u120 120),Z1077,Z1077⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7796 u116 116),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R Z3118 u116 116)⟩,⟨⟨Z473,(R (R Z5051 u56 56) u120 120),Z473,Z473⟩,⟨(R u28 Z1346 28),Z6180,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u100 Z2282 100),Z3446⟩,⟨⟨Z625,(R (R Z5337 u56 56) u120 120),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z6504 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2584,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4541 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R (R Z5584 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1923 u69 69) u109 109),Z7033,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z329 71),Z4884,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5976,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 (R u107 Z2125 107) 121),(R u63 Z3229 63)⟩,⟨⟨Z491,(R Z5214 u109 109),Z491,Z491⟩,⟨(R Z1391 u92 92),(R Z6252 u88 88),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2391 126),Z3501⟩,⟨⟨Z680,(R Z5393 u109 109),Z680,Z680⟩,⟨Z1732,Z6588,Z1732,Z1732⟩,Z2622,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4769,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5777,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,Z7176,Z1974,Z1974⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z364 71),Z4932,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z6032,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,(R u107 Z2219 107),Z3324⟩,⟨⟨Z551,Z5266,Z551,Z551⟩,⟨(R Z1471 u61 61),Z6352,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R Z2480 u46 46) u64 64),Z3551⟩,⟨⟨(R u7 Z723 7),(R Z5423 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z6652,Z1758,Z1758⟩,(R Z2662 u116 116),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5491 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z6791 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2764⟩,⟨⟨Z287,Z4797,Z287,Z287⟩,⟨Z1054,(R (R Z5840 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z7612,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z436,(R (R Z5009 u56 56) u120 120),Z436,Z436⟩,⟨(R u28 Z1290 28),Z6124,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2254,Z3386⟩,⟨⟨(R Z597 u92 92),Z5313,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1580 96),(R Z6452 u88 88),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2542 121),Z3647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,(R (R (R Z5563 u56 56) u109 109) u120 120),Z873,Z873⟩,⟨Z1894,(R Z6899 u116 116),Z1894,Z1894⟩,(R u63 Z2840 63)⟩,⟨⟨(R u7 Z306 7),Z4857,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1087,Z5898,Z1087,Z1087⟩,⟨(R u100 Z2067 100),(R Z7821 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z479,Z5194,Z479,Z479⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,(R u100 Z2288 100),Z3456⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5370 u56 56) u120 120),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z6512 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2605,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4709 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5733,Z907,Z907⟩,⟨Z1931,Z7078,Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4891 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5996,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2145,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z515 u43 43),Z5218,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 Z1398 28),Z6272,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u63 Z2404 63),Z3517⟩,⟨⟨(R Z701 u94 94),Z5398,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1741 100),Z6604,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2632,Z3775⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4776 u109 109),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5784,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z7262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z386 u88 88),Z4937,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1235,Z6048,Z1235,Z1235⟩,(R u107 Z2224 107),Z3337⟩,⟨⟨Z555,Z5275,Z555,Z555⟩,⟨(R Z1495 u94 94),Z6376,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2489,Z3570⟩,⟨⟨Z765,Z5459,Z765,Z765⟩,⟨(R Z1788 u36 36),(R Z6666 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2668,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R (R Z5496 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6886,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2770⟩,⟨⟨Z291,Z4807,Z291,Z291⟩,⟨Z1067,(R (R Z5847 u56 56) u120 120),Z1067,Z1067⟩,⟨Z2024,(R Z7665 u116 116),Z2024,Z2024⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z453,(R (R Z5018 u56 56) u120 120),Z453,Z453⟩,⟨(R u28 Z1302 28),Z6148,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u107 Z2269 107),Z3413⟩,⟨⟨Z609,Z5321,Z609,Z609⟩,⟨(R u96 Z1642 96),Z6472,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u121 Z2550 121),Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4222 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5573,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1900,Z6912,Z1900,Z1900⟩,Z2863⟩,⟨⟨(R u7 Z314 7),Z4863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5926,Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z7845,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3198 126)⟩,⟨⟨Z483,Z5202,Z483,Z483⟩,⟨Z1381,Z6220,Z1381,Z1381⟩,(R (R Z2316 u46 46) u61 61),Z3472⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6524 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2611,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5748,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z7116 u116 116),Z1951,Z1951⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z339 7),Z4899,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z6014,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2161 u46 46),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u107 Z523 107),Z5228,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z6288 u116 116),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3524⟩,⟨⟨(R u7 Z707 7),Z5404,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),(R Z6622 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2652,Z3782⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4780,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R Z5821 u109 109),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z7289,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4945,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z6060 u88 88),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u107 Z2230 107),Z3355⟩,⟨⟨Z561,(R Z5290 u109 109),Z561,Z561⟩,⟨(R u62 Z1507 62),Z6400,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2501,Z3589⟩,⟨⟨Z780,Z5466,Z780,Z780⟩,⟨(R u100 Z1792 100),Z6680,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2719,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5501,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6890 u88 88),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u126 Z2807 126)⟩,⟨⟨(R Z295 u69 69),Z4820,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5857 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2052 u36 36),(R Z7729 u88 88),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u28 Z3080 28)⟩,⟨⟨Z467,(R (R Z5039 u56 56) u120 120),Z467,Z467⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6164 u116 116),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u107 (R u100 Z2276 100) 107),Z3427⟩,⟨⟨Z620,Z5330,Z620,Z620⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z6486 u116 116),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,Z2570,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R Z5578 u56 56) u120 120),Z895,Z895⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6980 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z319 71),(R Z4879 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5960,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3204 126)⟩,⟨⟨Z487,Z5206,Z487,Z487⟩,⟨Z1387,Z6236,Z1387,Z1387⟩,(R Z2321 u61 61),Z3489⟩,⟨⟨(R Z675 u46 46),Z5380,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1706,Z6572,Z1706,Z1706⟩,Z2617,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5771 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,Z7158,Z1968,Z1968⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),Z4923,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z6024 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2185,Z3319⟩,⟨⟨Z546,(R (R Z5232 u56 56) u120 120),Z546,Z546⟩,⟨Z1461,Z6316,Z1461,Z1461⟩,Z2463,Z3546⟩,⟨⟨(R u7 Z716 7),Z5410,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),Z6640,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2658,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4788,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,(R Z5828 u109 109),Z1034,Z1034⟩,⟨(R u7 Z1996 7),(R Z7341 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z418 65),Z4952,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z6084,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 Z2235 107),Z3373⟩,⟨⟨(R u28 Z565 28),Z5296,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1519 62),Z6420,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2507,Z3609⟩,⟨⟨Z797,(R (R Z5470 u56 56) u120 120),Z797,Z797⟩,⟨(R u100 Z1797 100),(R Z6704 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2740 u54 54) u61 61),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),Z5488,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1848 100),(R Z6746 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2757⟩,⟨⟨Z268,Z4794,Z268,Z268⟩,⟨Z1049,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R (R Z7520 u88 88) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),Z4975,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2240 107),Z3382⟩,⟨⟨(R Z593 u92 92),(R (R Z5307 u56 56) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1569 63),Z6440,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2535 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5548 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z6896,Z1885,Z1885⟩,Z2825⟩,⟨⟨(R u7 Z303 7),Z4854,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1078,(R (R Z5869 u56 56) u120 120),Z1078,Z1078⟩,⟨(R u100 Z2057 100),(R Z7806 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z476,Z5052,Z476,Z476⟩,⟨(R u28 Z1347 28),Z6184,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u100 Z2283 100),Z3447⟩,⟨⟨Z631,Z5338,Z631,Z631⟩,⟨(R u1 Z1669 1),(R Z6506 u88 88),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2585 u54 54),Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4681 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R (R Z5714 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z7036 u116 116),Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4886 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2136,(R u63 Z3230 63)⟩,⟨⟨Z492,Z5215,Z492,Z492⟩,⟨(R Z1392 u92 92),Z6260,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2393 126),Z3503⟩,⟨⟨Z683,(R (R (R Z5394 u56 56) u109 109) u120 120),Z683,Z683⟩,⟨(R Z1735 u36 36),Z6592,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2623,Z3760⟩⟩,⟨⟨⟨Z141,Z4770,Z141,Z141⟩,⟨Z969,(R (R Z5780 u56 56) u120 120),Z969,Z969⟩,⟨Z1975,Z7199,Z1975,Z1975⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z365 71),Z4933,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6036,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u107 Z2220 107),Z3325⟩,⟨⟨(R u28 Z552 28),Z5270,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1472 u61 61),Z6356,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2484,Z3564⟩,⟨⟨(R u7 Z725 7),Z5426,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6656,Z1763,Z1763⟩,(R Z2663 u116 116),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),(R Z6861 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2766⟩,⟨⟨Z288,Z4802,Z288,Z288⟩,⟨Z1056,Z5841,Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z7621 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨(R u28 Z1291 28),(R Z6128 u88 88),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2255,Z3388⟩,⟨⟨(R Z598 u92 92),Z5317,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1581 96),Z6460,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2544 121),Z3649⟩⟩,⟨⟨⟨Z35,Z4025,Z35,Z35⟩,⟨Z882,(R Z5564 u109 109),Z882,Z882⟩,⟨Z1895,Z6900,Z1895,Z1895⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z308 7),(R Z4860 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z5902,Z1088,Z1088⟩,⟨(R u100 Z2069 100),Z7822,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z480,Z5198,Z480,Z480⟩,⟨Z1359,Z6208,Z1359,Z1359⟩,Z2308,Z3458⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5371,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),(R Z6514 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2607 u116 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4734,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5736,Z915,Z915⟩,⟨Z1937,(R Z7093 u116 116),Z1937,Z1937⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z336 7),(R (R Z4895 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z6004,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2151,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z517 u43 43),(R (R Z5219 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u28 Z1404 28),Z6276,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u63 Z2415 63),Z3519⟩,⟨⟨(R Z702 u94 94),Z5399,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z6608,Z1743,Z1743⟩,Z2635,Z3776⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4777,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5786 u56 56) u120 120),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1984 7),Z7266,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2964 121)⟩,⟨⟨Z387,Z4938,Z387,Z387⟩,⟨(R u57 Z1239 57),Z6052,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2225 107),Z3351⟩,⟨⟨(R u28 Z556 28),(R Z5285 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1496 u94 94),Z6380,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2493,Z3581⟩,⟨⟨Z771,Z5460,Z771,Z771⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6668 u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z6887,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2771⟩,⟨⟨Z292,Z4809,Z292,Z292⟩,⟨(R Z1070 u69 69),Z5848,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,(R Z7683 u116 116),Z2030,Z2030⟩,(R u121 Z3059 121)⟩,⟨⟨Z456,Z5019,Z456,Z456⟩,⟨Z1313,Z6152,Z1313,Z1313⟩,(R u107 (R u100 Z2270 100) 107),Z3422⟩,⟨⟨Z612,Z5322,Z612,Z612⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z6476,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,(R u121 Z2551 121),Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z5574 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1903,Z6928,Z1903,Z1903⟩,Z2864⟩,⟨⟨(R u7 Z315 7),(R (R Z4865 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5930,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2083,(R Z7846 u116 116),Z2083,Z2083⟩,(R u126 Z3200 126)⟩,⟨⟨Z484,Z5203,Z484,Z484⟩,⟨Z1384,Z6224,Z1384,Z1384⟩,(R (R Z2318 u46 46) u61 61),Z3473⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z6526 u88 88) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2612 u116 116),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5750 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1954,(R (R Z7126 u88 88) u116 116),Z1954,Z1954⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4901 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2162 u46 46),(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u107 Z529 107),Z5229,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6292,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,Z2454,Z3531⟩,⟨⟨(R u7 Z710 7),(R (R Z5405 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),Z6628,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2655,Z3784⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4781 u56 56) u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1023,(R Z5824 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7290 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z404 1),Z4946,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),Z6068,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2232 107),Z3357⟩,⟨⟨(R u28 Z562 28),Z5292,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1509 62),Z6404,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2502,Z3591⟩,⟨⟨(R Z782 u32 32),Z5467,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6682 u116 116),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2731,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5503 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6892,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z296 u69 69),Z4822,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z5858,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z7730 u88 88) u116 116),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u28 Z3081 28)⟩,⟨⟨Z469,(R (R Z5044 u56 56) u120 120),Z469,Z469⟩,⟨(R Z1339 u94 94),Z6168,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u107 (R u100 Z2277 100) 107),Z3428⟩,⟨⟨Z621,(R Z5332 u109 109),Z621,Z621⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R Z6488 u116 116),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,Z2576,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4357 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z5579,Z897,Z897⟩,⟨(R Z1920 u69 69),(R (R Z6990 u88 88) u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5964,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u121 Z2117 121),(R u126 Z3205 126)⟩,⟨⟨Z488,Z5208,Z488,Z488⟩,⟨(R Z1388 u92 92),Z6240,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2386 126),Z3491⟩,⟨⟨(R Z677 u46 46),(R Z5390 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1712,Z6576,Z1712,Z1712⟩,Z2618,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4748 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z5772,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,(R Z7168 u116 116),Z1971,Z1971⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),Z4927,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z6028,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2186,Z3320⟩,⟨⟨Z547,Z5233,Z547,Z547⟩,⟨Z1464,Z6324,Z1464,Z1464⟩,Z2472,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z5412 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),Z6644,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2659,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z7375 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4963 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z6092,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2236 107),Z3375⟩,⟨⟨(R u28 Z566 28),Z5299,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1520 62),Z6424,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2509 57),Z3611⟩,⟨⟨(R u96 Z798 96),(R Z5482 u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6708,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R (R Z2741 u54 54) u61 61),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32180 ok32180)
