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
private def s33478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 123705863938201) (lf 117659287601196) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 8191020978444014092300) (lf 117111747289221) (lf 117111747289221)) (lf 15772459235)) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 720658410730946582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726093)) (node (node (lf 14161240211) (lf 7822239225953552613400) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 7674737338654227218470) (lf 121510330671253) (lf 121510330671253)) (lf 8121147481)) (node (node (lf 1677893641) (lf 8633895967397272535068) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 5903624711100845686792) (lf 102816351084699) (lf 102816351084699)) (lf 16711884953) (lf 3490077))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8412535051706494795828) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 7674737324360576057356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130307497435301)) (node (node (lf 918828892453732493) (lf 12080021511) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837765199746654370) (lf 8634085132875273601078) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040730831) (lf 936831192845123606) (lf 16040730831) (lf 16040730831)) (lf 131407344681134)) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834789) (lf 128657222615126) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110882003) (lf 972886377069330480) (lf 122610110882003) (lf 122610110882003)) (lf 140753864851676)) (node (node (lf 972865490711134356) (lf 9150539909450900865052) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309039) (lf 8781325793804024987656) (lf 4228309039) (lf 4228309039)) (lf 15101305045) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 7896161325630509187124) (lf 12148056227) (lf 12148056227)) (node (lf 118761216049288) (lf 7969714097152671875092) (lf 118761216049288) (lf 118761216049288)) (lf 127008828350631)) (node (node (lf 113261375783046) (lf 16643981323) (lf 113261375783046) (lf 113261375783046)) (node (lf 130303739076749) (lf 117660227125306) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 1071941381091885082) (lf 15101206733) (lf 15101206733)) (lf 2023603)) (node (node (lf 7822230220957683957892) (lf 9150593950447406153752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 8781623065464292442182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211)) (node (node (lf 10478020867438799962124) (lf 7896017206044386557996) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6644342851) (lf 891787497708060680) (lf 6644342851) (lf 6644342851)) (lf 53332690018385) (lf 3473717))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 123157382692916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 882786897804951572) (lf 44535388921869) (lf 44535388921869)) (lf 61030076604459)) (node (node (lf 14026940553) (lf 7895981166252251250712) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 123158993305676) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 8781541979780278698016) (lf 1728707) (lf 1728707)) (lf 8121147479)) (node (node (lf 963853893275631750) (lf 94568469331996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120606745) (lf 134703462531120) (lf 8120606745) (lf 8120606745)) (lf 14564384981) (lf 3260687)) (node (node (lf 4228128799) (lf 8412553061706957799468) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 972852293282758664) (lf 55531042021381) (lf 55531042021381)) (lf 9445746397716005191888) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 123156845821996) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027664488512300269574) (lf 675616916899020812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15504007363)) (node (node (lf 81000834017446539126980612) (lf 954846689523597319) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7896161326730020814902) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 765694407004733462) (lf 5436465223) (lf 5436465223)) (lf 15906480301)) (node (node (lf 46731190509587) (lf 8633895965198249279512) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 9150621005030519259220) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 93465468076074) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754200477940)) (node (node (lf 5972959257) (lf 8486340029205837201436) (lf 5972959257) (lf 5972959257)) (node (lf 102816283967642) (lf 7674512142180183867400) (lf 102816283967642) (lf 102816283967642)) (lf 14967005387) (lf 3277089))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 7527109350565335220276) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 8781623033578455236620) (lf 14564335815) (lf 14564335815)) (lf 9003074083391570215076)) (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 8634112154473037873206) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972615) (lf 999881587628425238) (lf 14966972615) (lf 14966972615)) (lf 974931)) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 8634103170363527299168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 1071971067906097200) (lf 122610110881943) (lf 122610110881943)) (lf 210014640521278)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 7674539163777948139528) (lf 12819325103) (lf 12819325103)) (lf 14832803997) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8634031088580233429044) (lf 11611185285) (lf 11611185285)) (node (lf 13893214411) (lf 738671709728833556) (lf 13893214411) (lf 13893214411)) (lf 135805189808295)) (node (node (lf 3288473613) (lf 7822122132363240767512) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 125356808634426) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 7969930273233320935450) (lf 1728595) (lf 1728595)) (lf 1108019663920054450)) (node (node (lf 47830836387863) (lf 9150620972045170425880) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 134699301601288) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1071975465952804952) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 88521223397517) (lf 9150395803058917769260) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 7305766411889671651336) (lf 14161584323) (lf 14161584323)) (lf 1585320401457315920) (lf 3227961))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282355879) (lf 125356405981236) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 8781623037976501747732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407546245323)) (node (node (lf 1543675923) (lf 8633850929201975492632) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 128656551526476) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8781650066171335786528) (lf 48933972254741) (lf 48933972254741)) (lf 974903)) (node (node (lf 1253401) (lf 7527082315773431414812) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 134703328591940) (lf 1531963) (lf 1531963)) (lf 123709622509721) (lf 3162391)) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 5682263784414951669772) (lf 14295802051) (lf 14295802051)) (lf 9445746397715736690848) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 747674510937079820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8634112179769926238370)) (node (node (lf 112711552868493) (lf 1008889885857349643) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 9150539923744552026166) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 972859988790083606) (lf 6375989323) (lf 6375989323)) (lf 7449960527)) (node (node (lf 46732801155093) (lf 7896044216647034552344) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 8412724221582542372950) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 8781623050071129653290) (lf 52232775720983) (lf 52232775720983)) (lf 958525)) (node (node (lf 84122774184073) (lf 8633995046589074866204) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 5903633718300100444168) (lf 4094124061) (lf 4094124061)) (lf 122060556353690) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 8412553066105004310580) (lf 15235113123) (lf 15235113123)) (node (lf 14027366537) (lf 7010438369321756573716) (lf 14027366537) (lf 14027366537)) (lf 61029942616135)) (node (node (lf 647199) (lf 1035944469373550599) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 9150639002936354357302) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 720660609754202138) (lf 53331750412365) (lf 53331750412365)) (lf 679987)) (node (node (lf 99516339626117) (lf 8265105198911463276568) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 9150621011627589025888) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631447) (lf 7674737351848366751806) (lf 122609976631447) (lf 122609976631447)) (lf 2105569)) (node (node (lf 12550643867) (lf 125354795368476) (lf 12550643867) (lf 12550643867)) (node (lf 1556640) (lf 7305631303900850290696) (lf 1556640) (lf 1556640)) (lf 6510338127) (lf 3211569))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 8412679166894570913844) (lf 15369281669) (lf 15369281669)) (node (lf 15772262603) (lf 7969759133148945661972) (lf 15772262603) (lf 15772262603)) (lf 1108012517094375590)) (node (node (lf 5435957257) (lf 8486204919017992585240) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 855771894291759136) (lf 5839151123) (lf 5839151123)) (lf 958517)) (node (node (lf 84023517546404981246148614) (lf 6641602571436743295004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 666609718516678668) (lf 855784546461073558) (lf 855784546461073558)) (lf 66526963769431) (lf 3326217)) (node (node (lf 121506840682637) (lf 8264961094718503436332) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 882780300735184904) (lf 15235342531) (lf 15235342531)) (lf 123710025212065) (lf 3391803))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 7010456384819777716246) (lf 130305886871749) (lf 130305886871749)) (lf 131407411765419)) (node (node (lf 10134659219) (lf 7527082313574408159256) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 8486466160781729382484) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308436063486509076) (lf 90166933192740) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130775)) (node (node (lf 18143619768329) (lf 8412526031313100505116) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 134704670769240) (lf 34638576050203) (lf 34638576050203)) (lf 15101272277) (lf 3326231)) (node (node (lf 1318945) (lf 8265096202707324796972) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 6272559594774731063308) (lf 125908377182403) (lf 125908377182403)) (lf 7181475939) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 136350985551916) (lf 3422871587) (lf 3422871587)) (node (lf 14430101703) (lf 999876089398820876) (lf 14430101703) (lf 14430101703)) (lf 13134604255219359170628)) (node (node (lf 112711552966797) (lf 1116987274648551468) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8634040096878999814198) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 7969849206241004863510) (lf 7449862223) (lf 7449862223)) (lf 131407411994831)) (node (node (lf 86321931657363) (lf 9150422813661565763608) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 972881979022753840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105565)) (node (node (lf 119307280507017) (lf 8412670146501176623132) (lf 119307280507017) (lf 119307280507017)) (node (lf 11658617006051033448476) (lf 7674521149379438624776) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1843421) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 972891882010476680) (lf 675621314945531924) (lf 972891882010476680) (lf 972891882010476680)) (lf 61029808136231)) (node (node (lf 1433745) (lf 15301640203) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 8265096210403906191418) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 7969759136447480545306) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 9150548914451132366872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405335) (lf 126459138850916) (lf 3691405335) (lf 3691405335)) (node (lf 135804653068439) (lf 972881980096708670) (lf 135804653068439) (lf 135804653068439)) (lf 3252619)) (node (node (lf 18143888236557) (lf 136349911810076) (lf 18143888236557) (lf 18143888236557)) (node (lf 2097312) (lf 8781370829800298774536) (lf 2097312) (lf 2097312)) (lf 123710025162959) (lf 3326257))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 9150548929844295155764) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 999880487445331988) (lf 15772246211) (lf 15772246211)) (lf 197919140266084)) (node (node (lf 9731940489) (lf 6641602569237720039448) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8634040108973627719756) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1071944679626768416) (lf 14295916691) (lf 14295916691)) (lf 2007221)) (node (node (lf 118207768879251) (lf 8264916049926136627228) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 1103500665894404116) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332287332377) (lf 3326221)) (node (node (lf 990878240020267148) (lf 9150404810258172526636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 909801898499457032) (lf 1613893) (lf 1613893)) (lf 123709890961569) (lf 3211583))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 11141415048) (lf 7822257256844736544822) (lf 11141415048) (lf 11141415048)) (node (lf 8707854109071898132676) (lf 6051252714582900473878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071986469458493610)) (node (node (lf 10403111059) (lf 8412526029114077249560) (lf 10403111059) (lf 10403111059)) (node (lf 167129056116752) (lf 8486511196778003169364) (lf 167129056116752) (lf 167129056116752)) (node (lf 117112149942421) (lf 972867686445547556) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871)) (node (node (lf 48929945346057) (lf 6863008536317934354460) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584825526706189451290) (lf 630578717843881992) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14564368537) (lf 3277083)) (node (node (lf 10625473221738958618640) (lf 9150539918246993887276) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369674949) (lf 7305577262904345001996) (lf 15369674949) (lf 15369674949)) (lf 6913024035) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 9150548925446248644652) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 666609717644263436) (lf 125907840311429) (lf 125907840311429)) (lf 15369789635)) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 9150422830154240180278) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 8781370837496880168982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726061)) (node (node (lf 7748434236364146507923) (lf 7896026202248525037592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 9150611997831264501844) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 972868785957175334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121032793)) (node (node (lf 5972893717) (lf 100066027552796) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454634) (lf 666607514862911496) (lf 104466155454634) (lf 104466155454634)) (lf 9150593986187843240088) (lf 3522845))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8486322028001467220020) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 891789699013197836) (lf 14027382981) (lf 14027382981)) (lf 1099008066820260036)) (node (node (lf 918828892453707908) (lf 12080701492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053937981860438178) (lf 123157516910646) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13893198023) (lf 8781587010278994346006) (lf 13893198023) (lf 13893198023)) (lf 131407076245678)) (node (node (lf 117110136283283) (lf 9150503878454858579992) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074917) (lf 9150639020528540401750) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748119) (lf 1071965570347876400) (lf 119311441748119) (lf 119311441748119)) (lf 7449862207)) (node (node (lf 972861642219094152) (lf 8265105201110486532124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309023) (lf 5903651732698609958920) (lf 4228309023) (lf 4228309023)) (lf 15101305037) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 8265096207105371308084) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 8191075026037589147668) (lf 1663051) (lf 1663051)) (lf 135805726941383)) (node (node (lf 1187857) (lf 6346382606463792283672) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 9150548933142830039098) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432081) (lf 8781505947684724785178) (lf 14027432081) (lf 14027432081)) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 125354526933016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841255) (lf 128658296356966) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 999907975907491910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 8264952087519248678956) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033746499) (lf 936823494652854280) (lf 5033746499) (lf 5033746499)) (lf 53332690018337) (lf 3522869))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 9150593965840568942644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7674755343157132083220) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545429098570)) (node (node (lf 14027071633) (lf 8264916047727113371672) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8191291205416773091360) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 7896026202252887867526) (lf 9150359765465805717532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 171527438237720) (lf 134703730999344) (lf 171527438237720) (lf 171527438237720)) (lf 136903762043093) (lf 3293455)) (node (node (lf 6375612447) (lf 8486340038001930223660) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 8781623031379431981064) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8302034753247350751392) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 9150593961442522431532) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 7969687071156861091852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15504007331)) (node (node (lf 81000834017453136398098442) (lf 954846689523597323) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 8265096208204882935862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 855766396733620246) (lf 6376005711) (lf 6376005711)) (lf 1067481769849749676)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 128657088397396) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 891806191687614506) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153058410315284696)) (node (node (lf 5972893705) (lf 8633913981795782049820) (lf 5972893705) (lf 5972893705)) (node (lf 855786745484361882) (lf 666607518621007880) (lf 855786745484361882) (lf 855786745484361882)) (lf 14967005339) (lf 3293473))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 7822257255745224917044) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 1071933684510949388) (lf 14027382921) (lf 14027382921)) (lf 1099008066820014244)) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8781650060673777647638) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 99516071190661) (lf 8486457120597125791768) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 125359358771296) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 118754235842608) (lf 119311441649815) (lf 119311441649815)) (lf 210014103650366)) (node (node (lf 10404224882845061103626) (lf 9150548916650155622428) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819292335) (lf 7969687068957837836296) (lf 12819292335) (lf 12819292335)) (lf 14832738461) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (node (lf 129206509478091) (lf 8781388850795878055956) (lf 129206509478091) (lf 129206509478091)) (lf 1108016365720846534)) (node (node (lf 5435957261) (lf 7895909108658213191704) (lf 5435957261) (lf 5435957261)) (node (lf 129753983254668) (lf 126456320278586) (lf 129753983254668) (lf 129753983254668)) (node (lf 5839167571) (lf 8781587012478017601562) (lf 5839167571) (lf 5839167571)) (lf 991349)) (node (node (lf 47832447000599) (lf 128653061865496) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 1103496267042521096) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1071978764487688286) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 86322065875085) (lf 6863008545114027376684) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 7674701293364533772296) (lf 15235326147) (lf 15235326147)) (lf 1585320401457315872) (lf 3277113))) (node (node (node (lf 1188963496839159814) (lf 3219847) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503581351) (lf 9150611980239078457396) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920055308) (lf 1071938082557460500) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 130307900334283)) (node (node (lf 3422724115) (lf 94568200896536) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 136353133035596) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 8191120070829955956772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798647)) (node (node (lf 18143619768341) (lf 7822230220953321111580) (lf 18143619768341) (lf 18143619768341)) (node (lf 33539064487979) (lf 134703462809670) (lf 33539064487979) (lf 33539064487979)) (lf 16711885015) (lf 3227927)) (node (node (lf 4228112407) (lf 112161729380396) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 5903624713299868942348) (lf 15369543875) (lf 15369543875)) (lf 9445746396616225063072) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 8191120057635816423436) (lf 13893165251) (lf 13893165251)) (lf 1876069)) (node (node (lf 95118293049477) (lf 10200743947) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 8265105215404137693238) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 999881586956959766) (lf 7449731147) (lf 7449731147)) (lf 7449960495)) (node (node (lf 46731190509573) (lf 8412553050711841521688) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 8634085150467459645526) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1071950177185366058) (lf 48934106488855) (lf 48934106488855)) (lf 25502318652)) (node (node (lf 119307280507029) (lf 112160655638556) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 675614714117668872) (lf 4094074925) (lf 4094074925)) (lf 122060556288154) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8486340042399976734772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 7305586274501646270484) (lf 14564237449) (lf 14564237449)) (lf 61029942616103)) (node (node (lf 647215) (lf 14227767303) (lf 647215) (lf 647215)) (node (lf 33538124898341) (lf 136351656640566) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395921) (lf 8781370839695903424538) (lf 53331750395921) (lf 53331750395921)) (lf 13651122103079349665842)) (node (node (lf 117108525670533) (lf 8412679151501408124952) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 128657893703776) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 8781541996272953114686) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 12550627475) (lf 126454307012636) (lf 12550627475) (lf 12550627475)) (node (lf 2097342) (lf 7969714090555602108424) (lf 2097342) (lf 2097342)) (lf 6510338079) (lf 3244337))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 8486466143189543338036) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893198019) (lf 8191120062033862934548) (lf 13893198019) (lf 13893198019)) (lf 1108016365720617126)) (node (node (lf 3288604689) (lf 8633778871607937433624) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 891800691847594016) (lf 14430150867) (lf 14430150867)) (lf 2040053)) (node (node (lf 84023517546408279848181766) (lf 6715389547731715719196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 1103463281961631756) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332287348761) (lf 3178765)) (node (node (lf 720662262378037388) (lf 8412535047308448284716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 7674737322161552801800) (lf 14161633475) (lf 14161633475)) (lf 123710025179345) (lf 3522875))) (node (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 9150639001836842729524) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 7674539171474529533974) (lf 112713566560397) (lf 112713566560397)) (lf 129207851638955)) (node (node (lf 10403094675) (lf 7822230218754297856024) (lf 10403094675) (lf 10403094675)) (node (lf 167129056133164) (lf 8634040113371674230868) (lf 167129056133164) (lf 167129056133164)) (node (lf 119311307530437) (lf 7674737337554715590692) (lf 119311307530437) (lf 119311307530437)) (lf 16712130743)) (node (node (lf 2214797335) (lf 8486313007608072929308) (lf 2214797335) (lf 2214797335)) (node (lf 32439015923739) (lf 134706147213416) (lf 32439015923739) (lf 32439015923739)) (lf 136904298930389) (lf 3490073)) (node (node (lf 53328528793629) (lf 8412670155297269645356) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295867589) (lf 666609713886167052) (lf 14295867589) (lf 14295867589)) (lf 6778806339) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 6863008549512073887796) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 76972793659404) (lf 15503843527) (lf 15503843527)) (lf 13134604255219359170596)) (node (node (lf 774704907479523460) (lf 819754097288069172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 8191210135125922136086) (lf 14027448523) (lf 14027448523)) (lf 131407411994799)) (node (node (lf 99516071190675) (lf 7822338305145354944536) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 8634112172065223917654) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 999903577189630000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007277)) (node (node (lf 88520954912905) (lf 8486457122796149047324) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 7969669054559328321544) (lf 1564735) (lf 1564735)) (lf 1810645) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 7896125296833490157620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 114362498449544) (lf 8781325800401094754324) (lf 114362498449544) (lf 114362498449544)) (lf 65427854647335)) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 11068316684945203691532) (lf 116560715481146) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1513262256791060496) (lf 891797393312710682) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 8412724187497681911832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309031) (lf 9150621013826612281444) (lf 4228309031) (lf 4228309031)) (node (lf 135804116066455) (lf 8781623061066245931070) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 33537051025429) (lf 6715425585324827770924) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 765686706665242632) (lf 1597507) (lf 1597507)) (lf 14967038159) (lf 3277107))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8412724202890844700724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053955576194228418) (lf 81370840170516) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 197920146923622)) (node (node (lf 10805715085) (lf 6715389545532692463640) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 117661435084876) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 8781505950983259668512) (lf 1761491) (lf 1761491)) (lf 2023543)) (node (node (lf 118209782161559) (lf 8412490002516081475612) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421721) (lf 134700107366420) (lf 3691421721) (lf 3691421721)) (lf 66526426865689) (lf 3162383)) (node (node (lf 990879889489035404) (lf 7822257251347178405932) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412128323) (lf 7969930263337716285448) (lf 46734412128323) (lf 46734412128323)) (lf 123709890896033) (lf 3244351))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 11141415048) (lf 8264979114614571089974) (lf 11141415048) (lf 11141415048)) (node (lf 8117504253868195217548) (lf 720658406972850198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1062978719843958954)) (node (node (lf 12013723795) (lf 8486313005409049673752) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8634085149367948017748) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 765703203097755686) (lf 121510599237829) (lf 121510599237829)) (lf 1117028512710705334)) (node (node (lf 5972893719) (lf 7822239228152575868956) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 7969624018563054534664) (lf 105015911276715) (lf 105015911276715)) (lf 136903762026649) (lf 3293467)) (node (node (lf 10625756950164884619280) (lf 8265105209906579554348) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295801989) (lf 7453151215494289850380) (lf 14295801989) (lf 14295801989)) (lf 7181459523) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 8412724198492798189612) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 8781316788803793485836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789603)) (node (node (lf 80999653353768227677749252) (lf 702645106632753163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 8486421108292781178934) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 7969741119849947774998) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 8634112170965712289876) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406036) (lf 999890383721447462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466164312)) (node (node (lf 2214797321) (lf 8264979100320919928860) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454618) (lf 7010429355525432049672) (lf 104466155454618) (lf 104466155454618)) (lf 14967087307) (lf 3178785))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 100067638165556) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 936825695286984716) (lf 14564253893) (lf 14564253893)) (lf 1099008066820260004)) (node (node (lf 253969) (lf 12080021515) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 8634103147273783115830) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972619) (lf 972859989864153110) (lf 14966972619) (lf 14966972619)) (lf 1076488969238724782)) (node (node (lf 86321931657349) (lf 7896161310237346398232) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094074901) (lf 136353804124246) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881991) (lf 972891874627551280) (lf 122610110881991) (lf 122610110881991)) (lf 210014640652382)) (node (node (lf 972865490711134344) (lf 8412679153700431380508) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11732412989545260630046) (lf 693629112627183624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101304989) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8412670159695316156468) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 8781370836397368541204) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 135805726941351)) (node (node (lf 1140957193) (lf 6641530511643681980440) (lf 1140957193) (lf 1140957193)) (node (lf 129753983303844) (lf 123157785346106) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206673) (lf 882790196339834906) (lf 15101206673) (lf 15101206673)) (lf 1859763)) (node (node (lf 1237015) (lf 9150611964845915668504) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 136354877866086) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 8781650087062056714310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 10478020867438799912972) (lf 8412526040109193527340) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13356277955) (lf 972852292208689160) (lf 13356277955) (lf 13356277955)) (lf 53332689952801) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 8486529193584326639668) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 936830093333495828) (lf 44535388872717) (lf 44535388872717)) (lf 1630363545429098538)) (node (node (lf 936836693155217544) (lf 8412490000317058220056) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819226795) (lf 8634112166567665778764) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 972865487422292000) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 963870386017198214) (lf 6715425576528734748700) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 171531867439156) (lf 134704133701680) (lf 171531867439156) (lf 171531867439156)) (lf 119311441764505) (lf 3326223)) (node (node (lf 2080595991) (lf 8633913990591875072044) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 8781650052977196253192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9445746397716005191840) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 125355869110316) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 8191093036038052151308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15772442819)) (node (node (lf 95118293082253) (lf 963853888912556043) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 891795194289455126) (lf 7449747535) (lf 7449747535)) (lf 1957999)) (node (node (lf 29139004497941) (lf 9150404799263056248856) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 9150639019429028773972) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 936842187961401386) (lf 1761367) (lf 1761367)) (lf 136905708437720)) (node (node (lf 84628054144109948558278664) (lf 102265050841116) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094124085) (lf 8781316786604770230280) (lf 4094124085) (lf 4094124085)) (lf 14966939803) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 7896044232040197341236) (lf 15235080355) (lf 15235080355)) (node (lf 14564253833) (lf 5903633724897170210836) (lf 14564253833) (lf 14564253833)) (lf 1892455)) (node (node (lf 647179) (lf 13690830855) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 9150620988537844842550) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 720660605996105754) (lf 16040845519) (lf 16040845519)) (lf 811091)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566751396) (lf 9150612004428334268512) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415255) (lf 1071975465952673840) (lf 135804250415255) (lf 135804250415255)) (lf 17249018081)) (node (node (lf 102814874558611) (lf 8634085118581622439964) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 8781343808202534502408) (lf 105015844192430) (lf 105015844192430)) (lf 1826911) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 9150539922645040398388) (lf 12148056197) (lf 12148056197)) (node (lf 13758980291) (lf 7969741118750436147220) (lf 13758980291) (lf 13758980291)) (lf 1108016365720846502)) (node (node (lf 2214731785) (lf 8264843990133075312664) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 9150620990736868098106) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 972862188887408666) (lf 5704933395) (lf 5704933395)) (lf 958565)) (node (node (lf 84022336846697872777953286) (lf 9150638986443679940632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1103500665089097736) (lf 135802505322647) (lf 135802505322647)) (lf 66526426882133) (lf 3260681)) (node (node (lf 88521223348365) (lf 7822239236948668891180) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8191210127429340741640) (lf 13624729795) (lf 13624729795)) (lf 1585320401457250336) (lf 3309881))) (node (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 126455917625396) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 5903651740395191353366) (lf 114912724082885) (lf 114912724082885)) (lf 131407411962059)) (node (node (lf 1812127763) (lf 9150359763266782461976) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8265105231896812109908) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623764) (lf 765702103586127908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986667575)) (node (node (lf 13745439023113) (lf 7896017197248293535772) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064422427) (lf 134703731245130) (lf 33539064422427) (lf 33539064422427)) (lf 14564384921) (lf 3277079)) (node (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 6051198665889813790732) (lf 117111747289283) (lf 117111747289283)) (lf 1859683) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 128654404042796) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 765688909446594572) (lf 14430036163) (lf 14430036163)) (lf 57731139264581)) (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 8412679167994082541622) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 82470351798294) (lf 6375989319) (lf 6375989319)) (lf 7449927727)) (node (node (lf 46732801187861) (lf 8633913979596758794264) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 891817184522125360) (lf 52232641470535) (lf 52232641470535)) (lf 2105589)) (node (node (lf 88520954929289) (lf 7896161312436369653788) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074909) (lf 7010438362724686807048) (lf 4094074909) (lf 4094074909)) (lf 120960373571738) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 14564335753) (lf 7674521155976508391444) (lf 14564335753) (lf 14564335753)) (lf 57731273252903)) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 112162668904506) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525584) (lf 7969741122048971030554) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2023669)) (node (node (lf 117110136348821) (lf 8486466127796380549144) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9150639026026098540640) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 7969930293024530235454) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 102265051635858) (lf 128653330300956) (lf 102265051635858) (lf 102265051635858)) (node (lf 17181425824) (lf 8191075019440519381000) (lf 17181425824) (lf 17181425824)) (lf 15101321431) (lf 3260721))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8634040095779488186420) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 765693307493105684) (lf 129206509461699) (lf 129206509461699)) (lf 9076870067985174806694)) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 9150539935839179931724) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 972865486348222496) (lf 1745107) (lf 1745107)) (lf 2007269)) (node (node (lf 84023517546408279781031942) (lf 6862963500321660567580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 134699570036748) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 66526426882073) (lf 3195149)) (node (node (lf 990879889489084564) (lf 8633895976193365557292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 891787499989942280) (lf 15235375299) (lf 15235375299)) (lf 123710025179297) (lf 3277117))) (node (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (node (lf 11141415048) (lf 136351522422836) (lf 11141415048) (lf 11141415048)) (node (lf 114912724033677) (lf 693636812966674454) (lf 114912724033677) (lf 114912724033677)) (lf 1071986469458690250)) (node (node (lf 12013707411) (lf 7896017195049270280216) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879504) (lf 117661971955796) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530389) (lf 8781541981979301953572) (lf 119311307530389) (lf 119311307530389)) (lf 16577781975)) (node (node (lf 48930482233367) (lf 98966515908636) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051498) (lf 5460866824533992112136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709622493337) (lf 3195163)) (node (node (lf 53328528777241) (lf 8634031084182186917932) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369609413) (lf 7010429357724455305228) (lf 15369609413) (lf 15369609413)) (lf 6778806307) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 7896026217641687826484) (lf 3422904355) (lf 3422904355)) (node (lf 15503909063) (lf 1071933684510490636) (lf 15503909063) (lf 15503909063)) (lf 13134604253569890156580)) (node (node (lf 918820095555379332) (lf 1008905281637974068) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167055019) (lf 9150548930943806783542) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 7674737329858134196246) (lf 14027448519) (lf 14027448519)) (lf 131407344877774)) (node (node (lf 117108257235091) (lf 8265060162915189489688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 1071961172301299760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007261)) (node (node (lf 119307817394325) (lf 8634031075386093895708) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341815) (lf 8191029983444245594120) (lf 4228341815) (lf 4228341815)) (lf 1810637) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 112162266251316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760544960648) (lf 720657307461222420) (lf 118760544960648) (lf 118760544960648)) (lf 131407143526599)) (node (node (lf 1695879) (lf 15704342539) (lf 1695879) (lf 1695879)) (node (lf 11068316686594672459788) (lf 9150539925943575281722) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 936833390257504282) (lf 14027448525) (lf 14027448525)) (lf 2023651)) (node (node (lf 7822230220957885309074) (lf 8486511163792654336024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228309015) (lf 128658162139236) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 7969930297422576746566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 33537319477269) (lf 6862999537914772619308) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 8781415865796572561416) (lf 4765294659) (lf 4765294659)) (lf 123160269340878) (lf 3391797))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8486511179185817124916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1071938082557001748) (lf 1679437) (lf 1679437)) (lf 197920146923620)) (node (node (lf 14026940557) (lf 6862963498122637312024) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 9150548943038434689100) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 882793494874718240) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 118209782145171) (lf 8486276978811053899804) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 134701181108260) (lf 8120623157) (lf 8120623157)) (lf 66526963769369) (lf 3211535)) (node (node (lf 2214846491) (lf 7896044227642150830124) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 936823496263729160) (lf 55531042086981) (lf 55531042086981)) (lf 123709622460577) (lf 3309887))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 1360008) (lf 8412553067204515938358) (lf 1360008) (lf 1360008)) (node (lf 8707800064226900869260) (lf 7010483406417541988374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1071985919098699946)) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 7969849215037097885734) (lf 121510599237781) (lf 121510599237781)) (lf 2039929)) (node (node (lf 18143619751945) (lf 7896026204447548293148) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 630578721601978376) (lf 105015911276699) (lf 105015911276699)) (lf 16711950553) (lf 3375389)) (node (node (lf 88521223381137) (lf 8412679162496524402732) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369543813) (lf 7674512144379207122956) (lf 15369543813) (lf 15369543813)) (lf 7181459491) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 8634085127377715462188) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 675616913140924428) (lf 1630279) (lf 1630279)) (lf 15772475619)) (node (node (lf 81000833945388945089052676) (lf 810731504870522904) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 112162400469046) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 8191102048734865047574) (lf 5436465227) (lf 5436465227)) (lf 15906676909)) (node (node (lf 29139004465171) (lf 8412535036313332006936) (lf 29139004465171) (lf 29139004465171)) (node (lf 92484965266054652776169490) (lf 126458065109076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9002984002601856041108) (lf 999892582073237546) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284696)) (node (node (lf 48930482233353) (lf 8412553052910864777244) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155389082) (lf 7305577260705321746440) (lf 104466155389082) (lf 104466155389082)) (lf 14832722075) (lf 3244321))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 9150404814656219037748) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 972854492306014220) (lf 13356277897) (lf 13356277897)) (lf 1099004218327990436)) (node (node (lf 385041) (lf 1116991672695062580) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 125356540198966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714443) (lf 8781623039076013375510) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 99516339658901) (lf 8265096191712208519192) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 8486529217773582450784) (lf 3557072917) (lf 3557072917)) (node (lf 135804653084887) (lf 114356189265968) (lf 135804653084887) (lf 135804653084887)) (lf 210014640652350)) (node (node (lf 972865490711117960) (lf 8634040082585348653084) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 7305604282303086018568) (lf 12819325111) (lf 12819325111)) (lf 14832804045) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3539307) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8486457135990288580660) (lf 12148121765) (lf 12148121765)) (node (lf 12175328513094792527882) (lf 8191093040436098662420) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407143297191)) (node (node (lf 2214731789) (lf 6862891440528599253016) (lf 2214731789) (lf 2214731789)) (node (lf 129753983303820) (lf 9150593969139103825978) (lf 129753983303820) (lf 129753983303820)) (node (lf 1008921229322190992) (lf 7674737332057157451802) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1728691)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 136355146301546) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 8781623070961850581072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 88521223397525) (lf 98967589650476) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1071931485487235080) (lf 13624713411) (lf 13624713411)) (lf 53332287299617) (lf 3211577))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 8634103146174271488052) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 972858890352525332) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1630361895557480490)) (node (node (lf 1204243) (lf 8486276976612030644248) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 8781623044573571514400) (lf 46734814781461) (lf 46734814781461)) (lf 974935)) (node (node (lf 963870385950048390) (lf 6862999529118679597084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 171531867439128) (lf 16442523696) (lf 171531867439128) (lf 171531867439128)) (lf 15101272279) (lf 3195157)) (node (node (lf 4228112411) (lf 102266124582956) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 5534689831825006821388) (lf 13758931139) (lf 13758931139)) (lf 9445746397716005126304) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 8634112148975479734316) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736550504854511622) (lf 738667311682322444) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15772442787)) (node (node (lf 112710479126669) (lf 1008889885857349639) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 116560447045686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 936831191234248726) (lf 5302214727) (lf 5302214727)) (lf 7449960551)) (node (node (lf 46731190542357) (lf 7822257240352062128152) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 972870984980430890) (lf 52232775721031) (lf 52232775721031)) (lf 140754200461528)) (node (node (lf 88520954929301) (lf 9150422815860589019164) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094124077) (lf 5682272789415183171592) (lf 4094124077) (lf 4094124077)) (lf 122060556353738) (lf 3522851))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 8264979113515059462196) (lf 12013887651) (lf 12013887651)) (node (lf 14564335813) (lf 675621311187435540) (lf 14564335813) (lf 14564335813)) (lf 61029942616163)) (node (node (lf 385055) (lf 13690830859) (lf 385055) (lf 385055)) (node (lf 33538393350187) (lf 128655075131446) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 7010483408616565243930) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 117110136316053) (lf 9150539907251877609496) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751380) (lf 126458870415456) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631495) (lf 1071978764487606320) (lf 122609976631495) (lf 122609976631495)) (lf 2105593)) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 17248542881) (lf 720650710391455752) (lf 17248542881) (lf 17248542881)) (lf 6510338135) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 8265105214304626065460) (lf 15369412773) (lf 15369412773)) (node (lf 129206375243971) (lf 747678908983590932) (lf 129206375243971) (lf 129206375243971)) (lf 1071983720075411622)) (node (node (lf 3288473609) (lf 8412417942723020161048) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 9150639005135377612858) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 8781623041275036631066) (lf 5839151171) (lf 5839151171)) (lf 958549)) (node (node (lf 84023517438318590189256710) (lf 136349643374616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 134699302060040) (lf 135801968320663) (lf 135801968320663)) (lf 48934106603545) (lf 3293449)) (node (node (lf 121506840682645) (lf 7896026213243641315372) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 8781505937789120135176) (lf 14161600707) (lf 14161600707)) (lf 1585320401054597152) (lf 3359035))) (node (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 9150620987438333214772) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 693636809208578070) (lf 114912724082829) (lf 114912724082829)) (lf 131407411962027)) (node (node (lf 5570224147) (lf 6862999526919656341528) (lf 5570224147) (lf 5570224147)) (node (lf 1071961176664260774) (lf 8412679184486756958292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308434414017740820) (lf 999889283538354212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712130791)) (node (node (lf 1677910037) (lf 8264952078723155656732) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115755) (lf 134704133898320) (lf 34638576115755) (lf 34638576115755)) (lf 136903762043033) (lf 3293463)) (node (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 6124985642184786214924) (lf 125907840311491) (lf 125907840311491)) (lf 6913040483) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 9150638997438796218412) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 936825693676109836) (lf 15503777987) (lf 15503777987)) (lf 57731139018789)) (node (node (lf 112711552835717) (lf 11543085067) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 8486466144289054965814) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 1071939182068629526) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246)) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 9150593984532266614870) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 936853181466918960) (lf 52232641372183) (lf 52232641372183)) (lf 2105581)) (node (node (lf 119307817394327) (lf 8265096193911231774748) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094009373) (lf 7305586267904576503816) (lf 4094009373) (lf 4094009373)) (lf 122059885199514) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 9150422829054728552500) (lf 29140078338083) (lf 29140078338083)) (node (lf 118761216065732) (lf 8191029990041315360788) (lf 118761216065732) (lf 118761216065732)) (lf 56631493189671)) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 7896161328929044070458) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632502292496) (lf 8781397861293667696666) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007267)) (node (node (lf 117110136283269) (lf 117657945423896) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309043) (lf 136354475212896) (lf 4228309043) (lf 4228309043)) (node (lf 122609976533143) (lf 8781587032269226901566) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 1286173) (lf 9150638988642703196188) (lf 1286173) (lf 1286173)) (node (lf 17181425824) (lf 720650714149552136) (lf 17181425824) (lf 17181425824)) (lf 15101321423) (lf 3309873))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772278987) (lf 972858889278455828) (lf 15772278987) (lf 15772278987)) (lf 66527500755045)) (node (node (lf 5436219409) (lf 9150287705672744402968) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8486466156383682871372) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 999887084515098656) (lf 14295916739) (lf 14295916739)) (lf 2007253)) (node (node (lf 100615582834835) (lf 7822194192156302082076) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 134699570495500) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 66526963769429) (lf 3260685)) (node (node (lf 990879889489084556) (lf 100067101294636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 8781541966586139164680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025113761) (lf 3162431))) (node (node (node (lf 1253513) (lf 3506557) (lf 1253513) (lf 1253513)) (node (lf 1360036) (lf 7527109351664846848054) (lf 1360036) (lf 1360036)) (node (lf 130305886822541) (lf 8781343815899115896854) (lf 130305886822541) (lf 130305886822541)) (lf 1071986469458690218)) (node (node (lf 14161191059) (lf 8264952076524132401176) (lf 14161191059) (lf 14161191059)) (node (lf 167129056133136) (lf 9150548947436481200212) (lf 167129056133136) (lf 167129056133136)) (node (lf 121510330785989) (lf 8781587017975575740452) (lf 121510330785989) (lf 121510330785989)) (lf 16577781943)) (node (node (lf 1677910025) (lf 9150395794262824747036) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455804051482) (lf 5534653800828964536328) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16711885013) (lf 3244315)) (node (node (lf 53328528777233) (lf 116559775957036) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931077) (lf 7231790286609372577804) (lf 13758931077) (lf 13758931077)) (lf 7181492323) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 8264961099116549947444) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 882782499758440460) (lf 127008023044291) (lf 127008023044291)) (lf 13134604255219358924836)) (node (node (lf 918828891648401540) (lf 1026919680147488820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167022243) (lf 8412724203990356328502) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 7969930271034297679894) (lf 14966989007) (lf 14966989007)) (lf 131407344877742)) (node (node (lf 99516339626131) (lf 8412634115505134338072) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 9150621006130030886998) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 936857579513495600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1941725)) (node (node (lf 720660063086346376) (lf 116558702215196) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341791) (lf 675614717875765256) (lf 4228341791) (lf 4228341791)) (lf 1810589) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 9150503893848021368884) (lf 11611185315) (lf 11611185315)) (node (lf 118761216065672) (lf 7674566191972782178324) (lf 118761216065672) (lf 118761216065672)) (lf 131407143526567)) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 8265105217603160948794) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 972862187813339162) (lf 15101206735) (lf 15101206735)) (lf 2023635)) (node (node (lf 7822230218758660702340) (lf 123155503644696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691307031) (lf 9150639028225121796196) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 8781587036667273412678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 10478020867438799962132) (lf 7822230229749414133804) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5033730115) (lf 855758700152225800) (lf 5033730115) (lf 5033730115)) (lf 1843297) (lf 3424565))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 10847144912192639614982) (lf 8634085131775761973300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 8781505944386189901844) (lf 44535388921925) (lf 44535388921925)) (lf 1925227)) (node (node (lf 10805715081) (lf 7822194189957278826520) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 8486511192379956658252) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7674737335355692335136) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 819738705199775878) (lf 8633850931400998748188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120623129) (lf 134701583761450) (lf 8120623129) (lf 8120623129)) (lf 123709622509781) (lf 3244303)) (node (node (lf 2214846487) (lf 8264979109117012951084) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 8781587002582412951560) (lf 46734412128261) (lf 46734412128261)) (lf 141302345375905) (lf 3350935))) (node (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 1343624) (lf 8633913996089433210934) (lf 1343624) (lf 1343624)) (node (lf 8707854109071898132620) (lf 7969714098252183502870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726117)) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9150593983432754987092) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 8191210143922015158310) (lf 119311307415701) (lf 119311307415701)) (lf 8121147497)) (node (node (lf 2214797333) (lf 8412535038512355262492) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 5534689829625983565832) (lf 105015911211163) (lf 105015911211163)) (lf 15101272217) (lf 3440925)) (node (node (lf 10805813401) (lf 8634040091381441675308) (lf 10805813401) (lf 10805813401)) (node (lf 125908377247941) (lf 7969660049559096819724) (lf 125908377247941) (lf 125908377247941)) (lf 15504023779) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p33478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1012761c0f3004d3b0601284049d5710742a1476180aa3aaa05ac76101691f663ec8e769d7f15fc2f54ebd893a030275dc49f01811d4e3a980889d7312ac060479b8f361f6a75bc0511bb93ad63f387469d2701447494eb387863a12706ce0d0169378e16b8de29d631fa43fac86b0fe93aae19d82628eb7014405a875b10d21d1c03380051bcd383e024809c8fd702d4707814e8ebf02d43ad875f10d2216c3a387eb1d561022757c3490759392e0358e4b03f53a7e0f3807b1d3d3ab60288eab800e019a754c04701453a9e25682eb0d413a962df84b89d470d043cf4ea185ce1a8274fc0ed1d3b0d047224e9b8986030274cce490f4d3a5e067848f0e71389e24380511c4d3a56028840a9d2739e46f14dfd816a37f43ad4e9189421a823dbc81f0f6e0bda747c4a70d413a3617686a09d170b9c154406580a2001c03247658eca02d2744c04901353a1e0288171029d3a1633084469d0717142a2473980a21ce23a1c517092a1d0c2074e6582e23992740c75b01691d2e3a5885b0f660bda73fc05100d539f605a875b10d21d1c03345158a2a359a6f3cde704b939ee0bb879e9cf3361c17b485590e221543594e7380a239ca73bc371074939d672487b29ce700bc0314e7182e20334168879e9cdf01440324e6d80a200c40324df38b8a12e23cfc0511c3a207c3cf825b001e00146f94e1d80a21d3c3b78e1c9c1b38341304df7816a37dc0fd47779c221dda6fcc015016a37e439b4e6b80b614a40b047f18fbe1fc23a9c75301691d763ae80b48a8b02d425c85450eb539a672581f885170dc41454e6790fe1f4643887d09ccb014406681df03f2053470887868eb320243ef87589cc708a417182a89cc307c41da4e5f8e26217c438886e8e8b1d14409486190c621823b1c763016939761cd83b49cb720744148882901b21c4406479b90b61e6c6f14e59840a0eda72bc6e70b5e1ca272acddb0771394e181839d06ed376e06d8dda90f721f443d8dc49ca312b43504e4f89420302703c0d91c0d1e8e43487a29c9b216c3cd4e4b8f0e392642d874a9c8f05c40fc4e4580a602d470781549c870b5417b47cf90fa1f3a720c28d0f4a385c17a475590d61d526b3c6b30e26359c4294e3f9c761ca271ec6cb1b8a38ee3898d6710f51cd605a875b0e6a1ebc17b4e39847e09da715c07d00aa085c715828d0f3221ac3d24e0d9c1a1e6a71bc205077138d602a8e2a8ea71d6c43487529c0f00f404d4797807a00fc0ec47438fe202d43a187648e7f1e5c3cf87350e7e1d1c3f78e069c671d7c05a4739816a1d6c3af87350e721d1c3f58e079c0e019a718c0b508161d7c717c85b0fd538b63cf881f0fdd38ae10b825c9c531c0c32d4e278786102a712c3c30a2e1042711c2e5055138863478a109c3f05dc6ee476b80a6033c0bb80b50eb61d7c39a87390e8e1dac70ec0630006053270dc08505e238663aa8e1790d61ec270ac49b0181384e70780b49c17382c05a4e1190b61daa707c76b1c1b216c3af4e0b8ec236040a64e098e7e1eda703c0070815376e0e68dda8ed321a43b44ddd80c602d46ee87468ef3212c3bc4def9bde1e5a702c1e50299380e1d580c09c0321a43cb477590d61dd26ffc0db077137f639a87ff09691f9e43487e69bf702d43ba8df990d61d726fbcddd0f0937d6078815e8edb1db4425879c9be705340318df18ed237be43487468ecf21ac3b34ded8e7e1e7a6f5c2e906ad37a643f883f90e220fa6f3c79f016a1cfc3b14de585ca0a926f1c21704b537861788ddf816a1ebc6eec8690eb5376e022809a9bb302e41d64dd78dba1c9c6eacd570e09374e127832c9ba31b5c1f985a70a051c2e36b85630e1508b6115822d0d91369e2d58da69b9f081c1dc47458e8a219a6e6c07704f9372e0fa85ca9b9301cc10381a49b8f056c1ab4dc58dba1ca23dec8710f79370e0938dc18db20c241974dbf817e16f26dec6f31b6536ee11380269b73172c36784cb104a203c2764db78dd21ca26bbc6d709a615942d481290a091efe3898d770f7d36d6378856b1b671cbc6d6485790ae1aca6d8c77f101f218c4074daf81c60ee23b9c7450ee536b63698706902f21f440b4dab90c61efa6d4c021004618426d3c203011e075a6d2c6ed0aa6052c28d4da385ca0a826d0c2e305450f8e1f180150fc621a43994d9f8d02167422884789b3b17246cdc86110c620926ccc6d50c461c7c2814225844a088c1c44d97870a0e241118d9585ca0a8a6c9c5370a5e040a6c8c5a3041d363e19580f502710cb636c832c9b1b063c07881389b172b8c573caeb0cae2b9a387c72d0e1d362617a8d878f2e21a43d747d790d21f5a6c2c0bb041d360e3f68d8190961db26bfc30b065935f605e80269af71b3430f8d798e2620bc6bbc86310e5089e11282270d9135d625680c09ae7168c23f4d718e5e1c3a386c6ef0e1912de24384b69adf037c0ca820e9adb03c409d4d6b8b46120a6b4c57d0e1d151643487fe8a7f151435f853e8bbf177c2ed87208ba3083c39885d10e41359e43e886c9acb0b9c1524d6384520a826b0c85f105b21c44164d5f8e261eac42888748d731ae46aec6890b461c826adc6471a99356625f84c50181355e42e8d5590fa21ea6a9cd5315fa153458a4d538aa2155c57a4d5189ae13640134d4f8af223f26a6c22905c609c2382c6cb0e09) (ReplayFast.packedGroup 6 0x4540e14f958f5a0aea7c9c5710bc13e4635b86769f1f0a6433b43798faa0bfc3e783789cbf397c3824f8d85320e0a7c5c30b07053e2617f83789f0f01fc03e8f829f0b21844204f838be2199a7c0c7310e413dfe172837f07593df602a87ef1c5e37b4719800b04b93dee03f849310513de606d80c09eef16742ca4f7583de07b46454f739a3607ac6494f7187863dbe2058f6d9d6a019a7b5cd2905a634da5e7cbcf177e0b845e34f6981c63aea7b3c0530a2e218c6c181549ecb0b4c1d24f6380623d8606780669ebf181c33a4f5d8ec61f741d24bcf85aa0b4c5e74f5b8062102c7acceb51cdd3d5e01e809c9daf03e476b4f558b76136c2c74f5381f206d27a8c68909013d3e05d80b91dfe181c3504f4d8c621a5a7a5c33d029917a62bf85e38bd21c642f14f4989b616642da858e9e8f057c0b38529034d3d1607981c703693c3e33f8f0e9e8706d4080858e9ad30ab46b44ed98c1e3b627a0c63d0c861b2279fc6110d910f461a08edc879f0f441e786c89e7b1fc42044f3b9bde097279cc41d125506e60ee81b89e6f0c241964f3589521082799c7bf06513cc67008f289e5f1d4440484b89e5b1a0433d4f2b8c02188a794c33b1bc53c9e02d80c08eaf03140158e6e810b1d5c0424793842a0a343c9823c9e4b04ec0a180f506593c8e2b084d31ba13c861de84089e3f1d1c73f4f1d81e2059a78dc05b1db506e601581b900c53c6678183749e2f097478ac01308153c4e2568efe9e230b4431986969aeb0bb46ba4f0f8c0219ea786c6070ca13c2e15880c91cd13c2624f85bc9dcf3b9c6f14f07867e3812782c2ff06e90b0616087209e071f3c3ea4d8985a218cc6c4825c9e03145c0aa4eff85da1a8a77ec71707713bee08f8241004d3be61e284209def0bb41d64ef58c5a1082779c22704ad3bc66f6874f1cfd383631a8e0d1c693bbe24e84209ddb02fc1d64eeb8d060b12774c0f102bd3b9e3ce87cb06c53b961768eb89dc735e430e4ee1804203ec19782569dbf0cfc6f1876d1c093ace40e86b29d3f1da470247578eae1e240fc4e999c9239fa74bc48910513a5634182c69d270bc46f387b29d0f038c1074e859be239ba740ce9900cd39c606482b11ad301f410a8d689c970f2c1e486c89c831c0c4a747a7875e1c823c9c7930f4d38b642c8e2b904e17226aec045039a3572712c1691cfd0d660b086f906a50d461a886c106b1386e1308e0d9c5a102a6f9c70306cd379e724806680d701440354d9180a2392a6b4c2cf1c8121f603c8e1a8ea701e43a9487980aa379a43bc0551c1921d603f8e9690e70b44749473f80ae1cfa145c07d051521c62458df290df0b4c17b486d80fe3a12435c07f1d6521a616e8e9e90c71244712485b8b56364242bc1df1d0d214e0ef8e7090a3122474a484f85ae38aa426c6d31ad1019e028806680d30144034461d8d9a187212dc05504b5022603c8088851b01f414641ab80f606aa206c0570819102e02b840a810b01e4042440980ae1022208c0570821103e02b840e84bf015412f426380aa098a12ec05504b9098602a826082ab014c0aa414f80a6053a0a8c05302a1054e0298152829b014c0a6444580fe1112043c079010d022e03c808a86531b4419444f18d9e13c2277c6cf09dd13b636784ec851f01f4147444780fe111a275c6cf09d5187e366861e8c331b3430c461b8d9a186a383c6d30e0d212e43188569037218c40d482f90c620ba424c87110a520de42d88368f93216c3e4479390b61e4a414c8691d011cce43487328fe721a442447e190d21fca10fc7e1043d1f4e3f087d28f871f843e147ad8fc21eb23c1c7e10f05209e4148826903b20a440e48139052204a3fec8290ff91e0641487809087214442147fb90a21fea418c85110611d0643e8740907b21f441e47df8fbe213a41dc7df107520263ef8808903f207c4264839903e20e23e6c81f0f990e664258398860f212c18347cb90961f2a3c4c84b0f111cde43587368fcb21ac3f2479190d61e42389c8790e25216643b871290a721bc38947d590da1c4a3ddc8750e251e3e43987128d672164359474190a61aca1ccc7d507310c1e3dd8306843f1e3c10f40158e82005239ec73d00291cee39d80148e6f1cdc00a47338e660052031c0cd00a2018a76ec37103ce0b641d24de380aa378a702c0ed00a63812385c6f10e151c3e369870e8e1b1b4c3864d8f8096363a6b8c6d31ae1189636a862486631b641984d5b80ba356a138c05d04e1141636b850482bf016c0af416580b605920b3c05b02cd058e02d816282c3016c0b046238daa188a315c6d50c55189e36a86268c531b54314450b8dae142a283c6d70a0d140e36b85028a131b5c284432f8db20cba199c6d906651c2636987089aff1b646bf4d4d80ba353276dc2ed1c9d39a6167807d1c81018e73480629beb016c0c78df49c97171c7254ed98c1a009a3d5c8510f55357606d809d013635741074ed780b606540af47078ad61bc43834ed585a63b4e06982f09c2f1cc41d947a59c2e1e926aec7311ab91f6603d81e706e20b7410b83410fb13b46344847880d7033c03547d9851e1e9443587d89d9f1754107442180be1082766ce110fb53b2e2de8e7b89b616523eec81f0fb939de0678e7a8f370b7402a81e70f3639da764c71907653b1e19f879e8ff31f7c3fc4ec58046)) (q (ReplayFast.packedGroup 6 0x5028a2c3dd2089450e2a684cb0a3945061ca8397139144fe2d08504a27b250c49083dd125944ee08a9006a273171c25c5137816602c412d876d02a53d5e06c8f56a26b13542c84753819612343a951338c16009a6eac6dd1baa1c92898c5571b6544be1c483ac9b4308a46d0512d85ba0cec43b512b8076185c1f251298d0218342278674a24f193c325834f0dea059a34fc22104e11a7634e80bf0d3d449614c82c48eef1ddc0d551238a9e154c2aa8afea2433e0410750db8c72436a88fc5ab03b540de2d385088b9f40dc2e74085818e021288ec1ed0a2e053a329c1eb0ca5446e2ce847ea2330afc04d51178c4644563618508a2270d0442951118426096a887c21710f138d616b8e34843705d40ef81fa8433086c10c8740a21b1d0442e510b8fda38bc6c08e330012053a884c5ff0c49441e36186bd0a85194e16e8ea28c9f194c35e864ea20b00ac6ee51038dba1c92880c4510ce943fe3448099090511161e18444a0af079482b50fd8472187a7b7c013000a3dba87dc1f1033d43e63438720a1ef132c2754f5b877a3d6a73ace7505e902f605e805f00b616f426d8542a1eb05ec5c84b7f82e62dfa5c0cb9102de2e02879c185030205dc6164d4b84c61db40aa4d4580ba016413e4d439a96350c3198d449a9718d431c8d4a9c5738ac44150f18de6424a877c59f03620752876c59f0e4143ae4258824a1d3017c02e90e78bfe1942032c74d0fda019420450e58ce219cc3254f6583c23d92871c2d110f13b1e0bb8ec68e7f1cfc12e50e18d861b1c11950df85520c441c250dd8b3e076a86dc2df04b9436609f81390b52140a6f3cde71005435e34c86070c953abe1748eaea1ab02ec05c86a481db07940768154a1a7014c0f68762a1a31374867c3d50d91063e0c78160a19b0b5c13150cb809a101427f843ea19303f42998166a18f07ac0aa50c58b3a11247aa50c38fbe1a5a81fc5670bc240fc6ac50c1894e19b41ea845aa17f1eec4218662a17b42f485f88cf0222266285fc10d022a24a285ec8f912e2043c5224db181060e5c6d850bb8dbe1c1285cc4d3216f1be43644eef887a3bbc22050b58be21862859c6dd0e0942c635684e70c3942be1cb90a8a15b114424050ab8bfe188a854c08308d71eec3fd846aa14f1be429e48418be2210433150a58d12026416350a387d60ff40134db1838a36c42774ec5802e3b12850c0490145427e3779092a13b091c161509b872e212279dcf3b00cd426603b827ea12f202c84ac8170a351bae37585f71acd423e3678303211d33fe2c08dac9937326c19f8cfea1271cbc3845091a06e172a847c39d1e3142361ee86188d671acc845c81309d5422640986b2a10f16ac23f50858b5a38f2841c5790a09420603b856d083a10f283fc10503b141f62d0855f1f9141ee3898783038541e62f8861aa0ef132c2a784eca0eb1f0c40a50738f7620c430c5071908619927b8c48f1ee141be144906d9f421992835ce3b0e4d3c661c78f18a0cf419c1b1506984163f32833c7cd0e9d1d163a284eca0cb212c440480190021e3a72fcfeb09d536ce3658e5e8adf1bc42b78db2a0c71a3c424887f20993c661448f18845f08bc11886c8a0c31b241188388a0bf208c2e5505d891e0f0c2088eb1088d416e2ea85bca0b318e4207505781da1faa82ac45b0b3a3fea829c07f092220a2828c12b0665413e1bf81b4a09b1b94393504b84460a82824c87b10b9411e20a8026a07f016c81f4fb189b63ec2822c5f10c39410e6a6827888c3118422f8bf69eb33d64204504197fe05e45f3503f80be14fa81ec0e301b62ff27b6c4891eda103a6b4c6611ad140ee025813ea073191c1385037904e216281ac2e5018140ce3408676a06303a40768be8a05f1cdc3a447eb80a61faa816c04f004d40ae05d80b90d4140a63448091058d0a361678215055a0a32813c4970c62102a812c0f902cd384e0ef8e1302a5408e1bf8da2a04319941cd82810705407e1d383110705355e6ab8728a03b16ac04c81daa03716046b850198b5e401c6dc8e618736398280bc20b077136e62a58db8a02b07c42e54c85867a3212809c5ef0c354046265854b09d9401e2659006a01f20b430d500d8a9616bc72b900b8b9640264138882a00f152c72b84ed101e2202802c2470659400e093832ea00304bc1974fff8b423e027fec5a10a053fee26d8590828703cc0da413d8286005c09e4ff987ea188a7fbc3f90c453fd628186c30c45397672e8e569fe713546e84ff189aa140a7f7c0dd098d210630c882f10813fb606e809e9fd7204c42c4fe98b3613542824fe784161cc42f54fe58b4e0fcc2844fe3901a20b430c86ad09d53f8626a85089fbf0c2c1984fdd86160cba7edc601049618927ecc6f90a8d3f5e37c83549fab134c2834fd387f2142a7e8c24f06653f3e39885e09f9b01dc0d34fcb8f76210c3334fc989a614127e3c30906613f162b885029f870ffc3144fc18df2056c1aa4fbf8e621b643904fbd85320e227ddc6010ce939663988e589f731674228858e9f6f167c7d84fb58e320ee27d9c6f902b615b42a04fb1836216427d7c3f91b313eb62b68fab80ee1102400c80f09d91f963f288009f53091c6bf4fa7848e3cda7d2c1330a113e8e3028603004d3e8641e87d49f3f12bc2e44f9d898611fa7cdc4d50b1d3e6609485049f2f) (ReplayFast.packedGroup 6 0x188c917862aa5270e9c948c1ff076146ce34291b2a51f0d744eb52678502499a946c5af0aa23752939c2730c9d486e1ae8aa2a0ff0c449394845874e407c37c921a8f57167c0ec81d5108a11247bc42bb8da21e3c3dd8dab0f560ca415d808120fd4a2e08281f103a9471e361864ca2d7381c21d50cf8b3e433c8b58685238d4a2611c8d7aa50f16bc6e55285874e0ed2941c1f521214a0616a8de0a4ff057c2a3527d91d20d7c4ea527b8726257a92fc3930472497a93ccdab24ef1abc19452758726258a939d21b070549c637b860b0d9149be0e585089b2b0e246ca8384920f0d84483526d872a0e4c4ad526b9ac21c12934c31120b1499e1cd8386a4cb1b141c1525f8f1e36ac417832924be1872931c60504861892930c6f50d91497e1ec81050a1149762cd84d5009e496e0258508a4b31a3c90c92579bd241326cecd9d2165198e3318de922054956188838a9f0b486432b8f84a11748646f4924c9067422c41949ed847227b2929c35f11f1494630a8d66a49f0f7472f431f90b2359c409831f09d9493634786e50e49492e1ae89d0a4930f747f15247874e4836136920ca47b0e4c91e5245863e359a921c78f105e0c7c8588d66a48301dc21f523f8106071291ec23923b548ee35a86b70c9548e641c87eea46f1ac419451fba3f620ca379c311203e0e9c3798da106a548d62d78724a467368480f52318aae29728e3c59d23e211240d890cf0b221b0c3638d97070a18a417284030546471c00f9034a45f1b146cb522d8dee0d5a915c4cb0b5e4044914c80b102e0cf428d522789962002912c4db214d397e3678e5ea447407c1d3921aa38f023c0eb91c703b1485690a8ab0a4430ea406051ada35a0ca290fc6f30e11487637a841d0a79486e6d0915ea2cb082c2f250cf8b3e45921e9c3d3219d2c462a68557162148662fb868f0cc545b60418468a2d745ac8b688450362075c0ec81ff027d485e4179144a42b0bf4799521385fa0ca2908c4a70181483e18883a70709483637b915ea2c3020c8b0516b8042008c8b5520b810621643fe8468a413011c04e51ffa3fe0ca2903c6572175481624d85e0a40709b4328520184960b128ffc6b109dd47f66b090b2a3f7204c27851f987aa18428fbc27f23eb3d5c16551f3a146188a8f8c4e3036616428f7c2cb1eae09f28f6c3a7076547ae24d845aa3d33fac27851e787ba43da8f2c6f50c95478e1bd86c8a3c316bc84851df879a128c22d51dd878e10e24d1c54d13452cee36e86e516752c4e2a68b12a3b717c48eccd790c3542fe2f890be8ddf1bbc32a51d79aa2140c28283c70242009a6cdc5cb1b361c12761c5030a0a0f1c76151d58b4e10047d251d386ba2a9a8e8c0f3027129ae36586cd14d5473e2d383f31ba214242bc8138a39b1b0c32551cb89ba009a8e4c4f109d60c9c858515982b645628e3c1fd027d471637a853ca38713047e751c1902620ca8dfc231044618928deca7523770e544dc51b989be009a8dbc35d151d46d636186bd0a7946ce1fa90aaa3630f6431151af83ee37f28d6c6b109d946ae407832509d946a612582caa34f09c413e51a58d1e2cba8d1c68f160d46863478a6ca33f009c18c919d89be1b228cdc0f106ad3f6626f815d1fb1466606b8dfca297452c0d24f89871a3e228cbc5af0b95465608a9010a327204c43390b2a323130c072518f93720454587518d8d961b3c5264985871a0e544c2518b86ba2a7a8c4cb3506ba2a82709c0531c25461e1c6839513194616424885f2165460e4ba839114693e167c290baa303092c315517f90be1c128bec1f1076145ee3668fcaa2f303cc0a0517786ba260a492c55112490de61c683789f9717c47e551758aae152c52c51738aae156447f4efb849a3bea6c8c0d11b213b860788ee090fb032443e406581a201927d9c4db1f65459e06b82f69edb03447b64f6783da3d9a7a6c4971e9939de1688e7690e7033c43951438dc2450a892c683224942e60f481aaa15b167485650598dae42e27bac49720b13d2e0f58f4a9ee73dd47b9428b85b20a2a438c0d510e143fe069886e90db124c436486b891e21aa431c05710c540e62d08fc49f77167c8b34f958b363e527d8c5ab21fd3e861759038909b167c7d8472d8e5a21326b1c38d1f41225e33f8fba912b0b8c6b14845912a45b404f47ad908a19fc45c88a50d06225c11c87aca2e3011c12b47ad80f201f444b839305761eb43688712a2df116c26a83c70a1145b600c801b22d70a8c05f845aa2d318e439f51678362164a8b2c1b122c7164436383889f4301ec03e8f88912b02e405d82a3004a116a422c8bd108a2292423c2e7018121163688847108a225422e88970d161eec03f807900fa1eac3fd8843057611a4333823507b217b431348958d0e22e47d08f86908b0e541c988bd112a225c423871f00fe01e434388b91f0e21143fe846907b20f7445a84d50a1204a428188930aee0d844604f95836244d2457c7bb0ff6119a423c8470d0a22ba423c8b900f201f48b188af0d0222f444b8f8704720e4c7ca8846a2c71a2445751619abe0aea8afc31106a545760889076a2b7158428151598ada14fa8abc829001a10228aac6c50ca1454e300867f0c494546067873ea29f0c2c1c2514d877a10328a5c1651e3a069a8a4c0dd01411cfe7b7873ea19b085c86651478096))) (q (q (ReplayFast.packedGroup 6 0x182489953138c16099c32852b585364ad2988c1b107094c3e2ad893ea61b396c28d530b91be0d7c4e6478d90121e32965c36125954c1e1af88fc94e706c46cb8a7307114bd62a8855713dd4bb684a885ca5b716b4848429b8362365c6ca83891b420a6a95ac4d526113f362b08fc89f97090412680269b4f1bdc1368609082e1942539cda104ed0aee384801f1682007c15d8a1888d30204234429b83620e2411880250b3e213426d85bb0b2a0a6c6d3845a85774ad498182bb06220bec00f86cd14e60e4c11c87130f860ca4088823907261b3438987c3065204140d8859f2622075414081ff070e4b6c48642bba606007c15d4a73803e29d2355c56d1f990aee36681b1241e0e141cd86ab14e62ac411c82ba8d5706c41c48281070a0e6c2cf86cd14ea0e4c42493111f9621fc355844325da1ca2945c41d086d371e37c8dc68adf0c2c801856f251545161ee91fb22894b6e1cd82baa593220472b42bb8b3e06c437482fd07260aec71f82810b5a458a95ac01f161d4a2e80f83a71b4241fc37c92c8a42f2a8c1ae8a60a34b01dc21e506181ae4a0254cc35d153137a6111832c949308e450149ff8d9a485a498c7051ac241e242ac55b0a9a24c240dc82d101a41e498b84ec8de7206c28d401f8de61c2459586f3003e2cca2b7c0212569158e04a911e803f1b4c0d8859f003e1bc442684db20c216ec765830b06220c646a2872f0ade158a377c59f0362113498392b2803f167c0d886f30da61c24397872126121a2c36186c71b4e0e141c48d9507360ea41408da1003e03042248fbb0b5a12b425486ef234a37a2385c72f0e151eae496835b151d1bce6da86f28e231b3c71f46f38f5606c498486c707120a041c2839b0b3e215436687110de6212443f8e57149227fc54c823905fa0aea524c1b1070a0e6c366884910fe0e24140917b08863eec2d68a488ddb0bf4376884a90ab1bcc42a930f0e221c240d893090d8e0e141c48d95003e0e6c369872f0b3e1c840d886cd0d16369c81a84491f76402e2d68e3e8e2336d4388456382be158c6d380c119ff0ea41d945638de2477c22d85430036158c96d47118e221eae38486f32626215439793090d7e1b1c26a84e319fe06c46ca801f00320e141d4839b0712167c39792c7027e07c46d687ab0a923eec2d68a55a0161ca2524ce571b6e2a6a507c54b23cd2156397830b25ea0cbc0e383b88e231cbc36987090362167c984872109921b0c36384d507120e146ca801f0d160e6c6d0828103624bd42cf87110de6369c81a84491f7616b46ba84a90dde4c34524839313fe27549858a0f0dce0bf443f85ef10a9292652a8a49201b40349459006a61b37a434791a1072628426f4d30d1bd21caa98bc105046a0cc298ac23506594c4e37386e915294c4611c82baa61f1b9c3748a1ca61b17c4332530b9cae2802830d0611b2906460c88438a613167c0d88fb725a74b4c2ca4d799af242d2983c125012a0762838c7bb0be241c2982c3f708754bc61f9929c9d3712f474d5217a42e1e3a91ec6cd24794b661e78420a3b71b348ed52c783aa075c022813ea19f132c84b4f6d8a2e3db27fcc6ed0a35227605d85bc8e1306c47fc9303258e433c44e81b125b2167c36a87090de215bc26d85bb0d92165418c92f08e13167c39781b10b7a12942ca86bf0e114c0e0d892f4a6030d7c49652ff89ba10541eb52fd8616400a7cfc8271f3d4bee1858dd2a5f3093c31352f789ba1b22979c80f25e613b297ac30b1b2e35fa979c105065d4bc622d801b25b704fc970522fa5c201240ec521b87b2397a8dbc3fd0c4d3fe63428ff891470fd423c489da36e29d444e92c725b646dc86785ad1496155c0d892d90b3e228c90d8883104e172c0f88efd245d486e5388dc5249a440c1cd921b14d922760d891b7241e287c44e835f245e23dc38b92c183fe0ee28dbd2db258e06c490790cf0b5a46dc95586d103624b642cf884910fe2d1c5598db7249a1ba41cd8b450e4a486e1c383850d1a368436386c10caa477c2ca51b7a58e06c486785ad241e486c8db8393251d46de0d8920f0da24b642cf92c7236e155c3c79091101e07c40ea810509e20f6496083b8a43706c4907921aa5df129422d50cf8362167c8678592a5db16b47dd52eb895e16b42e452df8bfe4b9a917d2df245e0c5c18c90a2a5c71bd497147e3883a10fa399c39b25210f9639987e307c94ba62ff8626a5cf10748f252e58dee4b8e20e8650a5c307540ec80db013d4b7e96c8d970c494b76128862aa5b71a140d88ff99ff24b6636286051b294b5e24f92d5889211e2969c4a50b794b462658e5ea59f4acc1c1429b803e08cc14d80c0a59b016c02c81a2a5970d7446d52c9874e05841a852c787f216a426a8f950362140c2ca84a5258b15842de52c38ca2192c13586a0a5831c5c31152bf91fa0d7c51252bda57a23dc2aa8a4ea57b15742a888f4a57740940cf52b9a5660e1295bc8ed0aa6280a95ac1ad1b294ace18b8319004d4ac61288626a55f0d741b08908a55b0f1c22d52ab87262862954c6d5062e181436452a789a616a48ad52a589a6456a3c2c3a503f21f5c3c250218bee1a3c810904ca54716bc3738e3b9c761c92950c5771ae14a7e1af88e8a53b16a409485790a154a6e37b826d0bfe193294cce3d252f07c494ac39b0761457e1d3915ea45f) (ReplayFast.packedGroup 6 0x459e16a91669cef0cfc73b4f5181323d42510c59f1441460634391809f871a147e150ad8d0242b299ec59926793afe2cf8ebea2171a1c9a44ff18b363fc2535c6d114d5063e078818e9c17014c70550178e62405a23ec053221511ee23e871f08f53d6616987631c1221ba032c17100ca360442b801100063d6282bc07b20ad4dee0208dbaa01317248048728a6f310742b6843ea6ef1b344245375821e20029b9c6e10aaa1c129b8c62324c6428a9b7c30f065d4db60718e4ea6d715d489f536987222122958c07702b615b40d150e9862a0c4c37b90e90bfe369c85192b10a59412682490b2a6cf0234165536582ba441a9b1c52d251d4d860ab8356a6bf1afc3608102a6bb4acc0138119035a137c9a0535b81b2027a9acc60307e2188a9abd3310b294d3e2cf934ea57705f40b58b9283a74aec0e953558d8a1af41aa535384ca08ca50bc6dd142d4d4632286c8a69f3d54060534d8dee19429a5c20307714d2630282450c4946fe8df82a8a68f076c0eb80f320754d1601381ad25714d0e26e83d6a683056408152f78df24bda99fc5af1c593c6678c8b22a67b16d47fd52b7a56e282a8cec6f523394cee69682b118514ce629690b69d7f06bc75f50b789b642da99bc28906e94cd611182a6a66703e40af5331878e009a4efc393071a277a997cca30b8a320a996c14f001220a2782c38d1e094cae02d80fd2396059a994c6c7065d456e0b083569bf31ca46db915a850b0a146fc518d8da2463250bc6e7142d4c9e362910720060cbc08f815ea64b0bb43525323a0c62c7a990cdc306120d6298ec309216d4c6e1c78e52a633113423c435986b20d42965c59f09c606bc9659303a5de1652965c59f1e72164422d81af1af94b2637b852d0d914b1e1e29216a56b0d5c07e86c8a55f14b41a945218a42149c113528f8df24672944c11f004d485e186830f004d355e36e90b30736355a296c313242d148e29685230d91494e0ac819ea497136c79c5217862a009a90ac6f909be0c5436451ab8b52354401381210a09462e04c9086a313056c1a85163824e0cca1bcc6d106f1456e3728aaca02b1bec364500d81ea03dc36443078dba0c1a434c51310d13e5618a835283fb07f40604f838d9e38b27a8c5ab1ea13ce62cf858e9e6702340eb4ebf89c6164259fc6010d060a6433b8b2d167e1b040d8859f22c60e1c6ba90e91e2538de77f83b08b4b16947c04b3f83620e22596c08d058d2ca61c99288964f15544964b11961e253c2a78b2493df27bc2a6855b11c127be4f7855511bd2a9637a864c953f105421f4a9593f2280c2a788ec94e70d6c4a74a6782be150a532d02503a9297e32b8a6c944306c42ca4a178dca2c7a502c01f0e620814942493b8982241e2b3928a913f1bdc326489b8dc236ca44ccfcb065921362da884c910f286411c8a74908b007c39dc7311c6d1c2650c839314e915be373930d0e490c1e37386e915390a6e183873a8323130475f40bd86c224ea00fc0bd0e12064400f8b2d0ade02f438481911652281400f8b2d0d960a6c52d839306ba21243dd8a9f10fe210c1d3902120fe1bdc593456f86160c448c58a5a853702f40c88709003e2cb42b79003153e0d7c49d41918e1202f40c8888705362114552429b8e12007c05e8191167e4c0c14d46ef8362483a14dc35d14cd064638480bd03220a6c1888887109a16b4363859f03621654221908b0b762a9c185831105761b1c2cf81b10b2a1b14360835d113e299437791df2585221e98d829a904317dc332429ba56a0a6a331caa706ba29a215dc2bb120e288215dc35d24a50a6e14d8709017a064415d81b10b3e4c241c2920f09920e6c981866310420e4c4f989fd23564b22410ce3d06ba16bc54a4663948a403452842bb962215445774191817a007c3848b40817b007c539830b062202f40c8918914bd06460c88899057616a405e8a7306220bec363932324950aee15d80bd14e60c441859216832302f4539830b14c102f653980bd0cc6064441085a906221b1c0d88fb70b2a129498c8129255d20860c880bd003e285c1c982390cc616a453983110d8e1b340d893091f6e16542dd9319020a48523e0c1292105198e53980bd05760644188835d155d0646539830b14e202f698e889914e60c4417d86c70362167c42685950b7602f498c8105032235dc2cf92cb04720e4c19487c1106241141ec915a83231b1c42685bb0362167c2ca9319026635dc22185ad0be20c2c18b866321161a340c8835f110e4c820c8c3110616226c7ca8a22817b06c42cf8a730d8e1654221931d109a16ec2d6889906220c643608f83104215242ae8557017a3ccc0ff86ef03aa075c22d91df024a0f1c2a18fed03213cce0af854321163ce2410c1b10b3e1b1c2ca844306220c2c18c882103fe0754082928f05f61b3411c83931e653e0e539889906163e0c7c2c55714953e0e539830b113206c42cf931d109a1b1c2ca84430b761b143608f8514da10749614821a58e40544118821107e35547c192671b893e5618c83170d8a1b040998027114f107c3254899a63a0aec2d48a7306160c5c17d86c7003e3e540d885950b764c6409988a70b524c8c44c9320a64717c492fc6cd24bd229e2d488a7264315848eb531f813e075a98eca7326371b1c98453198b5214240ec847322dd4c5e37a86c92267)) (q (ReplayFast.packedGroup 6 0x4b22864c167219203ec7a04ea397ce410475154c198063d368b3863105aa035c24487b30f5e1ee471787f31012409c2078f4d273212e41dd83c30b5e197c22e8bfb25de3002a5fcbf305aa035c60187b71d5b1fbc3a78ead204d52f63a58066a977125c6028f4f1ae952e624680d11e5e39faa5bc08d03b543d62828f990285233646488cd0aae235a734c32d1b82391e025813a939b155c4e6452f8a5e14d41164c7f81ae39a25d9ce47176605dc63f4e47831643d2066c0cd1c8d4eb634f827ea7574eac9d64fd78a5a3f5aa5ac6f90a8152cea5994b512ae04444a854b5821a043c4df54b391be230c08a88d8a96316ac23c4c63a962318c2318bfca963119422f8bfaa95f0b4c73e4de781a2379c3ac54ad877a409aa55c1df0a26054a89cc48922711d4e2328752809f013c202447380921b5436b8472a78701340a04473878e11ca3acc45f278501a66c0874d00d112d63ac84b4a1e71fac23e8c9b80221022643cc8719352346468899b022225ca5c0c0ff03692dfe8798b7f170152a610583b0a94f01dca4a541587ea5052a52c6cb2121528e1c98083022a0712a50c4cb0a9a13b2a4fc3f925d152761fc92a4a93709cc21e5499a6d221fa85fc6cd217d525e36086c50c955256136827ca927426c43f51a98d0e46a2a48c6c50c4d523e219862aa2ab1b048aa548d97da185c5fb548b8b7a52262cc8594a90f1a3483854858dee09b432886c506a5520e26d8596a9031a14311547f848e458aa3ec11d02b215940d1547b804613840da8f76a8f349ac85a5477a8ea0a549675475804e06cc95c5473889216dc2c74fc38c0a09147e154718e2a0ee2a23c2ed0ced28fe51f8a4ca40729d4a238b0e8d6b1adc35a841d240551be32b8946a8db37c40a8546b8daa1b64a34ca5f14d128fe1ee8a3ea8cf10642a1546581a2033c5b2546385d609f2a2fc32528bd518614c901ea07f1c7438a903f0181517e2f7832723b111ce2398404a8bb10f421f944308eb11d4707545b8a6e4f6aa2cc115147d41ce2f79072a07f16e481f545795f21574495493d8aae156c49e5455934204444bb530f8aae4c3aa29c15f004209c2a28c6d50dae513e5808657160d51360ff81a6a89709a413e54498ab624caa23c111129d51164a4811114dd510e06e80d9087d377e06b8ddea8831a0c3038676a87f4034013543d8dae0d5c95a905902c150ee0a18f76a8733f8c8bf5437852a0e22a1ad0e906a550ce12594318d0e1892a17c0df041d50b62d383ff0a054d8e9b18026a85711447dd5429895a12947af4cf78ae2101267ac05100a6015c5cb4cf399ee33d42468cf299ef122424b8cf6a84f12242468d22a84b033c9f04e759cea39caa11c4d30df2056c2a154218dae166c390530d8dce4c3439453a789961b9c72b85af0a964c329adc5a9274d00f601e935aa83f41f42d0855f283b0134281541b873a0c0c1ba541982b6068aa0bc4ad1d195056342862aa82703cc07b8590a82316a4284540f8676502aa06c2e726d911be24f83b11d92175c6b781d908de3b2a58fcb1f1292153c584540b85ba0982a04c44d07ad501e31a93d69c3718d416e8e1aa80b1bd498993b9004d500e24b9168a803031403353ff83c203543b253fd84da09da9fdc5a70a154fe62f080e30bc94fde36788489e1b1a8478686a2973705cc0c28189173532469fb818702e232429fbcb9302ea2f129fac0211b454fce0108138a7e3403409c53ef845e0a827a1c37f1e854fb615882cf05e131c60f08c70a7d70f0c247840aa7d315c489f53e781fa059a956c49b25594aee1ae88fc96ff05fc5bf4c2f985e4aec5c153e59c1243fa5bfc1f121e62dfa9f1c3490761308624684971841377e16a8ddf22cd1f665fa8be717d22fbc3ec8bf0a7c30b3c17b53df81f205829eec03f027d4f6e25183cd08414f66184804b065d4f5e7be840b27ab00340098878a7a7126424685c8a71b19fc9c653d187664f3e38b82c4a79b11447bb53cb81e2058a902c5b7240a163a9e4c15b03494f1e0678e929d83013c7608256a78b05640d153c3890e12d29e0c04f04ad4efe90b802702360cba9dec42704f14eee03b9378a773182420f8650a327132c2a6919309d94ede3668db30d4e47629dac12f0af2141a9d9c1351b814ec636f868f0e494ebe36185910b2a0f549775065a0ca1ca29d5d3ab11c6155c46f53ad93f2282c2ac88eca75715742ad89f0952b27bc54a53a984da0d429d3cd510a05375e3468dd6a74b093c79b53a388b2163a9d0cd4d04ed4e7e06b848b1bc13fbe027933088df11bc7f750718d9a41c28a8c2d122a14e7614e8291003d4e6e0718e14a733035c25a4e7d80a239f2895c45f22554e5e19f8de2a72b12547904ebb81c2016475d539385c603029c8c48f07861022118c2a5054208c433a4f0183da3c02617c17d02e230ba9c7ccd719a6145c63d4fdb8d063f6a9c6c6010ced3fde33f86011fed44d62cd9134a7171d3473744d18c0e3e3a074c0e909a2146a7ccc5a91f311f062d487c081df03bc07484eca71315e47f453878fa20dd2643c33d0676321a9c2c6c50d7a0d5a9c1c2ff0e814e062cd858ea1770bec3a04d61a026358485d502fa05e019a3a2c7450e094dfe2c08dbca22b1a1c88a8628a6fb3e3c14c92649f1f1a0c7c750ab87f242aa86fc2e7045e437a9a4c71b1ab9) (q (ReplayFast.packedGroup 6 0x69c2388bfd16ea02a40b483351de23014249849917f63004a558f6904de2fba778c62d281a191c5f88bef1de24332238c0a9016211c20ccc06f16ea02a4059815b02d20cd40cc8bfd0912121c2468bf917f6301421293db17ee18b43238e6d28a62fba0ccc48502b610a45fc8495255e3002037c19900dd52ae19a816902b652ac600806129b652f45fc54db80c21214257815b02d20cd4a6d92af034d536e02d903d273152f619a816902b652ac60084850852069ca57c5d70b7952ae05480b3093212546028bf927b610ac316864708462dd45f78bf71cda514e6f78260a64b0b445f952af8ba616f2037c19500de2ff49928bf508562fe424b913799360bb4602406f82b6016c2448487091a2fe45fd8c05079a4f6c89b86f70c8e01bc957407382b6514c03981a6a8a702a4058903d08e31224243848b091a2fcc5fc8bfb1802301423893daa64b4c9407081a6a64b4c940d35399815202cc2428497180a03041738bf1042e3bc412d532580b60cd4242842b17f2123c24a849717f6300460280c105d60b9c5f78bf10f36530a89bc48b091a300460280731ae940b6725902ca25701745a98e731cde2fb401482210062009c7258bf6a0a705a40c58e6b17fd383602c80df08662fdc216843517f22ff41de84891806536425680c1059a0b9c1758bf11c1a2fba790cbff033239aa709c6351805084e02b8bf301ae00bc03387470fce38047098bef05a2084ca5e825b180a0cd425684a718022fec829939103da07a42868be7204a2fa2709cbf301ae00bc03387470fce1214709862d297e301425684a718022fec03f93910a1a145c2878be717fe065ca2993df06922fa45fa81e7295d384e7138bfb094e53046024c9b892a4e64600401199362fbc0bd8e13002202cc16782d305aa2fc45fa8c052722103c5fd862d0ce2129c9924e1380ba1fb43f88d810ea252ac0a8815317d6000c05281eb03da39bc5fa8c0116ea0ba406f8ebb1aea300ca6c8bfc8023326c5f7817b1c262dd40678e730e8e1da40a88153002202c42044e1382f63c8424480d7081200347098beb204e300a790cbfd1e42125c24a8c0518020bac9cc5111a1fe2faa790cf2108622fda64dc17b05a20cfc1099111226e1e743d08d810fe2326c0a847e5877a1224a6c861717e6035ca67863517de0baca6d84a717f61d643f2912aa9b7037c02c80c0a9ab034403354cfa99e102a813c0df00b2409c006801307862feca6c94d5094e536c31a94dd97de0bac06054db81be0164244840f0a1a144c2878be7180206549ef8f271aea2fa41758bf317ea079c5f780d721c553666028f4d17e5409ea6c8c050c62409c3f78e29907238a2a6cc0df0912535420584090c6a144c2878bef17ce300417584ad1e4d535606f80590fde37b4a6a8e2f100612242568c010b822fcca6bc0d70971535606082cd05ce0bac5f88bef042e18d412e54d397fe10cc5fb54d18c62523481394cfa47219623fbc3c310d61fdc7179026a99b05cc70254cb80aa1d9443c87f90026111a887c07d221d532603e807f17e22fec24d9034a98f300c31c8497086a2ffc381865b106a1f9c700840b298b004c86d54bd81ae0b7ca0152ad97ee11b623692aca733122475d8bfc9e2302943198e350f421f7c6c4866127322fea73cc63305a20154108800b0026001410b8bf105ca0a8c15482ab06fe0bd45f487b31c5e3924813806717f22dd473c8c01093207a440f4e7980be0b942548ebb206a2ff406f848d20c207745f54d8985a23c44246849917fa30046c48005042e2fc41728ebb297a2dd26c4c63305a239e412e42a58c660b4440f807d00f6002c5f88be91b1209741bf82e505561e8415287df0cbe1a5a40fc2d100aa21e43b18de10422085c40f82ab17e21a5c8118da30cbe0dec6ca5399816249542579399207a2fac0ee81e329894e66251805f0c660b4481a8bf11c6a1e8470087df0e8e1a5c32f91df08da2fdc7b1842b16e9495631980b105a22ff47a68bf900be128c1e694c717ea495481a8bf11c6a1e8440487df27321a5c22e865f08b5531e0f781e7298b530c600540b903e201a92acbfd04b249545f481dd17d6037c13e52558c6602c42c68c0103da078c5f38beb01f2080c8278bf11c6a1e8440485b3097143265f580e503c235d45fa463d97fa18b41688f3b00c22d4c3ad8489091a122c5fc8c051802017c2388beb01ca35d45fa91130c7a2f9a79dc00100163cea238c62d0952017c3238bef05a249547b480c117fa037c5ba90c908e22fea864c07f090e1d6a238c0df16ea191c5f7862d16a653145fa863d17ce11c41a08bf7281637bc7b1463d882e107431e862d00be432419a940b1c021d1c73f806702d200a40b080fd2591531620e80df09522d4c82d85bd0882162410484711e820d140b24e779cee2f9a92ac64717de0b4431682e70d362fc403e82171c6a21e43d08809095210742de85bf0bae2ff424384bb17f611748ef47d9814a07ac5f3853727be05a40ca85859cfe2dd2238c3c50c8e2f9c5a9858508e24bbc2c6865f0ce219a43d387d888e316143238bef17e60b445a9845d08e211b45fe80d70f4e2fd40f59255298716345f4525597ea191c5f78425078e2d4c0d494c50a6e530c86492ef0ce22fc492a837115695316751842716e9530e31e805f078e0fdc20e90c90b12) (ReplayFast.packedGroup 6 0x1a6c03a80c098c7010402f8b530a6a4ce49bd82270d923e84187825717de0aac10b8c7e896f3c442578bfb18c612da10dc1f1095e017c10d90c9204d086e601823500be109c5fb948d04362fd4a6d8d748437171c78884af21fe1ecc3da87b9106e1e244048659043612ec3168be728b6318a813cb751b23061c6c84de180fa0ab46f0440988fa1022736ce6d17ed3e260ba8bfe9ee339fc3a387691e0d3c4606880d51cf13b96709873e9daf08bc1544eb981a6033c73ccbeb001e2dd2702ce431809361e3f68c0080232fb4702876f0f9a37cc5ff842d086a10cc5fc8bfd17ee52341de80111b0d386e6c0874d1cfd38360bb8b749b1305cc5f54d878912533a456c48b1cf921be0bb8be6906b125c24694ed17f1201628b840e8f6f12645f982d501a61edc86947f3867a2fd23f2c72318011f7e2118bf68f4b017c060903505d22fc45f78bf300fa085c77280cf1e22438a3cdc6470efb12ac21042f385e618b46a6850f97e20b3c5f942f397e60f0c059840b0fe21d440538b53059e3dc473f8bf1005208a46a686450c7e05dc5f38eaf2656478a0fcd4c117e500460fc8bf500223014145c631180500465f9848900ea003c5f58059002220146ba8c010b8a535a0fcc43517fa065602b800f17d6077c0b9848901aa0cf4008828b0ede38443ee87cd0f0e06641b3836303f607e419185c505e601ec0ca446f8786102a179c1c30efa35543e78f89074a0b84881428b801e2fac0ef8057029a00240cac0b505a62fca008c00f17d603540b981df16a236043c487cb1c0a07e41b1839520f5003e601800f05162fe41398bed0fca2ff400882f280770cf45f34011801e09cc5f687f317ee00ec1458bf9077a1e6c60187e517fa015c2878bf50a9200445f3819502be3b5c0b280e701fa2fa4286807b08de300429e93950dea1fa46a68737042a2fc2008c33d00211e6e3f9800f04d20a2c5fc8c0304e62fb43f28bfd00b22fdc1de94d085e710d45ff40118a2600445f9428b97e6003c3cd87f30a1e2fd414582d317ee1214254849d094630045fe8bfb08f6318c0f7807f115a4662145c00f04e62fb42878bf505a6037c02c80c1272609a45f88ed7055a08545f482f30f4a0a2a3cdc00f0a1e2fd46018be70f36300470684a917fe20d419e87de906b003c02c80df01820bac6028bf31c1a2ffc2878bf50f921ecc3e2876903d60cf40bd916702a62ff428694ae8f37003c2878bf50f361fb63918c048fbf05ec6f9479b801e037c02c82eb1d71003e3cd8bff001e10b45fc400f8f362ffc7068c0108662fdc3ef8bef1806037c02c8635077a125420587ef1c5e37b44018e3517e20b9c0078be71e4e4db42538bfd17f62fcc06b8758801f2fbc60186350f362ffc2198bf7077a3834600849508161fbc6f687ed1b020cfc12f800f1e011e6e3ef8bef1806037c02c87f317ee20d45fe84a110de2fe41de879b17e240d41738bf51ed23c9c6008be7092a0d0470d479b97de300c4378bf90c6a1f7c41a8bfd0fe62fdc02c936d05da2fd45f992391b0e38d45f387a10fe24534286816527be0cd43cd8be89b0f0d046f187a10fe2144c8a6486fa9a620d63ef8c0301be01648138bf9095653ac5f880c10fbe2fbc1768bf517e6035c19d886f1b0e378a3f9c43317fe300c218842717fa409c5fc47df98062fbc602863305be53645ff8bf30e06196c41a8e010fe6503c12e87df17ea39e432f8d88a9b3300c21a842d17fa53645fc54d388562ff291cc21705a2300c0b4819517ce0cfc12d879d0f9637ca287c2e901be01641398bed180653bc0608bf90a1e12845fe87e58fca409ca69450f80b23014a6c863117fa3da421a849b18022ffc5fd87030a1e4e4491c865aa9a34db4a688c04a9df016406f82e9018212745fe84a9180212145f980d729d21c0c2e084b9100620dc32e8273084e5232a76c42917f953ae25580df00b2211aa74c42d17fd3b9631a863317f23b9460247df81ae2ff405380c300b238d41308bf106760cfc5fa8be7206a3c6c24e8c05298e2fe234bc2e317e201f45f982eb180a014c16680d7091a1d943ae87df0eea1a5c330872317f630042c68be92062352e1b881aa8edb07ac02983410eda38cc7228e4d001e098a3b6c0090016352a076c2630eda03b2a73c1df03c253965f3834917e93a964048ea50b79538e0b4817129c3057c5f350d5859e0ab473a421383da07a40f18be717d22fac76b821316e916161748b53004203fc2c286c9251e1bd4138458581ce00840a2850d05d2017435e863f04e20cd4a7081510ee236043f8874d0b0a2fe47ec8d7521aa19b49c88bfa8b0b12ac060807501861612a70cbe702f605cc0bb8bff17d62dd470680df1d72151aa6fc7e70ed2537c19a834917ce05dc0a954df9ab635345fc94dd8c5a103aa6dc4af03e201d407254cd8a6e3002741c48b1d05502e6ac940b091a2ff2a05c2d50b7e35645fe84b928161a5aa5ecec717dd52ae32f82a8a65b200c3ff8e112659514e19a8349299a2f9a9ccc1b703693bc60f082d310513ad62058eb51cfd066603e82d91c6501ce02d8169066a12140378b75033201cc7788bf9092e4e64a6e8c049de3016c0ad806f033201cc5ba80a9090a05a419a8ef127b63be45fd8bf7092639b40608c050e8e0bac1738e0117de4abe6f18bf09de3016c0ad806f0332))))) (q (q (q (ReplayFast.packedGroup 6 0xdb41b985148817085c24280f917d2004486d86390f42443c3f881e9081630041e184a517f5143e07c80fd1e222ff424f849b0b2d11be24280a717de03e45f4801108de07a40ee8c0117d612b4254800f180a2fe48b48b7488df12140538bef00aa03e45f4807b002202d43b18e330eca1de46f68e2f0ff2143c602846f09462fe431c94c508171214205446f81f22fa403d8011090a029c5f78055016a1de43b287f90a1e30147198e2f01ce00845fd866905520da485c846e8cd32fec242807b002201543b287f91c66392432f83be88df30042548bf90c7211ba1dfc485088e0f0c1df8bf917ee109c2128b750ba7434c73f450f890a039c01084ab095a129c5fc8c0117f642e41e185d28413029c5f7805501f22fa403d80fb0022039c010839b03ce082432087390ef2143c24284ab095a129c3b28bf918022fec3fc90b907860dc433484468a1f1ce43bc82090c8203e45f481e70736029c5f7807b01fa03ec008802116a61df43168f4117f21ea45f8850f0cde197c3388c0117f61254a6547a983ce039c6a5466f8a1e19bc33886c90dea522a3bec6a304111d8622d859d0b211ce610480110c821ed417b8bf28c8300740618f11018212845fe4209803a301410480c31e22190406046698cbe143c5f84209980a03e45f481e7014e2fbc02a807b002208241c587631c6637b471786690a1a1ce45fc86390822004c3b047398a6e1f92334c7e5014e2fbc02a80f917d201ec00881e7071638cc71787631bda008c79a8bf90c720cec131cf1504c50e2e07d80f90932125c2498c0117f22fec6c993da841330140538bef00aa03e400e862d0cd21af437a86f702ca0e2c1048485093212346008bfd1ab216f2104cc0517d2079c1cd807b0022008c00b801d004202d43c487231802082425294290cfa1a0c95c82a0841305a40f3801d018216f42df820903f62faa1c5c0f917d20e6c0538bef01f60044010850f17e20cec1c546698c5a301407c8be903ce0e6c0538bef01fa03ec008802116a61b24303850f17e2085c1b88669051e19845fd910f0d23008c00e8485091a116c74d8bfc8cd3039c3d487790355143e1c282a88717079c1cd805500f60a041b890cd071629fc72686911c650e963b187dd1db9029e053834917ea00741d280c31e2203045fe84a1093e361a1d2c50f17f2015c07c8be9014e0d245fa81e701f603f45a9834f0d920cd403d80110cd2301439c8bfd09121d8c3ee81e70022008476e83a517e20da43378e8a8e7303e45f480a7066a0d245fa850f17f219a4602801d26da4f8a334c05703ce01ec008801d0042125c3b187dd1c1207e432080c1207a2fac5f98ed31eca0aac76e836905422fc2320cbfd093e1f92287c0a706922fd407d80fd16a60d3c364815d004619043be8421180a12a43f240a781fa03ec0108b5304e2029c5fc80d38c82192436440a796a603f407d802104e218fc602862d01f22fa400880a701a62dd4334850f03d2300424f94bf17f919a624b80e700423c445fe849b093e2fec6008c030786102c3fb87e917e21dd43fa90b90ba7111c1b494aa8a1f2d4c31f80d316ea301424b862d00f61ce2069cc05092e015c03d800f17d62fcc0ee80d30ec60b667048e42814f2d4c07e80fb004209c431f8c05003a03040538b7503f203845fe40a7803a03040618b5301fa03ec01082710c7e301424b862d01f22fa403d80110e72007406081dd17d652fc81e401180422d4c16690e321be30140088271014e2f9c07d80fd0c7d029e166801d0a1e437c602802121c60044138869901820b645fc80af01ce029c03a8b7502ee0ef688e814f1802143428985bd17fe17542e980e482ab3c040a681551802143428985bd17fe17546c440a7859a143c86f8c050042438c00882710d3218b416c8bf90166029c01180170ee236043f8874d08162014207800707860ef4600850d0a26019c5fd8bf70b7a2ffc5ba86690b1216349e68cf704e64422864cbfd207a03845f58b7502e239fa008c315066a437c602850f21c602bc05380e716a62fcc16782d317e22fd4337834906961b245f3810117d243245ba800f04e62fac6018173002143260bb90c885b3438c8f1831505b22fd41a4923922713a160178e85029948e65f380230c8e1df426f858502050b6618a850f21c6008c5a982e105b230145f886470cde4a3c3be51e3a1c600847d091388a1f143c89ccc0521bf0b545f950278a2e2c72352d0df02a9143e87182cd01ce008428784ab095a129c5fc8c0117f61a941388335204e2f9c28b8f0121bf360c9c850278042438c16686a504e22d4c07c80fd069e0d245fa90df204d1a9628784ab17f2129c5fd83c3095a300487180b301ce008c00b801d16a618b420587e90eea1a941b492b3217218fc0808be88d4b143c31684a717f612b460084ab17f2438c16680e700420aa45f882d917ea0eb475783351ece2f9a287c2cd00421a94154850e8d4b0b3400e90e30046005c5a992b309c61a9431fc63f26a1438e9928beea1a7062c5ff40ed8c7203b2864ce1b0299018e0b881df01ce000c818939900c5409e16c8bf098ff12341708e3298c73c4425d913917f112ee2e3821b1802122ca6b421b879a128c02f85c70a923c44257844129ae12ec246845d180a477c860821b0cbe19c43348f2b0b122fb45f88c630efa) (ReplayFast.packedGroup 6 0xa921dec0a70352029401083bc877f01a45fc80a70042125c60282eb077b09c418a83a589c6040a0a7c0a717ce079403d801101ce382c3b581731cf102960d480a700d202941df8bfd0352053c17483a5014e2f9c0f2806917f2039c00e84a126da03045f590c901c21d1c5ba876902e20ef21dfcbf30352053c17483a5014e2f9c0f2807b00d22fe4029801109121cd21d2c069014e1904052438b814e2f9c03d81e50022014c7ae42a5814e2f9c03d81e50022014c1d2414f97ea06a40348bf9014e007405282eb029e121424480c1207a45f45f5414f814e01a40d480a505d619045f381e500f62fe4029801101ce02d46c0803b1e0230042568154814b4d7ca4b864b0d86040a034c0a500d200ec5fa406996a601a40a78bef04d6029419a8023002e00741d692b309c6034a10bc2e517e62fc475c910e829f029c5f3833f014901a60538be701ce008c1df84210a1a0e2c5fe842908562dd48208069016202a40a78df1042d01a601183bf07162ff42158b7508462fdc0188429014e4104210850d17ce039c1528c0103da01a40a742a597e60efc1c58bfd08562dd460180a717ce007475c82a503be07ac5f58bf5207a35d43d28c048717008c1df842109be029419a80a717ce00445a9846f1802149429a838b16ea410425d81eb03ca2fd45f480ff17e61b247bf85ed17e22dd45ff8f11095e2d4460184411cfe0f643a78e0910720bd415782ad0f1e20bc381861d0cb912ee01183bf084211bc6008525014e0e2c5ba90411e2214345f380e7096f386c0a7438b80460efc210846f180214945ff850d014e2f9c073800f084e0e2c5f58bf703be171c0a7877110122fcc25d84b688df3c4401183bf084214340538be700a600440f6848b054a2dd4007838b17d64cb443842a580460efc210850d014e2f9c00880e708de053c15287ea88df029c43743bf814a0cd40538be7004202fc138833f17dd02960538be700a6004407380a5090a12a4251849d18022fec5fe81ed00fe3c443b28e45101214445ff84250eb22fda052c0a7014a36043a683bf16ea2fcc1e89041084a3d8c5fb43d19d7239fa10bc4290846085a1dfc0a50ee22024007842b084e10b45f58bfd17ee2ffc2e384b718c62fca10bd0411cd905467b0800504b502960538be700462d4c1df8bf507a2029405881ed03be07946008beb17d2003c07f810116ea085c5f78151084211bc7a0903d01fb03f46024151814e2f9c073850d0a4a41040a8446f8022008c210862d04c23a943d04217814a085a1e8c0a717ce039c0a6838b1c190efe0538be70022039c01181eb218e053428684210c5a0e2c5ba904102e210942148beb17ee2ff423880311e220efc5f78e7d04da22aa1dfcf3b10ed0e2e007842d1f122faa152cd8100024e2a10bc0a717ce039c0118b5303da077c0f28c0117d62fa4007858b01fe2dd406984210a1a1494820946d1cfd00ee053803a84131dec3ee83d0814f029c10b8c0505d62fbc1768bf505ce2fc479480a7042e301407c8be905da2fd41738bf106e2082407387990eea06aa10bcbf3042e2fbc1528b7500a203e45f480a71d72082403d801104d60e2c3b18e0906e73ae472142a5814e085c5f782e9001e0ec210bc209014e03e45f4807b0022085c600849909263ae48878bf105ca44b45fa4217842e123441a849707162ff45ff8bf90c5a108c2158bf716ea300c7b18e290e9d085e02a8eb9041203e45f4807b00221d8c704821717ea0a945ba800f22210a9610480f917d201ec00880a7017e008c1528bf90c7244b2152c537084218b43ad42179d720a946014209814e02fc05c80f917d2004400e80a5016207a40ee81e718022fac5fa8d75001e0ba46028b7517de03f4a018bf881fb1e9460140a7803a029c5f782170182030c1b98c0501fa2fec1df8beb01c62fcc10492551805082600e821701820efc5f5903d06e630145f9848d018608245fa80a717de03e45f4807b0a1e207a1dfc3bf17f203f45fd8373180a007410b80c10186143c2378499091a1a446008bfd17e6197c29b940b1e11143e1b98c05014e124c5f7446f81f22fa40ee80a717de0dcc602846f092718cc601446f814e2fbc02a80f917d201ec008801d042e030406180b50ef208245fa80e710ee102e19a83ad06d206aa1dfc373180a007410b80c10186029c5f780f917d2004431c8497077e2fac0ee93d6877f030c007940316e903f61b98c050926007410b80c1018608245fa80a717de015407c8be900f603ec00880e708162fe407e815d1b260eb4600836903d237ec85c40fd88162fe41b98c050926110c00e82170182030c1048bf5014e2fbc07c8be901fa00440738023084218b41df948b1801102e1b98c05014e2fbc31c840a86e7085c3518b5301f203ec07e820917ea11bc1b98bfb0c5a3d042058bf886e719b433883730d9111be10b86a08817007410b80c10186029c5f780f917d2004424793d703ba2fac007873f16e90efe02a807b03d221dc05a83350ef20eb41b490b886e70d348974217814e2fbc287846f17e2121402a80f917d201ec008821717f212a425184ab18022fec60281e91ef619843b287470ff20efa10bc0a717de143c2378bf1042e121402a80f917d201ec00880e716a2102c60284ad094e30045fd81e9016a38cc43c87791c5e18dc31d90b92722)) (q (ReplayFast.packedGroup 6 0x2f9a152c1ed03de5392145c05100fe0b5424291991cfa118401483c51af9098e1458bff095201740288bf304c6108429b8be720820f4472482a501820dc60538c02854b3c4417482e305d62fd45f88c0503d601f463f4263878a2fdc01883cd04c50a2e212852517ee4f6c01882639bce2fea115c3691ec9018e5f9818529ce0cd475c8011252e2fd41a4834b06862f9c8958747074e1da4031814c842f3a643d94209a1aa2fc2053c0a70e9a1f2c03080b903164eb419a8df2814f030c05341f98186019a0d5c22b068e09c20ccc0110a1a144c5f3834902cd05561688eb9002239247268e7f02a205a4820833502bd052e2578eb90c7904065f381eb1d4502d6300862881532fc48278be8814f062c73f40a59cee2dd2034c683059500ee5ba80a9016202cc01d805d297900ee5f58bf322fa2fac5ba80a517de121401d8d5900d216345fd848f17f2191c77f4069890a16f4286803b02e202a4008903117d201a41b48857075a36041a1834b0e9a44aa052c0a9016202cc7634069816212142de850d0eee215a01dc2eb05da2fbc8898bf4802301a45fc80a517d2004424a848f05163002008c155007630040a58c050412066408080a717ce004407380b517d6077c1b840b580d22fe405a8bef17e6003c5ba8e1322a1052e0a58155820202d45f7803b180202945f480a717ce0044073858d17f601fc1de8155180a0bb45fa81eb1d3905561de80a517d200ec600858d17f6040405a8bef00d22fe40538be7002218e43b6905d17ea19841728bf082030ef40348bf9014e2f9c2898bff0a1a02d45f7803b1802004408081df17d6003c1df8b7528063012080c0a717ce02d45f7833f00d22fe40538be70a262ffc286803b18020044073810102aa301410483bf1b12382a0aac0b517de01a45fc80a717ce014c0088639071638cc7178e4d04c5040601d8c01014a2fa415280b517de029c5f38053002238cc7268101180a0b9c957410180d22fe4008863904c102d601d8c01016a0b8c5f882eb180a01f40088bf31d72029c5f3805305d22fd40f587650ff202945f4806917f216344358bfa816b00ec60080a517d2040407f80a717ce0044073801d00422d4c0cc80b50296301431f8209095a09c406083351c8a077c0f58beb17ea161410685bc8297102c0d5414982ee39fa05ac1ab00d22fe405a81f9180902d60538be7042e05240a5803b180206640348bf900a600440738209095a02d46c08154842f06ac01d8c01033202945f4810101fe029c5f3801101ce00845a9821716ea003c5f581df0816301431f820904e20cd4705440b80d207e45fc421780d22fe40538be70a262ffc28681ab007630040cc801101ce00841c5821703be2fac1df94bf18090efe256905a871700ec60080a517d20a9603f828b8b1a2fea10bc0531c161d9475b83350fe2001c138862d10a106ae01d8c01033202945f480a717ce014c008801d17fa3da424f8beb0182077c2c68bfb00fe20a43a390c8833300740618f110182127c5fe403b877a02945f4803b03320cd401081ab17de0ba41388b53020203fc31f8f7f17e201f4602862d014e2f9c0f6806917f2145c029801101ce00743f5876503f21fc45fe886317f605cc9cd8bea833306ac5f7803b05d2029c5f381ed00d22fe428b80a517d2040407f801101ce00845a98f010ee21fc40cc8e4500fa01fc0068bf117f610441bf862d1cc609c4339834b0d9106660348bf90c82066201dc3bd00750666602828b077d00ee5fa806917f2039c0538be700763c0470881ab17de07b428b8053002239140cc8bf105c608243f641ab83562fca104c0a517d2008403e807f17e208245fd41ab814e2f9c0f6806917f2145c00880e71d7206ac5ba800f17d60a94602821706e305cc3f54217804201f403f8bf117f6085c3388e8a854b3ae40538be703da01a45fc8517002218e40a74217814a2fa40348bf9014e2f9c073836906fe2fd41a08f011d9a3d920d5ceb90355082633881b3055106ae0538be7002207b4763414f9efa4f5420840a580d22fe40538be700a6004403d81e517e6085c75c862d014a1d0c60040a584122fd400e8217014a029c0d4935f00d22fe40a794bb0ca1053e1048bf517e606ac75c80a717ce079403d80530022039c3ae877508162fcc75c814e84132fcc0528bef014e2f9c1a08208842f029c5f380a517de0cfc5f981ab014a2fbc0348bf9014e2f9c00e8217090a122464d80c1207a2dd44298bea842f2fcc1048bf51d72085c60280a717ce079403d806917f200440738e450a2e3c4c600420983563ae410b8c05014a2fbc0538be703ca01ec0348bf900a6004401082090eba0a941c587f517e20da4154865f0ce22fec1e18446841301a45fc80a717ce0074242848901822ff4070903d16ea444c5f541ab842e30140528bef014e2f9c0f280e705da0b9c5fa8bf106e208240d54217814a2fbc0538be703ca01a45fc80110c72125c25d8bf31d7211bc1a0821717e912ee0348bf9014a2fbc31c80a717ce12ec19f83be8977029c5f380a517de0cfc237c06917f2125c0538be703ca004403d80530eca1fc43b18ded014a2fbc31c8262877f01a45fc80a717ce039c00e80c31e2203045fe849f093630047b38bfa814b02941deceb917e502960d480a5077e029c5f383bd05c60ba45f88bf5067a) (q (ReplayFast.packedGroup 6 0x3c5f784931175086e0528bf3001e2fbc168800b16ea3ae4028807d1c66065e0058b7517e6003c5f780ad17fa39240808bf700b62fe42128154820300c4a6a40ad814a016c5fc805f17e6003c5f782d100162dd475c8051093a040406082e717e201f40568e331c92065a056c10100b62fe402f849d01820bb45fa82e717e2003c5f781ef03ce07840568c0117d22fac6f18def0fb1052e0ef8bea8203301402d8bf917e6003c5f7800b16ea3ae421481550f66390a052c05b17f2017c5f9800f17de0b440058b751d721214052814b020241045fa903517e2086c5fe822b180a108c5fb80311cde1d1c6018e010c6638d210dc21b18022fcc0078bef05a23ae40058b75014a052c0808bf500b62fe402f848d1aea3012115c21b18022fcc0078bef05a23ae40058b75014a052c0808bf500b62fe402f8d7484372fcc0078bef05a23ae40058b75014a052c0808bf500b62fe402f848b093212445fe8c0517f60bb470a414b80b62fe40a58c01091653b20a5c05b17f21494a76800b16ea02c402d8bf917e6003c5f7848717f6052c9ed40a580b62fe402f800b16ea2fcc0078bef002202940af8161066a14dc600848b093212445fe8c0517f638541738bf11bc638043a381979ec61f7a052c05b17f2017c0058b7517e6003c5f78eb9002205a403981670a6e3004245849909222ff46028bfb1c2a39fc78d82e70e8e2fd47988bf080b700440cb80b1014a016c286816100e6059a0cbc00f17de384c5f982d100162dd475c873e828f0cd40088169028e53820cac19702c1016e052805b0436123c0ca8bfa84372fcc0078bef05a23ae40fdce13029d06560ca8bfd1c2a2fcc0078bef05a2002c5ba8eb92806301460182e70c6a2fc471a87a11c021fc43a3840d000e3d82052cbf3001e2fbc00580a4832b2fcc0078bef05a2002c5ba8eb909123b92056c00f06762fba007c0ad05d630145f9819517fa12341718bf100fa0ba45fa82cd00ba3ae40058b75002207ec5f6822129822fe40078c0104c618b420e826f02ce2f9c0f58696801f002c5ba8051002207bc456882900521ffc007421384c630020cac0ad17e60b341758c0505c62fc41748bf504263ae40ca821b0f5e4f8210dc07d1d72002c5ba80510f461f8441481ef03ce0e7c6008be9051e1634009886d17f506561758c0505c62fc40058b751d72125c5fc84230329084e0058b751d72197c3308bfb08da06520fdc02f055a3a4a0cacbf71ec61d3c70493e0815b02b40ca8bf8815b02b45fe805d1d7906560568bfd00ba300c5f98eb900162dd406084a1180a0b6475640ad80ba2fcc75c800b16ea014460180c1090a06541458bf91e9a301410984ad094e09c46008bfb066a0a9403f80ad17ce0d247ac8bf4815b145c3529391000602b20cacc03032a106c5fc41958c5a002c5ba8bf31d723d3460284a70d322fec71387ef1c12509417c8bf1055636820bad4e317d503862e08f2f29a902b63f8875129a901bea668be6801f009c1e283cd17ee1d645fd400b97e6002c5fe842b001d015611581b4801f002c5fe8bf9001e038460180590c6a18c45f78c0505d6393a007cbf900aa2f9c0058bfd01c20164037800f00fa01fc45d8bf117f6126c060939305ce193a037c0e100b2004424284970182301417582e717de2fc403b84311c6a05845fb87a10a1a1fc48a6400f801e2fac0378bf503c20b4c02b80e11d72016477887af1c86301425080c105d64f5c5f7406f80ae038475c800f17d60164a648f1b180a0b5424b80ad0f621ebc3fa882903c607746008be9093e163481a8bfb10d62fc202ac00f0762003c5f581df00162ff40708eb918060164a64805517de4c9431a833f298e44dc43b405580b20384a64800f17d60ba475d80c1180212843db8c048017003c5f5800b17de01545f381df02e605d40378bf882eb3ae40078beb02ea07ec3c3878b1c2238249f090ff05f2390c5f88bf5055630141148d5b2046514c5f44175801e2fac2e394e880df002c5f7800f17d601545f3817303be09cc5f68eb9180601647a68195180a2fd403785c5180201d46ba406f891207ec3c694d680ab003c5f5800b17de00441de807702be539c1a48bf505a643fc20487b917f2202424494d68017300c0078beb00220b440058be7077a01545fc80ad0f722024a6b8871180214dc0b3806f02c102b675c82f680ab0b44244863529ae200c7178e4d1e2d002e1688eb91806003c5f581df00162fe4244940680170e2ca74800b001e2fac0ef82d100aa3ae402c8e83180201d421380ad091a121c6028bfb1aea086c5fa93e5100d02b616880550a89002e0078beb03be0b4402a8eb900fe02b40058bfb079a128c2168bff02ea535c401932d1c9a143477a825c8717003c5f585c518020e2c03f807b29862fea1c5c00f17d6171c5ff81df05a2015475c842d05ee2fe474b87ae801b12240ef81750a260e2c00690f2871705d41c5440b9d7207ea204cbeb1e2212bc00881610a5614dc5ff8c010bc606242458891111e37da1dec00f17d600442e285c71e4230021c5c1df0a261022109cc05095a300402b8f11090a08841148bed17e20b3c6f080bf054a084a145cbf31d7212ac2518c0517f60a2c110822917da35a45f8428b89462fec03f84a9180212ac6028eb9002209c4152828b16ea003c5f587b727c6) (ReplayFast.packedGroup 6 0x3c5f3800b16ea00245fc803b0e8e537c28681990a2e2ffc1df8c00807700140058b75001e2f9c06181488013000c1698bf5059e2fc416a8c0505a22fbc05980af001e2f9c00280c30176002c5ba801116a6191c6ad834306964b640bb850d2256537c3a34003801e2f9c00280c300162dd400180b10012015481e400980162fac13e800f17ce002c5ba817117e600ec001800917f20014061805b17da08847d08c05042e0dca02dc00f17ce002c5ba817117e600140618e7304121d3c7048bf30076000c0048bf9000a030c6ad8e0480ab0154a5e403b80060cd401d8bef00b6122c60084af00122fe4058800f17ce0014061800b16ea0394238879f0a4a410202dc00f17ce00140058b75207a2fac4298bf280ab00245fc800b16ea122c2468c01180a191c131403b80122fe4002800b16ea09b401d8beb207a122c109403b8016018c5ba4009801e2f9c002800b0912125c24a8bfd207a301401d8c008007003c5f3800b16ea05dc0078be7000600240a5402980d2398a004c005000602943a78e09001e2f9c0f28be900122fcc0058b75002200a4a128bf08053080c8274003801201545f7805b17e6003c5f380050186002c5ba80511bba00a40018031005e382c5fb8bed066a029a02dc00500222d4c03e807f00f62fc45fd8be904520dfc82790231cc61a0c2c387a7296d01560058b75001e2f9c0bb8009001e2f9c00280c300162dd40288b5117e602943a3874d0e9e01543c48e0917d60bc40ef80cd10520e5c03d907a80ab38043b4800f17ce00140088203272e3c1c054400997e60014061800b16ea01440078be717ea07ac0048e331c9a20a43a3805517de0d040a8405580aa003c5f38bf503d6002c5ba8051000a030c00488290e8e016c5fb8073005200bc5f680a78442001405c80b700162dd400882710c5a009c99883c517f621d45fc4073801e2f9c5fa81eb00162dd402880050186002470f405b80162dd40188072801301545fa800f17ce001405b800b16ea004403e807f000200245f88bfb00b62fb41118fef17ee01cc3a3876902ee3d2a039c0050186002c5ba8011020239bc81e817480b72fd40058b75001e2f9c0bb800b16ea00240078be703d60014061833d1d0901565fa805b17de01cc02a8bf7002201f45f8822900fe2fec00280b71fde2fb403d8be90012000419a800f17ce07ac061800b16ea3a1482080a70e8e1da42128bf91e02163460040a780162dd40fc800480ab2fcc039807b17d2002419a800f17ce07ac002800b16ea0044053903d17d605c40a68e650ede06dc3ee8054814f0cd40078be700162dd4053876902ee0532053c00b16ea1d1c0804073801e2f9c0f5800b16ea0cd43b58bf280df0884816405b801e09641a8400f801e01bc5fc8537180214ac5ff800b16ea2fcc02d8bef02aa1e1c401807317fa122c2e094d680e7003c0378bf90a6e30042958bff17e6002c5ba800501c62fac0c381e30b86102a037cbf300b62fbc168800f0a1a01bc3a387e71c02384c12e8013081901be0058b75000a030c008806f1c4a057a037c00b16ea2fcc02d8bef001e143400280c3066a01bc60085290ba501be168800b16ea001424a806f03c62fac81e94d502a2001c79e87a080df001406181fa80b72fcc007850d000a030c0058b7500a2004402d815f0df20d241a38bf505a601bc5fc80730e8e44ac829818518022fac24a82a5207a1d7c00094d480e701bc5fc800b16ea2fcc008805b02be0d245fa82d3001e143400280c300a21f9c6018073014e2ffc7358c01092a0a948ab4073802209b40af406f80162dd4008805b02be0d1c007800516a614ac2998bff01a60dc202dc00f000a030c05c80b700162dd40088b5302b601bc5fc852b0a6614ec29b8bff045a30041388fa1083e301401384990052038402d406f82d20014061800b16ea3c7c3f3800f02b614340378c010016001405c80730c5a4eb2039c4950fce103a037c00f0a1a001405c800b00222d4c29885391e8e08b481e827109125372007c0050186002c5ba801102ce05840b48bf3001e2fbc1a4834f068e2fd4169874b2255003e0078bf91c262fcc168800b16ea003c5fc801102ce0584039800501861cfa007c011000a002c007819501ca10a4007c01102c20014005800f00b740f40d3400f801612bc0088161000a081c072400580162dd4008805b17f202b45fe8197000a12a42558c01180a078c0f68beb17ce003c037819517fe1704a5c406f832e016c5fc8005095230040f6821b17cd003e0cb805b17f200142548c0103da2f9c0058b75002205a40c581610a562ffa002c19700b62fe402f800f17de2fcc0058b75000a2f9c0f58bf5206a2fc4037814710e501be02d8bf9001e2fbc0cb800517ce07ac5fa805f206a2fc405287471c024e5a002c06f015a2ff402d8bf917e6003c5f782d100162dd4008816702c20cd40b480a50e8e380412d8261000a18b49ed8ef917f6379c5fb40a580162dd41e88bf280df01bc5fa8197014a016c5fc805f00162dd410d8be703da30046ba80fc843702b45fe80a500b62fe40078bef17e6002c5ba852b0a6e2ffc60085c102aa200ca6b406f832e016c5fc81eb03de01ba0cbc21b17e2029402d8bf900be2fcc0078bef05a2002c5ba8eb900a2065c719807f17f6128c06082e7180a08ac3168f3a8457)))) (q (q (ReplayFast.packedGroup 6 0x296e08292b0945f008c00d8140945b1a6c7af493d8a5a24f24c2c23f0492009a49ec6f91bd63f5a493c4d31ff924964929455021e04345264925925e235c08a88fe83f707ec4a7491d9aaa413248dc6c5062a47ca468ccb71966330463b8853175922b6228911a914f2cdc2ac8b0e91073e7c44148a3885e108c883488fa0ea0ca243ac5291ea63fea439ca6923a62d0205ec0bd14b521c636086bb0d8e3b5a437d187230521b61ca8391145903ee07d816690d71b1436086c7045e398c745864c90af261442b896e90c706d42ca4857930a0e445174855873a36da423ca9914e120d608e812d004d1d0e2cd8742900b038c76d463f872a18fa1b8c6f506e10b6618a82d8859f093c1674495892a2012006c0d5001920a6373923490431134a3d481f81924fb23f2c5992409123e01087e4888b123c22247798af21de2208c059082108ae37a822a900f1664a394803805650023ffc56528451fe637a93b88fef166c7cd43bd839a0ef23fac67f1e551fce269941e88eb037423a47f180b24dea359c6cf0d651fbe6e28df88fdb0c5495a47eb891a41823dfc6cf0f7d1fa636591848fcb005c96546ed8da21bb23f0c5a923ad1f7e1ca8f968fbb005c77047d98b3a4c623dec6d9263906462d181908f73167496b47b7862649c23dac6750cf612ac42347b181b6383a3d4c4d327011e960258dba8f4704e409e804d1fe10d3e1a783ce8f4304cc09091328f3f168c34284c111451cd62f786570a9a1cd23c6c3dd0aae50e23c5c5a9025215e47e945f98b5e40221f2c5ef0bf20f923c4c5af0f0f0e7471f477d8dbe195c6d947358e6a43da3bdc4411df210fa3bcc12d07f6141a3bbd0c327fd1dd62ff90e71d4e192a3b8c6cd1c7d1db636788008ed717b430c4765a7ce3c74282476387d2140a3aed2ed0e091d6e12594148eb31b3c9ba474b883a1bd4269853c8e873fc42368f9a8e7f1a2439047398daa43e239ad1c10c311c3e03b841d0dea4de4352d2c30942479234bc3970f1d1a4610685ea8cdf1a1c900466d8a7219a66a683828cbb045427846418d8e0c4418981b526ad18fe08a81be8c7b08e4809463b86ba2aaa062cb450d1e2d1a028c07900a2031488246378dea150a31ad3bf025704ac6e0463383c607848244629a69e115c06042bd872e020c6af82bc8bc7167c0d892e08ba7181c30582a8808b1144a1d84e30276013402290ac8b8f19ec33a82e70d45170e2d385028b8302ec05c863f0d45161e2a180f114cd16162d78da48ae70bfc1c683288a8b4224808453b84ea14e617482708a6715cc3874531807a067a0dec1bd0b9514ae1d383111f81145609386aa8a23049c0d340b58cfe02d2287c9cf243e280a25dc239105a1ef493b861a8933029436193cc89271a3c410405f80c6193202ed47105da167c0eb805d03620eb202ec4ad00ba124c2de405d80ba35d47898f4f216e0d0c20e915480bb167c0eb805f00ba0bb425684930b7a06c41d686f91e19124e39883b889231224032448b845218446d480190271121ea5a90a702ba411a242c397072227a2238c05f258d11be36791e888c30064010813a888f04c408f9132883f234420f810f022a23ea20fc92b021a291a208c0df2069103e0eb804503a91036025804703b1102e07b91ca881309a41d5918887a3105437c84d30dae0fec213852d28fa371c1168026877f050c73d43bd81b60e2e022809c86e71b6490b86c886e315b475543318d02440217bc02505420a9c173912885e718c428c42e39f46189a16ec56d23490b661d3920f01f20d5216bd37124c63e8c85192dc859f52446e942a58c4e1b14198428f880240da145c5ff236d09be9ec8f3684c704c4198425d883a096e136864e8457182445342298046006c09c421b8436043c08889748437267c0868a4a83f3448c0fc855b0aba2bb210bc05d05d64842109c93d28ad082625280c08023004460d8c0f055a30520fdc9b9021a29d2029c05300ae30ca0fcd123162e448c2ac8af683331c5c1d94197832e30d40c08b98832f05bc0bb8b88832b06544a0892f0a9624e20cac19510aa249a0cac5571249062e48d891d0aae248a0c3cd850b7901be02e806e82eb2e6c5d9415589aa1b747f485090a920f64a3c415189a650b20a5c397241505261cb9160828f0fcc9fd41018d0e18a207ec6bd0d7e3eba070c68d2719034e33f829f21463caa066c28906060e741c78374816715348f340b18b5214142179410815b0e3c51740a994ca067a053c683053219ea052c4511e5901fe3408689003d01f638c871708f2120406e809a80e71a248c540638d8a1af41a9405b8d0e092c884405585da030201dc059086646aa008c0111a120ad4678401185720ac4676400f80924cc2005c947129e481c4a140098d3a1a8c253867a800b1a047af4003801e2f9c00887f300220cd402a8bef001e2f9c0058b7500762fac0b88003016600140618bf301ca0b541678009180a2fc45fc8d4d05e618b43228bfb1eb64394956401180aa2fbc0078be700162dd401d8beb02e2000c00280c300222fcc16782d317e22fd41148e7f00b61d1c74f8be880b7413c811859f296d015601d800300220b7416b8bf517e201545f490dd209d01560078be7000a002c5ba803b17d605c40618f708077000c5f982d317ea0b3c5f882d5180a0b445f780b3015e) (ReplayFast.packedGroup 6 0x510414b868300b6181c05b81811d8a3fbc1654181884a01d405b86d707f63fa4998900d0c9209f2028c60700b60f1c05d845d017202dc03a805108e60234024945d080a13cc67b84fb0ac24b242de8197075a06020cbc0b7224a47c44c24181878e117402d805100921014046807528ba13cc27d80bb0ac233dc2de8591016e11cca3b8b810302170413e418180ea510415f827e80cf00b49e3405180ea181c02d862d078e02ec34180c3017202dc15582cd1d2a0b2c14b867121ca09244c2825b23ca1afc20280e7075a166c29a842f09fe15e467b81650b7a33d4028849500ce05dc0c081eb02de000c5c18b8d00f21faa0c0c17702de2e12033c067186206045ca406799ea07bc033874f1c92382417c8f73032e1774603406780ce200c016800283df2f3c5ce8b9316ee07bc03c939e892b12547248e111cfe15f45d08b9d0e462e522becf4b179a44745e4449599ea1ecc17c8f73032e15f424a87471cfe2de45df85dd80f231fa2becc930e46322a24ac7690fce3d2c68a84951a35065e60e8bc71a4634bc64b802b1ed901460cb80510afa1ecc17882d51ed515f67248e111cfe2e647a58bca80a3345c6948f73182e2f0c68f82e1092e014229ac0bb016e10fc76184c50b7a44d220fc0b704922614202900d1fd10b3614c8e948573091c19942b18d8646d48ef858e8423153459341e986fa2e020cdcec90772081c02a417b8c1a183c41a40599b3e4bac7dc403f80b200fca1f40ed871a255201ac71f0cf1002e06f800b006a01dc107405389b6150201ac1a9033616b489a81e9001603b406f80590b324cf40dd85930b22104422886bf0d861b1c27180c100aa19dc16682e9271a1c5c341832f041605841d5817b0bba15f421985491eae10b432a82112966000c029803517f2286201acc6518c231ac01a875284233d5c10890bd124a107c32b8011046a3582108cf5700060ac45fc866a82f73d5c2f08dad0856195415c82110a6a000c0bd866b0563316c1588c548cd7362c04189b882f72fe40bd4535a17a249420f865702f7148429a817b06ba23ca108c66b124a2fe4108816f194919ae0018c510562315a15cd4b3152a28645fc8c66855b183422c867c833701dc0cd4211994a343c76f8d028337002c06f80590352083c0dd92211c06066a0ddc45717dd066e0d480df0016083c99e81650b3203b41cd865f075a02fc17282ed05d212649c68f5703361c6c341866b0cfa11640dd86bf0d8e13542c4832f055a010412b82110e5a193496c82b90006314c7858c58857342f4492841f0cae350c68242ad8ee252cc1568c131a0e0ae467542ad91ae30641568c0c91af0ac415a8cee8ee3000c6238c531ce231620ddc1a9267a166406f81f10b223b3c2eb850500e206ea383c21b11aa045447e41bb9eae35c40dd45358a42156c2a6835d11e906ee2028277086e08d42108be90c9a0cbc36d87710e0e14d415d8dc510fe20b40dd88d70e0613a430f41bb83764fda335c6c30cd616520cdc2ed05ca23b2076c0df073601640cd803f041e166499e80ed0b2a16446ba84570b5a0824767922105d20eac46f841111db3e443d348df81be066c6b8818f041e07c438d86830cfe1a049a4866b11be40e421382770c9e363c80a48df807e041409d900d0db614d629a88ed0ee31dc446f88c906be25ea46fc6cb12060d7c46f83971c7d240e53c83911c7d23b638388d71b8a38f443f8391072e2034a5089dc91af371443f880d0f2e264c8f389a88f2f25fc1af88ce8e0f1b3c383898f12c60e3c71f47078d9e1e5a29aca950a421c1c38187710d9e14d42a789ab0f2f121471f477193422c0c24287708e0f235c0bd88c90e0e24ba0bdc35f02f626843cb8ad491af14d41af854f02f626ac56e87978106302229ac535119624e4383c3971c7914d62a684cb11ae248c4a283dd1b6114862908535121a153448145358a9e156c54e452192022a242aa8a9081db1354271813a8017037c02c81a90b3e2fc424c8bf517e61164060805505d2002c89a85911d7e1b0c36386770d061e5c970802703364f7477d8232801706a45f8805901be167c5f9800b0d6e19ac3d3400b8352016406f8bf117e616242d6859f17ea01549c680c105d20b3422c8499073619dc38b871b0d061e5c970803d0336081426383ab1dd216f4286870704ee2a9411a8efb04ae008410882270a42436429a83d901da23b400582bb0c3e20ac23ecd550fdd03b60058bf701da11f461382b11a5511f623e8c1b192a509c065817b20ad11f606b82b108f903b667d8d131a16322419f80ec88fb30ac6118c09182230847ba81e502f611f25fbcd0d184a0ac4693400b97ee002c5fcc2bb14be195c31d400b8fde22044308ab300160d6c53a4bf78e0627665598a7314e923b64ec89c906b623b2427c2b1109d2fce2cf8bf297eb115c5f9c5930b2a35d4361867c97e3167c06f80590822115c2c985951aea1b0c36384d509c6138419886750d061e5c9708027033637a49ee4bef8b3216dc2c94bed87ce1f62222c4451d624e425f5c3dd23f642325f4c6c10d8a193223cc47f1d1211e23a1c7430fee15e422d822922dd2f9e14b860f26a52ece26c8138975b099413d4b9b8af2051a5bac60f04652d4e2bc8ff296a31b346bc4af78ada4f22576c08105852a6629680270c1e4162532c3f50169)) (q (ReplayFast.packedGroup 6 0x19d433d82e727dd0dc617288708683409429841538ef24efc1f4815285bf0c3480042db8d0a0ffc2d39116857f0fe42bb8dad0e2e1c647fa425b8d7a1afc2bb8fae84b3043ca5041f98dae403427c87a483df0c547e041eda5ea27ec2a689f0803b008c00e8dc11df63cda014c029058507ae2468dde83cf26fc1c689da83cb0e9c73141e38df2150c88386c702f1077636686cf1605065e2b881958b42142a0c0cd510a1105f61ee846a82f34bdc9b1417183f2065202bc057092e38c20b6c8350a0d05ae1c891da82a735449da414f8d9202de27180b681eb0dc426e91b8816f138401340af891a12e2028c0f7228d012605384a71f1d00365318573158d000622e8683016e0f641e3805100020b3405780491d2a0b2c14b8673046a092c1248247001a1b5c2b08fcd26721f8420f88350de203d207cc391071a25da07ac86f13b20aec5fc8d7a80930004034845d078e000405780490d06092400686d71f0102be341859b0596092400640ab9aa62cdc592854b161d019e59585af1631012605d805100020b341e3845d0d0602dc74a82cb050219cc1258249048e261420284e30dae16f4a0991351d7e3fa40d480ff0a9215e42bb86c90db621bc07a8067009236ca033cad106f229d2024c013006f0d84534401386c2297a006cfdb0809000600080bb0172014435140018092036405b80bb08ba0f1c032800f01560034000913504fe092c67b92c480030144006842508ba02dc032800f015602ec07380d901723de42c680f90366004c06c8cf509fe152406e808d016e02ec05c8f7901860aac7ed85610af215c42bb8037000202bc03380f502d630bc5c58b89170e1fac31888ba81eb24dc48b8943129e23544a383910cae226a033cbd7171a2f940b58066815f019406c80c3017205c473f87470ed2053419a91a6800300046708bb9188a33a40b680678a2e24da000ccf5015e000461e938f00cd02be5d88bb7176a18c481340018002337c6718c3f0a2e019e0b684b680030b543f58001278d00de01b8c8318f60b5407a4037806e30ec6558ba102fa4cbc49f403780ce00dc16a8c2f057e3252033cb9d173e2e5c0578b98806f00dc6478067186900de2468037186630e461b80af8c6217145974037805a05f44498e7c802702bc27f82ab006e004c12585790aee03d40f18c37173a32a40be82be81eb2e4463d8067185900de05781df03da335c62180671769004e057801303c6324c61b80671739004e63c8b9118f630b401b93c6801b117405b8065001e02ac2cd84e300923b0c05b8065001e11740558fe901e2054c0738051078e003400980dd01b2092c8654013816e019400780ab1fd203d47de84e308e63bac06c80b90ce61b241d6834b04e9003606e80d9016e02ec05c8f7901860aac0c08013001902ae7ed8ec480cb1a0c30782970ced003606c8cf501ba02dc05d80b91ef2030c0328197029e07740bc807b0156332c667800d1965077669f8bd71a823644670417982f207740f58d4683bb12240f58ce71a763b5477887ae82f32f3c0f3414f9a5a34a45e38cd91a46144c248406581b233d406e80b7017602e47bc80c3029e01ec0f28179092e019468b8c8f1786349417085130ebd019624b81dd19162efc66880651a31077624b82e118fe39240ee8bc503de33520eec1dd18f62e4c0f7cc911cfd0776289800d0ebe2eba0bcccf503ba347c5e08d151a4205e474c8c7e83cb01ec06c8cf501ba02dc05d80b91ef2030c16a87eb03ca125c0ee8d3117a6337c6808ed51c1207bc0bc8d3c83df030c05c8e751c3a33cc19a869e83cb01ec940414f99ea053c0f282d50fd631cc5d48cc9198e144c0bc849721e5079665e8cad197631bc5d28cbf091a01962898064829f02ac0a78cbd195a32ec637800d197d053e00080ab029e4f1c5d5414f829e07946398ba903d7144c0bc84b683cb000405593c7171e00345d1414f800202ac0f540138556053c0f282df0026000445d8639197607ae9e38ba683cb096466188d1068231da0a7c07b0026065c0a78d2d1a52509c68e88691a45053e168814f03ce079469b8cdb001a34ea0f3cbdf177200345f141e58682214c329817919cd053e5eb8d3322263382009ccf5055607940098639029e1fac0f3414f978234546698c910ca5004e16f814f091a1fac43b88791efa0d040098d1510a22efa0a7c14f03cf34f46988bd302f2194a0a7c2df092e053c43b8513068234d20f2c2df19ea0aac0ee8639092e4f5a0eecc9d0fd632320a9c0dd01b202dc05d80b91ef2014434180c31df23f6c26d815304f906060c081e503be07ac6574181830207740f38c7c830331c46364153878e117402484051fd2166c2868473030208b40078ec3106a09c4073815d201a0cd46de867302ea054c0f781e503be0afc65841ef857e31d40ee8c8082a705d40f7815304b60afc6408b9f1b22329215fc94328de253a12dcca11c82327a0a9c1530ede36043e6874d1cfe096c5ed8df317b9096e0a9876f1c12224c24691671c8a0b6c5dd41ef82ea065c0a9876f1b0238243a68e7f177a4f845e341979946320c6538d911741060635e86f91a9a19da028c3c708ba02dc02d860700a201d4212841d030211cc02484051fd2065ca208297057e003c13c86492019065e02d86430f36107c13c41818d06060433882c68303) (q (ReplayFast.packedGroup 6 0x17b459e868f05090bce2b780010fba370409a8b01020a2ce436f8dc3128615741848b1920221aa4265880b1102205c03382f310511f7600087dd0add0e960d783a48fbb1bdc6e183091b82007479b826d10ee0d5c3fc81608adf29a45288b390fba00042b785570aa22c046bb8b188adf01dc00081ff177a18bc580856f15ee2c622b7c1ff0ade1bbc564462f80ee04a42bc944c8adf0bfc36f86cb099615bc0a2819f020a40444058d55270618bc881456f8ade146c3178eb294a329a4a5387dd86c2250a34ac26d0ff21bdc35a80e7083a097436286070c16018ca0b8e8d09423f646be807104f62e2421d463592660d84528405f8d1a017a2d9c6d724ba3bca1b4c1210301000659587031362000434a8a690b662ce44d88fa7141a0e5c6bf82351fba22dc45c831106d21b2c19a920f203e03cc140863502922ef40338ae31e4639a234ac703116e22e41888369066a0d841ca8943074e3f049068067167218d63658e3d2122216442481f303ee209c43f910327a61a547ae45b39afe09347d386d906221bdc13683570fba19ac5c883cf269916c69b28b908a8b0c246e0919b17710e7e37b864d0a8a4d32000c9b1159200041cf454588361a821cfc39f0dee09b46d3949500ee01c44a1852d06c20d5c5348fa71e6e1f745dc439f87222cf43658b390bee1a3c1428fa7073e29a2142c28516790e7e59e86cb06c2250c5de949924990a168378a0c85071fb48ad40e784da4b92000c9b1000229a46e081051e6e08d413783090db22cac56488b711721bfc38186fd0d960cd47d38241171e28341cf8179081618343a9863501ce1f740798123128624f49aa8b0103ea0e6c52a85ad0b6216cca4193cd0886115c6c580c1029605241ed83df01860a0c142439f93622b241c886cb00ce2c641cf928312850e7e53488b7117205a40a9836316021f243549007104a22041cf85cb0b9220a40fb8c7e80032cac56486ff0e061b2c1b082ff128601dc5de80010bda1b145dd8b010a8a2c642b693c91f8207c41cd8a5497771b0c2bc817b0ef2068c0ab87528a8b132c08a8544800301dca4a807704fa2ef403b8ac905fe0e441348265177609fc11a824900021be42b6815b2562372420594670181000634180770dfa2c645df867527b6223c58085791066374421f843d1b16126c00084c6911f132c08a888f09d92efe03b868d0d46440c25584a110fe490421d880d0af20f642538b0097772b241c88a0d112a2eea5dec5ad1f66019a5ddc6cb177619dc38b90911cc238f25ddc6cb0d1a524c8814bb991be3cda5c7c6d90dee181c6d3900d11bd111e7ee830b065a09041268fa90db2102c5db8b8f088e181c091811b17552ede2059260976b1c7c2814bb189ba2e3a5d7c20d07712eae185832d049a365c7ee8ba981e604ea5d3c4af215d2e966ec820e8abf157c4934ba3872e4dda5d0c5b500a52e7e22c8674973b02642d581d6973309ac1d646998d321a6c0604b978d32435c2518f5e8a6b0f6429a4b95847215ca576c89905850dd6123832d07660ae41dc82fb073604140f88375038a0a04576417782ee05bc5c54b9397c205dc652477188de1dc430e41f99a8a07e20c0cd450301078e6a281e2829f35140a740b79a8a02da0bccd4502f105b66a2816c81eb351407a419b9a8a066a0bdcd4502f52a666a28a988f4b35143d249859a8a261241acd45106924f66a2893c8f6b35143da491b9a8a246a3d0cd450f4119066a286408c53351431448059a8a201231acd450c690f466a283d081a7351406942e39a8a0b8a104cd450411102e6a2840a972335148994b8f9a8a4c5a223cd45088d121e6a2848686e735141b9400f9a8a003a5c4cd4520592e1e6a28fee80ab351402a4b859a8a3f5a5c1cd45207d2de66a2947696ef35149644b279a8a51d2581cd451f452a966a2919e953b35149ad4a919a8a50124f8cd452819276e6a292ce93b335149df42d79a8a0b5a4e2cd45268925fe6a2935c83fb35140fe497b9a8a4d3a4b1cd45266125566a29338928b3514910490d9a8a46aa481cd45242d14b66a2852c91db351474d48df9a8a3f2a46bcd45256523466a290a29137351481a48999a8a3de243ccd451ed121de6a28efa90e335146ba40c19a8a0302434cd451ab1009e6a28026906735146a846a98996153497946a78dc2132c18184fb113518661ee878d0d4e1aa4419861890a749248bf484b8bee4222401c55b0eb10b26344809905911fae18186e310951f863df83288f9b0a6493280a68f5f02941bf93cc8f3712b476540a58d02114405286790c0e3c4a3b7cfb928561b0c3b74771846a04147ef476f8b3a11440528f430b251da66a280b72746009a3afc6c90ea7351476c474d8aca3fa2391c11b0cd7351444c46559a8a09047e5860d029d038614080e08ca71a0c390464387da170a31ccd4502624a22318c0f102c117765cf8185190117160b981b88b8305dc0b98bb68afb132c3b6454b8d02168c7df4535a4d6187a298c6e9073a295228bc54f21ed144e2cd8fe08a0f026434482ca89ff132c27dd2511cbd13e6185931089e704d49949410897316847c944b786621b0c7dc44a78a9a43da24bc4d51fc912561018f3289230a7c1c4446ba4da27141cb8970883f25841ca89c685bf0e3c1c8896282a715e409792cd20021b1c16f815286f3) (ReplayFast.packedGroup 6 0x108c3ba4bb58c4e18ac3618bb4854b189c15286030c0a04da5e1c8ed178610ea5e2c687221650c45e286bd05b12f3e05c80bf098d10962128774979b36bc2634bcb906a4daa5e4c59b25492f1e36a860124291ed63bd843f01761ed25e2c8d11606188a5a1c3f90af22d0a55cc56d28cd268e55b85511571265e4d1899697874f6c23d4bc1a4120b1a5a1d3590c461b0c302816c95ef041423747b98f7216f2577d35907fe0b6c3118605106905462b28150923f51f401348819102512457748cf919e247c04188e49463428401e8440924f249c57885551255249e2ad854d126923d61ee846e91770e5408a876c902b36a490a46df8af23fa436f8ff08ff3132c2d7930d200e2954082814521f51f761f4890c8f6b4f6c3da401d8b5e01dc8f088491c5a07c440c84af034a007492047a18b321c8233cd3df06a1129689a84a50d2108c611886788d2f15e40d046959b9e0302348c4d50b36218c07985948c7f1b5c26a86c88b6715e4326864f0d86182c304842302d9151636b883316ed14662039142829b16bc36587d510b238fc8488d55102e204c0f088292942132c87b80e90a32146c0a68d8329590d1e36383470a8d1396184816101e20cba09bc137146110062d384d7106620d4200850a8933023c0604259a83a141202fc05f11e61554520405f8a9a156c47a401d880e051428f401389aa16ca000c0010cae017c12c801d0ace1f744a38499160e41f449383e90ff2004a24cc6570e76251c37c84e506c2297c1848b8f1cd1007612c805f0002195c3658b2f0ade251c00e855d160e134c2b08499136607d41b08a5f1f4e3cdc1378a1104820e5c96d848689334ecc009401d8002195c12c805f0dfa15bc4a38b2f0df21b2c2728557003a26cc0fa8361021e297c1848fa71b822844734839700460b64079909108de15142d683dd112a3f64a418d8b0932106482a401d84b2000432b8b2f0aae017c37e856f128e1be41b08a5f28d60c247d38f3704de370400e866b1422041412082350b3e19545c490d1168621149258e7b228a2b2c2d681cb1b160e3c7c184af08f515be0ad856d00ee10246e493c9018210648ac887924810b061f4802684b31a5402fc0010cae1b2c02f82c1163a17a44a385550ade297c7d38f3704de370450882410c7e26cc1cb8803160e20cc12c87f88c7f37040828fa714221cc410293b3250a2c1c56584cb071e20022b7c65703550d3e434869101810b0637b826d069e0b041808a5685830d3ca5386f704da369c2a288fd0aaa0b040db805f0d9615bc92386f704da369c2a281b710de292c10d9226869f0d3ca5383af86c224da1a7c3610e06529c0009247122e0bfc1608395063a06dc37b805f0dba1b2c27f856f12590b0613686f700be0b0439d89750603369c2a242c1a94e017c39d80c786c2235202fc0010cae1b2c02f8b2f163a15440638947058207d41b08a5f1f4e28441cb91e08583000432b805f018e251c5978b1d0aa21b844d985af0582297c6e093b3020a2c1c265901110161e846dc42c18002195c02f80c703570d844a340c78002195c02f8b2f163a1b2c16089b3018e297c18481531f4e2c1c50886a90d2d031e0008657058226cc0b485510dc21b2c1ca80c728a22c1c0d581f123c106ae2bc8077034e0694096811d04fa09a413281ab004e0fa41a7843c818f0e5445d8335099604541d790111596202c40a880d241e355440b8783104606a40e1863f018e07cc2d7913b105213ec28d82e127a60c0470542c18aa21b8432b86cb1b86297c3178b0709960ebc9498aca80bf529c37b826d1b4e2f046d3826d294e1bdc57b82c11b4e09b4a5381b70dee1b2c37092470a8a21bc5e1836100be28d25e1c1b70dee09b42a2924710de245c02fc5af0dee4da471f887f0736017c4144bc18a8a2ef257bc9370a8a0d8452b47a182e642521d7c38d05fe13ea160c6f7000209b46d394a70a8a0b0446a836112e90b0637b826d1b4e15149238037177a2bdc36b85a9177e50f41ab83530d861e849ef81d5282207641d783f3245e0b049fe4bbf8b521b1c29683fb1f492ef65308bbb86c224fa57bc6dd0dee2bdc5258a57099616bc5dd86c500c60d5c1cd8145274d2eee36e86f7269a1934203868d0a32396c8814af78d960d8448b8937125a0e3417f84fe806f00dc58a8555127d00de2ae8551126d000600080370fba2bda5c7c15d17412bde4a1856706c229a479b826f1b82090420585b5090d294620c92408ff3048c5dc47dd8ace01dc10593c885e716d4912403796321f741798037000109661f49038806f250c4d8825916021fe401b42598d960964409836114d23e9c506839710b11f763ee85e900010f3e1e7843c9463048c013480389961d623fccdc10ae2048c7f883e9177117a6105857f0ff221a47d592410bd23cd42098ef88ff30eaca5447dd8dee1f741368da7294e151431a47dd85e60004a5386f704da369c2a292470ade42f43ee87f911f2291451884cb0722200a3fcc8810ff124a61b08928910315542a689288ff30e541b0857d12511f764b88361119d1b7e1f488348adf166436b85711fe63fa43d180f3201a181c9d744f9862a4d82179c73b00010a1601b894280032cac00086cb0ade1f7459c8dc1003a3cdc09882f3050a2b241d384f8850b3e9c506838f0df20c2436c90b70caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25741c889e293130e5c1c78988982f48c45234c1583d2050c19744f3826a13cc1978c1387f60fa44814c0f981e0e3c1c689ba981f272c1c98a1a98071bd420e856109a6161c7e64131826209341208c02981b099c8704c058c9e477c602451180ee1442604c40b0b0d301e363830f14cd04c619683330262240a600c6f5083a4c4c1159497180105f61ee80770b9e11bc0be81f1020a020435581d2980b163c35f91c69807240c600c639065d133e05c820e80af133c02b458b8dea10749898d95266618dc2c5853e97ff0f748574b9984ee35fc5cc49bd872e0e444de42c180ee1bd4269841d28fa1de416e931305812ff62bc8ff097f7426415d4bf98d962fde08a83950f1e22ec6d59236946345245184bc197820b125f9c0db058d2fc60d481c297df1a447f44be993ae2a1c857898297cb00045db4bdf86ba28d25eecbb7178b0d749834bb7944a0d061b0890a83b716a46bb812903fe076c1a081d4974f1b2c3ea87cf06ba29c44e380cd14692bde0008662943b04dc1974a05a70e21fa48ec9d7071e2a0248dc9d7072e260a447caf706652046383813d0005145e4eb898310222a1a20fc41f0a2e0e5c4ba48118106045400147b59cbe11bc2658115143918ae1ca888e8c07166443145e9872e0e4c4b342f38db20c2c6bf8fdd0482093408d8b91176d0876806813a8357024423f414d804e2c0c97b40eb87f20bca000c00101d60fe415287f5074a06ac1fc87f514e2460410e814d14d90a9612782a485372ed414d8502835700040d587f507f203aa28bc31d0726107a0d5c36103550dbe1ca884885e715c481c8bb50537135c26c8bca8357000407582f303560fe48c0820111d60e4c4a3894b029b1b2c0a6420187f201dc2bc8eef0c06135c6cc414d89aa2fca095c3f9179103ae000820101d6454c1278a4b0256156c00080eb0fea0f648a98251049e19fc9318601286605a410081ab138e295c26583eb1cbe2f7c1c7814c81d708040008bef00024e9400081ab040204ac1d286dd14e229b452b868f0bee03ac10e918107b2145c40888430cca0a04337421d938e0e5c1c78975140a28d2075c4cb0ab6486c2658a6d14e21a3c2ad86d5066a1b2c8c080eb0d0a520440186bd12ea2f742d58f808257000409587f507b2454c128824f0cfe498c3009433040206ac52589c714ae153426583eb1cbe0e5c1c78975029b28d41d389c4825708040008bef0002080409593a511f904ae000820105e62fa40d5812b274a29c452b91a10a9a0534343943323020b5c1ec815721ee4d54405839b123905364e38397071e25d451a85e9003d04ae0958001040206ac1ec93a514ae1534968412b800208040d5812b14ae15341008a710356295c26582f3234200045f486dd066a1b2c0758bfb029a2982075ca710bee22844528a3d0eda359c8368e5f20c600e41b7821d01d60f6c14d412b849e04ac7e3811b05c50f161259098874b4a6c37b826d21ce12ac746943484030d84000862b0fea0f6430094330cfe06ac36583c512360e9449689f705ae0fd403b815715a62f142bf81a504021ed45d3899e978b2bd43658d5315fa16bc94c91e092370c740008393071a107c4f3901f241e034e0d680d2874b1c0c31581ab00021fd41ec867f24c61b7448d82d7074a19fc5fb43a5926e055c2378105022a0e944d443c580021fd48a982510cfe498c30086d50dee09b487383c50a5a053a315c36103560bcc5f88393072a18ac00086d50bd223ac5f288d48c572fc4000831d178e1a1c125862b071a0ff484c8bc5122d2fd61cd87f897e30bcc0d58bf117ea17a44964bf597ea15342f4893697eb2fe436e85e9126e2fd44a54bfba82a1e7c1fa84c108864f6ca40843b00ee09cc4a58063073649625fcc5e9128d2fde265854d063e397c2f691b097e30bcc0d586cb17e22bf458591a325462bd25f8c1ab1aa61b7419a8bf1126e053449f4bf5899617dc18fc6cb063d2fc60d58d5305e62fc436e8001066a1b2c84c825104862fd405b8bf297eb2c840a68b3297e71f5441e8d550d1e493490c904d0b5a110c1cd8ec90b1d026e21d93db25b252c423d80bb01352fc60d58d530dba0cd458e814d165d0bce00086f704da4a6c87384ab1d1a000437b826d286906ae00081ab0792159c5c782f297df4e945254be9a74a29b25f2c6870b492f6e3438f80971f1be43428b8f05ad0bce7a491df05e506ae00083c917a61be45ed824f049606ac5eec9c717ca29c453685f70d1e271c365906320da0e6c144907f146906ae0008bdb0496093c1e4856f17a61be45ee81ab06c217dc4a54bdb80024e940008be917b6180c36180010d0e0b5c0ae862b07fa0f2437c86d5127a2f1476b866e97d300041e48bdb0bda15bc5e986f90d962f7453889c714da46845f18be5871e0e5c51a801f12e92f8e36285ed0faa41b46aa883d0512408451a4bdf94961c1c4ba839708dd2f763658bc703560d844a588eb0d1e418c836839b051241fc48b4bdb80021b5431383fd07d625525ebd30f15fa15744964bc787260e3420f801f13cd0f2637c86d50c0219fc8a987f5178e50cc9318bcb170e2e241e4831106f12f4e2ff80e69797094412180268eeb19fc85545e790662f2a2f2c3ab06a1109697485e5085e442438f871725d2454c2f584250bcd1796884871f0e2e4ba48a985eb0bca) (ReplayFast.packedGroup 6 0x87c00a8571046e16847f3428b981a20ca143c25105150646398820b032108461088af50ab624da10fc001046e1c0c31d4219937a25441c789668383136c5fc409b920a155c2ae8900803b00745498a8a803b155c2a88a88802b08dc00e801507f2026c00083af1449026e00e829b002b007436a823700021a7c512801507ea46cc34294152902094436286bd0eb6026c98340158d3e298400e8001002a107c02d8a4e802b29c451e8001144a292c2ab8975046e1b2c424878f0faa21643898819101e1e041af88fd00ee0054536821914ae15b460c9241088207c43d891df07b252948d484eb0b5a271c2648597010606a40e042198d961e3c40784cb094e1bac1ec83390a3210ea00ac001144a1b8c53888a1114a184c365862d00b64eec32c89c714ae20ec26584a720220f641ef83db02124ba400a823504320c1414385fd043d1a7e000869f1021293e12591a90cde28be7ab90429023000440889b386ba22ee5518557151d204611b80010c770d7431d881106c20f647d6890a90232a3c4c1865d822a11ba31dca8f13062a6c08a857c875f0d7c6a78fab11f9007631d83af003a107c0008a250cba4c1a00ec0010c7628943718a6128d20ebc11b86cb06be353c47e93bb14ae310c00e47259656195c59746b38af23eaa31dc63b072a1c9232ec6df047e426231dc35d15ee0ebc3658001155e1e3c417823706c2242c2bc8fab0a3b0f646299044875f0ebc203c63b28d10ebe0008663046e19745258a61144a155c1d784070a3a1acc52b451d883e1a2443786e31496155c5f6930700ee42641248bf516f1101e0008a250dc61b2c424878f1032203c1af88fd277601dc52b84ff0996129c19c83d90a3a101c21d43af8cba00045128237075e1ace9dd9306875f00043318a4b147a0f745308557144a1b8c53885f114ae0ebc26580770d660cdc3fc465d8002198c38180010cba1a7e1ca91768cbb0004365878f06ba203c54789830d3e185c32e47439366195c4d8429b80020fe41ae8bb70af22d0c38f829a8c77000431d865723a51c9600091768b6700045538657155508de39282370d0a00042d98aef17b916ce392823707ea5204a0a84c1236616cc00082350d96107c3a189c714e229b48d08be28e8745dc1ae869f8d962a8c547855717ed08de392823707f213542cd87432072527478445178afe41a2266c557098b15345274237800216cc11b84bf098a107c8a486cb0faa21643e784cd06ba271c5388a3d149625d40668083146a2044398820b128a0ed2266c8132292289454789830a2e045451794a123d63d2454d4237883e452425786cb179e3a4411b835d138e29c451e8a4b12ea298485780830aae0f644088e2d0b5e295c16e856d083a46846144237883e1b2c42c878113ae2fa451288a915462a3c4c18a8711561a7c1ed83df06c2155c08a94a30106242c5fb880103ee15b403b8237099a40bc5bd47258e4a22ec2d9841f095e130479180010d961a7c1ae8a6114ae310c99f469f8d962a8c54d869f267d1c9645d86dd0b66107c25786cb0faa21646aa87fd17fe271c5388a3d14d225d485780830c2e1c925ffc5b30d9622ec00086dd06ba107c42c87fd0faa355425789d7154e260c5438aaf0472020c392c14908ce198439285ad0e8522ee2d984af17fe13043818c3f11752ffe3658bff06ba271c51e8a6918c6292a5ffc001154e000436589d7185e260c5ff8a8698c72ffc4ba45b38b6630c600089a5a02e2f723dac999294226921d7c001257e1ed410883ae8b6730c42d94c59872a260a618d18108ea46a234fcaa30aa22a6a2d9c69f0b66000462c8a6914be1bd420e93131861316634f85b31e462f3c2b080011d22474c32b863b188e166c60145b38d3e00043318c5918c6297c51285b3260d318e32b80010c760d742d98bb698b31a7c78487428d3f1c0c62c869f187f00043318c6314be289437a8c3f260d318e32b800106ba2aac5db8c618dea30fa62cc4af117700043318c350d9622ec5388a6114ae289452585f1099617e42d785c9066e43aa45dc00106ba30bc4c188bb1535311e20e822b23ca441c0ac898521312fe620e86f518b122ee26588ba8d3f2f3c0008bf91aa62f5c03b827f04fa092411f869f01ea0564748822b13092fe62578c470002198c5e78e9117f2297c512841d04560d7c47e909905ba3b144c24c59a90648742a3856d26652fe6000835d185e260c5db8bf918a708d484c47b580021ed43314c47800230d43318c4714e2298451e8a57144a292c2f884cb0bf20f7419b86b2988f00043dac35d185e260c54383dd072a1ed2622c98306ba25d2621ca610aa2295a61fc41d05ba4c4c1f383f7004e056407a4c3d9602153458c4c3b9f0a298261bc001185e155c5514c358dc21b8c54d4c33834e03c40d24c318b361b7c60145b3897a15e45cd8dd1023a135c4c286bf106a099c8708ea10b65303614a8c0c8e87166c3fb849b0e8530be0008a8e985b15847ea4c2b87e6120a285c3fb0096142a612c8330ec604e401383e903011d8e2bc85050af21d8c41a4c23883a2a42610c5570aa22bca549c54d152510ae2159272983b10fc22084170809306e9d6827c983315b422081a5034e0ff40ac8140920b24142ad8a8a81373eac03b856d01352a7e2b68a9e93c7477c236843c93134f6c8b5495d9312)) (q (ReplayFast.packedGroup 6 0x5f6000810902162a9c2d98aaf0cb2015c0be900328fe04c436086c50682105ca43864a82fb042408580570b6619640e1410b8cb200040848aaf00ae0a9400a878b117600043c58a8f054a289430988a911561b2c42c871310261f0c37f81ff02fa13ac276831f0072042c1e085fd0bee0c120bec78b151e0a9451280770d62132c54d856d0d5630cc082812508de0ca41ec823505c5042608480570c5e015c32c810907be0f9416480010d9607fc331870306ba29845258859102611c452b8c61277628f4257817c88e3298436590110d4e283c0828a35147a407400f43e587be042432c805700020f9407ad003061e049c03b81ff01ea03ec0cf43e5a0060bec279812700ee1b8c3658725289e155c3ea881703fe14540cf86a9028a132c28d84fb00cd0f7e152865902120f7c02d801f174d0f7e02b810903fe0a9403b878b0cb21b2c381835d14e229b452585f70faa21643c787cf10260f7c52b856d0d5630cc08282d70eda1c5c34386b1076a007c5ef89c707364cda1efc6cb099643dc3f583d9146a460400f41098cb2015c10f873d0212070e0a981c28213087c02b81530cb21cf4392944f0aae087c02b807700021b2c1ed81090d5215b41ef83e508e212bc26185cf03e2069406083b104fa0ea475744718ada01dc7d59241153e11c430ac9d9004219aa1f2c56d097a29421efc56d00ee1c8c089cbcf1835042639e87430cb21c9410f86cb0faa20f434f85570dc6132c375845d07be200472f83c10226042430a88b707ca2ce2375c4cb043e196439e87250aae1b8c37e86cb1b160f7c92786af167a1bac59c473d854a087a1efc6cb07bd1c8e03b8fab153e101232cd01700ad18ee58589f7019a2aea19cc57f041601dc8a5405780020ce402b8bb68673015c5e242c986ba51a202bc05709e619640008bdd0e7a1c8c5eb82cf00ae00043658339155e16cc55385f1180218ec346906d05020d0412382c886832abc00f89d705122a0219cc057059e1c8c39e8bd706be252c4a183390682107460089210d1a42fc098844307ce18249a1473d80022f740008c35059e1b2c3a5835f155e2a9c39e8a9a8e971b2c4a58943126e1cf62f883df89960f7c3c747238e76015a34fc8bd1f0e22e231dc001155e2a9c1a08a86859f0a9400082cf08c34aec48542cf80020d7c1b08a24854b093c19681f78d8a0c3418788d125f1015e10f805703ee0fe415241f780ae087c7e88dd3059e118418788d0821f134c2b081f680af000431d821f021e015c39886930d3d1aa658c865716391a7e2b88ff11fe613543f28bef07d2116a349c5a10ae21cc436c87211f5235fc3458241049a20cc6e8405780ae147e2d9837586be0ce6a37894280af087c087800100ae152401b84d303ef1bd420e8587180e0cba02bc10f00021b2c02b81f7154607d4a5285ad23c22a6c11bc5610e9507de1af805683c31b641238fa9200a21ac16240578c5a043c00086cb1216224c4a58943127e1b8c2f88057126e300c38c823680af212443f8859103a47842d78e57105207840fb8337067a0e846b380570a3d043e10f80010d96043c2a48bd7042217ec39882370ab62c2c58086570be21e3c58384470dea107455d8c070fd60cbc2648586846f087c36588d51296250c32b88590faa251c3c087cf088e245c066837511d5043e32c86930d3e087c00086cb06722a8c557890b0b662a9c0fa810f0682173ca52875908de08dc54384af0b5a13241ec84470dea107494585470b3a21d219cc693043e1b2c371835f1296250c32b83410faa0ce44a389210f9e24dc20e84470dea245c86280cd11d6401436292c28d3f087c349865900021b7439886cb0d3e242c4a589430cae0d0419c8947124224dc26085a30ace111c2f089170b5a1e1a34fc001021e0d7c55785b3154e11bc1a0823707b224ec5434693800218ea32cd301185d18ee46a835f130517ee547855b121514763918fdc8a33082c8a54429883a318416e8ec501eb4eec6308bcf0dea107498983db01ea2e4474891268387087c00086cb038626bc4c189b1133e26d42ab86e30be21e3c1a0899318c226a426583df8d520bec6b341c3843e000436583df2776354c61a842915fa30bc57a83af03861e2455d41c393ee2c2c424887f0e261e0c45a88b306163f746bf8d97020a06a42d7882923c2070c716848d0d2607cc0fb80831bf910a610f8001277630d4365878f08521b2c3c7882f0e261f4c31693bb046e0ebc0008c3506722c6450085f10a320334560451980ee0c2c7ee877102360f6433584170875129e5518aa71536283c54343df8d960f7c5808b0b0f1e20bc253841d0a3a0b72253c6cb15fa12bc6a9933f15e90f7e10f83df083a318416e8bcf07b61014748822a87bf087c6a98001186a1b2c3c783df08532cf459084ff05f61aa21efc3db000230d4257862d0d960ce458a8b191c5a173c1a085ad03e22b6c25e83df020a046c3b684c90b3a163c22689030cd50f7e03b832f034e1b04362842925850f6e1269050875f091c84c434187ba27fc11a888e86731b2c3c7880f09961aa4a5082fb0212044c6b384fb0bfa17ec45c88b7060b196441c873c846f000461a86cb154e2a6c27f84cb0f1e0bec979421f843e00540008a25202e4c1a10fc21f046e005214dc57f1fcd08de1ca9017018d087e1ae80010682) (ReplayFast.packedGroup 6 0xc5432041e1861239a201dc0430075042e26a90f4813f249c58f40858216021404f8fa71b86491c171409f810a0f6c2148131013e152404281e103fe14420f0c09f0a92042c0428153075e01dc28c81ed072e077e4cb85570aa2265204fc08507b610a404f81318c121c3a04fc08507b60ebc03b809f021f049c02b409f810a0f6c0858429075e0a940a9872305c60054382885f101a35fc7ee8235020a027c08489310d5218eca50839713e9027e1ba87b529420e5c4fe4085860202142a4809f010a078408586fd021e1a7c39d84f302e1043e04281e1061635fc6cb81310b0e043a098cd7f1fba03cc46f854907d23fc2042c0150dd6021437b830904da1a9c1a9839b1bae0972042c6eb026213ec37587250e7604c42c281e1004a0a9c08580150dfa058c2c1873d0e86343c04281df055e34aa0efc5f10d96077c4e788db13961b84265937306d644320efc6cb0dc60d7c38288e110be1a9442e40859a1e3294042824f07820d7c4e9838f14f902160db831d066633e4159821504761e541cc836d199a3d140e58ce5184e05cc0ef803301091d0e985838f14f20d7c487473da4fa0e3c48a835f14fd1c9627986eb86021baa391c6e10dc6273c1cb897c82c74f2c9b781628dd7042c0f085850d3d162e2c58397071e262a34fc69f072e0e3c375469f8d3e272c1c889528d3f1a7c1c8835f11b91a7e1af88c28b1727941c8895e8b0b0784422810b06163f740f08d7f1b2e03cc3359247088e08d46e98015175608cc36e870510be2174416881707d240e42c2869f072e1e5a2c2c01520f2186c356858513020e5c4ea4585a53e0e5c4d689a70b0a234a0f0c2471f4e07845cc819885933ea480282470db20b242c5410f8dfa043a352c5f10d491bae4bc835f118d1aa6579924902122b62353c6f7061209b46e08357023e0582352c4cb2176206a34fc8e506be274a349c6930a9a156c4884693921e155455b463b802a2644429899c8217042c1238d7f0c75196634480910595192e1eb86bf0ca11296348845b0286129231dc10b048e1b640f082b9065a0b2438b886b213a0ef41dc458b84fe21ac7ab909c873f1bd420e84d30ac2299a085c2a502150dce145903883270f9c1fb8372821f15242c5817082170c7400a810b02d2043c19a86f7061209b46e3835306ae3cdc6e0924702a60eac99a81930a2a30f413680150d961eec41884a7073d0bce36e82f2815301dc054410f8216405c0858153002a043c61a82f39aa636ca087c2f30d963c0c00a86dd02fa44c430a410b8602043c085821106831b741a0417d8c762a3a085c10f0dba00540858bd71b65043e36e8015021e05f46d98693006d05f608782330dba00546d98549006e05f47fe461594122ccc55180cd1589161e39d8baa826f04dc46f8332851f0c3409b828f120514566878ee71a05139618486f704da13941ab44fb882e182401186f509f6479426e92c3095a49fa27dc6f50d4a4eea273c4a12585129e2f686c5262a186a214c9030c290c0637b826d06010d0600a8db284671b1c26c84d70cd505f61fd83e912060a2c305824104ce05f4119428b87f60fa409b883327d1087e20e86f509a6161c7ea40f5871e0e4c51a401581ea0a9410f828b00ee0b3c39d8014859f092c13f401581ea0a9410f847100290a2e16780f483a70e4c0e1c38d06c223720becd65277a193a07ac17d080e05f407a801503861cec3a1417d81ea00540008c310e76074c0be82e283a7091c3988b99076505f6349844706722eaa07ac015000203d42d98aa302fa074c2388a25071a2a045f28077051607fc13e8c2f11760ec413586dd073613ec3fc8a9a83a703d40be8001154e2abc2f885b3002a1b2c27383e509e60d0448e8c2f186a2a6c16490050996129c17d908882fb0054000821f1236260c1c88fa9150103d600081d301ea01dc0be842889cf01dc093947f22c609340ff851500af02a42d580568853005410f874303870e441cb84e70cae070a0bec1ff183609f417483b081eb074c0be842903fe1b8c00a800100ee03d4317847104fa0ec4135839b09f6354c1ae8a6114961fe452b4471803e11c2145d29d0f820fec1f484d9130a0a2a214c21f002a054c1d784291aa60b8c1858d7f1fba147411a81050212173c2fe9145136a0e5c50a45fd93260e5c4f545cf933e0e5c4fb417d800205f4331451b825216a40ea417d83a6005428d8ac9061605f480189b082fb0e5c0be451b871e0ebc50644fb8ada4eec7488c4689d713ac4c3839713c113ae1c7839112b510a60a9842886eb27cc1cb899883a7074c1ba44e787220e5c5658fa91421074e0e98bc488e32f1c1efca35071e271a0e9c6d903a60f941ef801506be23ac1c7891687cb3ea400f43df83c20ae4802871710d60ee40e6909c878323941c78912868304c420b801b00461bd46008a9109ba0c7e13583059ca249fa171c2e3131a0e3c4b042e387220e5c4f342c98d1207820e9c01506be23541c88397122e3ea447541c3959205f67d48a0c8217159c04fc41d0dea4c4c04f40a983fe02a2084c609082e0f9c2709408813f301c196832f049a302202bc1ff03a6067c04f90251b9e1c6497040158002015c32c8109155e042c55385f102fa0054512862f00022a9c3658a8f186e21643dd8713102620c43e186ff23920c7c2738617246d))) (q (q (ReplayFast.packedGroup 6 0x165c38c81870771192603e88ed1caa11ea208c1f704821cbc2ee83b30b8619ac6c284110711085e0fb824d026e04ec07982c90656093c12386d9213e160c2fc914f1b2e03cc1c482e501ee181c9e6900d1d8a085a2fcc8b30b861c642de9412842f0f5403a82170182106c21b43d584fa192421e421780ea1a64215413783ee0904091813707d23fc410b812303ee090409b823305920cac1278247049a15dc27e86fb0bf218fc1ea86910b1e0a8c2d6839b14321fbc43f89b917462d022fcc2c9042e15dc37d84fd0a92048c0fb8241026e08cc1958247049a1b6431f865507aa0054348858f054616b46ab428f802a22da10bc12303ee090409b83e904660b24123824d213e2e4420b83d7042e152427e828f0d4e1a9415186db0736116443a8273087612bc59285f9166d1a9e34f83b1182a1c1c89a469f9e8a061c89a428f83ee048c1208137082e08cc1f4824d17220f5c22c8084842f105c1f48233049a0a3c21e843700ea09cc5e7821685470ec47c58187099e1da415145fd914e253a164c2c903ee0934231813b01e6453c195838905ca091c5d58447048220ec03a80c1041e0ee438c85cf88ae3d52298caeb16822d1434f8b0e8a3f42cc42f8db30b9e17f44298a0d213626c2242c3dd161d118e0fb8241024604dc1f48bc8859307dc126824108160cac12782470db20c742e187190e5e121409d86a903ba008c07982c90d4e118c2ca94130b5a20ec03a820f07620e6c6d1851f008a184480686db0a62005432545318a62145228fc1f7048e09041d88da3073616b422184630b861cbc127875b1b16077428f89b916822c3c50c83dd02951d6e0fb824f03ba091c18e851517ae11f2325c2df1c7d14c65eb88da8593170c39781f7049e090438c848503ba093409d82470db21524a0985ad0a4e0874298883b00ea083c1d8839b0592147c23ec2df08fa1f52164c24f03ba091c16484eb167638fa298c5c30e5e07dc1208719090a093436c82470656224c04288da890b048c09b83e925490c1640e897a85d70f9c476843a8593091c253883110ca1eec85982de8373170489e81b8842f008c5c8864f0eb6192c250844f098d07de36c8333065a1b04362830d1e6e09fc01f80751afe07dc13b82c90a0e085c1628e630fd63532164c2770db20ccc19686c10d8a0c3479b827f007e01c43638d7f0b863c94231871718260b2420b82c521ca0f5a10bc717090907de36c8333065a1b04362830d1e6e09fc01f80750d8e35fc48281f704ee167c10b82710a7202fc1d885bd1e8a164210bc6c704d6105ca4b80c1042e12b479c41f7865a1b048498f3703ee241427981dd0db20ccc362830d04fe00fc0388075061e1b1c6bf841506ea152421983d704ee110c44a830504e214e417583b10332057c0f88d5d0cee151c2d6890f002a14c2487c01111ba2862182c6c10d8e09ac1829496920b0cb436086d906661b141868f3704fe00fc03886c71afe22cc2e18f250e32304c281842d07ae09dc231845925851456652851502e63392472c01511b5237e26384368a6314c48458b31159a284c1c790908a632ac456785311669237636e90b31b36217c3e8861491b728645a38ad11566423c58743058d320c12469c2e30fd1232e00d86c50d821b1c9a185470b1a167c22692e09193225443582eb0cf922f61c78f032635206e5068aa716022cf48478ac8890b1a0c40d42df85be12144c748b78dba162e2c58db2916b1b8c89848b39b0a3bb41d844638a722064138444596fa2f445ec8bd508c61112449c607233a2ec401345c597c232946728c270b8a3332447c45507ad06165f081851726063c6724127824e5132402c3b9100a0eca2c5c58b126213aa43ac75b05da193a435d04b0cf60eb40cc483b84fa19ac60d85390e62206240ec4530181206e0cc83b9077a0abc1614819899e0ec2408c44f085120064a28da300aa19f23f5c26b0f6a030477681988f6b1a641358f5f08aa03023cbc0090ced1e5617382a08bbf1d4c33b45dd8e5e0ee219fc5df1d0d06e666e8cc5183e06e45e8433b8bba0cfc19d8c988bbb321467e45c18b8217723c3cb23161a406459a426f9b8209bc5d4920e85e70b8c17947718db20c2c0a74515994a340c19f85148eb718243278e8f07ad1cf66138d0f103e34aa016c02d0056000a335c27d0a720eca2e1c3b9174a0eca1f6c731175d0a3e2d382330b8614141f68123051e19aa352c6d906163f7439e86a48e970eb426783b88e871b141eb473d8d8a18243058a1c8e4b17647df472392722c5c0fa89aa8e1f0a244fc47079dda16f2375c0e3098d1aa6196832f009635b2353c41d0dea301c2a1832d065e137c72346a589ea1b2234fc5ef17d5144626a8511078e1652320c44d0c7706bc01346198dc215446d945e9939a27422c3ca7914f629f41b68a768b0b159426985c28a3b4cac29f44cd899a29042a88a428a332344080451189aa4c0c89a44fb9192153446544bb91e6155c47b448f8d0a0fbc3ec43c18266048458143af9f62258c039439980b6092c34393a105890dee2d0949c84371c1c10d892c86eb1b04603841512050a3e363828e86e30c2c28e436f8da20dba1a3c6c1068d0db62ab8618815f035c057436b872612ea1a2c38f0bd10ace011848e83bb1b2c0ee42af86f60dc207dc34501f508ee368945e842b) (ReplayFast.packedGroup 6 0xc3c3638fdd07623b240da818e82470114197830f03ee091c6e0824d12063f74127824106ea105409b81230372057c11588ca824707dc1208247049e09340228dc1065e3f74481830f06ea04dc36090930ac2152420a86c50d8e08d40c2812302be232c0c988e511b61b74859885f0fa205f2091c6c5024602fc0af81991196258c2e34185882a194408f831f23c904de36090930ac2077420a86c5030a04dc1cd8da31dda06e48aa8eff0546005416f80c50faa3554393904d0dd22ab209bd0930ac204dc47241858d82424c2b08549082a1b1411a818b1b463bb40dc91551dfe0a8c0c242eb8b5a1caa151c5df0e2e1d2a0dcc2e90759062e84985610a9208d409b8185916e236a09bc819082a047c091c2a10371047e32890d704e6225446483b103c60f1c375843a808b04dc02286ef008a04d408f813721e207dc12682470482048c272858302e206140008bb90316368c50c859f016e073c208869d018a072c99d8d108317139408f90f1066a0cac1238241063a0a8c150818b0d3a03141b28d111a761f143eb8edd199e0ab67a283b0854709a4990418b8542062a0c2c13721e2011409a81230b06047c0c286bd077d06160fb8137008a047c09a812309ca43c42c18171030a0a8c12382411b4607dc1278247008a04dc27290f1026a160c1d5811f17720ab4345816102e20cac12682410db20c742cf814f0f4e0d2c28a42ad87ce23b421b93db0826126423d42a3849a1d4c12382411b460eac12687970e3e2ee40e7c2ad1e261da20c2c11f066a091c18e8d39030a225499041859a1e06143d987db1dba33340e5873c830b39343e48de306c6340c13981848317062c35e81b983321e5a091c045023e04dc0fb832b049a090436c86f902460eac0dc8bb90816121c20a8e4b05ce3aec21b41b9808a06e438c81cf077106e62a481f70482093409b8045023e048c1d581b907361be4878832b0db20a8c0008bb9081610545c4817921a21d4c062897b0b1e01d42d6843b0e56220c59b42a383ee09041268137008a047c09183ab0372091c37c850d066a0cac12786d9063a0a8c1ab8273067e1b0c3a991f90c22392c20a843b0a8e0bac7f6849f10f2131c2e080c3088a419c73f433f8db205e2151c6d90a52148c3a991f9249506e620e80e704da193c30486071afa1a82091c1370df2011408f81f706560d4c13982e703ee04dc37c832b008a0ec40e78f4506aa14a47fd4045826e43c40fb832b020a093c1238241046a1b6409181e104de1aa407980f7008a13942c1817103720e6c1d58da305461c7c38c833f06ae1af436d87970b3a07741e7800105be2cdc062878725464c8a1e7c58b0a610cfe13983b91b0a0cfc3bd42a3826e048c13781e101e603dc022841083730ec4764818f830e1642091c137031e0e9c11981b9026e0e9c09181f7049a091c120856109fa0a8a0dcc12317720fa47648502831f04dc0228123031e0efc35f81b9182a166c20843bf83ee0cac0b0835704e60b9e12086d917722e241e741e3889e3cb20c7c4f509fa01140c781b98d3e0ec20c7cc150821062e1d8818f06a9011609b81f706560934127824704821b6437c909308c60784354802309be24f41ab8355054209cc136818b041e038c40a80450a9252d422080a50809011636c81f7049e04dc37c832b08c61aa41ab826d03c22054022813708c6078426f81f70df20cac354835706aa09cc1238241049e0934849826d03161ef40f881dd020a06e40008d8b05be28643898783247e26e20dcc1f7049e14c412781dd049e091c3f484eb094e20c443287bb05be481c4ae418b83c2008c49e82a109be03cc0ee86d907721c6440a81b903c652d40ba84190b5a02941df80c10146110c07284af05ce4eac466818b01060e5c45742e78b8a24fc00082df1c5906e607980450a9207740518ec51ff616b4292843b095e06e400082df1c5a2cda10bc56107d2105421e413783ee0934120813705ce085c05b9308842f0b9c0fb8241026e18e410b832b049a1b642cf80b708223d141d885dd0e0e1bec1e98f388bf3183433e42c98c1a0b22173c1f7048e090409b8639049a102c173801f08b22882173c1f7048e090409b8639082a04d408f82170b3e057c2fc82e71ae24c9c29f85bb0caa236a173c59f048e04d408f832b0ad60b9c46d45f9826e047c0af81f7049a091c1208639082a04d410b824f0db217e4993853f17ae167c2dd8655002a16b43488e7b1e8a1852348c5ad0b3e11342c6868b0d220eb43d380b9263d1a4600a83b103e2237232ac4590b8e39ec38b8f45077117e62cf824d048e09042058135023e18e4195824f046a152417380150bf239ec79c8f450b5a18566ab83b08bf3152400a90b310be1f4436e844d02fb005430a817d10361e344988ae885cf093412086d90caa149c3b442c98cea19ec173886a845710cc13e421783ee04dc43b811f09e60cac120824d0db2427c5c88417042e160c164822b0d7e4c22164c6d903ee0934120832b026e047c43b8417042e167c2708109059210440e383b10e0e3bdc1d682e91809104696985908593167c16487070ed10b261d8819904061a643da864e8457105c725949b0ca1085e2058a910dea224c18f822a826f07dc1958241049e093436c82c9026e04ec07b80f3042e104437d814f0bf236a41c486730b2a)) (q (ReplayFast.packedGroup 6 0x2c0a98009004a0f947d492fb07b60dc47ee803502121b7437e86cb0156147a02ac05500fb28641cb89b880ab2d1c8ed8b40806b11341f380f700fa33fa012c0090016054c1ed80251f4e4e9479b8dc31b8243c4120811b03ba00d402a8301016e0b7c06287d5142e3554393839b0109015601a800b004a3e9c6e1815300020bca01ac00b004a370408d8f37061201dc37c856d05cd009601a8247021e009201ac00b00120a941ed842900ee00d4093882102a635c4089811f004b015400583db0852009405b8077006a049c01182750a72021208fc00900160f6c21482a500ee00d4093882102a635c40878113846a236c00a86dd0b16005440d82e3023e476c6bd83dd1615043e00583db0852105402a8077006a009405b8333065a1b042a1853b1bea0ec202ac00b07b610a403b8035024e208401280b7054a00240a98055026230741978f0913c6165c7a2914a8213002c00483db085204c420a8077153e0b741f3811280ab1b14360841700aa139c21f40859d9206d42084035801615b401a8247010a0f6c03b810e810b002c1528009006a091c11a858102a6152414788da806b002c1ed8429004a002403b832d006a3bb4746853b00ab105ca4b4035801600d4199400980160f6c03b86d900120c2c1b88fdd004a008c3068055074e407c0bc829d006a021410380c10766104c38c843f1e121da2042c3a707610156004800b06e21834011802525f6054c1ed807700aa35c4042877108b21bec0848c1d1e121da438f914b0cf627c47af411f95c2155c56940f787ce1922042c00b00120c2c1b88025088e19b46e6405580123f74005837107b601dc2b6819d07720ec438b87190752306c011802504fa1ed444e87688013002c0048dc102363cdc12083db004e00247d3800b00ee0214005800900aa369c03b80f70e2e06646e783ab0182104c22a85f90942490207bc60d03c619ec3cb83cd078e2f3c21c4055801600246e0811b1e6e09041ed8027001600246e0819d1e6e09047d38da70c1a0ee41d887171b460eac3cb400980aa002c19783db0852009403b80090e2e066409b866a80130154005832f06660ae41ed842900ee0024042c89504f9002616483cd0c1a19dc042946300110216360860d026e047a02ac00b07b610a4306802500ee021412380551b9e0ecc1dc8da31dda06740f18bcd10020f348ee4055810a0154195824700160f6c214860d004a01dc36c87170e5e0b241e383d30df60f5401a827d1b46191433b40558656091c00583db0852008c01286d9176210542b680550e3e06646d181ce80ab091c00583db085218340128077059220441e380550871021684c800a80ab2f3c022c2a10f2d00d60ce83b08017011436c800b1fa20ae4199832f1fba0934481873b006a2084398868b0f4100d60058045066609347ee832f0e76240c18786c708b2180a005c0450e76002c09d81e1008a0fb439883b30756030407b8807001604ec0f080450e62048c1d983ab10d20fb4060839b21e2093c0ee8241010a00d4123824d0db23b140af84370832106c6d4821d0db6015416f80c520d50156108805482bf011409182410016021401a824f048e1a2c3988725077102160af826e806b01142a5800b0246093c123824107da1cc4042813b03c23b141d983ab1b4603044348437095212ac25180350bc104ee02281230482057a042c04500160fb4398857103c203cc1d983ab0376030202ac00111a5002e022873b008a048c120815f049a091c1f68731027603cc1d9800b175606ec4a2400b808a048c120815f049e05f439681dd0e620ecc1dc839b04e6093409d8023048e0fb47768055001610cc2028431084e216c3278fcf0b5a11f41d9839b02c5002e00580450e62048c1d983b91dda09040af824d027603dc079802303160614042418b8baa17642c841858bae176c2c84085886e4cf4210400b808a1cc4091817d07660ee41f68eed00aa091c1208da302be093c39681dd073609cc126813b01ee03cc0118e550856193c483800b010a0b7ca4487610b5a0c1c71f400b885a18b40ee839b01ee03cc36c865f0c0e1664005900d0b221b6c2d681850a422a543258693071e0c0c1bb8e671b89061665f8c0b1972213c65a417d82460934022824102be04ec07982470656093c1f6817d17560e141c4854b053a25144348ec50876106c41d417d82460934022824102be04ec07982470e620cac1d98da3225e0ba413e416385c638f20afc5a1051608cc7e24123808a1b6419686c70d821b1418683730e76087405fc07104fd0116022832f0d82424c0fb8dc1049a240c3638fdd0482048c05f8eed0e0e04dc29c815f09e6160c13e807502c60f3479c41639e720f1c22688de82bf011419780bf1fba37045d28eed03ee091c12689030482368c09b8eff0a72048c0b186c121260c3c363831d02be170c38c817d0a0a05c4472851482fb160c115818082bf177c38b85c2826f3bb436286c1082e525c961869b075902fe0228dc10246058c19786c1212607dc123824d12061b1c7ee824f048204dc279858302be02fc1e684131d9216f42c740bf8b0606640be82a70d3a061405f82ef04e61dec21e83e7179d06160b8858304e20cec5558aa7123a1df4559417d88b20b220afc6c50d82105c08f949722aa4b0c2508273087d04de0228123065e) (q (ReplayFast.packedGroup 6 0x245ee44e591362bb226fc6d71fd23fc43d183d90ed6403226bc6fd00be0d7429040ad93be02b209dc59f0275009626a80248957166c28841e38c1a078a15fc4d70c85096e12d82be89531b3c27f44a38dce1fe223ec6e70f110f461e887fe8477195c11d44798a9e200a0cdc719033505562cd815488e311c420f44638f5e1dba01dc3e9007510e619989ae884b23141c888ee86170c2c51e43df92d24da451443c187b206021bac395071a231a1a2c82d14e242d41ec8a6112ea0cb62cd8bfd254a23f41848a56861729841b68a4a841b21bc42441ef8e6215a48b241018b6e115c3fb403d95ae154456f4033806600f41fc83c1006600f48a9800906160cb412685490201028e26a85131e8a104201ec03322a6028c01e8687230219bc8858463081611e201ec0a303de454c1d38de5213200cc004830b0dfa09fc39d803d00224eac08041efa2a600cc72c800921320c2c5eb81018d9610e48594033814604041d38009061600cc1fc824d230215241c54033806607bc84c8bd683df028c080915300120c2c251868708c60b12080c1ef06ea08340f783f922a6028c004830b0d9642cc42f9181090a0402106c1ef0af209320f7c20d00662f5c019820d0a92028c00480771aa6056ca0c81ef27860d12106c20d22a6002418584ab04fe06648fa847c859f29c41ca89b4841b028c8a98009061601dc167827b24660e2a0a0c141034d04060768848806708342a4824d22a608342a480a31c2e0e9c18580330bfe1bdc21294311462082c6f2801117a627ba019d1530146385c1d3873100661a1c1628e230c0a0f7c08040338012028c8a9820d0a92385c80b813d0d3a0e9c18586131bca28c400894b318d6000c62a8c4918b60b540198e210f250836196820c89470e9c1c5c0ed0fd108368a980a30daa12a42bf838b0d0e128c162820d075646fa106c731076e17641069120871700240518e17074e03b41c544ab84fe0664a4744a98e62454c05184a90d0e128c162873907be3b2408086051c4512a68a980090616405c23ec2771462368423e44a597de3fa47f883c70949129e2d0920f09aa44fc12c91d0888b13542cd8444865713542cd832b0c7d128e39891ec893313542d48595041244d2242c311074e41fc0dc86bd20b106e618883a7203e36840dc445b8b7a116c3fb447d827a343c67c8c2718ce0ad4a594345a6aa189a10cc2290a2503b610c8345072a03b223cce632862442c711806288c70eac1d391be888f0e9c71144458216104221bc1ff279110ae1d3901f053e2c9a1efc2cb0f620ee2051c39901460024185842b22a60f7c21b8375003e303c3f4443788560f7c45d842b0146454c00f800907be303c1c543df8146454c215800906160d7421b83df0dc61b2c382843990be11c4424443786160024051842b22a6007c1ae80b888571cec05144298d0e4422210ca25071a2a02205c3fd07d627121e0c5a902020f0488a4405a6ce18a414982c487cb27d450389e5071a44c21efc5a9293a1e2c95e40b987be02e2056c0ad13850f6e61993c287ab21b44b643d392d64da451543cf872a0e344bc4365872a0e4c4a9416d8af205b2114c2290949028e0518687059619bc02d8a2e8173292c53088b51449026e04d835f0975028e1b280090616107c05187e921320d742fd40a380120d940518975138e28f40419099027a086c00140a381460a1c05c43cd86e6156c1dfc3bf072a0e4c4ab43bf937e0e5c4b5438b86161fa21b2c36506eb1524126437386e60e541c988c286e723641cb88c486e325641c9896e86670e5c199433b94e20e5419d436580120c2c19fc41f0fd10cee93d8a7086670e544e1432f86ba2a1a196c3f90ae22ed2195cb8108210c7e37a8aa4861f114419885c70226128423c408d811a024c34c8192861b1cc43d0430ba2a60052184c553250d0c0656a808313f10bde7a0843c85e71b843ae42ef91da120a173c38b01ba10e2147c28f256d0b8e28e853c85bf112c06042dd88f6112406042c9844e3cfa15ccac5156a2b241b68aba854b1b0c33a42a387ba41ca150cb1315f50a3e147855d0aa22382147c8e30aaa27ea145c3dd15b909be3fa8014849f02dc2268f771e72072c784908680ab1db42be86b100a909361fc8bb4848f1b34771424184ca09a40224233890a2baa10ec8590f76204c418861d0d5a17bc2778b088423154c6e540b99d52381c05080a304f202e400c827083ef1afc9f441e187f6144a0eec027081603c42a041cf825e37020ddc70510be2034416893120262c6c57291e7160906e633c8384821f02dc08741938ea62e7c013418f895a171a0c5c6990c9906164d1854d0aae2afa0bec5ad0fed058e30392e682bf0844588413b816e164209bc1b10b3e04c627084590b29049e586870f1579048e3638742823f1eec2378e5f106242c208dc60d05ee078a089c0b901761a8a087c45907ad04261e684130b8d02163408f2d0f2a19d202acac31e32280a01ac6cd23b10096011859b08b2218a005d13d126e251c4968735128500260059017001601dc00480251f5200d4087901e806b002c0a9802525f6406c00483e51f520f6c1b88fdd006a04140848055002a0212087cda104f903de59a85af164502160558b0f16822bac03e88f480ab0214004802507ca002c7d492fb203635fc11a8054810b) (ReplayFast.packedGroup 6 0x3f8c413805907b20cc4187819b1b3d0cb600780c702fa1b3445d80090dba42cc6d9885f06ca259484d89ba83e71674340830d03e60fb435b830f0d320cc2063c00f0012031c1ae84f5065a0cbc160432d801230ec160c6dd10de36ca063c009001e031c160839f06590b0600480c705810e7e19787e886db30ec3f4432f8a923fca196c8bb0fd10b063f48549065a3fcc160432d8b3a16d48e142c18322135a04dcff30ae2026a10bc29f13b506ae340859d08a228b4002869911da06aa0cbc4c10b460fcc25c85712072065c2f585891bb611ea0f9c6890b463e0435d86b702c5066e2618698832b107c424417d88a2029c3e686c308c5058e14c8f8d009240a44a240c7879e031a06ecc591449026e22886811e460fcc3dc87f680b31b0c306860f00b2118c1fb8b26801f184c004809b001e0cba04dca3d001f311404d8657001e0d741ca8703002a197c5ee85b3115622a405e8aa302c62a6c36585af23c24a8c71e8e2d05c212c43bb400f81361c0c00a8c45008608d4365817d14be2f745128a610c0e058c52b819500ee05a420f886f047e1a0c0538f8f05320b3413e8bc101ba3e84920843b1a9e3b1400741958b5e2284452847d23c24a8c7168a3503e61a347c781eb057a271a0b1c07702c64de416084a106d905f652f8bdd017b082c19c82c107a9026e6228043046a026c05e839506ba0d848ed93b71af600d448483d90bde2aa484088470672154455040bd8086026c53884f506161b7411a893120f220ac6aa883d017a29b45308551098902f690c93b1088605f204dcc45008608d4365809b072a0d741b093b71af600d43c7854907b20f7435785ef1b560ca408280bd1fe224045469081003902f60ca890108be2a3204dcc45013612fc34189a501360e441cb84610616010c124823f10661094303832d0336154405e876300ee1c6410b8dcf10da0a645e040bd8dae4af405e839f00460c7a262cbdd098a295a0cdca1f06be066a196c2352166217c433882d104e187c1ec832c8337181c42b88f709a201240cd8762884b010c11f824910661a0c5118a3306be0a6421288fa898b01dc10b44618616271c3418043046a404c4188865216618b4124823f106629842ae855111fa295c03b876328fa28d4764875305320ea43cb436d87aa081c263409b934a010c11a93b71af600d42a483d90bde3fc404d8c1721020db222fd08106710cb61968a60884b2f046e787190ec5085e36b84d3042e51f437a82270ef2009a1efcc33228d0f4622182810cf50dd61328dc686db0dd41b6855114810dd62628a428643181c5bb420d8c0e039a063ca1b0722259205ec8570aba0dd4212404380860004019820d00122fea021c20d001200cc0218a69072a26c2021c6dd008600cc10680c7001236cc05e8b2b0aa2002433183d1163102f605e855d12850836106870321320c821dec71f05950c8610683bd0aba0c8402180c707be0e5446a43df80121b2c3c7882f0aba152423080370df2137a0f2c3db23ee09fc13b81991eae0b0c0f28d4c85cf0b9c034403d8d961e3c01a8dab0d5e17bc1948a8514b600f21e8c3d117910ef6021832121322eea190c20d064242641a2c55d001223f2190c00900862982106c3df0642083400a432187be031c0218345072a26bc4c98395097e42cc42e8d5510be20b436e86cb041a26d422f85f128f241e414083d906420b0c16287410e2e1c7c26492a50a1226a41de8e5c88bf42cc42f883f0dba26d42f894790cce110c22f817d1b390d168598867104e217c1ef80c70012010c1068344897f002420f43df8fd2426400084e687b71a0c8fb43d58ada0f6a1e9c001065e0dce365835d0f762164617883110260f748e442a384da0402063d09905460dcc1ca80c686e7010c273800117ae1fa21a7c0010fd10a8e004803314d2002402184e700020c2a106c00909d5010e02184f50313082c398928500ee15fc0d294a91d5e040603b827a808713d40008f370e6200cc02183b307da0ee49fe839b074e0eac27284bf020206241b0818906ea1cc400590850971062653486dd0e621b2c05081890972109480541898e621b2c05084b90b5a38f41ea9373041a217a050c6cb0142017c1ea90b310be20341e980b307bd040625f87310766159c2dc84190bc214fc38f8eaf23dd010e02183610066250c27a8f3700860d841b982a300021b2c3f4878f0a9220bc08086f709bd04064a3863d11d5010e151804309ea3cdc0c480ed07da0c441d381b907060a7408080c0831313d479b88fd09ea3cdc00080430d9621643f487810aaa06240c18a3b12da48fc4e042a3808600cc27a80011e6e0d3c1b08373054622043f442a389ea3cdc0008043069e0d8479b837305450d3e20f80a180be1fa2021c03309ea000479b8043027a0d3c23590bd09fa0d84467800307da028227eca4511f2156c3f4434f89ea3cdc20f84f51e6e010c1a7836105474ff400086cb0f1e20bc496892107ba0a8c87e88e6869f000436587e910b21e3c3c0882f069e23c447982a3211a23ec2f680e6869f156c0c48183137e28e491f896a83bb4ea47ca8160808715c42d087310df2157c3f98fc907d204e401080f103ba24f42dc834e807f00fc0218512805309dc13f8f57005113d600489a489e742645ee44eb883e449443743db80ee1aac1ed908089cf))))) (q (q (q (ReplayFast.packedGroup 6 0xdae127802683bb09b437b81dc8617010c11a886f276d02e60048bd72166217c185882d0171069603b856d086d02e61b087e906460c9480980b91255058e004800106160e9c00081a50dba1c140b1885e834b0e9c03b8001066a15240c281a5071a4f8c13a8235007906ee0dd836b06e506ee34483ed0e62159c0dd4373801200040f190b30fd2217c42e883f1aaa21bc536831128c24084538436b8d1200041b5854917ae0fb439881bb8b4613041d983b90bc20eac2dc81ba86d71b34859885f10c20cb43c74369900e03021a6c6dd00021bf40b8870510be20343f4832d1496086c47e907714ad0cb6191832c837b29745298a4712e616bc0de9010866f0004382885f105a404c9bb893112e60e44538946114650cbe000870510be0cb41918db2865b203441690130c364ddc3568395064a13b44cd42ed8c3e404c30d85730be617d42748039020e22c41f141bb841222646b941798ace03045c185b90832121c8da86c702f1028600480010c2606ec80b873107660e9c005c0a106c2002a0ddc6dd008608d400086fd065a05c40dd93b728c20bb2196c6dd008608d40048001066a00f417694610376077c1ca84cc85db0024437403d80124edc266803d006a35ec2f783dd15f2186457842e38d061d4c0349367058a0f5c0e6845511360ec2167c021062609948ad42bf8fba2a720cec077253a15e43e083fb07d213640ce890c828f37445d9814685431b343c782cf28c221ba07dc16d01f6085e419876281f71b5c38f87191d9213dc2808dcf074e068c5e080fb069a055c3af8e2282db15e4124823f042e1c7c38c8ec91b9e0e9c5e08e23113620cc0b6860d0212223a10bc8330a0506ae2d383f300ee15e45cd8503057e0474200819d930a2eb20cdc1ad0711063e11182568167063c33a40a9847e09241b48984811f085c361819c811b002400e405d98420a82024c59f1d7e1da200ec01d0dfe1c0c00a800f17ba07fc31780770e76066c34192c121321c6411f8249076209f4054808f0a72046430389850212012451e8a4b14c228940598a570ada1bd497382e3011a0172024c01d002a066c3418bdd213208fc00781ff076201dc13e85390c0e18bc39d808f07361c0c1ae8c2f150e2a8c1b984a308422a6c14c804927762cb4263419b8c26003c00e8bdd0e7601dc31786ff0e06101c0d5832d147a292c5308a250166066c52b40b38166132c17684a2865b1c0c1ae83d30726275a0d5c00f003a184c5ee8703080e1cec31781ff0dfe16ac63080a9020a06ac5258a61144a295c915900685db16bc91441ab8e060d7461789d715360e4c2be419ba1023b0413f412581321a0416585ab065e4d1a00ec00f0e7600745ee4123857e243200ec00f03fe00740948d770246146a00ec01d061600741ae88bb06ba1b745478853150d007600e800f03fe023a05cc6dd216636cc3a2885f06461ab4807408f8b5602640eb832d076100765ee800f0e76003c04781db001e07fc04780b9003a1aac082830b0d9a0d742f48393047203763c79279006902e600781ff0762023c06e80b9001e07fc1d4859f026e43bc0d880bd024a009c46b829f225d037685980dd10bd02e6007808f003e037442f80b921650376185835d01b9048e8128696811f2f7404792f1001d023e5ee8191001e023c0ff8bdc811f2f7400785ab0336023c05ec1ad02320752047c19b07620ea400782b9066e023c3a9868107ce07cc01381ab053e1e5a047cbdd001e0cdc2d582b9033602f488f81d5011e06b43a981ab05da0d9471b40bd8336003c15c83370b561a0408c875305da0d941b580bd089e12040e583850212048a1b5c00f0b560ea4060808f05dd0d96340844b094252c20cdc00f0b5602a41d8800f05720cdc00781190ea6066a19bcbdd001e16ac19b80a98d5602a219bcbdd020a003c00f83b1075a0ba419b80b9801e007c4d980b8866f003c00f807704ea1b74859823510be24c4538836b07c9007600e835d0999042620b810883e701d40f943318b5611dc937432f8406429414980c1089612f4039432d9efe4292187c0c111da4b52176d12920660a7c01341ab8d3206aa15cc1250ac5085e2288a2083e7023c8c841e38976156c2ae8a4283571a048198675273a0b7a0cec5ab08a20cc4a1581b10f35066e1d682e505da40ca0becb2d1289058e3668613018e0ae206ec6cd0c26161c063c38d109102f610b89c4801f002405e800f16a62f7205ec00f018e005432b8613017a2f7403b9099046a08fc124827d01ba0a640f189db11ae14e4303816281bb2f74381801501ba0d740d58a6c81bb260c5408a25151e16cc17f8c610c562a6a05ec0c70dfe1c0c32b800f0d9a03741ae80bd14c22f7420f8a6d14962124630887f14ae12a419b8e5681bb031c381800f0c26260c5128a8f01ba2f74203811518c215f454d40bd818e184c5ee80bd080d055611f8834818f003c0be832f02fa002400780c70136066c1ae8a7102aa13540f986dd216651e442e83d917ba29846aa8ff10b0a067452b92951cad066e007817d065e066a0f9c73107da201c4a283b282fb00240be81f3061e0d7461d800914e21b744988235001213ca187c8bb033507ce007800903222f720cdc00901ba1fa20bec00f018e00240f9832d06ba30ec02cc17d0b3a1a0436e90b31b66217c4338439077e) (ReplayFast.packedGroup 6 0x2eb4013403d8012405c01e40518472022a025c04b04ad00f6036800b00a201642a48001066a014c0f681df099a01bc1cb8239248e00f491e8b2900ba0f6402040538df2056c20480531b92024e2dd80c080df03b42a480010d9a0cd40f681df099a061403b82390faa1c4c3dd808b006a05ac3e787c3106204142f68d63034e081c03782ed08ba00f2037c6f704da062a02cc05100da000400580590a560e2a02cc0012166219c413885d1aaa217c41f882d10c2002c1c59247062201bc8099021046a010c3f4805906750146036800b0c26014404985490c26111480f80a116a6010a049c06d0125028692e818e81270004859885f00161b340ca408b8d9a0372036c73b0c5e07fc00580930a9202840ad808b081210dc0d08dc900da04641828026814315240ff80010d9a07b42668077072608e40d3810501b9024e0d2862f02d200043f490b310ba205c42f86dd036e002c19a86ef015a024c0f38fe307c202841b189c10f8e464c2d7876701d2045a050c38d064a464c4ee409381ea1fa201dc7f320fa04e401082570075021637b8607059e0212045c31306e901467918d77039e1be4009804280831a042288d9f097a171c3618f091f71008e8d08a7080170024011873100a200041f683c107661cec00586890d06010c9048447008204f410d833518b63154001881f0f6639247268de3189e09cc1a48b8b187205dc3ab40418002008c39883b307360e9c00586890e760c2c2a48043049208d41d583c110663ff41ec88690c3e12e441585ad10f5002e011873107660eac39d83c107da030400586f704da2e5c223841b178219442d186b71f01002e011873b00a20004020813d0e620ecc1e083ed0016111c5e085a31f02086c5ad400b80461cec1f6873107660eac00580430d720da2005c0230e7601440008041027a1cc41d983ab074e0f041f6824904362d6c32981790c26168c00540418dae3ffa01dcf230085008e045802300a20f04a4a93fd008200ec38b86890d0606649a583ab0182369c1598d7c807700ec9fe9495008209b4155809304da18b400086fd066a07740b8858316e234ac68182d104c239343d982f11da603246728c2703a21e9a01dd3fd292a0f042d48da7007602a2045c02327fa5254020826d0116024e20e825d184601d4a4288711fb1022e028808b027a000437e81710b06086c633408b80460144a4a808b0e2e50bc1dc408ba7fa5254020826d07821bdc41980930116308c20e856102ba18da049c8331eae169c8e783f303020c548cd408b83ba0eac92386f7058e174c19540238046022c283805100020f0413f80b90b52028438b868303320ee422382c301264d2401d818081430b14165809310660afc01d9411085a04840e681cb004e0ec490782e31c45022e01180430d120b2c04b8091058a01441e0827f04ee022c0dd81bc8117169c4198c25028e0fcc21a90371da203cc90782df0551008e0a781b700a20aac00086fd0c2608fc124802308ba16ac04c90a50142049434e808b088e0ecc38a8815027e0ebc4c281d9024610d4a2588ec8247137424383e70b1a3d42045c1710b0634ac6a48c2705aa032404540a1849208fc09180990b561a241f98fb105de10d4a25402380a2053c00080b90b52008c38b868303320ee41d380a109a615847e48503038e12aa050c5a901420fa40514023829e000402880b9049208fc0118561057d008e0008051029e02e40508023049208fc419823502c20ec41d383ab057e152485983e910be20b430d85ed02c61a8c0608b2d0326388a0b1c41308a60f5a0b0c02302c216a436b87a706a209a40b140a18b52092411f8985121a0484050416382c60fa4a0841638406071c24c414f80a208fc0a7868902c606f410783b1077251c41d383ab0e32431435180c1012240a47119129130a48543398f9c841f1a24124823f041e0ecc7648715042a0244071848308fe0f1c5c3815d170908566c284cf0df217447938355170a0d4420a8346841f36142678689047e0e9c10788992052038c4568e22837b01441a64163829e3c8c0a78051047e058c1d883a7037a40a4089889d096e388a0dec3b10756169c34483f3061d058e2d38689099e3614060809101c630aa0a7c051049208fc0008613029e02e438b871b0e3e1a0c0cc83b9041e037c419827d06960d0c36482c909160f2c0c0414f80a2000405c8051049208fc0008833037a1be40a783b107720e6c38c8163105620c46aa88652166152438084870b5a1ca20b1c6d7049208d430d83bf0bda4fc2072c6d700ea309495280e502ba228c90a414f8492058c37c86d7049208fc30982c7029e0c4493483a728c20b642458ec9171206020a7c4cf05521be441986d70ac2121c2e8887900ea11042cd8bef042a19cc0a741bd80a208d400086dd006e42cc43089310541058e06d809c814315248fe83be80a3405ca53805080df2034366878f065a06f2028c0772132512c11f86df00de1be40ad856d256206946e48051072101be84c823f0dbe08d403b827d289602840b192c103fe4a4404c8715203a0d2c1a18bc3023201ba0b1c6dd1aa60cbc19b40a1a13208fc36f80a103fe058c94843c184ca38e213bc26904ed022e1788e1901150efe11a823f04920f0430f439f87d226121c8cab901810dce04b82ee82d706140ef816b00b9)) (q (ReplayFast.packedGroup 6 0x43c400581710012009201ac03d002643c401a86ef001605c4004812508a2021402083d9011500d6005803d002643c42c18009124a04f40b88035188200ec2be8722807724bc57f81f5134100d601e8d85099e004c87881710b06002409e800b124a2d640c380250d02167425b87a703ba1a8a012c2330115004e878800b0026009480f924702110096009803d0016009401a803b00a63c8c01a4053807a002c36680c510b2209c26a84972876110c85f8b35129a2c8c07b8211136d00ee01a8f230dee169c00482cf07e604e461280dd030100d6004821909563d4c0b68229094a1b3406288490ac20fa4219887f08b636145bf8941105224e2012c03d0b5200947918497029e028a012c013001600f401280c50d9a212443f85a90dae0acc09980350df2158495382bf07d20c4c132895506a60ac41cd82ea806b04cc036814f006a00ec0298f4503963bf401f40538a260e7c029403f858e0b2c111844680770d440cc83b11cc607241634035829e01b406286130d9a00d41cd8a1720d500d6004835104ca095c1568052804b00f409f826d0dee16a41678da700b204e405c890d106618c411594108027026c00940218d023bfc118865904e60172009c613007a00d401284d50b361b5c004800b0d9a00ec1d383ab00421be42e78163018221643c787fd105e004c34187a70ac24a9426f8bef04b20f646c5844308d20392009c0090c26004c03a827e8043166c36b806d029e050c0da8fe90a260084219803f0d061e9c02ecb7f129d00fe0048613278209fa01dc03d006a166c00581470c26166c004803b0622407c9078f8d03660a7c05080bf184900ee01280090d9a01b442c878f0352050c3c0882f0a260f640cc803b07b60ec411a81f10c3a29d44dc81bf0bde04344a4403b829e00ec1a8402589aa1b5c37b826d248e181c3db80250642497413d86d7007d00d601e800b006901666d38bbe80774d54120403580b20eac26a86d70b521b3430987d50f9e00d401d86f90b9e18a40b18eff26961c5c02e8405092a49740d7819280bb16a402e8fcc80770eac2d4803b026606bc3a981610d061e5c14b80491e26064a0b0c1330b5200ec0d78753075605ac22b84590182009c132816082d716a401d81af00121fdc0598f130e2e19f41dc80a1038e014a0b0c009269601d438b8160806b0e6c37786f704da181ca1e82fb041a16a4004803b02d606a4346803506ee4a8c56140598b52051c2d4814f00760d449aa8133035e016201cc567007105b6136922d03d24ea20b5c26d113e1b0c9c28121a7be1042051c3f31e461354377812104ca0d441d588ed0822028c0e581f305b902561fb80952159058e1898265044e08bc5ba405984ca009c02483e900b105863cb80a104e904ce09981e082b74d2c1d983ab0c51053e9ef806c8243144c26a859b23aa0484013844d049e1fdc2ca83311e1211ea0a3c56109a64a9412c83e9170a057454c413f84da039c12e82370c0e505c031413984da1bdc00b807107f6456c13d86c724b5037618a80f1017100f601e80dd0416002408bc73b00ee15fc0c483df034d03ce27791ff0996292206ec03d0012002c07990f10ade03741d39291237903e6005870881bb43c403b8009001604b408b8a6301ba296451b84a30e6603e2096c38d15a1048e07c8a37072a263a08bca4d071a2af2087c10f13920e3c51b410f87260e344f440f3807a15bca53800921e203ca084c281018a41c45a340f380162c3c5a28a750bde1b3450b8b25015603ca083c1ff057103ee366924281e7132c922857c81d316bc71d40dd94c645d4526408b8d9a1eec3c78831101e29d48e48b0e80db166c01d403da71218bc01e81ab00da15e436f84a5052a407a036c17b00da1a0c2bc807707d204240b682e6807b18bc9c481050016529c045807d007902a638c83b4813f092407d408b8af636f2037c22f058901b608e812d106a26142968be680bf1b343dd88312026022c537403d8d9a1e3c6d587bb106201dc00486df17fa09941ec827b046a187435785ef065229ba01dc4d5082100d65638a6305fe0dda005c00900da152401d80a9007a00e402f8361007601b401e80a90a9200e402f800b0e760f3401a40398b321cec39886f90b6a4cf426d8ba127f21f947a98f2704d2457a01ac6cd0f7620c42a480010dfa0cd44f784fb04722ca40458035202600e427481070be617d404f888b11121cdc1f1826d0f3211740418a3104be304201dc03d0152002c037873b0c261cc40cb803b0a921684021850b04ae0084167813903ed032639d85a109aa3fa412c80c881530024054803d00161bf403681e327560e4c11c86fd02e200040458035047617b4073821280db002c000806d067d02a626a859b00de152412c8fe9007a002c30980a901931e8c01082571fe6010a05cc26d245902a603785491fe20f647f4803d0016000437e86ef01520a3c02e80b911b215744e140b986c2070c5a888e8815301bc2a48ff107b200f40008b290152157453040a9868a23da037c03d00160004037806d0716026c242406f807a002c000861300da010c11a801324ba1b6c12b8021027214d4289406d807a002c00086ef0fd203d40e189c680bb048409986f90dde13542cd86d715321d4c22c8e7b06f2071c77e40598b7a104c08740539fd2144c1fd83e90866) (q (ReplayFast.packedGroup 6 0x8201bc4c10f3e1a141fa89891ad500d601b856f007e2ef401a4037807e011402a803521e2014c01b4055815a0ccc02e837080a7014c055834e806f000402a80370fd10156056833306e2483c80f80d30371011601f800b165500fe01f80350002011437c83c90ade488c09586dd00aa292c238913080ab1b741b081d3226224b2022c035008a015452b405da41e407c069801e80ab1b7400085510b5e412494b8d9a808b00d41b0803f21e21b7400080450726015449b8053015636ca02ac0010c31011650086dd00021b2c19a85510b5e1c148248dd51b36367442f82e10c6603543f480c7072a1e1201fc035007e15bc0058284807f00d4000800b141a29a41c98619163100d601a90f1166d00d601a90f114e900d602290f1007e2f4c022856f21e2011401f83c90da20094087803480a31bdc874826d0bfe0a0a022d0f114ea01048788051008a1bdc1518da704da13e45e540458da24aac02280c5109221fc4148b24808b1fd48a986010cfe0ff41f582431796055c21582410bca0112029c579040209346d382870bfe090c2a240518da201440dc810f074a00d2028c6d50fea454c300867f07fa0fac12182d70856014437b826d0fd901461208045016e0eac764812106a10106878803f80162d0201ec36112e100ee2fb906c806b2d1450c8b47004a03142fb906f15a100b622684e10fb21674784858e8053450493a401389961b9c2d780128043048c01d4013802605fc0b990972021004e26585cb1b7220940b786f2801b450408783a71cb249d44bb400b8012002c8788a75001a004c01090f100160e3401483a715a100a61ca8325071a0c8c87882ab007a002c1d88ad10622483c92380c50d3a46ec0d681c703920d6462e8c5f1896000c169827310fa00b45c640218012002c8788a750026002c006946121e204b2009c00d21e2002407c400d801a1cec878803d0012002c0fd800b001a43c4009873107660e9c1dc81f10736002436688590f1e1f543c08dab0f9e2b4453a85731e0a08d414082c3010207144dc4013a1e200f4004800b14ea07ec009800b007a00948788020804b488c37c81b8802743c4005803d002600240fd4013a1e2002c0068731007a002436680250052491c3c78dab006a004c10686cd0f1e36ac42c8813007603cc30b85731232263c23c8ac28027002c00486cd0f1e36ac01a803d066a08340098051007500a6004803d004a43c4006873100160cd401c8b0f007600fc0af8028807f017c11c8012807723fc4bb847914b1004e54a8012804b00f400690f10012002c2b884a714ea0086366878f1b56286411c857315a1004e2be850e801b00940108013007a002c366803f21e21e3c4178053248e4ff411a800d161e00ec0c184e9208a253201dc6cd0f1e20bc85881050012047c92783d900aa28fc0888922801b08d4366878f1b560024006804100b201742ac803b22e50176366878f1b562164409800908de46b41ec8055147d016652685731579014e005802521e200fc009803d0bfa014c004920280ab167c85280990a0e3d4411181d904921902029c0090116021402f82350a0e08ca01fc0250042004c01e8009001643c401f9203003e184c366878f1b5621644098009006a014c02a854900e901562788a3f07ba27b48d6405380aa0106136800901ba40ec9ee827a807f2c3c01f94450bde1b9453a832701f500fe5878041110e017a01dc573123100d65268abd172a27e2012c021002600f40058025006a00ec37b826d1b4e52549fe8f5700e226142968f95017200fc6b78efc8077002c01e80130042009401a800921e2249401d823503c900d601a909f248e184c0048925027a014c03a909f248e1bdc3098b5900da0b3c1538c51024e15f4145846e80a709b42c180e704ba1b0c03193852182505c7a98596806b0024878892500a500960098009007a04f4010800b0d9a43c4492803505561a2442c8773004a0174a4a806100b205c4073841d00e216c202cc26d0c5a0cd45ac8c4d18ae0b44130879d1c9a1f2c3d9836705e23b4c0c680c31882051442d87a7275100960048925027a1a74062802500b102160148b0e806b0084009803d001600d400490f1124a04f4366861300ab017402a807582e21ad4036405580ba491c37b8b5900da0b3c1538c5103ba049c1cd805480db369c37b800901ce097420e93fd0d861b14305936527821fc417b405d84da160c6d380e704ba10743058063270a40ac746815d1e3635f40389304806b00f4004800b21e2249409e869d018a00d402cc5fd18d100d6005803d21e20096062869d001204f44928549161e00a46354021806a1be4009803d0012002c01084db02b61c543978163004a1bbc0048125279a046c04a863a804b17f401240418bfa00a653a86cd0f1e36ac42c88130116185c8d64021806a004c01e800b21e2016402080290756518426d8009027a1be422890c5279a03047a98b810cb205b41ab820f0041010602c946109b61be40208029841a51840048925007608d4014405989b61be402c8311074e407c14e83551d92173c06083b101be038c1d98715216e19cc2c785290a6e10fa02cc009124a136c37c80590b3a11447dc804110c64fd4052405980120834029c887007501069e68f5317020d5201dc6cd00be087458783dd15cd00d60098035007a) (ReplayFast.packedGroup 6 0xb941d682952682009a05bc74d07d20552045c08b084e0fa411f84d30ef2247a045c0031e4635dc20c80b507d2134c3bc88d7016e085c41a80270e3e0564081808b058902de791842723be1b5c3d4852f04f102d66ec8e0f11360b0a056d42f1f6900ce0118a730065029e26a8dd10949011607f8044806700cc03040a5800229d2051c6cd0e2502862b0821e806305241e8814a805700ac0188c1e813f17c4123403f807e15dc2bc894e807f15e401f409b8602020ca2c409781b60eda048c2cb279e025c14a80268103099c0804061809201841ad802d127d0186016800914c10126016804900062a8a02ec0091449012601990930de201240018a9a809301240198d710a92000c02e8013151d0176950803380ba00cc004805f8006023415d405d8012000c5128003009201741b08ab280bb36d412d804900062a3c54d8a250ab216bc373915d00ba20340b9905e80bb433c8ae40498006242a023c03f129d00b601f802d0e5a253a01fc009013d00b6004800317ba1cb4016803380062aca016c72d06be0d6c011c00914e900561259124801f299401940018002405c04f4001801e00b400a800106d9003e05086d5007e29842cc8023001e03d41868687138d008e36a8bdb083d003e01f8a610b3200b400a80011496003c050803303622134112840d0276295c2d6854d23263754082802300b6178a01fc00f005a028401985bf049611c2016c0a1001e00cc12580a10cfe0004525800f00661b544e3803f14ae1534265824304a202dc023802d0fd1011e07a841f061a4c2201fc9c7001e02840008a4b006600fc0238a61009216b404f824304a2017407a841f026e25fa02ec6dd0e224a5ca524049814200040078a3d138e00fc26d80330d9601743f487bb0006027c13787fb048609441ec804900be25d438c916d0886070403b866a80bf0944121804909b616442c784590ada2f2c03b91792789017607a8fb7083d011e2cc85b503de027a01fc001149630ec2ad85990b6a07bc47e402d9cbe0f64137400f801e114402380a0801f0004525800f1876156c0c888fc801f00542ce80a10d0a117436a86cb11422294007803f12ea3e0453090b310be217484d8d55138e0184512805d14ae43142ce8685005a010c0408ffb018216b40488db705960e6c02f405da166219c413885d1aaa395c2d7928d232e0e841d18d9d27a646ba021c29107520e1a016c59d0d0a1b543908f810366010c14883a9279e0e0c02e86c507de113497f802c808706cc030859d0d0a010c0408b7900ba3dfc162408191da123a030c6d50b3a1a147c08311241e407c1d381b3052a0a440218b7900c20fbc01640438d0a100c1b9403f8d0a1b5401f85a50101003e53880a10002292c51a8003144a003c01f908f138d003e00a82c08003028404d80a50086092c052841f0002028c53086190256295a000c0a50002003c53483f904dd029600e8a690136000c04f839903b5028e050809b0066027c12182510019026e04d80a1803a29a204dc09b0c5e027a04dc09b07fe3fc42ba809e81370b6c4ba809b14ae054404f409b94c2026c1ff826f0d961b84382885f10ce426c41389c71f8616bc18485c911fa12bc2478834813f000c5ee409b8aa23c8c52b4099a8d229d204ac0cf051a00bc740408f825a29d2045c37f1c45021e06584b5010d02165ad8720803b000c00e4073841221e40394081811e007a03ad18f14e901c60898bc080df16bc7158828803300649f9406d800621ca033c8390cb5018e559801d154d00a6014914112ed018636a814c807b092c01e405f84aa2de202ec255048a009a02cc0db24110156001808c80a73ef436280a680a31b441ca87ba808f0fd405a860123661a142e38f0f112e02ec25e836508f6011c88c404586fa0c6a020c4a10d4500fe125850680070024001403797e62f02005c6df09aa089c0374003800600dc0058035849600e2005c00b0ade00d201bc00300160104343824b0df20f2416b910b04ee00da01ec507006500e6a0a80328017000c00583c50071002e01c9017007a00e40b4800b066a011401f8b2b163222e45718b4101562c0400086dd0e0a132c033928d2092217c6ce8d9b05e60b84246880d096618cc0778e0a808b00e4001819d007a00e4001807704fe15e403b823f013d00fe9bf8038807b00e480b8003007200f401c80030356002c9bf8b1914d226c45a08b01022a00048c9403d81321a240ff81070596407411f811906d500e6001803504961a1c7ed82d7221650cc13b86bd006f19bc16c82a8806b002c8788025850a2d02006c5a10aea179c41983f10a05000e01a9017006a1cec01a8039001a000c01a873100021bf48f680ed006d000e01a800d004a03ac0218ea90002002c23586dd00a2011409e90bd000636cc2ad88ce806f1b740af8db2804b00d439d803d006e00d439d8025007b00d401c800b08d6003431a8053008a42f444084cb007e1d6401e4053801a00d4028c571019101164948a44807f15f449940378ace2e3a006c03500720032012d1b3006d00865028726801b00d402080eb001a082c08b400d81d6008439d800c80431b54028400da1e246340068731142e00840128b25129e29d45a28b0f15a22d1c265915d05fe212a010d0f10fea454c1ec823523da463442c88130e261f0c492805923fe)))) (q (q (ReplayFast.packedGroup 6 0x42c05880a080831354217859b0a0a004400e842307f2000402083fb07d200bc0348087098e510c366804d02860b3423685bd270101a67849134809b021425783d9002e01f4854402f89a61bd431b859b1f9203c45c88027005e4b8a020c011093a1284327826d001e01342188040809b004424e84a10c9e0134280812f025204741338c24808310bc008849d0942127c065804127ce126c1fc800107b21d947cc871f1ebe002405280350be2426411a824700cb0e540424041885e068a008d2a1005a017495083d907f2004406480010bde002404c801701520e4c123401180124a841fc800100160fec217802d07b202940088475019217bc3668085012a0e5412392a3046a01a40534011857e002c00e84af179e0254020862f00ca011c053801100dd02c609a80b0805b405c01640d383521642068c59d08a2164a02ac2ff05fa0152067c3190335032e2698565238900060008b4080230004008408f8002023a03ac00100e903260008b44818f00040874029800200a2062c001024502fe000918e8177000446d407d800201f2057c0011249029e00080c48137000445f409580022c92044c00114b1021e0008aea810b00044dc4079800228da036c001144d01ae0008a0a80bb000459b405780022b4202ac001150500f60008a0280730004587403580022d1a019c0011565005e0008a18801f0004019400d80ee07fca26819f0ada015c00b8166800300240008003007a000c37e80a100ee003400e83f90af23fdc359843d093a003c1bd8338801f01dc5e786eb0d42306c96f914a801b000c5478003001e0034381826f07b201741ca865c801b003c0db86fd014201dc01c82510486003411a80550fea0f6401a86cb072a04543df8feb23fd015600781b70dfa028403b803904a2090c0068055006b003c00180351376298436e839722610156001800f036e1bf4050807700720944121800d072a01aa007c003001e3112006c20b0afe0034053400f8002003c001803d80aa2a9a007c0030dfa00f4050873b001e007c6078003001e1cec317806b91760d02007c00300ee07fc007803d0cfe094416b811924a6015a000c35d0001019e14090a4800f001c2d2405f800e1e92027c0070e7d012e003900c805f001c116402b80be01e200ec08d1fe5004659b85531649001e063827d000e1c5413f8221000619aa003c067169e0324a328011055602240338b6f003a2dcc3238b6b087618b436c80131cfe1d1c3a487e70eaa4fac4288b6d0776001c239804f16ad007636c82d505ea1ecc72480131cfd0046133808900ce032438e86d50e2a1b4c36b871b0db202ec008864716de2dcc16a848d005e2d749e09171009600ac5b48b570906021403693c708ca021c00e809a805f00bc36986d9014a0b5436a86d7278e3d8415b82390ea22d0458088090dba44c40574011819202eca3282670112019c31686d50db22dbc5b5923b0876122434683d927823dbc5ae802f1ec21d1c3a487e70f224fac5b6847300d62d7c0088095108208f205dc067169d02a600e888681132d9c033c71504d6019c05f841b0d2901ae3388da080cf03240338b4916ca10ec5b0848901a218b436c80131d6a39fc1dd800707861d245b1875508e62d54027c6d50dae1b64133827f2782013c155845d0111019e054862d0daa1b4c36c801300da01ac00e80670e9d02a613686d30db218b436a80cb015202ec03640a9969a03245a580d70da6196c55988370f661b4c36c80a505fa1b5c58786d50e2a02fc2b692c105f22c9415580a88197032438e86d30dae15243f1815f053602aa064c27f0e2a0ee41d980e30192000c13e822105d209c491d849d0181032638a8804818f01dc05f40c3867a3fe205fc6d900261b54369805f129d02ee36c801c8173094c13140b789961bb2056c317092102a65a089b9110e18aa053cc33028102860098046811b0024009803e811700240458013203624d2045c08b0012294a045cb4500060d7454b407ba6b220d4302862303f2189200cc01903d5018e009806280f3004c4a740718daa0fac18f40198012000c00c88a506ba22aa012c13d0dae4fc200cc0190e5a2302011c683053205f200cc8c11ae200dc00c8037001235c439786d3004601c4876802480e300243d640239ae21cbc3d6942100c6008c6b8807b00f204543ef877f101e40442c0856b1119018e6b8858111f900de0048012804b160444240238b02222a00cc5811121004e00c835b06be008c6b88549004a00dc52b85770026292a01bc01906b60d7c6da8022804b00641ad835f00461cb4530401982d20122005c00900320fe400580030e16009404680a514e6018a012c01907f2002c004870b004900669528c2d254e002c38c80030142157c0048019015a19aa005cbfd001601c40458d771e46000c38c868307721ec401b82cd05260eb2038c0a70152002e1f484d30ef23f3408e802701161a0c6bb8f230dae0a5c032800b0dea01c2053c08b0d060fa426987791aee3c8c3d88ec91f9a047474a82cb0446009a045cd77014e022c1f484d30ef22de2053c561014d02d601388d7286d022e6bb8f23000602dc0458eed0169022e1f4808b016e02e4097856107d2134c3bc8d77106a0a541628717017636341dc40bb8a7e16ec6e789448173134c3bc80031f9a1c7c1628f7f055e) (ReplayFast.packedGroup 6 0x40148031000208e40524031804201fc30380870062021201dc003001e001401d803982d200e201dc015000a1acc0154039801600fc03b843d229612743754025804200148558021000a007c01c824304a217fc00a871f0c4220cc0c08d990af2009201cc021293e0012017c08310b238ec71f8149057a1ff41d186610032119a011c00500160224530807908fa01b2010c00f005a008c0648015000a002c017801f0dca029c01c8a6b0af2008400186fb0076001c71d403b800a16b489a859b09aa3fa40d987f70036017c1e38502804329ac014802101d2017201cc04f000900be0138023000a18bc0284027803a0012011c02d019200147fb80010bde005453580070042008c00187d51aaa017405280331052395c17e868d0736166c26a937d24be005a011c0051fee005453580070042017402b847d00c90086002800b012900560028153001d003603585af0079001600280078012029404783950726012c0424005800e0014034800d00ba00e436788591026005404a9011020a3f7403a4015800a014c001803300721b3c38987c3000e01a400d82350012029403a9212800b010c003805700720014006805d0d9e167442c8813109221fc38987d3017e404400180950066136c42a8e530b5a034a002c057000e00e436787130fa60014001803300ce506a002c057000a000c05d4005802e00e436780070b560194181839d0dd222f400281a90041003600380370322011a003c007005e00e4367802d00ba008c00180150066003402b847d0129008e01c8087005a01743678859102600045078095000600360048039014a00bc00382ab0d9e212443f87130fa600cc26d800d00ae012c00d823500890036729941b10aa06a414085ad0b223bac74a8fb50b3e0162003c02f00721b3c043885910261c4c3e18009014a008c0098007008e015c0138001015215cc082807500060032013c039010e1b3c42c8813005e00240528023000e015c00180330dd21c4c3e9839d283603840134007800e014c0428041012900be0438039006a00bc00089ff00760024054403b801200ec0438035007200bc00089ff046a01c201dc087006a00e4017800113fe08d4367884910fe0324053807300760e6c14093d0805f00d401c86cf001200bc337805b00f500be05280390d9e216440987bb10861c4c3e987c30f1e005c04880c9000601f40198235019a0bf4194804500ae00bc00f4091802e17dc24982810512015c029901f012a02dc019407d802e00e400192e900660f64066805700a6025426590f709de00bc05540738192029c826402188a21a0406885950d8602ca002c68108a2181c002867b0d1a0a040104041822a0102037c0c31cad0196001803280a313542cd85791fd2140c1f4814300c9008e1ec83dd0045013e005820080471fd4000401f800e008c00f4045810a00cc01c8075072a0bf43f0401b80360ea414893d0803735fc028801b0622013c89283170d8e01bc38b871f00ca01141d9406f8d8e0b1415783811d9201962ca92ef0b21006e00d80510d8e35fc011809100fa0194060809d08a601cc1614065a24a00d4052806f000201949e78dff05850196363802305020e042ca844300ca45ea048d1250e3e1c642ce83bd058a0274157809680fb014436386890b3a013c226859507020b12027c59d009e1a2418c809080e70e042ca406f8d8a0c5c18c851880a335fc0528023224a00d4042806f00021a1c028836f108621fc810807c80df184c0374071885201be84c802a80a7014c003884480a7010c001803305fa021400b800b007202fc18e80290da21e3c6d5832900de08d426d809300a61bd497485ff25520ff40384053806a21643c080c900e6014c15a8bf08127454c11a87e080ff027c01a407b850201ca005c07f0ac21c2c004800b293a1c7c07e807b0141002e004800a80df01bc049800080171c2c005806f14d6000403f810500061e3c6d5809381520294909803280df031c037802880ff15842cd8fc880e703240398034800f01bc33f800680fb44240644073814e00ea037c00300660004025806f04720e4c011800300e60bf41ad8329008e041400640738002012c1c987c3014501be03780a480d31cec034406fa5fa003a034c07f000d014e34786e50076499c835404b8046005a003c1b1000d010e00480a4804f005c052839320d5001e003859f0046007c021802708ae3eec2ca84ad0549010e9ce8389070e1b14a2340278b3e008c00f8131015a010c0eb81d5081e271446b802707123afc27180f1017a226c44e8595008e0364339804b0a4e05d2021c1fd001d008e03780690002008c01a85f10b3e06c43668043241e1254039830700a60e6c03e8fbb0b2a16b426486c709c2138c83280b50172029417e803280fb014c1cd81b10086008c01a844323be3a3c92c80c900fa1afc8e6405383620e14363807c804706c414c8053070e115c011407d8b3e010c24a859504121642039c4db01261642037c5ab03622e74021849500e603042248fba80d301a402d80c880d3460459f862d014e00d42fb910b081623441cd80cf0502495c332404d8836435a020c4cb09dd00be004873b005e04143968517015d00be0828533001e13549b54011802200bc217870c805f00b4008842f07f60fa4211802f09aa166c03480410362)) (q (ReplayFast.packedGroup 4 0x12435f86c1002229541cd80070cd2321a008c5ad1f6d003e37286e70115001e003859f03620e1436385948013000400681ff03e2002c3688d710a92002484986f1002601840248917071a4784005835b126d00362ee8000801700040048062800b4a84000c02d000a135400087c1001d00060028001004200343ba800a801b00140008003002a031426a859b004229ac38987c30046015401585790ec63fa40828329046a0202005c005003a014400740079b7e0822000c005000e135400a8001014a1b4400f8003000a002c38988490f86208c04a805d0066021418482fd008e005405280050b36006c11a8329020a420a000c031003e009c00a8029001a00d401286bd0d7e00140058003060e0044000809500ba026c00b8033010a021c05485af005d004600283f9011a3662006c031004e007c0108005008600343ba805d002e000411c80150052000c043884910fe00140058095013600cc04292a31cae0af41d18018801b00840028775008600c40138015003e00a400180050016025402e8017010a021c99f836f005642bc2a4807710460f642208001000a002c01c857900ee0f64008914b165207c4035800d0b9900c600a86d101490096002801d004a007c00780310d161c5c6e78021009a25140cc403180760f6400b801514d6) (q (ReplayFast.packedGroup 1 0x24dc485893f11aa4654265880b102e35542d7806e800f001c00681ff00c1001e0008db5213e003c00490f1001a07fc0b28205040607c46b885492126) (ReplayFast.packedGroup 0 0x480d8003001600143d58001006e406c6da8003005a001c0058d710a92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33478 : (runProg 6 (evenMask 217) (s33478,get4 s33478 0) p33478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h88 h94 h96 h100 h109 h116 h120 h127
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
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,(R (R Z5282 u56 56) u120 120),Z797,Z797⟩,⟨Z1756,Z6898,Z1756,Z1756⟩,(R u121 Z2538 121)⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1023,(R (R Z5428 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1975,(R Z7200 u116 116),Z1975,Z1975⟩,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z431 65),Z4803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R Z5776 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,Z7613,Z2180,Z2180⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z560 28),Z4962,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1490,Z6733,Z1490,Z1490⟩,(R u100 Z2288 100),Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5321,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z7017,Z1817,Z1817⟩,Z2605⟩,⟨⟨(R Z297 u69 69),(R (R Z4301 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1070 u69 69),Z5490,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2013 71),(R Z7285 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z473,(R (R Z4856 u56 56) u120 120),Z473,Z473⟩,⟨Z1293,(R (R Z5811 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2216,(R Z7714 u88 88),Z2216,Z2216⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z595 u92 92),Z5019,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 Z1571 63),Z6763,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u126 Z2386 126),Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5373,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7078,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2655⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4723 u56 56) u120 120),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1121,(R (R Z5556 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u100 Z2067 100),(R Z7352 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z491,Z4887,Z491,Z491⟩,⟨Z1358,(R (R Z5860 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2238,Z7829,Z2238,Z2238⟩,Z3327⟩,⟨⟨(R Z676 u46 46),Z5199,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1669 1),(R Z6832 u88 88),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2459,Z3568⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R Z942 u20 20),(R (R Z5400 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z7150 u116 116),Z1928,Z1928⟩,Z2735⟩,⟨⟨(R u71 Z367 71),Z4775,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7473,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z4934 u56 56) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1410 28),(R Z6506 u88 88),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u100 Z2270 100),Z3386⟩,⟨⟨(R u7 Z713 7),Z5229,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z6879 u116 116),Z1732,Z1732⟩,Z2501,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,(R (R Z5295 u56 56) u120 120),Z802,Z802⟩,⟨(R Z1787 u36 36),(R Z6915 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2547 121)⟩,⟨⟨Z270,Z4009,Z270,Z270⟩,⟨Z1032,Z5464,Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z7236 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2818 126)⟩,⟨⟨Z447,Z4809,Z447,Z447⟩,⟨(R u121 Z1265 121),Z5781,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R (R Z7641 u88 88) u116 116),Z2187,Z2187⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u28 Z565 28),Z4974,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6743,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u109 Z2332 109),Z3472⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u65 Z849 65),Z5329,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),Z7033,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2611⟩,⟨⟨(R u7 Z306 7),(R (R Z4357 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1075 u69 69),Z5499,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2021 71),(R Z7290 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨Z1313,Z5839,Z1313,Z1313⟩,⟨Z2222,(R Z7726 u88 88),Z2222,Z2222⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z599,(R (R Z5026 u56 56) u120 120),Z599,Z599⟩,⟨(R u96 Z1581 96),Z6774,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u126 Z2393 126),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5378,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u109 Z1899 109),(R Z7093 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2659⟩,⟨⟨(R u7 Z337 7),Z4741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R (R Z5574 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z7388,Z2083,Z2083⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z500,Z4896,Z500,Z500⟩,⟨Z1384,(R Z5986 u88 88),Z1384,Z1384⟩,⟨Z2242,(R Z7851 u116 116),Z2242,Z2242⟩,Z3352⟩,⟨⟨Z680,Z5206,Z680,Z680⟩,⟨(R u65 Z1694 65),Z6849,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2475 u46 46) u64 64),Z3583⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3866,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R (R Z5405 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7169,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2748⟩,⟨⟨(R u1 Z389 1),Z4780,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5747 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z7487,Z2151,Z2151⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z546,Z4941,Z546,Z546⟩,⟨Z1447,(R Z6622 u116 116),Z1447,Z1447⟩,Z2275,Z3422⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),Z6885,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2505,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5304 u56 56) u120 120),Z811,Z811⟩,⟨Z1791,(R Z6969 u116 116),Z1791,Z1791⟩,Z2556⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,⟨Z1051,Z5471,Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z7244 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2839 63)⟩,⟨⟨Z456,Z4817,Z456,Z456⟩,⟨(R u121 Z1274 121),Z5796,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z7684,Z2196,Z2196⟩,(R u62 Z3190 62)⟩,⟨⟨Z574,Z5008,Z574,Z574⟩,⟨(R u62 Z1510 62),Z6749,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R u109 Z2344 109) u125 125),Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5334,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),Z7044,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2619⟩,⟨⟨(R u7 Z315 7),Z4569,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5504,Z1079,Z1079⟩,⟨Z2032,(R Z7305 u116 116),Z2032,Z2032⟩,(R u57 Z2947 57)⟩,⟨⟨Z483,Z4869,Z483,Z483⟩,⟨(R Z1339 u94 94),Z5845,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2228,Z7777,Z2228,Z2228⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u109 Z635 109),(R (R Z5044 u56 56) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z6786,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,(R u63 Z2409 63),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z5384,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u109 Z1905 109),Z7114,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z341 7),Z4746,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z7435 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z517,Z4921,Z517,Z517⟩,⟨(R Z1388 u92 92),Z6029,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2248,Z3359⟩,⟨⟨Z693,Z5215,Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z6861 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2484,Z3591⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3875,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z969,(R (R Z5412 u56 56) u120 120),Z969,Z969⟩,⟨Z1956,Z7179,Z1956,Z1956⟩,Z2761⟩,⟨⟨(R u65 Z415 65),Z4788,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5756,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2162 u46 46),(R (R Z7520 u88 88) u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3047 121)⟩,⟨⟨Z551,Z4946,Z551,Z551⟩,⟨Z1461,(R Z6694 u116 116),Z1461,Z1461⟩,(R u100 Z2279 100),Z3430⟩,⟨⟨Z758,Z5270,Z758,Z758⟩,⟨Z1746,Z6889,Z1746,Z1746⟩,(R u57 Z2512 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5310 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1796 100),(R Z6989 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2581 u54 54)⟩,⟨⟨Z293,Z4246,Z293,Z293⟩,⟨Z1058,Z5477,Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z7261,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863⟩,⟨⟨Z467,Z4824,Z467,Z467⟩,⟨(R u121 Z1280 121),(R (R Z5804 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z7701 u88 88),Z2210,Z2210⟩,(R u126 Z3202 126)⟩,⟨⟨Z581,Z5015,Z581,Z581⟩,⟨(R Z1521 u32 32),Z6759,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u126 (R u109 Z2377 109) 126),Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5363,Z882,Z882⟩,⟨(R u100 Z1866 100),(R Z7051 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2632⟩,⟨⟨(R u71 Z321 71),(R (R Z4683 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z5544,Z1088,Z1088⟩,⟨(R (R Z2055 u36 36) u56 56),Z7339,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u121 Z2952 121)⟩,⟨⟨Z487,Z4874,Z487,Z487⟩,⟨(R u28 Z1344 28),(R (R Z5854 u56 56) u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2234,(R Z7792 u116 116),Z2234,Z2234⟩,Z3322⟩,⟨⟨Z654,(R (R Z5054 u56 56) u120 120),Z654,Z654⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z6792,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,Z2432,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5388,Z917,Z917⟩,⟨(R u109 Z1914 109),(R Z7125 u88 88),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨⟨(R u71 Z361 71),Z4768,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5721,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z7443 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z523,Z4930,Z523,Z523⟩,⟨(R Z1392 u92 92),Z6154,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2255,Z3380⟩,⟨⟨(R Z703 u94 94),Z5220,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R Z6872 u116 116),Z1712,Z1712⟩,Z2493,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5421,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1971,Z7188,Z1971,Z1971⟩,(R Z2769 u125 125)⟩,⟨⟨(R u65 Z424 65),Z4793,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5769,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2171,(R Z7562 u116 116),Z2171,Z2171⟩,(R u121 Z3060 121)⟩,⟨⟨Z555,Z4952,Z555,Z555⟩,⟨(R Z1472 u61 61),(R Z6720 u88 88),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u100 Z2283 100),Z3446⟩,⟨⟨(R Z779 u32 32),Z5275,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1752 100),Z6894,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2522 57),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z798 96),Z5283,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1757,(R Z6899 u116 116),Z1757,Z1757⟩,(R u121 Z2541 121)⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1025,Z5429,Z1025,Z1025⟩,⟨Z1976,Z7201,Z1976,Z1976⟩,(R u126 Z2807 126)⟩,⟨⟨Z436,Z4804,Z436,Z436⟩,⟨(R u57 Z1248 57),Z5777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z7628 u116 116),Z2183,Z2183⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z562 28),(R (R Z4963 u56 56) u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6737 u88 88),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2291,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),(R Z7020 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2607 u116 116)⟩,⟨⟨(R Z298 u69 69),(R (R Z4302 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5491 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2016 71),Z7286,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z476,Z4857,Z476,Z476⟩,⟨(R u28 Z1299 28),Z5812,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2219,(R Z7717 u88 88),Z2219,Z2219⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z596 u92 92),Z5022,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1572 63),Z6764,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u126 Z2388 126),Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z5375,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z7079,Z1871,Z1871⟩,Z2656⟩,⟨⟨Z334,Z4734,Z334,Z334⟩,⟨(R (R Z1123 u88 88) u94 94),Z5557,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2069 100),Z7369,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z492,(R (R Z4891 u56 56) u120 120),Z492,Z492⟩,⟨Z1378,(R (R Z5863 u56 56) u120 120),Z1378,Z1378⟩,⟨Z2239,(R Z7830 u116 116),Z2239,Z2239⟩,Z3328⟩,⟨⟨(R Z677 u46 46),Z5201,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1672 1),(R Z6834 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2461,Z3570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z943,Z5401,Z943,Z943⟩,⟨Z1931,Z7158,Z1931,Z1931⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z369 71),Z4777,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5740 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7480,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z543,Z4935,Z543,Z543⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z6510 u88 88),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,Z2271,Z3388⟩,⟨⟨(R u7 Z714 7),Z5230,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),Z6880,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2502,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z803 96),Z5296,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1788 u36 36),Z6928,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2548 121)⟩,⟨⟨Z271,Z4011,Z271,Z271⟩,⟨Z1044,Z5466,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z7239 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2821 u120 120)⟩,⟨⟨Z450,(R (R Z4810 u56 56) u120 120),Z450,Z450⟩,⟨(R u121 Z1268 121),(R (R Z5783 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,(R Z7671 u116 116),Z2188,Z2188⟩,(R Z3120 u92 92)⟩,⟨⟨(R u28 Z566 28),Z4975,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1499 u125 125),(R Z6746 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u109 Z2334 109),Z3473⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5330,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),(R Z7036 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 Z309 7),(R (R Z4359 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R (R Z5500 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7291,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z480,Z4863,Z480,Z480⟩,⟨Z1322,(R (R Z5840 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2224,(R (R Z7728 u88 88) u116 116),Z2224,Z2224⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z625 u45 45),Z5027,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 Z1584 96),Z6775,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u126 Z2394 126),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R (R Z5379 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1900,Z7094,Z1900,Z1900⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 Z338 7),Z4742,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5578 u56 56) u120 120),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),Z7391,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z503,(R (R Z4898 u56 56) u120 120),Z503,Z503⟩,⟨Z1385,Z6010,Z1385,Z1385⟩,⟨Z2243,(R Z7852 u116 116),Z2243,Z2243⟩,Z3353⟩,⟨⟨Z683,Z5208,Z683,Z683⟩,⟨(R u65 Z1695 65),Z6851,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2477 u46 46) u64 64),Z3585⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3868,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z950 84),Z5406,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7172 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2751⟩,⟨⟨(R u1 Z395 1),(R (R Z4781 u56 56) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R (R Z5750 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u46 46),Z7509,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨Z547,Z4942,Z547,Z547⟩,⟨Z1452,(R Z6646 u116 116),Z1452,Z1452⟩,(R u100 Z2276 100),Z3425⟩,⟨⟨(R u7 Z722 7),(R (R Z5265 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z6886,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2506,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1792 100),Z6979,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2560⟩,⟨⟨Z290,(R (R Z4039 u56 56) u120 120),Z290,Z290⟩,⟨Z1053,Z5474,Z1053,Z1053⟩,⟨(R u7 Z1993 7),(R Z7245 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2840 63)⟩,⟨⟨Z458,Z4820,Z458,Z458⟩,⟨(R u121 Z1276 121),Z5798,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z7687 u116 116),Z2198,Z2198⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z576,(R (R Z5009 u56 56) u120 120),Z576,Z576⟩,⟨(R u62 Z1518 62),(R Z6753 u88 88),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R u109 Z2345 109) u125 125),Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5335,Z859,Z859⟩,⟨(R u100 Z1859 100),Z7046,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2620⟩,⟨⟨(R u7 Z316 7),(R (R Z4577 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1081,(R (R Z5506 u56 56) u120 120),Z1081,Z1081⟩,⟨Z2045,Z7306,Z2045,Z2045⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z484,Z4870,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5847 u56 56) u120 120),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,Z7781,Z2230,Z2230⟩,Z3317⟩,⟨⟨(R u109 Z644 109),(R (R Z5048 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z6789,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,(R u63 Z2411 63),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z5385,Z907,Z907⟩,⟨(R u109 Z1908 109),Z7115,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z342 7),Z4747,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z7437 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z518,Z4922,Z518,Z518⟩,⟨(R Z1389 u92 92),Z6030,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2249,Z3372⟩,⟨⟨(R Z699 u94 94),Z5216,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),Z6864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2485,Z3596⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3876,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z999 84),Z5413,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,Z7183,Z1957,Z1957⟩,Z2764⟩,⟨⟨(R u65 Z418 65),Z4789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5757,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2164,Z7547,Z2164,Z2164⟩,(R u121 Z3048 121)⟩,⟨⟨(R u28 Z552 28),Z4947,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1464,(R Z6710 u116 116),Z1464,Z1464⟩,Z2280,Z3437⟩,⟨⟨Z762,Z5271,Z762,Z762⟩,⟨(R u100 Z1749 100),(R Z6890 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2515 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z5313,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1797 100),(R (R Z6990 u88 88) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2582 u54 54)⟩,⟨⟨(R Z294 u69 69),Z4254,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1060,(R (R Z5478 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z7262,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2864⟩,⟨⟨Z469,Z4849,Z469,Z469⟩,⟨Z1282,Z5807,Z1282,Z1282⟩,⟨Z2212,(R Z7702 u88 88),Z2212,Z2212⟩,(R u126 Z3204 126)⟩,⟨⟨Z583,Z5016,Z583,Z583⟩,⟨Z1553,Z6760,Z1553,Z1553⟩,(R u126 (R u109 Z2380 109) 126),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z886 u20 20),Z5364,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7052,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2633⟩,⟨⟨(R u71 Z322 71),(R (R Z4699 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u54 54),(R (R Z5548 u56 56) u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7346 u88 88),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u121 Z2953 121)⟩,⟨⟨Z488,Z4883,Z488,Z488⟩,⟨(R u28 Z1346 28),Z5855,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2235,Z7793,Z2235,Z2235⟩,Z3323⟩,⟨⟨Z658,Z5193,Z658,Z658⟩,⟨Z1659,(R Z6818 u88 88),Z1659,Z1659⟩,(R u109 Z2438 109),Z3559⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5397,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u69 69),(R (R Z7126 u88 88) u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨⟨(R u71 Z362 71),Z4769,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7460,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3018⟩,⟨⟨Z529,Z4931,Z529,Z529⟩,⟨(R u28 Z1397 28),(R Z6162 u116 116),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2258,Z3382⟩,⟨⟨(R Z704 u94 94),Z5225,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1717,Z6874,Z1717,Z1717⟩,Z2495,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5424,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1972,(R Z7191 u88 88),Z1972,Z1972⟩,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z427 65),Z4794,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5770,Z1235,Z1235⟩,⟨Z2173,(R Z7576 u116 116),Z2173,Z2173⟩,(R Z3069 u127 127)⟩,⟨⟨(R u28 Z556 28),Z4956,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1484,Z6727,Z1484,Z1484⟩,Z2284,Z3447⟩,⟨⟨(R Z783 u32 32),Z5278,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1753 100),Z6895,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2524 57),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z800 96),Z5292,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1763,Z6900,Z1763,Z1763⟩,(R u121 Z2542 121)⟩,⟨⟨Z268,Z3975,Z268,Z268⟩,⟨Z1028,Z5459,Z1028,Z1028⟩,⟨Z1977,Z7223,Z1977,Z1977⟩,(R u126 Z2815 126)⟩,⟨⟨Z440,Z4806,Z440,Z440⟩,⟨(R u57 Z1250 57),Z5779,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2185,(R Z7630 u116 116),Z2185,Z2185⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z563 28),Z4972,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6739,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u109 Z2323 109),Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5324 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),(R Z7029 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 Z304 7),(R (R Z4303 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1073 u69 69),Z5495,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2018 71),(R Z7288 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2877 u127 127)⟩,⟨⟨Z477,Z4859,Z477,Z477⟩,⟨(R u28 Z1300 28),(R (R Z5814 u56 56) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2220,(R Z7723 u88 88),Z2220,Z2220⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z5023,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1574 u32 32),(R Z6768 u88 88),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u126 Z2390 126),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5376,Z897,Z897⟩,⟨(R Z1893 u45 45),Z7081,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2657⟩,⟨⟨(R u7 Z335 7),Z4735,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5569 u56 56) u120 120),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2074 100),(R Z7375 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2962 121)⟩,⟨⟨Z493,Z4892,Z493,Z493⟩,⟨Z1379,(R (R Z5866 u56 56) u120 120),Z1379,Z1379⟩,⟨Z2240,Z7831,Z2240,Z2240⟩,Z3337⟩,⟨⟨(R Z678 u46 46),Z5202,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1689 65),(R Z6835 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2463,Z3581⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z945 84),Z5403,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,(R Z7165 u116 116),Z1937,Z1937⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z386 u88 88),Z4778,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1169 71),Z5743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z7484 u116 116),Z2136,Z2136⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z544 u79 79),Z4937,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z6514 u88 88),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,Z2272,Z3390⟩,⟨⟨(R u7 Z716 7),Z5231,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z6882,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2503,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z804 96),(R (R Z5300 u56 56) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1789 u36 36),Z6956,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2550 121)⟩,⟨⟨Z287,Z4015,Z287,Z287⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z7241 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825⟩,⟨⟨Z452,Z4811,Z452,Z452⟩,⟨(R u121 Z1270 121),Z5784,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z7680 u116 116),Z2189,Z2189⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z568,(R (R Z4976 u56 56) u120 120),Z568,Z568⟩,⟨(R u62 Z1507 62),Z6747,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u109 Z2336 109),Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5331,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1853 100),Z7038,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2613⟩,⟨⟨(R u7 Z310 7),(R (R Z4541 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,Z5501,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7296 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z481,(R (R Z4865 u56 56) u120 120),Z481,Z481⟩,⟨(R (R Z1336 u92 92) u94 94),Z5841,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2225,(R Z7729 u88 88),Z2225,Z2225⟩,(R u126 Z3302 126)⟩,⟨⟨Z631,Z5038,Z631,Z631⟩,⟨(R (R Z1605 u79 79) u127 127),Z6778,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2401,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u109 Z1902 109),Z7103,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u7 Z339 7),Z4744,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5579,Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R Z7393 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z514,Z4899,Z514,Z514⟩,⟨Z1386,Z6014,Z1386,Z1386⟩,Z2245,Z3355⟩,⟨⟨Z689,Z5212,Z689,Z689⟩,⟨(R u65 Z1698 65),Z6853,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2478 u46 46) u64 64),Z3586⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3873,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),(R (R Z5409 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1951,Z7173,Z1951,Z1951⟩,Z2757⟩,⟨⟨(R u1 Z398 1),Z4782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5754,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u46 46),(R Z7510 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨Z548,Z4943,Z548,Z548⟩,⟨Z1455,(R Z6666 u116 116),Z1455,Z1455⟩,(R u100 Z2277 100),Z3427⟩,⟨⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6887,Z1743,Z1743⟩,Z2507,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5307 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1793 100),(R Z6980 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2563⟩,⟨⟨Z291,(R (R Z4111 u56 56) u120 120),Z291,Z291⟩,⟨Z1054,Z5475,Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R (R Z7246 u88 88) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2843 63)⟩,⟨⟨Z459,Z4822,Z459,Z459⟩,⟨(R u121 Z1277 121),(R (R Z5799 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z7698 u88 88),Z2200,Z2200⟩,(R u126 Z3200 126)⟩,⟨⟨Z577,Z5012,Z577,Z577⟩,⟨(R u62 Z1519 62),Z6755,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R u109 Z2346 109) u125 125),Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R (R Z5337 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1862 100),Z7048,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2623⟩,⟨⟨(R u7 Z317 7),(R (R Z4579 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5539 u56 56) u120 120),Z1082,Z1082⟩,⟨(R (R Z2053 u36 36) u56 56),Z7328,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u121 Z2949 121)⟩,⟨⟨Z485,Z4871,Z485,Z485⟩,⟨Z1341,Z5848,Z1341,Z1341⟩,⟨Z2232,Z7787,Z2232,Z2232⟩,Z3318⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5051 u56 56) u120 120),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6790,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R u109 Z2428 109),Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5386,Z909,Z909⟩,⟨Z1909,(R Z7116 u116 116),Z1909,Z1909⟩,Z2665⟩,⟨⟨(R u7 Z343 7),(R (R Z4748 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7440 u88 88),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z519,Z4923,Z519,Z519⟩,⟨(R Z1390 u92 92),(R Z6058 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2252,Z3373⟩,⟨⟨(R Z701 u94 94),Z5218,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R Z6867 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2487,Z3602⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3877,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R Z5415 u56 56) u120 120),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1963,(R Z7186 u116 116),Z1963,Z1963⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4790,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5758 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2166,Z7551,Z2166,Z2166⟩,(R u121 Z3058 121)⟩,⟨⟨Z553,(R (R Z4949 u56 56) u120 120),Z553,Z553⟩,⟨(R Z1469 u61 61),Z6713,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2281,Z3443⟩,⟨⟨Z771,Z5273,Z771,Z771⟩,⟨(R u100 Z1750 100),Z6892,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2516 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z5318,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1799 100),(R Z6991 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R Z295 u69 69),Z4286,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1064,Z5479,Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z7273,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z470,Z4852,Z470,Z470⟩,⟨Z1288,(R (R Z5808 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2213,(R Z7704 u88 88),Z2213,Z2213⟩,(R u126 Z3205 126)⟩,⟨⟨Z585,Z5017,Z585,Z585⟩,⟨(R u63 Z1566 63),Z6761,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 (R u109 Z2382 109) 126),Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5370 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7071 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2651⟩,⟨⟨(R u71 Z329 71),(R (R Z4711 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u54 54),Z5549,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u100 Z2057 100),(R Z7348 u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z489,Z4884,Z489,Z489⟩,⟨(R u28 Z1347 28),(R (R Z5857 u56 56) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z7823,Z2236,Z2236⟩,Z3325⟩,⟨⟨Z664,Z5194,Z664,Z664⟩,⟨(R u1 Z1663 1),Z6828,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2452 u79 79) u127 127),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z5398,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z7127 u88 88),Z1924,Z1924⟩,(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨⟨(R u71 Z364 71),Z4770,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z7466 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z535,Z4932,Z535,Z535⟩,⟨(R u28 Z1398 28),(R Z6394 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2261,Z3384⟩,⟨⟨(R u7 Z707 7),Z5226,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6876 u116 116),Z1729,Z1729⟩,Z2498,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5425,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨Z1973,Z7193,Z1973,Z1973⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z428 65),(R (R Z4796 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5771 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2175,Z7601,Z2175,Z2175⟩,Z3071⟩,⟨⟨Z557,Z4957,Z557,Z557⟩,⟨Z1485,(R Z6729 u116 116),Z1485,Z1485⟩,(R u100 Z2285 100),Z3451⟩,⟨⟨Z795,Z5279,Z795,Z795⟩,⟨(R u100 Z1754 100),Z6896,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2525 57),Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),Z5294,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1765,(R Z6906 u88 88),Z1765,Z1765⟩,(R u121 Z2544 121)⟩,⟨⟨Z269,Z3986,Z269,Z269⟩,⟨Z1030,(R (R Z5461 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u7 Z1981 7),Z7224,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z446,Z4807,Z446,Z446⟩,⟨Z1256,(R (R Z5780 u56 56) u120 120),Z1256,Z1256⟩,⟨Z2186,(R Z7640 u88 88),Z2186,Z2186⟩,(R Z3118 u116 116)⟩,⟨⟨Z564,Z4973,Z564,Z564⟩,⟨(R (R Z1497 u94 94) u125 125),Z6741,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u109 Z2330 109),Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z5325,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),(R Z7032 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z305 7),Z4306,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1074 u69 69),(R (R Z5496 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2019 71),Z7289,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z478,Z4861,Z478,Z478⟩,⟨(R u28 Z1302 28),Z5838,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2221,(R (R Z7725 u88 88) u116 116),Z2221,Z2221⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z598 u92 92),Z5025,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1580 96),Z6772,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u126 Z2391 126),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5377,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u45 45),Z7092,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2658⟩,⟨⟨(R u7 Z336 7),Z4737,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5570,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2080 u120 120),Z7378,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨Z499,(R (R Z4895 u56 56) u120 120),Z499,Z499⟩,⟨Z1381,(R (R Z5869 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2241,Z7845,Z2241,Z2241⟩,Z3351⟩,⟨⟨Z679,(R (R Z5205 u56 56) u120 120),Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z6838 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2472,Z3582⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3863,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z5404,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7168 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z387,Z4779,Z387,Z387⟩,⟨(R u71 Z1171 71),(R (R Z5744 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z7485,Z2145,Z2145⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z545 u79 79),Z4938,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z6526 u88 88) u116 116),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u100 Z2273 100),Z3413⟩,⟨⟨(R u7 Z719 7),(R (R Z5232 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z6884,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2504,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u79 79),Z5303,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1790 u36 36),(R Z6957 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2551 121)⟩,⟨⟨Z288,Z4021,Z288,Z288⟩,⟨Z1049,(R (R Z5470 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z7243 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2836 63)⟩,⟨⟨Z453,Z4816,Z453,Z453⟩,⟨(R u121 Z1271 121),(R (R Z5786 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z7683 u116 116),Z2194,Z2194⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z573,Z4977,Z573,Z573⟩,⟨(R u62 Z1509 62),Z6748,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R u109 Z2342 109) u125 125),Z3486⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5333,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1855 100),(R Z7042 u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2614⟩,⟨⟨(R u7 Z314 7),(R (R Z4543 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1078,(R (R Z5503 u56 56) u120 120),Z1078,Z1078⟩,⟨Z2030,Z7298,Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨Z482,Z4866,Z482,Z482⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5844 u56 56) u120 120),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2226,(R Z7731 u88 88),Z2226,Z2226⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u109 Z632 109),(R (R Z5039 u56 56) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u96 Z1642 96),(R Z6782 u88 88),(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u63 Z2407 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z5383,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1903,(R Z7105 u116 116),Z1903,Z1903⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z340 7),Z4745,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5582,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z7394,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z515,(R (R Z4901 u56 56) u120 120),Z515,Z515⟩,⟨Z1387,(R Z6022 u116 116),Z1387,Z1387⟩,Z2246,Z3357⟩,⟨⟨Z691,Z5213,Z691,Z691⟩,⟨(R u65 Z1700 65),Z6855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2480 u46 46) u64 64),Z3589⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3874,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,Z5410,Z961,Z961⟩,⟨Z1954,(R Z7177 u88 88),Z1954,Z1954⟩,Z2758⟩,⟨⟨(R u1 Z402 1),Z4785,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1177 u88 88),Z5755,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2161 u46 46),(R Z7519 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z549 28),Z4945,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1458,(R Z6682 u116 116),Z1458,Z1458⟩,Z2278,Z3428⟩,⟨⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6888,Z1744,Z1744⟩,(R u57 Z2509 57),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5308,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),(R Z6987 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2576⟩,⟨⟨Z292,(R (R Z4243 u56 56) u120 120),Z292,Z292⟩,⟨Z1056,Z5476,Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R Z7247 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2848 u56 56)⟩,⟨⟨Z461,(R (R Z4823 u56 56) u120 120),Z461,Z461⟩,⟨(R u121 Z1279 121),Z5800,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z7700 u88 88),Z2207,Z2207⟩,(R u126 Z3201 126)⟩,⟨⟨Z579,Z5014,Z579,Z579⟩,⟨(R u62 Z1520 62),Z6757,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R u109 Z2347 109) u125 125),Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,Z5338,Z869,Z869⟩,⟨(R (R u100 Z1865 100) u116 116),Z7050,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2629⟩,⟨⟨(R u71 Z319 71),(R (R Z4681 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1087,Z5542,Z1087,Z1087⟩,⟨(R Z2054 u56 56),Z7331,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z2951 121)⟩,⟨⟨Z486,(R (R Z4873 u56 56) u120 120),Z486,Z486⟩,⟨(R u28 Z1342 28),(R (R Z5850 u56 56) u120 120),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2233,Z7790,Z2233,Z2233⟩,Z3319⟩,⟨⟨Z652,Z5052,Z652,Z652⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z6791 u116 116),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R u109 Z2429 109),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R (R Z5387 u56 56) u120 120),Z915,Z915⟩,⟨(R u109 Z1911 109),(R Z7124 u88 88),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2668⟩,⟨⟨(R u7 Z344 7),Z4749,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5720,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z7441 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z522,Z4927,Z522,Z522⟩,⟨(R Z1391 u92 92),(R Z6094 u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2254,Z3376⟩,⟨⟨(R Z702 u94 94),(R (R Z5219 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,Z6868,Z1706,Z1706⟩,Z2489,Z3606⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3878,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5420,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨Z1969,Z7187,Z1969,Z1969⟩,(R Z2767 u125 125)⟩,⟨⟨(R u65 Z422 65),Z4792,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5759,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2167,Z7560,Z2167,Z2167⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z554 28),Z4950,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1470 u61 61),Z6714,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u100 Z2282 100),Z3445⟩,⟨⟨Z773,(R (R Z5274 u56 56) u120 120),Z773,Z773⟩,⟨(R u100 Z1751 100),Z6893,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2518 57),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z833,Z5320,Z833,Z833⟩,⟨Z1805,(R Z7014 u116 116),Z1805,Z1805⟩,(R Z2586 u54 54)⟩,⟨⟨(R Z296 u69 69),Z4290,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1067,Z5488,Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z7283,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨Z472,Z4853,Z472,Z472⟩,⟨(R u28 Z1291 28),Z5809,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2214,(R Z7713 u88 88),Z2214,Z2214⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z593 u92 92),(R (R Z5018 u56 56) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1569 63),(R Z6762 u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u126 (R u109 Z2384 109) 126),Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z5371,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7077,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2652⟩,⟨⟨(R u71 Z332 71),(R (R Z4721 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5552,Z1108,Z1108⟩,⟨(R u100 Z2061 100),(R Z7349 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z490,(R (R Z4886 u56 56) u120 120),Z490,Z490⟩,⟨(R u28 Z1349 28),Z5858,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z7826,Z2237,Z2237⟩,Z3326⟩,⟨⟨(R Z675 u46 46),Z5198,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1666 1),(R Z6830 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2454,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),Z5399,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,Z7144,Z1925,Z1925⟩,Z2719⟩,⟨⟨(R u71 Z365 71),Z4774,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z7469,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z540 u79 79),Z4933,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1404 28),(R Z6486 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2269,Z3385⟩,⟨⟨(R u7 Z710 7),Z5228,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,Z6877,Z1730,Z1730⟩,Z2500,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z5427,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨Z1974,Z7198,Z1974,Z1974⟩,(R u126 Z2803 126)⟩,⟨⟨(R u65 Z430 65),Z4797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5772,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z7602,Z2177,Z2177⟩,(R u28 Z3080 28)⟩,⟨⟨(R u28 Z558 28),Z4960,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1487,Z6731,Z1487,Z1487⟩,(R u100 Z2286 100),Z3454⟩,⟨⟨(R u96 Z796 96),Z5281,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1755,Z6897,Z1755,Z1755⟩,(R u121 Z2535 121),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33478 ok33478)
