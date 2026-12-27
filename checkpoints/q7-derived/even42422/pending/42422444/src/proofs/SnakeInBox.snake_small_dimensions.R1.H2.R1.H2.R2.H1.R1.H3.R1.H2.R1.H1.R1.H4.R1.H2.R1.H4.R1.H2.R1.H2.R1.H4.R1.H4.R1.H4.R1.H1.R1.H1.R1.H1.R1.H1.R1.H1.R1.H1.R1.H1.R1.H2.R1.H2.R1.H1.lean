import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33516 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3424627) (lf 7969930265536739541004) (lf 155659)) (node (lf 6778331173) (lf 1144016568389681176) (lf 6778331173) (lf 6778331173)) (node (lf 1062963875027697804) (lf 9150611975841031946284) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1071986469458690218) (lf 136354877866086) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000833945388945089052676) (lf 918820090991050763) (lf 936849887629803542) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 6862963500321660567580) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154714497172) (lf 1144039658134208566) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121147479) (lf 675621317093015572) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 12483387450) (lf 1044936279760633894) (lf 12013756563)) (node (lf 16644571321) (lf 954857684640038952) (lf 16644571321) (lf 16644571321)) (node (lf 15101321423) (lf 9371900858127027437632) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 936839991085629478) (lf 3260687) (lf 3260687))) (node (node (lf 87971467526284) (lf 15436144742) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 1144039658134208552) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 9150639015030982262860) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 6272559594774731063308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3441021) (lf 738671707312914452) (lf 1204363)) (node (lf 56628540153895) (lf 954875276826345496) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 1116994970222805046) (lf 14966989007) (lf 14966989007)) (node (lf 15906480301) (lf 134704671031384) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 9060286504) (lf 765696603612069914) (lf 385035)) (node (lf 7449485359) (lf 10469425180) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 102260353335354) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 738672811387944982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116558702747780) (lf 136348502523976) (lf 1044936280431722544) (lf 116558702747780)) (node (lf 104466155454618) (lf 125351036895272) (lf 104466155454618) (lf 104466155454618)) (node (lf 12986944728738600517664) (lf 136352327729216) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 936845488643768368) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 85765531074584) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1144008871808253996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 9150611997831264501844) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391821) (lf 7305586270103599759372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 94560952975371) (lf 999900282278887444) (lf 10000375941)) (node (lf 1400875) (lf 128649974693912) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 589878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1076488969238724782) (lf 972868787232243750) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 94567328825388) (lf 7969786161343779700768) (lf 1695903)) (node (lf 16040583343) (lf 1008892084880998428) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 1008908577555529786) (lf 136904298930389) (lf 136904298930389)) (node (lf 1999084) (lf 792718205939744794) (lf 1999084) (lf 1999084))) (node (node (lf 1261025489527685140) (lf 1008922874092453972) (lf 999907981276201030) (lf 1261025489527685140)) (node (lf 106115691405471) (lf 112155286896680) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181459523) (lf 704584) (lf 7181459523) (lf 7181459523)) (node (lf 3326251) (lf 909831587460890686) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972919820304) (lf 5771690008) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 11543314476) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1144039658134208598) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 7010483400919983849484) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9664798854) (lf 125353386082328) (lf 828753600967917590) (lf 9664798854)) (node (lf 8633913990596238000266) (lf 16643981336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 1144030862041055286) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 1103509466550960216) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 125353386082358) (lf 1044936279626416164) (lf 14026940553)) (node (lf 450611) (lf 8412724189696705167388) (lf 450611) (lf 450611)) (node (lf 6510321749) (lf 918839882200711232) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 765702105733611556) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1138774) (lf 1044949469739221060) (lf 1286173)) (node (lf 175926222913568) (lf 1026937269984591912) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971941) (lf 8486457149184428113996) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506485) (lf 936859782294929482) (lf 3506485) (lf 3506485))) (node (node (lf 2885984291) (lf 105557411676184) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1008900880974135340) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 9371981940512506298464) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 909828289194442764) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 6051207677487115059220) (lf 548883)) (node (lf 125905692565667) (lf 1035933474257109016) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 9150638997438796218412) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 9372063010803357253738) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 85771235803164) (lf 972859988790247446) (lf 112711552868493)) (node (lf 130304007577765) (lf 8633850931400998748188) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 1117021358502264886) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 765693309640589332) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946361877) (lf 1116998270033264704) (lf 7969930279830390702118) (lf 1946361877)) (node (lf 16644571321) (lf 1035922479140667432) (lf 16644571321) (lf 16644571321)) (node (lf 17114587343) (lf 8412724209487914467392) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 1071947979906990118) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 15704342539) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 16643981352) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 1008922871206690900) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 666609715228344332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8560027921910960783380) (lf 1597587)) (node (lf 95668720124038) (lf 1053954470104891416) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714443) (lf 105558888153142) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 792710508485935116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 5771689995) (lf 8191120065332397817882) (lf 1187979)) (node (lf 4228243495) (lf 102265050841116) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 12482838586) (lf 48934106505241) (lf 48934106505241)) (node (lf 1121531563521933528) (lf 101165137199126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 47832447049751) (lf 112155958018059) (lf 891817192172601406) (lf 47832447049751)) (node (lf 1564735) (lf 136347495350312) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1008918473160097864) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 1071953477465129008) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 954848888546885656) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 8412553061706957799468) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941383) (lf 128657088397396) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 6125012663782550487052) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 102263909990424) (lf 7674737328758622568468) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1026943867054456856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322190992) (lf 1008918473160097846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007735) (lf 114361558327376) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 11543085067) (lf 7674701306558673305632) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 7822338307344378200092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644776148) (lf 123157785346106) (lf 16644776148) (lf 16644776148)) (node (lf 14093884496544902529086) (lf 972862191034892314) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437673631771) (lf 1053958870366240852) (lf 972888582535184458) (lf 32437673631771)) (node (lf 140200551866543) (lf 125351037042728) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 1053965465221333064) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 108860778528836) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454623) (lf 94561624227864) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 8633995055385167888428) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1117021358502264918) (lf 66527500738633) (lf 66527500738633)) (node (lf 3318163) (lf 8560027917512914272268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 128652189450264) (lf 7969741119849947774998) (lf 352267)) (node (lf 26941055131661) (lf 837755296490520604) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 128649974693942) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 747674513084563468) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 128652189450294) (lf 7969930278730879074340) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 8634103132980131954716) (lf 12550824083) (lf 12550824083)) (node (lf 6241820701) (lf 1053947873035092032) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 891802895300214820) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 139647305891926) (lf 8560262136579375169606) (lf 18143888187405)) (node (lf 106115288670369) (lf 123151745466408) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422340206628) (lf 13690912844) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424567) (lf 999913475613114448) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 5771804696) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 11543429164) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 136354475212896) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 7305766414088694906892) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 7969669061156398088212) (lf 1138821)) (node (lf 1026915284114751620) (lf 112155286896664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 9372062976718496792620) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 134700107628564) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 1035913685531148316) (lf 6125039693076896153626) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 864776894657511452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 864793387868880954) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 81372987818004) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704425477) (lf 9328836680) (lf 909828291207708714) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 1144008871808172072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051161) (lf 9150593972437638709312) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522841) (lf 93467615723562) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 864785690750533676) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 1117009263874195540) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 7969660049559096819724) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 828755799856988180) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1026937269984591896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 1053947873035026486) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 101165137092630) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 327691) (lf 7674755346455666966554) (lf 1695889)) (node (lf 11879702695) (lf 8412580074508629049372) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 8633995063081749282874) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 909809597228335126) (lf 1040507) (lf 1040507))) (node (node (lf 86871553228934) (lf 1026932874555457612) (lf 1071961177267748926) (lf 86871553228934)) (node (lf 69823350956087) (lf 1008908577555300392) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 116554004594760) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227943) (lf 111063023550538) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 1053928081825431576) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 7822284272944942678060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 9372062998708729348180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 693631312992616460) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 116553869885447) (lf 7969930269934786052116) (lf 1122439)) (node (lf 102815948431523) (lf 1117015860944044056) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159329734800) (lf 1117004865827602486) (lf 123159329734800) (lf 123159329734800)) (node (lf 1007715) (lf 134705745166440) (lf 1007715) (lf 1007715))) (node (node (lf 5436088337) (lf 102258474139659) (lf 828753601907441700) (lf 5436088337)) (node (lf 106114751766673) (lf 8412670146501176623132) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005339) (lf 125356808634426) (lf 14967005339) (lf 14967005339)) (node (lf 140204310388927) (lf 101165808287776) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008792731) (lf 123154362794070) (lf 1044953873154637912) (lf 102815008792731)) (node (lf 1144019871287689374) (lf 954875276826345512) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15772442819) (lf 1117018059967332424) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 122054918258756) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454609) (lf 94563771711512) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206509478091) (lf 954857684774584364) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282128667113555558440) (lf 8486529217773582450784) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 828755799320117260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1400971) (lf 139647037456408) (lf 792716002353086486) (lf 1400971)) (node (lf 59926403915789) (lf 85767678656540) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731908) (lf 1053965465221333046) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1728691) (lf 855760904141651980) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 136348502523958) (lf 828755801064947750) (lf 5570224147)) (node (lf 169328146415636) (lf 128653330300956) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701903) (lf 112163071557696) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 1071946880395362340) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875768844) (lf 15033171979) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115624206496) (lf 1026943867054456872) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108474425509) (lf 123158993305676) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 1044953869933412440) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 442392) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947084) (lf 8486511174787770613804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407546245291) (lf 126459138850916) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539307) (lf 7453376395475658784780) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 6272613642368306118676) (lf 1138823)) (node (lf 1368103) (lf 125351037042712) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1008908577555300406) (lf 7449731143) (lf 7449731143)) (node (lf 15906726093) (lf 16442785860) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 10470121500) (lf 6272640667264605274138) (lf 7527046286980976582794)) (node (lf 1433647) (lf 85767678771228) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 8412580091001303466042) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264484952) (lf 999880490264281108) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 954848892909928580) (lf 589831) (lf 101166881472560) (lf 954848892909928580)) (node (lf 105015911276699) (lf 112155286749224) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 126456722931776) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326235) (lf 101166882029616) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 17046790270) (lf 10805829783) (lf 10805829783)) (node (lf 56629748359235) (lf 1008900880973873196) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726957799) (lf 9150593983432754987092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408201) (lf 5682272791614206427148) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 101165002424340) (lf 4630814725)) (node (lf 57727649128485) (lf 1117009263874179096) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395921) (lf 5771952182) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 792723702625468452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302663) (lf 918828887084204043) (lf 828753601639006240) (lf 1302663)) (node (lf 12819226795) (lf 9371810766343270563868) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 8634031091878768312378) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007709) (lf 1044917586049695766) (lf 1007709) (lf 1007709))) (node (node (lf 18143619768341) (lf 13691347020) (lf 118759604551748) (lf 18143619768341)) (node (lf 69823216705591) (lf 1116994970222805032) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 14227767368) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 127555697967208) (lf 3522857) (lf 3522857))) (node (node (lf 53328528744465) (lf 102258474024984) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852103) (lf 9371810775139363586092) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 1117015860944044118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7969687071156861091852) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 9060401176) (lf 5903651740395191353366) (lf 79174032212100)) (node (lf 129205167022243) (lf 15435874328) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839151171) (lf 1026937269984591926) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 134705744511044) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 116553870131211) (lf 828759099465662500) (lf 11879456909)) (node (lf 864788446912544912) (lf 9371900838335818137628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899888282) (lf 128655343566906) (lf 14899888282) (lf 14899888282)) (node (lf 140204243271870) (lf 972865489569775648) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12550643867) (lf 126453166162006) (lf 936857579513495620) (lf 12550643867)) (node (lf 1581121) (lf 13690830888) (lf 1581121) (lf 1581121)) (node (lf 57731139264581) (lf 1117021358502264904) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 972886380290703430) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079184) (lf 11543085080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893198019) (lf 8634031084182186917932) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 9371972933313251541088) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424613) (lf 8191120057635816423436) (lf 3424613) (lf 3424613)))) (node (node (node (lf 42334217707533) (lf 85765531074571) (lf 855785094336987158) (lf 42334217707533)) (node (lf 11068532859376786243596) (lf 10469310492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429617172) (lf 1035953265466703926) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007253) (lf 936825697434468364) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 954865384912748602) (lf 891813892429758502) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 94561624227880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 8412670166292385923136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326221) (lf 855775197792813094) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 15301640203) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1035953265466703912) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 9150611993433217990732) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277119) (lf 5682263784414951669772) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 1008908577555300376) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 9371999957110039068772) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 7969903243938975268876) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286731) (lf 3506547) (lf 8781650055176219508748) (lf 286731)) (node (lf 6778363941) (lf 105557948629016) (lf 6778363941) (lf 6778363941)) (node (lf 129756131049612) (lf 9371972904725949218860) (lf 129756131049612) (lf 129756131049612)) (node (lf 1071986469458493610) (lf 139653412798566) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 972878684648833046) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 134154915848340) (lf 15435874358) (lf 134154915848340) (lf 134154915848340)) (node (lf 8121147447) (lf 720657313366802452) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1116994971498381370) (lf 1071957877524906022) (lf 14161240211)) (node (lf 16644571321) (lf 94563771711528) (lf 16644571321) (lf 16644571321)) (node (lf 17114603743) (lf 1008911876090413120) (lf 17114603743) (lf 17114603743)) (node (lf 3293455) (lf 972868788104658982) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 15435874315) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 15435874344) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 136353133035596) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 6493920523659648335884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3473789) (lf 7305649324896429572116) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 112155958018072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 105557948629046) (lf 16040730831) (lf 16040730831)) (node (lf 1067481769849749676) (lf 134705073684574) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 647179) (lf 4832165899) (lf 7305676349792728727578) (lf 647179)) (node (lf 3154468903) (lf 1144000075715231772) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1026922976333332538) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 747680010642702358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47830433718291) (lf 954875276826345483) (lf 7305766433879904206896) (lf 47830433718291)) (node (lf 104466155389082) (lf 126450682740776) (lf 104466155389082) (lf 104466155389082)) (node (lf 12986944728738600452128) (lf 139650862661696) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 972874285662797872) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 864776894657298456) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 7084387488397454164012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 9371972926716181774420) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 7453160222693544607756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 1044936278552674324) (lf 11074117765)) (node (lf 58827831877675) (lf 704536) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 136347495497782) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696787118) (lf 1044926381270302758) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1695919) (lf 1026915282100977708) (lf 936849888300892192) (lf 1695919)) (node (lf 1450033) (lf 1053928081825792028) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 1026922976333447226) (lf 136354476007636) (lf 136354476007636)) (node (lf 2089087) (lf 101165405634586) (lf 2089087) (lf 2089087))) (node (node (lf 10330573015638421454868) (lf 1026937269984591883) (lf 1044943977549987910) (lf 10330573015638421454868)) (node (lf 140200686117051) (lf 116553870278696) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 136347495612488) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 936853185225162814) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972919787536) (lf 123151745089560) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745221) (lf 1116987273641525292) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1053968763756265558) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211615) (lf 7453205258689818394636) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1138699) (lf 125351036649483) (lf 747680006079299606) (lf 1138699)) (node (lf 8633913991695749628042) (lf 17046683672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728707) (lf 123151745466422) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 1044953869060997208) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 125351036895243) (lf 972867685371641892) (lf 11879587985)) (node (lf 483379) (lf 8486511165991677591580) (lf 483379) (lf 483379)) (node (lf 6510321741) (lf 105558888218688) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 792723703497883684) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 136348502523990) (lf 1044953867785797700) (lf 18143888236565)) (node (lf 106115691389105) (lf 1053958868151468072) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 8634031101774372962380) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 972888579313958986) (lf 3522869) (lf 3522869))) (node (node (lf 2886000675) (lf 4832280600) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1026915279752052780) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173291) (lf 128657893703776) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457383) (lf 936849886958714892) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 6272568606372032331796) (lf 548899)) (node (lf 125905692565637) (lf 1053947873035026456) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 9371999926323713490988) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 139654620758136) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 7969885235038023893014) (lf 95118293049477)) (node (lf 130304007577741) (lf 94568469331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 16643981366) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 792714907404861460) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 116553870278667) (lf 8191327237512327004198) (lf 46731190542357)) (node (lf 1531963) (lf 1053936877918584872) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 8486511185782886891584) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 792727002032767018) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 15704612970) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 17046683688) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1026937269984608340) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7305577262904345001996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3383707) (lf 747678906567671828) (lf 1597603)) (node (lf 1035923583015338118) (lf 13690830872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 1008911876090232886) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 720657312494387220) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 125351036780555) (lf 8781415875692177211418) (lf 1187975)) (node (lf 7449468967) (lf 9371783744745506291740) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1144016568389795898) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 855766401699790870) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84022336846697872777953286) (lf 112159514869836) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 864793387331960872) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 1026932871938015304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 104465953783870) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 85767678558232) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 8633913990591875072044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 9150639019429028773972) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 6272586616372495335436) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 9060286488) (lf 7969885233938512265236) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1035951066443415576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791199888) (lf 1026932871938015286) (lf 114912791199888) (lf 114912791199888)) (node (lf 974947) (lf 134704671424600) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 11543863340) (lf 7969930276531855818784) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 8412634117704157593628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16644833497) (lf 9150593969139103825978) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544902398014) (lf 738678308946083872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85231410240267290920763402) (lf 14227767307) (lf 972891881070067792) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 128649974579240) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 15033172040) (lf 15772475619) (lf 15772475619)) (node (lf 3506477) (lf 111059801817156) (lf 3506477) (lf 3506477))) (node (node (lf 106113677893777) (lf 864785690750451736) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175202411205714526218) (lf 112161729380396) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738601) (lf 16643981398) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342687) (lf 828753600296828940) (lf 3342687) (lf 3342687)))) (node (node (node (lf 614411) (lf 1105944) (lf 8560036930209727168534) (lf 614411)) (node (lf 24741897609229) (lf 864776894657396764) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 704566) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 765688911594078220) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1105974) (lf 8191291207615796346916) (lf 1543675923)) (node (lf 102266595197074) (lf 125354795368476) (lf 102266595197074) (lf 102266595197074)) (node (lf 6241755165) (lf 12885491776) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 936838891574001700) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 1026943869671735392) (lf 8781695123058330501190) (lf 51129505521685)) (node (lf 869299194036617376) (lf 125351037157416) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134550210374361710628) (lf 8412724216084984234060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522871) (lf 1044949471886901328) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 123151745204248) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140421) (lf 1116987273641639980) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133265261412394) (lf 139653010145376) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 7453340366678639755276) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 6125012668180596998164) (lf 1204357)) (node (lf 125355399856260) (lf 116553870278680) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 102259413696566) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 134700241846294) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 1053928081825431563) (lf 6272613645666841002010) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 85766739247132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511405016791359471638) (lf 7527136375461634375738) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 891794099207192596) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 123154362794056) (lf 972878685991010346) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 102258474139688) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051153) (lf 9371954901322555981888) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162395) (lf 891806193835098154) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 16643981323) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 918828887084285996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1144030862041071700) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 8191020978444014092300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 828759098391920660) (lf 4630618117)) (node (lf 26940786663461) (lf 1035944469373550616) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412365) (lf 12885426230) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411994799) (lf 1044917585177280534) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1138728) (lf 828752502127362080) (lf 1302667)) (node (lf 12819243183) (lf 8486367050803601473564) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 112162668904506) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007723) (lf 936831194992607254) (lf 1007723) (lf 1007723))) (node (node (lf 86871553228934) (lf 1035940073810214988) (lf 108863999754308) (lf 86871553228934)) (node (lf 69823350956063) (lf 1026922976333217832) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709958062240) (lf 1008922871206674504) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309863) (lf 114361558433872) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 10469212184) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 8412580083304722071596) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 1026943867054456918) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 7305604284502109274124) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 8560226080294565445652) (lf 1237127)) (node (lf 129204227498147) (lf 1053967664244621336) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 1144026463994478646) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 127555697860712) (lf 1007699) (lf 1007699))) (node (node (lf 5436219409) (lf 102263909990454) (lf 7969741127546529169444) (lf 5436219409)) (node (lf 864788446912544912) (lf 8486457122796149047324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966939803) (lf 9371972912422530613306) (lf 14966939803) (lf 14966939803)) (node (lf 140204310257855) (lf 87970057584672) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671595675) (lf 123154631229526) (lf 1071975470918910040) (lf 10671595675)) (node (lf 9371810785588751483038) (lf 1008918473160097832) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 1053968763756265544) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 127552476479556) (lf 3244337) (lf 3244337))) (node (node (lf 864779649745649808) (lf 1008900880973791256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758980291) (lf 8265096202707324796972) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757367775272) (lf 8634103170363527299168) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 7305676342096147333132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663115) (lf 139647305891864) (lf 7305703369191469744150) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1008892084880736284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544200349672429731860) (lf 15033172022) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1108019663920054450) (lf 76974941306892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 136348770959414) (lf 828759099599880230) (lf 10134659219)) (node (lf 20669825044) (lf 9150638988642703196188) (lf 20669825044) (lf 20669825044)) (node (lf 69825498701855) (lf 9371864829330008408128) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 765703205245239334) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 15033524320) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 1053965465221333032) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307497681061) (lf 8486529206778466173004) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473723) (lf 1044957168468295774) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 139646432886808) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 8634085127377715462188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900334283) (lf 9371981942711529554020) (lf 130307900334283) (lf 130307900334283)) (node (lf 3162479) (lf 8191246158425383026700) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 828750302298767380) (lf 1204359)) (node (lf 30239321546787) (lf 128649974579224) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 1026922976333217846) (lf 7449862223) (lf 7449862223)) (node (lf 15906726061) (lf 134703463071814) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 94567060045864) (lf 6494019610548032061466) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 1008892084880850972) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 8486367067296275890234) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161192) (lf 1044916486538067988) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 116558702747794) (lf 1105992) (lf 891813893100847152) (lf 116558702747794)) (node (lf 105015911211163) (lf 116553870131240) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 9371981922920320254016) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391773) (lf 855780695350951984) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 1144050654123114616) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 1026915279751790636) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 8486529211176512684116) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 6124994649384040972300) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 85770966892568) (lf 891813891221798932) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 1144030862041055256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553310987325458780586000) (lf 123151745351734) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773452463) (lf 101166076616740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433735) (lf 954857684640038923) (lf 792721499911225376) (lf 1433735)) (node (lf 16040452267) (lf 918820090991411228) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 116560715481146) (lf 53332287234073) (lf 53332287234073)) (node (lf 893021) (lf 1071939183813967894) (lf 893021) (lf 893021))) (node (node (lf 48929945346069) (lf 1117004865827602443) (lf 122058139484228) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 954868679756480552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1117009263874179144) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 130854232850542) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 105557411561496) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 918828887084433452) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1144037459110920278) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8781343810401557757964) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 9328836632) (lf 6125039690877872898070) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 1144040757645852696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 1053958868151468086) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 972886379418288198) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 116557561364534) (lf 7305703376888051138596) (lf 14026940557)) (node (lf 105564995960976) (lf 1053928081825906716) (lf 105564995960976) (lf 105564995960976)) (node (lf 14899822746) (lf 136351925076026) (lf 14899822746) (lf 14899822746)) (node (lf 140204243140798) (lf 999887087334047776) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12550660251) (lf 128652189450326) (lf 972886377069330500) (lf 12550660251)) (node (lf 35738356162593) (lf 1117004865827602472) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 16643981384) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 999907978054975558) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453062800) (lf 1116987273641295896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772278987) (lf 116559775957036) (lf 15772278987) (lf 15772278987)) (node (lf 15638249700) (lf 8634112177562782056544) (lf 15638249700) (lf 15638249700)) (node (lf 3457381) (lf 828759097855049740) (lf 3457381) (lf 3457381)))) (node (node (node (lf 42333143932933) (lf 85771235541020) (lf 101165136642070) (lf 42333143932933)) (node (lf 97318390292645) (lf 1116978477548240924) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 1053967664244621366) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 972854494453497868) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 102263910219834) (lf 909828290939273254) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 837764092583575592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932668928030) (lf 8634031095177303195712) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162383) (lf 91268592468006) (lf 3162383) (lf 3162383))) (node (node (lf 87971467575444) (lf 15301959780) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033746499) (lf 1053967664244621352) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004452) (lf 9371972922318135263308) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309887) (lf 5903624713299868942348) (lf 3309887) (lf 3309887))) (node (node (lf 6778298403) (lf 1026922976333217816) (lf 6778298403) (lf 6778298403)) (node (lf 130306155323533) (lf 8486529189186280128556) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411765419) (lf 136354743648356) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 8191264172823892541452) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548875) (lf 3539315) (lf 5682272796012252938260) (lf 548875)) (node (lf 6778298373) (lf 954868679756480536) (lf 6778298373) (lf 6778298373)) (node (lf 129756332400780) (lf 126455380754476) (lf 129756332400780) (lf 129756332400780)) (node (lf 1062978719843958954) (lf 136355146301546) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 954848888546885643) (lf 1044936278686892054) (lf 95118293082253)) (node (lf 130303739125901) (lf 8264916049926136627228) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 1144040757645852726) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 738671711876317204) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 105562176553024) (lf 972868784883269670) (lf 1220629)) (node (lf 2031801) (lf 1008900880973791272) (lf 2031801) (lf 2031801)) (node (lf 15101321375) (lf 12885606464) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 999890385868931110) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 15436177510) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 15704342568) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 139651667968076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 828743704692031500) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3506557) (lf 7674584206371291693076) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1026932871938015256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 918839882200645686) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 1103463281961631756) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 116553870016523) (lf 7453250302382673575962) (lf 647215)) (node (lf 4228243499) (lf 7084387479601361141788) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1035930175722291258) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 765694409152217110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47830836387863) (lf 954875280517398604) (lf 7969930285327948841008) (lf 47830836387863)) (node (lf 102816283967642) (lf 128649974431784) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944727638820388896) (lf 9372062987713613070400) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211553) (lf 999895883427070000) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 85766739034136) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 837764093523214380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 8634112170965712289876) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 8781325796003048243212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 3624075275) (lf 1071957876316946452) (lf 11074183301)) (node (lf 58827831894059) (lf 136347495612440) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 139646433034294) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712428351662) (lf 101166479269930) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581133446) (lf 1035922481624170540) (lf 972878685319921696) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 10469572636) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034163412) (lf 12482953274) (lf 15034163412) (lf 15034163412)) (node (lf 69826438225983) (lf 855768600723046426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853262868) (lf 1026937272601968724) (lf 1071965575314260038) (lf 1261056275853262868)) (node (lf 140200686117039) (lf 5771952168) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772459235) (lf 1026943867054456904) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 972881982244192318) (lf 3391789) (lf 3391789))) (node (node (lf 106113677910173) (lf 128649974317080) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 8265060173910305767468) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 15435874390) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244383) (lf 828752500785184780) (lf 3244383) (lf 3244383)))) (node (node (node (lf 106507) (lf 126453166161944) (lf 7305658333195195957270) (lf 106507)) (node (lf 1417261) (lf 774704900767809564) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 125351037157430) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 666609719791747084) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 125353654517814) (lf 7969885242734605287460) (lf 14027071633)) (node (lf 3959873587) (lf 8634085118581622439964) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 1008911876090298432) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 101166076723236) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 139647037456470) (lf 7969930297422576746566) (lf 18143888236557)) (node (lf 106115691389089) (lf 14227767336) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162274341) (lf 116561923440716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 999910177078231114) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 112155286749208) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1035922479141011500) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 9150639026026098540640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178857) (lf 972878683977744396) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 828744804740546580) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 12885426200) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 136350985551916) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 134704670924888) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 1026906483658555403) (lf 8560181045397803286550) (lf 112710479093893)) (node (lf 130303739076749) (lf 9371720694350722990108) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 17046683702) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 101165002981396) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704458261) (lf 116557561364552) (lf 828759099868315690) (lf 5704458261)) (node (lf 34638576050203) (lf 11543085096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621381278) (lf 8634085138372831739968) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408153) (lf 101166479376426) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 1117021359509012586) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1144050653250650152) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1053958868151484500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 7453151215494289850380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7674593213570546450452) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 116554004594712) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 1026926274868150326) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 134702523645972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 126453166161960) (lf 972878684917268506) (lf 1302673)) (node (lf 7449600047) (lf 864776895194464284) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 7822338323837052616762) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 82472499445782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517438318590189256710) (lf 1008918473160097803) (lf 972881985465417790) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 102259413696552) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622460577) (lf 13690830920) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 12349145156) (lf 3162407) (lf 3162407))) (node (node (lf 35736342749213) (lf 1026906483658555416) (lf 35736342749213) (lf 35736342749213)) (node (lf 126457193447558) (lf 102266124582956) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143297191) (lf 136353669906516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 6493947545257412608012) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 112159246352408) (lf 8560181044298291658772) (lf 319495)) (node (lf 102816082665643) (lf 1053965465221333016) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322190992) (lf 1035940071326974006) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 118759604838488) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 8191327234213792120864) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 8486421093999130017820) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007636) (lf 9371954898024021098554) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544365527102) (lf 747685508200841248) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404098780955983101962) (lf 14228217940) (lf 1044949475108126800) (lf 10404098780955983101962)) (node (lf 864796144299262110) (lf 589864) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 1117015860944044104) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 114358336749636) (lf 3522861) (lf 3522861))) (node (node (lf 123705863938193) (lf 94562832187416) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175328513094792527882) (lf 9150503889449974857772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731139051561) (lf 17046683734) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 7453232280287582666764) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155211) (lf 196619) (lf 828755799991205910) (lf 1155211)) (node (lf 59926403964965) (lf 918820090991149084) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076821) (lf 136347495612470) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 792710509358350348) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 442379) (lf 8191327236412815376420) (lf 1812127763)) (node (lf 20669939748) (lf 9371972895929856196636) (lf 20669939748) (lf 20669939748)) (node (lf 1826911) (lf 1116998268757803072) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 972867688593031204) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875818004) (lf 1053965467436007520) (lf 8560262142076933308496) (lf 10478164982626875818004)) (node (lf 106115624272048) (lf 704552) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134568224772871192612) (lf 8486511192379956658252) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 1071971069651173456) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 125351036895256) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162629) (lf 1144008871808516140) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288167125515646877738) (lf 9372063005305799114848) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 891789696731480076) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 6272586620770541846548) (lf 1335429)) (node (lf 1026915284114751620) (lf 5771952152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 918836583665713206) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 134701315588134) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 1053928084040663068) (lf 7010483408616565243930) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 918820090991263772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 7822284280641524072506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 936830095480979476) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 125353386082376) (lf 1044936280029069354) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 105557411676200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690051105) (lf 125357211287616) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 972870987127914538) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 16644137080) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 954857684640120876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 8412724220483030745172) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 8559955859918876213260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 9059893259) (lf 7969786154746709934100) (lf 2483200005)) (node (lf 57727112241189) (lf 1053958868151468056) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 1116998268757737526) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 972862190162477082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433739) (lf 94561624227851) (lf 7674584212968361459744) (lf 1433739)) (node (lf 16040468655) (lf 8633941003393546321948) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 9371864826031473524794) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007675) (lf 972859992011636758) (lf 1007675) (lf 1007675))) (node (node (lf 10134634630) (lf 1053954472319729740) (lf 111063023042628) (lf 10134634630)) (node (lf 34638576148527) (lf 1053944574500093992) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709957996704) (lf 1035944469373550664) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326247) (lf 118759604944984) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732817) (lf 1144000075715018776) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166964805) (lf 8633941012189639344172) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 1053965465221333078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 7453178237092054122508) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 116553869885451) (lf 8191327227616722354196) (lf 1368199)) (node (lf 129205167038635) (lf 15301640216) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 116554004594742) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 972881981371777086) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 9060286518) (lf 828755800930730020) (lf 9731940489)) (node (lf 105564995961004) (lf 8634031075386093895708) (lf 105564995961004) (lf 105564995961004)) (node (lf 14161633435) (lf 126456320278586) (lf 14161633435) (lf 14161633435)) (node (lf 140203773386943) (lf 891800696276959264) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102814874558611) (lf 125353386082390) (lf 1044957171689521246) (lf 102814874558611)) (node (lf 1144019871287591070) (lf 1026932871938015272) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 15435874376) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 909835985507401798) (lf 3260721) (lf 3260721))) (node (node (lf 1008894837821505680) (lf 1026915279751708696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206375243971) (lf 8412670155297269645356) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 125359358771296) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 7453250294686092181516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155085) (lf 774704900767711243) (lf 7674638250666331865110) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1026906483658653724) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544182333624451366932) (lf 1117015860944044086) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040053) (lf 891789701160681484) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 918836583665713163) (lf 855785095410728998) (lf 10403094675)) (node (lf 34638307581975) (lf 136349911810076) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 954868679890862144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 792724803009511462) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1035953267949748324) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 15033172008) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 8634103159368411021388) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 1071984263790706792) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 864793387331960856) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 123156845821996) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900137643) (lf 128658162139236) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 8781541968785162420236) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 7010483405318030360596) (lf 1335431)) (node (lf 56627600613411) (lf 589848) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448523) (lf 1035930175722176566) (lf 14027448523) (lf 14027448523)) (node (lf 15906676941) (lf 108860778963014) (lf 15906676941) (lf 15906676941))) (node (node (lf 139275) (lf 9060139048) (lf 828755800259641370) (lf 139275)) (node (lf 3288719399) (lf 1026906483658768412) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 105565599039546) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 693636815114158102) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 589835) (lf 936849889374634032) (lf 116558232961156)) (node (lf 102816351084699) (lf 5771804712) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 128655746220096) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 96766150606896) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 85764591550488) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 11543167020) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 8634103163766457532500) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 6272568601973985820684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 85771235328024) (lf 936849887495585812) (lf 10000343173)) (node (lf 1333122667058085924) (lf 123151745466392) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12396576851988690042896) (lf 126450682888246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712696983758) (lf 972867687720615972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695879) (lf 954857688331354156) (lf 7305703374689027883040) (lf 1695879)) (node (lf 12819226791) (lf 954848888547246108) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 9150539925943575281722) (lf 66526963769369) (lf 66526963769369)) (node (lf 208915397443676) (lf 747682209665957914) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 48930482233367) (lf 116557292945492) (lf 127555697705028) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 1008911876090232872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 123151745466440) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 104462732001342) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 4832165912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 94563771940908) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 1053967664244621398) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 6272613637970259607564) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 123154362794008) (lf 828752501456273430) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 15704342552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1745107) (lf 14227767350) (lf 1745107) (lf 1745107)) (node (lf 13651140118577370775602) (lf 972888578441543754) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10805715081) (lf 9328836662) (lf 8560081973902582349860) (lf 10805715081)) (node (lf 105564995944592) (lf 10469687324) (lf 105564995944592) (lf 105564995944592)) (node (lf 14094516378) (lf 139650460008506) (lf 14094516378) (lf 14094516378)) (node (lf 140203706269886) (lf 1044923083607834656) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12550627475) (lf 1106006) (lf 1044943972181000260) (lf 12550627475)) (node (lf 175926223028272) (lf 116554004594728) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 17046683720) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 1044943974328762438) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 1144008871808172056) (lf 1335331) (lf 1335331)) (node (lf 15772246211) (lf 9150539918246993887276) (lf 15772246211) (lf 15772246211)) (node (lf 16644907238) (lf 126458870415456) (lf 16644907238) (lf 16644907238)) (node (lf 3506533) (lf 7453277316283856453644) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42334217805837) (lf 837755301926486044) (lf 891813891356016662) (lf 42334217805837)) (node (lf 97318390292621) (lf 1144000075715117084) (lf 97318390292621) (lf 97318390292621)) (node (lf 134154915848402) (lf 15301640246) (lf 134154915848402) (lf 134154915848402)) (node (lf 8523817079) (lf 999876092217769996) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1026922976333217803) (lf 936849888703545382) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 864785690750451752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 105785658228184424395685918) (lf 116561118134336) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 891803994811842598) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575436) (lf 1144039658134208523) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 15301640232) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 126457528238156) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 3020234789) (lf 1053944574500093976) (lf 3020234789) (lf 3020234789)) (node (lf 129756332400842) (lf 8634103141776224976940) (lf 129756332400842) (lf 129756332400842)) (node (lf 129207851638955) (lf 139653278580836) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359091) (lf 8560199054298754662412) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 5903633724897170210836) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1026926274868150296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 128654404042796) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 139653681234026) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 954848892238331932) (lf 7969849206241004863510) (lf 112710479126669)) (node (lf 97318390243469) (lf 8412490002516081475612) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 15704342582) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 747678911131074580) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893651) (lf 12885426187) (lf 7969885243834116915238) (lf 1677893651)) (node (lf 16644571321) (lf 1026915279751708712) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 1116998268757917760) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 1044926382142717990) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1117019160754192486) (lf 4228128799) (lf 4228128799)) (node (lf 1017928978064261315) (lf 1117021358502264872) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 57731273252903) (lf 9372062994310682837068) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 7010429357724455305228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3539325) (lf 7969732111551181389844) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1035940071326973976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 954868679756480566) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 666609718919331852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 9060401192) (lf 7674611231267590848538) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8412553052910864777244) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1053944574500208698) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 792716006916489238) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47832447000599) (lf 112159246434380) (lf 8191327243009885143088) (lf 47832447000599)) (node (lf 855786745484361882) (lf 442408) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025179345) (lf 954875276826345544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 1044931879700856880) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 918820090991050776) (lf 14966579351) (lf 14966579351)) (node (lf 127007486173379) (lf 837764094462738476) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 126458065109076) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 6051225687487578062860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 738671712145571973) (lf 9328574488) (lf 972858889278619668) (lf 738671712145571973)) (node (lf 58827831861283) (lf 139646433148952) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159329751244) (lf 954875276826345526) (lf 123159329751244) (lf 123159329751244)) (node (lf 9372022478413690945710) (lf 108864000188486) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187857) (lf 1053936880133685292) (lf 1044936279357980704) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1116978477548503068) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 8412724206189379584058) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529118) (lf 891797397742075930) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 1053958868151468043) (lf 936859785516154954) (lf 1269787)) (node (lf 140200686117023) (lf 123151745351720) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 1035951066443415624) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 1044939576282251326) (lf 3440941) (lf 3440941))) (node (node (lf 123705863954589) (lf 327704) (lf 123705863954589) (lf 123705863954589)) (node (lf 99135754527527676485877828) (lf 8412634126500250615852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273269289) (lf 15704342614) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277151) (lf 7453223273088327909388) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 128649974185995) (lf 7674593214670058078230) (lf 221195)) (node (lf 26941055131685) (lf 85765531172892) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 126450683002934) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 738667313829806092) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 126453166161974) (lf 8560181053094384680996) (lf 14027202705)) (node (lf 12550824099) (lf 123155772080156) (lf 12550824099) (lf 12550824099)) (node (lf 6241820749) (lf 1026926274868215872) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 90169080840228) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 139646433148939) (lf 8560226107782356140102) (lf 15944730714125)) (node (lf 106115691323553) (lf 1144030862041055272) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134568226422340206660) (lf 9150539935839179931724) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408183) (lf 972891877848842320) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 116553870131224) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688581) (lf 1053936877918928940) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133265261609034) (lf 9371999954911015813216) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309929) (lf 1044936278015803404) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7305586274501646270484) (lf 1106053)) (node (lf 125355869642914) (lf 1144019866924613656) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 139649520484396) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 134705744666728) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 1026906486276390940) (lf 8191327228716233981974) (lf 112711552835717)) (node (lf 792728653582860428) (lf 837755296490635292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1144050653250650166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 855765302188163092) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 9060401224) (lf 855785095679164458) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 1116987273641295912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 123158187999296) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 855777396816068650) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1117021359777448042) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 837764092583657516) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 14227783764) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211591) (lf 7674512144379207122956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3441023) (lf 7969741118750436147220) (lf 1089541)) (node (lf 126455515504774) (lf 1008922871206674456) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040845519) (lf 1035933474257109046) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 747680009770287126) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433745) (lf 327687) (lf 7674701303260138422298) (lf 1433745)) (node (lf 11879702699) (lf 7822284264148849655836) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 8265060181606887161914) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121530463204868280) (lf 891795198718820374) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 84023517546408279781031942) (lf 1026932871938015243) (lf 1044939579503476798) (lf 84023517546408279781031942)) (node (lf 35738356211743) (lf 102260353220648) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062288) (lf 1117004865827602504) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211559) (lf 108864000294982) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749209) (lf 1035913683047514136) (lf 35736342749209) (lf 35736342749209)) (node (lf 126457663250566) (lf 9371783753541599313964) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394310) (lf 139652204838996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 7010456379322219577356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 112155286503435) (lf 7674755343157132083220) (lf 581639)) (node (lf 129204361732267) (lf 15033171992) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159329751184) (lf 13690830902) (lf 123159329751184) (lf 123159329751184)) (node (lf 974899) (lf 122058139721822) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 1144008872681259052) (lf 8560262115688654241824) (lf 3288604689)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005387) (lf 8634103149472806371386) (lf 14967005387) (lf 14967005387)) (node (lf 140204310388959) (lf 792721504474628128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404224882845061103626) (lf 1144030862913814612) (lf 999917876880851032) (lf 10404224882845061103626)) (node (lf 1144019871287689390) (lf 136347495497768) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15504007331) (lf 15301640264) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 118756383326276) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454621) (lf 954857684640038936) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893214411) (lf 9371864818334892130348) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 1144050653250650198) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 8191102043237306908684) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1269899) (lf 136348502523928) (lf 828759098526138390) (lf 1269899)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 1026943867054456886) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 101164466110476) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 1138742) (lf 8781695104366632828964) (lf 3422740499)) (node (lf 20669939732) (lf 126454307012636) (lf 20669939732) (lf 20669939732)) (node (lf 69825498701911) (lf 1144019866924679232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 1044925282631090212) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 15033491552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624272032) (lf 136347495612456) (lf 106115624272032) (lf 106115624272032)) (node (lf 13134568226422339960868) (lf 8634085144969901506636) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391803) (lf 999917873659625560) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 126450682740760) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 8412724198492798189612) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 8634112179761805312100) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 936825693676273676) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7010456383720266088468) (lf 1597573)) (node (lf 125355869642884) (lf 123151745351704) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 954865381221548086) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 16443179144) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046280383705464964) (lf 10469212171) (lf 738675005847797786) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 954848888547098652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 8265006138411358617658) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 972858892500008980) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 126452897726536) (lf 855785096081817648) (lf 85771907383428)) (node (lf 105015911276715) (lf 4832280616) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 9371972915721065496640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 999892584892186666) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 17046683659) (lf 10805829787) (lf 10805829787)) (node (lf 47833655337027) (lf 94563771793452) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643239) (lf 123159530176596) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 8781316788803793485836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 855785094202769428) (lf 4630683653)) (node (lf 57727649128487) (lf 14227767320) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 112155286896694) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 101165808181280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695883) (lf 837764092583575563) (lf 8191093047033168429088) (lf 1695883)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 8412670162993851039802) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007725) (lf 999881589775908886) (lf 1007725) (lf 1007725))) (node (node (lf 10604437638) (lf 13690830859) (lf 114361557975108) (lf 10604437638)) (node (lf 34638576148511) (lf 12482723880) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709555343520) (lf 1053958868151468104) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457321) (lf 122058139828318) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 94560953106456) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 15033172054) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 7674539165976971395084) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 116557561364504) (lf 8560262109091584475156) (lf 1630343)) (node (lf 102816082649251) (lf 1144039658134208536) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933395) (lf 1008922871206674486) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 1044939575409836094) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 112159246352438) (lf 8560054952304818077732) (lf 10805715085)) (node (lf 97318457409680) (lf 116558702215196) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899888330) (lf 9371981919621785370682) (lf 14899888330) (lf 14899888330)) (node (lf 140204243271902) (lf 936836692550746144) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537361555) (lf 125353654517846) (lf 1071984267011932264) (lf 10537361555)) (node (lf 1144019321196232862) (lf 1053954470104891432) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 59930430972003) (lf 15704342600) (lf 59930430972003) (lf 59930430972003)) (node (lf 3326257) (lf 936857583271673926) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880453079196) (lf 1053936877918584856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15772262603) (lf 8486457131592242069548) (lf 15772262603) (lf 15772262603)) (node (lf 136355080093924) (lf 9150612004428334268512) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 7674611223571009454092) (lf 3391845) (lf 3391845)))) (node (node (node (lf 24740957921293) (lf 774704907143184412) (lf 7969786155846221561878) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 1053928081825529884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200348022960848916) (lf 1144037459110920246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007269) (lf 909804099670196236) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 101166210383910) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 139648446742556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418591) (lf 8265096213702441074752) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 101166210940966) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 15301640199) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1117015860944044072) (lf 4765294659) (lf 4765294659)) (node (lf 1099008067021611234) (lf 125358016593996) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 102260353220632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 9150593961442522431532) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 9150639028225121796196) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 7674755338759085572108) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 828752501322055700) (lf 1597575)) (node (lf 56628003282983) (lf 136347495497752) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448519) (lf 12482723894) (lf 14027448519) (lf 14027448519)) (node (lf 15906676909) (lf 134704134160464) (lf 15906676909) (lf 15906676909))) (node (node (lf 253963) (lf 3624206347) (lf 7010528444612839030810) (lf 253963)) (node (lf 4228259887) (lf 1053928081825644572) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 9150449853951027707962) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307046488) (lf 720658412878430230) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954848892909928580) (lf 1138760) (lf 972878686393663536) (lf 954848892909928580)) (node (lf 104466155454634) (lf 123151745204264) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944728738600517712) (lf 9150639008433912496192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 891809492369981488) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 774704900767711256) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1116987273641377836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 125358553464916) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 6493929530858903093260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 9060024344) (lf 972878684514615316) (lf 11074084997)) (node (lf 1333122667527872548) (lf 125351037157400) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12396644407632502292496) (lf 128649974579254) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144045712696983726) (lf 1044925281758674980) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1433759) (lf 94563771711499) (lf 7674638256163890004000) (lf 1433759)) (node (lf 16040452263) (lf 85767678918684) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 9371900854828492554298) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007277) (lf 765696608175472666) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 116557561380948) (lf 972886383511928902) (lf 48930482233365)) (node (lf 106115691405487) (lf 12885426216) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 128649974693960) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 891817188951375934) (lf 3309867) (lf 3309867))) (node (node (lf 87046200935750735069642768) (lf 116553870016536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 1008900880974020652) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 15301640278) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 6493974566855176880140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9195012228) (lf 123154631229464) (lf 7969732112650693017622) (lf 9195012228)) (node (lf 8633913991695816810634) (lf 1117021358502264856) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 1117009263874179126) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 972891876976427088) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 123154631229494) (lf 972878685588357156) (lf 11879456905)) (node (lf 1466419) (lf 1144000075715493916) (lf 1466419) (lf 1466419)) (node (lf 122059885199514) (lf 9372062984415078187066) (lf 122059885199514) (lf 122059885199514)) (node (lf 1148553160883421374) (lf 747687707224096804) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6862900449933387776138) (lf 704523) (lf 972891874627551300) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1008922871206674472) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930430971973) (lf 8412670172889455689804) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473717) (lf 1071965572093034566) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 102258474139672) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 9371900847131911159852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16644907236) (lf 9150621011627589025888) (lf 16644907236) (lf 16644907236)) (node (lf 3539301) (lf 101164465553420) (lf 3539301) (lf 3539301)))) (node (node (node (lf 80999653353768227677749252) (lf 85771235688476) (lf 909828289865531414) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 774704901438930972) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109332) (lf 1117018059967332406) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147495) (lf 1044912088491556876) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 12482723851) (lf 972878685722574886) (lf 14161207443)) (node (lf 1573049) (lf 918828887084204072) (lf 1573049) (lf 1573049)) (node (lf 12913288357382309134366) (lf 9150539929242110165056) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244303) (lf 909818393321357350) (lf 3244303) (lf 3244303))) (node (node (lf 86321998758028) (lf 1053968765970890854) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 1117018059967332392) (lf 14161600707) (lf 14161600707)) (node (lf 1099008067021611172) (lf 128656551526476) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375425) (lf 6124985642184786214924) (lf 3375425) (lf 3375425))) (node (node (lf 55528357437477) (lf 12482723864) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260748) (lf 125355869110316) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071986469458690250) (lf 128658296356966) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3391859) (lf 8781559983183671934988) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p33516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec3a452dd87f61b0296dc199026d4b6606b92d780da02548c38092a5ab188414842c7853e033c1ad82c6a5a718841fe52d1833a14a40ea43b180ae0ec2967c0e5089d4b3635384caa59714a4964c19d0a191dee3e4877aa0ff43ec17a907e8f3f1df43cf47138dea205c389412b81d604e409552c78402463a94ec03f2355464e0389192a44b10ac2dc470181824a72053c701014d00ee01d805124494b1601f87c0a58702b405c8060a583039c20f80c4a57f039c95ec4210189016600e801500b14aee9228082954b2a3c1988aa4a5730acc1ab46fb81b60602370c0a70dc21bea95bc0550b460eba111c2a304451e6e40c879aa56b01c415780c4a567038c0ea5235814e48d409652b181b24abe02a82b101894aae0c6806725554ab605880c305ad4aae07682f5025d4aa605882daa54f491403f52a58852190a951c2bb0c851c1638280a6867b1b1419e52a1815a02fc16b529f8df6029a90fd21f04494a7605f86428fff207c3ff865ca53714b4227529986b60b323bcc7f50ef148ae00680a724561b8a94bc053034e04ca94ac1e7052504d602981348f2f1df43cb5245a48a029a949c1e704191bf637e80a6a45b0c34053922d029546960538441234a1bea948cad506c14a3e182836ea4c30114930528d8d2e0c12079c0f3026109261868248a50702fc941528b80d20922944c2c506c14a1e196835ca50b20b43b7c81f0edd4a0e05682daa5031a9c184527f81c60b6a93ec2b105b52b5640687828dd71bac3d6473f8e7e04240868ad48e7f28d408789b08dcf1cfc00687c90dcd08a61588228a4f71a6c93cc6bd1016207c40e423b84761d7c39bc7fb0e6d49de02980f302691bbe37787b6a4eb114429052738cfa1a6a406c80f10191c0e38180a6a4e31efc3e988308f63207c3d8526f82720bba936c2e305dd1dfe1ae876d8efe1db2935c1cf06e11b2e34384ef0d9549a617182eca4cf0b9419c8310a437035c90d4829905620a4909526588460312931c1a106ad49860f2820ca4bf02c4321413180a60694098525985c6496239dc24b014e48ac39d525d807e470a398c8070e61496e0d2813780a604da02fc051007a017a097c04b014e48d4097525985da47fc188525790561db292ac0c106ad494e1769251a4221a6a3a8c73b0ea20b22927c03d0f811bde40c86f6a43b487416451978cba1af48cb87fc8de71bcc365524d8de6484a925c72f10321cea924c1cf06e549060269240a48f029c04092458df6205c37a5243807600f40bf46eb814e1bac38246ff8dfe029a3c8c8070f211cce39987c90f2949060f18224a47f2e141218b36a47b00fc8d4523b80fe0b1c37b875190321d4291cc073246f10740625233a466029a384c8070e1148d638488070dfd48ce380870b0255486e0368179243548c615e922f80aa08a238bc7f50e2d1c5640c87148f1b205c3c6522d8e2a48ae40c86fca4531c8c0df522786ae0acc1b9522581aa016210bc071042d1ba63748732a44720b43f5c81f0fd5488615980d905ad487e39980a70dd21c0a10bc2b904bd083e1078015042d088e0f18222a43b029c3a788170df5486e0208092a433015415e81e50451461600b802b04191bce41486f31037206c35e476b81be0b5a1a8c67d23090d3e1a880bf069d1bc6378876aa3ff47fc3b641f183de07c433946ef8dde204a90bc6790d8148560438404a42719f490151efa3de1db2908c80b0eb7207c3ad46ed901a1bb43c1835ca41f0b0c1ae46e18dc21e9c21e520d818614323bfc6f30efd482e0218210a4131a24365520783760d7a902c77f0ecb20ac3b252038d621b2a3aec75d06be1bb43c15201905247fe4158758a3fb0bbc8dbc6bd236e1d728fdc12705f147e6170822105ed2006400865ca3ef1c743d9c80f0f6547d634886d8a3e7049c0a1470f8dde1c3a8f8c4a91d6947be4158808a3db073c29b51eb8dda1da417c51e98f5e1eee41587baa3cf0c8419182e704b9479638e91e3901e1d728f0c087039a05f28efc1f5057609728eec1cb010e05f28edc68f094a049c24851d98572096a8ebc2b704b9475630c91d387ae0ff23e7c51f08a3203440787ce888f111c0588450a3a319dc23e51cf8d120cc417b51cd8936472e22a8470a39307a40f38324a38f0c84192807103ce0ae412e51c586860c828e1c05100bd470608b802704251cb6164872d102e1d3a8dfc0b1018207521d4c05707511c2e3fa870a8b3f16542cf8672a37b02dc05e802ca37715bc8dcc6bd0fb246de407882083d707a40f58672a36b015c21283a8a36710bc06247c181ba46a20edc8170f81075e0ed80ad03ad1abe33a86aea36319d434886aca35f14ac8d6c421089d46ae02880df00b946a6028805ca34f038c1b482daa34b205c3d351a38d221a542eb51a1856a19128cfc41f089d0eae028841f0755016e02880e100b5467620f83a8a3371a0c25e869ca333198c36051979056206a8cac5f123270aec12f519183da096a8c7c69b0ad2463640587d7903e1f5a8c5c6bd0e921fec41151898cc6461e31086c0a30b1a6c3649183901246064158828a2ff1a04255869ca2fb19b433485b50b5e0afc1145179a2f2365c8bdc49d1b6d45e625184af1b1d45de341869c88c3117c230802ca2eb1a748b9c64f05d945c635a82e506560c3a118c1ed056e08c28b7c2210475) (ReplayFast.packedGroup 6 0x4f5603882b901894f4e30c8600a7a33aec2f28eb0a46b012c91a53cf83c209ac94553cd85a218840448292a79710642c183a0a793030c05880590455067e0cf80fb02654ea621293a8a78f068418d82b906994f1618d91d8a7870a2c16ec0d9012d0b5616e80af05a94f068f18782a77f02440c053bd86e646cc29b53bb8a7615a29dcc455093211ca9dbc455276d20c629087d110614ede24c86cb08e61ecc417412181ea057a08dc1210026046a9dac2b906a94ece28083dea763117423e53af8982120a9d6c42f0c894eae06d844ca7530df41d853a785e219642b653a581b6025a9d1c2e10ec60bb29d0c7b710414e7e3059358a73b1ec43eb85670cae11c29cdc4e707220fca9ccc45d09014e5e1968312a72b02449c9c15902fd4e46170833105f14e3e40287ef0bd91d0e3f48742a71b1dc48f1926ca717095419253898a8a17fa9c3c1cf06dd4e161eb84d6a707056426c53818f6611ca9bfc67d0d394df615c83528f531e2c3d4537b90161a729bcc67725c54dde40684730c9a1a729bac11509014dce2a4854700594dc62578473020a060420281ab086214929b7c45d09ad4db633484d695ab2b541af536b839a071c0625369821e05ba3a6c74d04ed4d9e24e9356a6cb1fbc402536384aa18029b0c6bd0c921a729afd2790d314d7612a831ea6b70b8c18a535980d601a49a85357a4f21a729aac6d306414d4e406869ca6a314f42f6526385720c6c931534f809a1e543c886e90dfe000c112534d80d610543e9534b80da035c062534980260832392d1dd018a01b40be41bd837a1c9403f5347808a084a95ec19d01ca4af29a2c67704254d0e2a585fea6833ffc2c58ff0a67f0ad499ec4230c814cee3108402a673152c32153378b0618a299ac2b305ad4cce07a819702e6057a981c6172605040e0af810309ad4cc616b932f8186112a996c0ad05ad4cae07382d6a5c3154c97045a9884214322d2c5a50b5219ca994c2b305b148b61c0837f0ce544ae03482a5245941fe83f912aa64f0acc1b19320a64b107c1d8532381be0182990c0e705b54c7e0138116a63b1864302531b802646a298cc5450aed4c5e15a82d2a62b0ad416b5313817e074a988c0e708954c3e0cd81d2a61b06a41a6530b868203128d9c2b303524afa395c1a92365081e0f0824b0e56081a392c6f70e494c26112800b07414bfe21792fea60f10ac1d851b3858246ca982c42b075d4c0e2a28604a60310ac1d452ff8daa4bba97ec2e3061d4bee93491ff061d4be61f78080a5ef02bc056834ca5eb07ac109428d851a1b02979d25710354bc614e85850e5b1cb411252298fa648a2977c2c10c891d460678750a5d34ba41a652ed83d60852975c6e50eb14ba616086d6a5cf0ddc1d052e58c360a4296cc6d50a194b0630c86c0a5771b541608354a55718645c2475185361d4294fc6a306094a6630d8292a4cf1af43c3835ea4b30bdc926c7650eb148ee14d826703c21d463a8824a8e571cac39e521f807a46a2904c8210fa2147a412c29d0466032c018826f10494706072844890571a9c2ee4827808205e496c47338e660e82412c0652475208e03292ba903f013490f46f38d621bca124c0690491207614f929890330aa495548178d6249321a8c6b106a1203e02291c082570614095405d80ae0172403c0572581200635a92588ff71ad493347f9808a08323fbc6b1241117ae35985ea8bdb1acc2f645e98d6617a22f3c6b30bcd052e033814a81070194041424b80d2092a0a6c0670299053e033814e8743013c1d0407f80ca01fa1cfc04f073d0e9602783a48747013c1d14227809a089a112c04d044904b6025812c879701ac1e5408180ca02021e6c06b07991b1e35886c6861f1ad418743158d6a0c52189c6b506250c4635a83108d931ac436446cd8d621b323fac80f10011da640787688fb3203c3ec47f3903e20723d0c81f0f411d1640f87448e37207c38d400d900e0032395c8070e551f4e40b929e8f13205c3f947878f121e1a3bbc7890eed1d8e3c487628e9b1e243a647398f121ce2390c7890e411c463c487108fa31f4c3e847bf8fa61efa3dbc7d30f6d1e963e987a48e3f1f4c38f47ef8ff61fba3f1c7fb0fc51e8e3fd87a28fb71fec3ed46e590561b923f4c82b0fd11f8641587e08efb1df43fc47cb8efa1f2a3d6c77d0f591f263e487f68fcf1f243f347c78fea1f1a394c7f50e511b8e40c86e28f1720643c546bd904e1af2410c8250d79207640e86bc900b208c35e480390421af232ec8050cb91ff6401865c8dcb1ff432e400d8dca0032371c6e30019088e0268222a56f107c95b422980aa08a2365c6b10d95477e03891dea3af01c48eb51d980e247628cec0572339467e070919ea35f03948d7409b80da026a04bc06d012d15e633b857887bf01cc1ef422d80aa08b2115c055045508be02a822e84c701c4131425b80e2096a12ec07104b9097e038825ea32301c48c8426180e20982354c6750d514656038919480c30144030409580da0252049c06d0125026603680988267014c09945778cee15da2bfc6770afd15ee33b857a8afb19dc2be44838cf2120a23fc67908fd11f633c847c890319e424046ab8cea1aaa356c6750d59057e037815e875b015c1d643af80ae0eba8dac37d236908c602a8230a5c7187436052e18aa200b296fc75f0e93)) (q (ReplayFast.packedGroup 6 0x148e29188991116211c33a86b512a624fc472885b09c201b40378271035605f2472c6090d81222e42385231112148c0a0806d118224fc488888b125601f41c58fde919713b426d489989da21ee039806f09b5148e47c852290bf02d4424c023245d148e477807300de211c26d84dd09da114c465888b016e02a4039806d00e21124291888712822494486807d086e3f5c7f78243071a21ea291c88b0a461ad442f84e11091222e05b80a900e601b444c485f90be222a44cc44f07fd21269d08849277109c69eb852080ef23bc42388cb00ee0504138889911ca2534121860f05ca01b4010801100e213a49798fd102ce046481848e5919601dc13888990d6a01cc03888e5128225b4274930312d6184c19bc6bd0ec60cda472c8cb00ee09c444c807300e201bc47289492606236c4a289250c2613ac80a84db282a253a472c07704e2226435a84e911ca1a0ca0387f310161a7425b886891cb232c03b82711132236c4728609127213a435a86bd0e42050405a80b300fa40541ab836f035650f40b848e580e601c403786050cda137246dc07300da186420148d38ffa215e3db84708803139c9ab427191be25ca03bc8cb00ee211c1384337840649a2138c33700e601bc138840109c2215c8cd84db09ba202449f84ed08a61eec8ed44018a1e1ad4a1488d3095e1002469c07300e24014307861310f725249818944880306ac35a807300da23943e88525086245dc40587f30c121854200893084e3050419b86830d6a01b4038888709c212bc34e880b0eb61fcc934827104da3f42291c61512610cde28788d310f501dea0488db2812139446586b50282424403b86130fe6202c4239177094624fa19ac6450c0d01de34184e50d6a01cc036806300e201bca2388210fe61f44405919b0d3a128c03b895b2606255a03bc2e509ca090c8f5909d20da3f448888337066a01dc0b293ff0812104c291544780e601b43048615080624c2a04c8cb02825022a22c6250d91502627284af11ca1edc23381610d6a01b40108011021e047c239864d0d3a3e14a04880a91cb1ad4409882122ee2392803c2ef1f7b1d8c40a869c9f5f04148034f999f7a3ebc1868f98a83701b40388293051e187ca0d54438ad251063ed875ea87f0b8408482eea0170b8417748df80da01bc80548d38d6a239446f88d3200e236e42388daa87b211c424543ba3c649a21a8c33906a13e66036806f1f323ebaa1bd1b724d14dde405875b24d1406629e8568a02b01cc037850309b53ef603890151f7a05940b390189f7b405403680711f02058c7de500b839e05f2803c4e1095e208440187b726ed401642b88db128249e48cd493180e601c430786131261050647c814091f701b4010801100de237247cc06d00420044037884711bb04740bf45eb848617aa469c06d00de21f6082817e82830504423c07300de41620a0c8490282234c423887b11b60b8c17787610f6e13a4a1a88dc90932124084810f10ad212641e810d110d0506039806f10920504274887d107a0b9417784dd09b61d64229888909da1eec3478127093e1242424c0210022045c848807100de215c47c82e505de1d643b2893f0d1e049c80582f8828300840088117015246a48488141107a3a040938888828300840088117016a008c91780a923524244a1b884905c20bbc3b0870f11f606ac1b281411d1e0bd474348fb80da01bc802812711f540168028f7702ca401a805d00b061a4012a1cc68f23f550de0108011022e02d405491a9016601cc03784db09ba13b422994370a060d5ca1d943910e550eea19896928730ce4747543785ca217c17787610f6e4ee4239885b8962216a42fc85f2866254aa1ac455093e11caa19c4e90d1e049c24f810b092247a4239543189c6200aa17c473285b0bbca15c7630f7150a6036806f02f9416622e84dca0270044011820c9f33404c17a900520b205a47cc50918166008409945938b2619ca809c06d00de424480981691f514bce35a92f30629509e036801100e2008c3609425a68a0a52a11c60f04860c542f494218fde1dcaa0fc8050fb6159a80ac06d00e201bc7d5909302d24052a0ec0b501520b6aa0dc0110046084a49ac2f90de21a6a498c935260624c2a06c6b50fe5501e4c5860f119547ae35a94069f8325ec305898a9f5f01b40378fc11f5d4076341941a9f83503480e81671f8142568f5882e9f5f3ebc84a541b85f223a634e86f18de22052472c07300e2183c30988e511d150662278400a82f0b8c8fe541589da0ce440b48e5a6062392a09d24d05f11bbe3778472a8231fd4417540f816a02a416b5381a702200a80bd3a108e13ebe80b81691f5d50360b181651f0d502e5b08b51071a2d0aa04c75b0fe609c417954078c1e090c40d9257061d50160f981f50ce5500e33981f50649500628680ad08990b4e1b482d2a7ff03b491a53fd8082036413e8096a7f7068418d815ea7f31a1436453f781c64fd60cd80c4a7e7038c9f8c19d01894fbe21683aea7db0abc16b53eb883e112a9f4c1e704b54f9e0cd82b306ce0d32891c36906ca448a8bac35f0f021e0c3ad880d22e920a64148808a31b463434d53e58a7a15b29f1d3d5018a01bc19253e187ca0f8c7c453dfa4f245da9eec2ff0d593e862c58fa0a7b7011408e414b831603b40a553d985660d329ebc7d11041) (ReplayFast.packedGroup 6 0x20248c087bb24061b1c24782a905ea103c22d9232a8b302f405583f508953ef67de926ca8af112ca2ac61d0bbd47a68f4896ea8a7193c1774e9990161d6c805479380a2015c74980511d321e4c41f884b09963a5a3c9c05100a63a043c98e8328963a5c29388eb91d63a52a25c13d091221623c9c5290a563a5c1dc8e948e171e4c3c8870b0dfe000409651e98a1e20fc8f4944aa8a31d7ca27c737047951361db8f4ca89720fc7e880bd0156014422784cb1ecd512629e860b0ad1408e8118f06a88f177c2ee85430af950f605d80ab0bbe187c16b45b78eb60bca2d9c5b70cce16caa0ac0b901560762a04c1851eed501e32d864f091d4ffe18c82eaa76f19f436353a787ae17fa7e8c83f1fa247a625c84a112c53f4602b91e900a23f447ac53a18c42024420251e987720ecc0288fd11e9d44c640591118eb60bb283dc20124d1401610186130add3f4641f84ca9f83015c02885c7073a3d724c0c6910d55216e309885a907f20fc435491780a23cb2475c05700a23a4c1d98e9091430144888483f914225744758127107e1a9c46ac05300a23aa2453c4e104e1228641f88a71142235444e805107760ecc7a9489d8d4a015c02a8051001e007477e8f5d113a171c11a8ee904263f044c0489d80a2015c029889d1d5d235645380510d5644c483d83bb1ee5228646a805300a2401402a88a11d45245630f86c09143014c028800f003a228411089170d263f0448a821304023a82482c10d08f120fe9d0884b017202ac0288f6f23d244c4354883f03b2241476c483f80a6014475a883f00aa014478180531d6a003c00e8fd104263bb41198f2306c63d1417a820111c14e86028884b114e015c7ac933987663d3a975d2eb05d93f462ea8fd092a308cc7914913a8820bb2487cea702763a2a453c8a71097212c48989510976243a489c4a50952244a425c85d1096128442c5131817a02e489848a7914e02f40558051089e3d9a979c05700a601447b78eb709123d6a8f5c48912b947a605e80b90d5a44c6348850ca1e33cd409e8ea8914f02f405c88a70a1a43c2888d1111d1a014c028911782723aa2888c0511da1443e00d800f023943c602889991ed1262e270898aa13b043449e507f8b6a4ce42db507b80ae4502837c3310fee0d74836c7871065408e1198f26a013003c00e861d0c4208527ebc15902f52416489884b03762412453c8a71332014c028883f1d65229e45386a70d2202f4055844f1fad4016093890e9faf015c02a8051001e00747eb82131f823d5c7b58f010b0e26027f7c0bb01560b6a441c34306e120ee441883a9faf01447eb8eeb00aa014411a8f009faf01447b548a7817a02ac028844f1e6520fe41f889d914e049c44e4fd191aa088448b4fc180ae01547ccc5430b69266605e80ab089d262e22a898b23d2476a4c5c10d277125ce8d4896d802a48ba4b5c29d103d25a6336867103ed25861bb83b5073d256e0ef8957855608924a9c47d0239253e21683b0929b152c3034949818202c40ec494583e248ba19ec195055a0cf24a0c04b03261c0a49fc365063d24e61c28672926303fc099492b82ee04823a0c24b0e821df43144901808a15f2477c1bb15aa1a7a467c1d1088a14d2463c4290bee0e141ef48c18d021a0c63548bda6d614d244ac8050fde179a429c853135a043456848538212043c518483b9076043c429488382120434441488fa046409c244900891131a5436b47b5871e1ed423a86570cb615b4a2082ee8f6b1ed43dc87db0ec64e9a443c65905e121fe29e856690ef1934327942e90e719f434c486989c24eda3f0c17d02f6010404b47d587ae100a2c7c62101220a4a19ac61303fe0b1413c42fd86620d7a11dc869120201dc0a088730d6a23bc459898505ca088411d82fd066a176c35542fd92f626144598fc105fa1f542c6c20127750bf64c2898b0a7e02dc05a86410d1a22cc11087650fc21b942c6858f0c4e26648fa832905fa122c4b0423b80da01c430f8293052a0b0c0fc823b24d121ce05a8023245e050405b807300e221cc2ec93030c8223bc45989851316088487890fb0bca440a439c869016a008c917814111de22cc4c28221220121a643488b3130a171c48f48699202050484880b5016621a4349869506ae02d4011922f016e01cc038899511de22cc4cc907f0b960ce44bd910f2606262c32185e5226121a62dd81410d562654421c8b30b9e247a41ec6930d55148e40191e305d9046683790f305ea445a03bc901028223bc29188df00ee046446088430d5a0cd441e88c6908721dc039806f098222f44218455119650ca41ec5e1016e02d405986930d2223143238357119e189c19c91308233050446f9091023222244348895048601c441e812720d921a6444807300e24c0c19a888f0d5a1304443883d10fe049c1c7907a8233050442f88df10e624ac1218869066a1ab42608118866b02dc05a807300e2199c34986910669046601080110232424405a80b300e601bc80a84db06ae14a47cc486980e601bc4ad884709b613744a484ed08a650cc43448738672211c039806f202a136c26e8969129e13b4229943310e524ae05a80b300e2443c80a8356924b13a4085943480ef01dc4ca49118d1a14fc8cb490d86521b6244cc4e105ca0ce48f5488b84de3f42291c0770a46265242dc1ff0add))) (q (q (ReplayFast.packedGroup 6 0x3d5c00d800700a63abc0758f2f1c3621ac0938139024a3b542948f5b10961b04111861f0bbe104a111c40d00aa015c0288efd017602ac1138223053a0aa478f912305b1088e169805500ae014477e80bb0092007405386ff0e2e1de439882231e26096c12e830b0be23d7c0a7833d1d8e0c6c79f42d38176015c028801d00d201ac7898f550bea0972113c0bb0156015c02880d305a63c7a111c1e30546088c11385810bba3f02425c6a70825208e00d805100ae014c757800710463b5409c886a9047014402b80531d5e14ac2968f5b090e3d623e5c5770df319b4240401b80a2015c797805100ae212c7ac84cb0d4e22744354007817a02ac003844f00ae014400d86f59e5e13f679683b31e65006e00d841380ae0144077c0811e923d5c1e08f5c810303bc7a983b31ed5006e4ae92cd000f257400380bb00ae014c02880490a1e385400d808112aa104c7a48ed51d5e3a4c29681931eae209c2068e7500ca03341f791a71e3e0a7421f441392aa014c02884131d223ab47698193091a14b436080ef1e9a209c4938f531ce6033437a80311dce15d42ef441380a2104c29683b71dba1a9c4aa86c109da24f2209c3770766105c4aa850f017a02ec028804911d6384476b8193091a209c73c91a71e42104c3cb87cb074a13f42c0858b0d8619147b6441380ca0a7406587048103006c4ae805700a23cbc7968ed1076614b4799401b9c2a143c003805700a206242098e171e5e3cb420b83b306ee3ccc711801b104639ba00dc6f9017a02ac02880490036019406480330e0a0aa4151844b1e563c341f0808102c205949fd8ec29c47014402b8f2f00a63aa42468417017a02ec3cb87cb074a13f42c0858b0d86191479d44139c2a001c4aa8e2300ae01447a48f731cea00cc0648189035613b420985349ee706ac27688230a693d9673a88239eca1b02209c6c1017a02ec055805700a2012400e844b07c2188430c83f504ba3d5478984130546208c13482d71e3d388e4ae80071c46384a7b2c0bd01563c1e1fd844a9c23014c0288ead07663aca475c05111d52556028801b001e19e408e8e10927b3d9429a492780a219d435384c11ea624f41c7838b12aa4b8c4934e1380a601447098ead07660edc7598eb90d4e3dca70ac95d00ae01540288efd1dee3bec1d983b71e023c1c353805100aa38547b9c6c11ecb02f40559456810709bc0414f638a5a26627b0c5430aed3c96408869e8dd7123442c443f8dd610fa78ec3631fdd3c5e3b182f29e231a0434e4edb8d364844177495d800e015c029805112ba3d647118eb492bb25740034eb7877a0f0c7a4495d80ae014c0288eb71d5e121c4ae4eb7890a257273ecf2f1e6a0ed47964e23891a2572710c1e3103d387e15193ce9c3b51042b749638546490222dc50306a9001e003805700a2116c4b18e199eb23d5c4b5c3bf1e91258e028896312cb4ce47b3496380a2235e1dc83b51e9921be414927288b702f4055845b089516267ae83b51ea5116e8f4800708b621bc2c4489b869a3cfa437c05700a2388470d83b51c31162646b83e10a5602ec055805700a60144024801d11363d6475a8ed91dda3d3c0c280390d825164310861907f63d8c16b825d1cf61044791886f01921624411489b91ae14ac4b186c100a2015c77480551dfa02ec055801d0c4218641fd82d704ba39d478f85890466226a4b1c0bb015601540298051076a0ef477d8ead1da63b9c7a981df030a1b04a2c861d0c420fec7a585db05ae39cc03584110b023c7406488f1846625aa46bc00f003a40249a286c090e31a44354486f80aa014414e829b1de51e4e928900a8b1309a41378ee0891f18bc36c445ba5e62572003d1e900ae014400385270a5a3cdc7ad8edb08b63dcc1db8f5088b7014471186a708b63c94a1e86c088b7014c0288eb7030a388c05e80ab019e112c7a886c107c2014402a8f05053a015c7ad80bb00920074a2c86210c320fec7b2825d1cfa104478b803304d2208a003c051000e116c7b483b31ea1116e3c991e9000e116c294848f0766014443785891e5921be02a80511df516264378589015601440078f530d4e177c30e861f0aea025c77380311ce521be02980510b123d4c7568ed3030a034435386f588160144024886f1e2201a415187d30dea21c42ef80bd0156014400f800f0c3a187c2ba809707be3b9c7398f4b04d60f94041486f81760074437825d10e3185c2ef486f8c3e177a2c4c01b001e485c08e448f80a2387c360800700a23ccc22d8f6b0d4e5154028879323d2443c7a6847b0a52014c0288eb30036003c08b848f0b12134c0bb884d9ec20fa473c4589817a02ac00f84dd0fc2186c1ef448f909a249c09388d688b70144077c3bb2899001e02b80511eae001c1e08f48800f014402b8f2f1eba1a9c8f48f5b0a523b5406880531d5e061402a8efd1c3a0124281848f08b6258c4b2867d24e6202c404918124061b1c15482f5081e04bc37f800701de03c439887ff0b12089a22dc49700a2015c0298eaf00aa3bf479791e91eb614a476a818501a23d74353850308b6049c478805100ae014c757849700aa3bf479791e91eb614a476a818501a23d74353850308b61a0434c880b10121d6c3dd940700a2015c029926f1d5d123e02b805100d6019c7aa84d31d8d116e024883510de2164438868124e6) (ReplayFast.packedGroup 6 0x51363ae900aa34b0d0c8d251eb8d6247aaa25c7f31006202c8f194530d3550f62ea8543282950ce8e484729ec317547b054258d4e3b42a0ac6930b5d501e8f182f2a8031d6417653f78c4e35529f2c6271bb947c609391f0a7af189c6d349b5821e04344da4a15896228529e7c4a3097234c29dcc5b71015268e087810d13454e3e1008b86a58f172c9635389802e084a9b2c65f0d814d661688296a68b19d43605339817e076299bd35b23fe49a2993c8290d394be61968cc4a5e70e3c8e652f1875216e2256c4ad093234fa74cce9922ed4b5e3dc876320154b4656a9176a59b203493952bb95ea043c6d65241a3c60bba905c197018947ae3f9880b24e547a61968800a3cb202c34c51df8366281a8ebc10f08f24726a1582f29a6f34dc2508d8c80a7115402951a783da0adc13151a58dba1b6c34a878ea32302bc0568263004e057a8c1c6910db544ae25684af0932350a50ac4ad09322852887d10f15e1448e0f38212a21f182c5754fef8d66182c7f7509d88e6402632d82ee9fdf14f49c74fd18d6219f49ab4fc1a4f21a7a7b9c68126ad3dbe251935691df12f44774f6d831a44aa7b2c6bf28493d8e06982cc9eb71084a004f2188324cda78ec23725e11de6305877885b3186c16c40838062020a4b9c2b112e53b0e06692f89c470acc9fb4e1b88aa50ca124c2a504912076067881c83df07bc116437988120de21cac2b10729385e30593e49c2b0cc43fb4e1383524aea49dc4e12771017606f805c922f185c9c445f98bf2477a449c2b723211fc62fa83f9050a1d2a3a6c06500d2224c43a874d11191d2e49d896f012d0fce48b861712f21fc4032806b0c1201a430d88c9040609dc3a587a507e60e3448e4e11a392482a4ccc3df00560e0c9c1826092df005400b896b84ba030c1ef49618dae1b74334831b09b125760ac84da92af05644aac4d90ce20c9249ec06700d24d6a49dc0af0162097401583de922f245c4c4492d885e0aec0624917922e1acc30488c9100a0194034874904ee07f44584927a3ca0bba48bc6b30c12187c4bc936526b123c6335831e91d70b0c1b848d5840609da450c1cf0a6922760ac863e90d7079491747f18fe2187449b47f192f21824032806910d624dc30c898911921d369ac82030e9a1fc2435c621126d2176086943490b3248c49693af1275212e1a186d890770ac41174837804e004c109483583ca08b2411c66f0b6920662a286170af11ea606d80988f1f10a415d85fb0c811de61c893e48e4f1c9c6fa86111afd1c9e306860b1aed1c1e52a8a2b072228da375c391071e2d0231fc45d09b118f60d181208a9f153c016437986f20f8c1e54525864a0d5a27ec59b129d116e0f691d6886b037403043958b3a08ba01cc0390782158c1ca40fb81f604c2209c6190aa20f542ff4393872607f41008a86872729941018a74867b18f4061863e85b3095414842d3853e034c8d24227877e0fbc01980cd08160ddc11389610f1e1e443c587ab072612c421d4227877e0fbc01980cd093e12941c987a90875088e24f84a509563662097c061238602c400b83a8810318442b3405385c2465a00dc53b0b7a1a6c40587d70ffe1adc2b3400f8b16255a003c01b000e003c02980511d6a0ed4756401b800e04bc709800e800f006c003812f001e041443581390102070e9cc84c8837f05d404a408180a21a9c04084311ec606fc1db8ed2837f01447b58f631db906f636391830d3904ae0ef88f0817b4f5c29240b982d2015e06481bc809319dc360401b803647ac007401b801e015c00d839b10b1006e02b8051000e070c41a8ed900aa3c0c097800f02560bd47a2804900a23b647b3801b0a6e2172024c18500aa014478180eb017a02ac02493271e460a7406780a7246a1ca424692f3089e02ec05c850f037d04ae41a818500a2015478180eb017602ac024812b0e0e088c91980c9019e39ec7918f4f06ee00dc1138f1504fa0b5a111c05500a23c0c14e82a91e463c747a241c3801e070c02889648387015c00780bd0156113c028852b0dd63dba02bc051001e001c08280b9015604e476c8f4f07663d9c02b81d90a56120c7b7848d2139015e08289990906015a097c00700a204bc0e188d502763cd20e1c051000e041409788a1001e245c1d98f631e6504be028800f025e13f20dfc1c306b2116a097c0bd0156113c097800f00a214b42958f351e6e121442c412f80a2014c754800f1da2512c42c8f35091a149c79b4057839e20ea00dc50f05a5003e02b8051000e014c70d8f2f1d5e03ac111812f1daa04e40c2812d0e121c9c00d800f1eae06fc0648f64837f143c028805700a63abc0c281391c3606fc0b48f64801f143c028805700a63abc0c280eb027204b438487271c3602ac00780d1037e05840b492d71ce90b4e28b8fd0844f01a40f186e2825f015c02882271eb2014c75780eb05b204bc4cc8f56825f5054028805700a63abc1b28f3f0322015477e83691e3e0a7417a82d301a60cf4097881900ca3b1c0ba8e74867b10d44b742d980ae01441138f590a5a014c757884b01d60b4c0e7830885a7015402b80511dfa014c75780b901564b440e981d51eb60da41b2852d03263c7c79f8f57053a034c17a840d106e04ba113c05100ae014c757813b10b1088e028805710463d5c111896b1eb1088e02880571046)) (q (ReplayFast.packedGroup 6 0x740fb82570189088e6cc912b2ade28e41118d909b3336648bd958caaf3561cabc4d999b1236642538d32ab1f01bc0119520ab1b353424d8db8ab17109c21494c4ab13109c286558781760972ac2d52102f605fc00a81cb012d560eab68321033605eaac0c321064601c4ab249db93b612945f5557f80de01c4191557d815202cc0ec9428aaf35594016956782aa548248dc91b095612fc69e491b942e129c51e4007800e246aab2c2e705d200b2aabd5572aca1174423889d02b21424285847d090213b426e8497020a0f249bc83df0056548416f866b2ace55e419494eb2afe0bbc3b087630fa233c427186bd2afa147aabfc2ef0ebe1d8c3ad87a30f020d7c0d581bb02fa01d451584e307e21af4abec6b32aa955ee27191fc98531a743418681185155e68f38323015e1d2cabbc1d902f955d6191832100e219acab3549da93a5572ab9c34306dd55c61a1928eaadf128c25e8a42aadb05ec0bf80d703b14d8640a9360aad7100cab4c0db089d5596aab845d108e22740ac850909021374082937907be00aca9082df0cd60bbc3ac876518e655941948db72872293aab3c3432acb479c191956385761b62ab0c6810d06318aaafc31f0bf219caaaec3430db5556e265847caab3132c241555788ba211c44e815909ba109caa4850ca9d753ac306860f1795555621b8d56979b5554306860f1799555660486151b0153be12094eeaaa7072c1b8554788a6196caa3555183fa0bb2aa7c45308f955362da85b12a9710b41d45549817e06a48f35547a8e61202aa2c1eb0419501ea038746aa8705fc0bd874b079e4d2aaa0c073084a524c46e80c490fb200c40291e30e920bc413b807510f954fe082953d835605eaa9dc1fd297d0d863f9878106c1535e4ab896b0c3a535aa75cd7f0c2a301a3dec75b0f7946968d294eaaa7337d43098c06a48349043248655200d54de9399111a31e202c32c9110aa6b193c4895533820a125c9dc869eaa63302c3098df8aa5f1c7439091e30d7a1954178552d89c64d5aa95d441277554a625184b91a7d2a2657486131511549e10182011609513608481b1289954968f18886aa47080c1008b0ea9f7548433585b929f6116c15e8322aa430c9419082b904b9547e9ef8c80aa3b0b84803551b824e080c82e5159886e147a1dec3c507860ef48ac49278cde0c7a0b7c2e10212249c0b75519a58e2be2a8bc105201549069ab88030c9e4902a8ac1fd16e1544ea6c8e16aa23182c3078a869767182c5d9550f820a1202968d44305e5146624b950d2015144619892d10a3214441af906d0fed4b46198917725a2202428a91810fed5426a8484e309ca2b2aa86c1050905542e2758a72aa1335ac2758ae0aa0f1174a5dc04509014fe631394bb24464fe2376c6ed0d354636305918d10fd5416a5d92230d09540e30987f2aa0321fc42bc8570fb953fe3e48794a9fb19aca7dd22f0b7153e60868472a32f15648cb51738ec645caa7bc61129eb0e4480b54f3a45e16d2342c6270d0a1b1a9bdc2e10ffe4deaa78c10d28ad2fb600b91a893bb2e845f6812713b953be0a38322a9db12bc6374bb38c1e2eca4ccc1fd16c125ce06f897292c3255c4cc842912c153ae1a188f088f350b423c54e985c20e4c176412b82563dfaa73c4550dc953961008b10a9c7056c1a584d929c319a436d54df89c22a6aa6ec2e10d1a1b92907c329241d536e1008b00a9b3510417954d782b213643368671238e15f2a6ac7872511534e96b893aa9a304344d254cf840653368989176a9971a7440587d70eb6385c23782f2a9930564a5c48dd810e2372a63d42d10b905b60a3816ca98b1a4436b54998cfe5262a61c0430135530610194bf85c20bb249cc45508e50e0e1c189389e2f3c5c35e54bd893a12bc6d954b58c1652d2a5dc53f0c4e179a4b5c96b12de1d2c0ac88dca973466426c53a3a7461af2a5bc76305e135d621480c4979335d43098611179135d65fe86151ae952d6307860d178d52ce33484d892d7009c014896aa96312bca57c10f28ad52b60db9266a9570cc493354a58fba1f7c3b187b7294a0bc2a54c4af28ad529e20e852ea8af21dca2b544d86625132a52c65b08ed528e306860b1af1528606d8094a423484434c549f88ca057426c549d8cd64712a4dc41d07bd52662de869aa92f1d843b187b70d7a194c23b5009a01211daa4ac4ef04e1524e1be842507bd23c647886daa37346e42b4513185c244c244ac6b30a7a182c44a549180ca019c7dd8fb3287a019c03289830462162c7d4548f8d2616e2a46d26d05de0b8460d548b836e06c45245489a7721a72a43c07308c211f28efd1df15615216a428d45097e2922a42c4b9097a2862a41c0c106a926c60db89b0a8f751ec6a484bd1435114629084510d314d4e33e9352a903125c23e547f81ea045aa3ed3330a6551ee25c84a71b6924860038920a5a30cc49685447a88e15fa7b7c6811edd51e60a3935aa8ef00a400b811ca8eb05fca39c10505dd51c622a87f4a8df0b84178546d821a0bbaa35c2c306c14a46948869ca8d3128c6c553518c164d42a33c68906621b229b8c80b10261ec43e89370a8cb47fc97e54638d6a505aa30c7b70fb9517e936921124e54b36966882ea8bb12742598d40a8b712bc8bd5459a016480436454578d3a5156405875b0f624272a29c497285d) (q (ReplayFast.packedGroup 6 0x1174a9c86232b1e0c848e383252a424774194834108b6095c1e7895d09da10bc215948f122220c4af184e12406367462c8d9b105e0b845e649119bf232046d18df30d660b8427089108feb550c35895db107e19d402981592bb21b04229866d0ce21174ac78321238e0c94a9083290682116c91184e10c4657ac8ee8d8d18b6095c34386cb05c20f3c41787f512ba14ec217842b291e3692af5c159064a116c120832106820ca4a9091c72b1e19d436086090c46477412b83cf12ba13b4217842b0d9a523c9eb522382b220fcaec8671064a090419083290cea1b0430495430d621fcc41686cb24462f9c63495e984060b8443e522382b20c8419486b10cea1b0430487f3105a0c941208fef079225742769222abcb0b8434787f4a8e30b843479470aa87576c41f80532bb219a4338845d08ca0564a90801d064a0c841a086750d82188c8ee93d5079e25742768e072a8613846d755438d6619d436086092bca561435681ab092e09c2418c0532bb6578c41f95d90cd219c422e846502b2548400e801506420cfc1a08329064a5614af2811d03561ab4aa1849712ba13b44189202abcf067c09a802705d25482af2c3212a420d940139584a4471b2c3fb8c6a8d9b577c91186cca00b16ec8025539aa72183c3058bfeabc71a1c3448c64abc3080c43e52019c2a4804a5f556d82f655b405f819b23cd577e29e85e8a80f080ca038276abbb0804ae65403a8065482aedc83f0e971d2caec496b82b225ac26d55d982b24e0c26e912b2b11575e2708d9eabab13845ed5579865255e2ae9c3d32ac91d2e22e874aaba30fe40be483fab0e20faae7c20116195736a5f94412031572e17095bd8406567648990189a6f34dc5a651f381ba06025fdc2e7062e56725d8c53f17f520feade86910cea05645d8845d113a211c26e937509da0f4c41f95652b8d2ec634884c527b9229eabe860900a605643a5958309ba4e0c16f82e907f213b4285958502fe06ac0ec8105015e479c19488a7176228dc67cd20719eb4f041774bb199f22ec467a820323e60bcc386c75b0e1957268fa842f2305571eae2958f2a420c941908015003a009c15c94050696031422e88dcab8b14241e784daab07560ca9051f3984e47cc50255c38406148aae0c1fd16f541660ac90588f6b080c3da55bf8d224f72adec0532b7719d4ad9c6230d812f26a5a8bc8ab5351842b7550187225402aced1f505760972342c015004e1a12a16c10d285956160bd817d2aaf010408e5555857e251251eca3d1a7a127c50b54d78a2e0fc2a6ac0ff02693ebe07281d9089b03042264d378376535435e4a3d893612d451e4053aaae014c9bc815929ae34dca9095851b2300546c84d3782b219c417484dd084e0f7c00b8685823a5642029c6852aae56740298bc5898a21c23a5c1591f5d12b621b8cea80a7555c5e293792b52111ca758053095a1acc35e87632b6634dcaaa8a150e9556b624c8d40aaab10dc5a68c412a762f0269bd4eb1a6e1d2c724cd8f094234e269bc4371a7112b6ad68d7f2aaa397c2568d3680a7555c5e2868526f256a42ea94eb092e1a9c72486b30e961af43b195b3086e31046aa8d4100a634e2724d5a9088e56b46bf95551c9156e62768329230556de17f8980ab672f2c627953b16b156b6a7586bd0ec6301c5c2953b190d014e29f868d00a5569e239953f04e15676aab815929ae44ac9da86712b2b562426e53b5864a4ed41905583802a009cac1558782b255d2a63c10d298d3ebe33884652a420054ac14bc5a6f22f14aab8de30d663ebcac34bcd8d6214fca8287f507922f32ac3c6bd0ec62fd463982e12b393ebe9bc95a6979b114c26e46c781621432342d3792aae05645e6957529ae13b47d78de91c1253ac0ac95871b5a13843f9882d1c0a382c64587f70d0a1a241948e010d8e0c8c190862508b619c433585b9292613728bdc7f3105a1b1a7d7d557179a535c276937922f60564a7595572b2a138425795ad0d6609c40d58faf02f556b625784e102b255d4a758fd11c0d56566b284e322f256aaabac3432ae945ee9bc94eb2b2a56b46f18c730d6645ec9ef55adab2a4de4ad24bcdaaae4de4ad68bcd2b6656dc6d6474b8fe61f340ac80bd0a3e06ac276817d12aa1d2c26d55b789c238146c18dcb0d66126422a90170716356aadac35523cd382635886b31c1156cead68de8ab5f109c1ef55ada6f2555ca7595ad19f61384257896f2b5d56c6082817aab5f12bc27094eb2b2533ee8bc94eb2b3e33eaad6d37929d6555cab095951ae2139c8bc935712de1acc68655939a3a564c6194cfb92de33ecac98c2692df05649209361020a1e1cac8817b002a06aca90835f0ce20ca426e896f064556ae6d4959318b956a6270959eab4f365cad2c4e71ae1535e0ac94d709b5568e35987f2ab4313b44ae559f89c63592a9ec1472a79567617681fd16e9566e17091fc83c30784006873d251553c625b94f0ab33150c2bd53678d024d9aacbc4ed0db55656aab8d96ab271acc9ef47cf8f9e1a72ac8c17b02fe035c04b4d279a4e138c6994d6fa6c21d8c17686550c9e4d5a5e2cd6f0c1a183c5e24d6f9ade18545f9558d85c21a0c17b55878cde1524a90557986420c8c6cc82e72af1560e08e9582aa930b141ae512b816655226ccc06f003256026c8c027023928e6ab2831e84af) (ReplayFast.packedGroup 6 0xc7a0ecc44508860312029c01f2b1e056428183212a42538c4ae8349003a25848f095c50189007e00f8bb5003e1d2c02981d91bee1fd42518dbc8feb014c3a5801f03b237dc5fe8c7b2b8253320ecc86103b219c43fa41d99b76007c02995d700a6007c43e88c303b21acc0ac8321065254e4a8f881727be13bc632486190c2347c6dd886125d5230ea5e946881570b8405593de90c3076433c887d0d66007c029845d1b76211c16f866b090204141778763102a230c8fe84e310c233dc512919b18952186430919b11c1230e0ec88470cf2007c029860f296a230c67b487d80a625bc00fc87d0ce233eca40801e8c9f274c25f8bbe803f193c67d801f10fa0b7c338956109020414803401f8e96007c4c6952914be12ec6ac498d99f6007c43e898d05be19c42408105200e1a043418c68931b263468f887c931b007c3a58c0904062634683898f19f621f4173866b0cca19c4029815919ee55d42408d81022a138c18182151c763c9267dcda510f902ae24b8cfb08fd007e43e86710fea193c29e860b10fa0b9c337866505be19c40ac8da52bb24e0c26e85090792120408281151b1a138c177875f0ec61fbc40a85e72932189436080ab07be524c00f94fb290e313424b91768157369433881592706137428588470cd6199467b83f9015655da6c6c87d1b4a19c424081050c161acc16f91fc8feb05643fa464f90fa19c4327874b2ab533ee08291fc97e754d42b4487d9b7621f22a7c54d0a9d21f643e8cfb17e6080c309864f03b2379c33e95370b962dca67dcd8d0a7a182c327887d2ac233ea6c6c1d92bb2114c327887d2ac214f430586b3258e095c58f4cfba58e2d7c25b89c298b71a1c0938e1524e2124262ac4bd094627425f3c67d264d1016202856890fb36ec80c8cfb10fa19f435881d917f60564aec83212a420c942298015003a2f9c25184af279e31546c682030a7a316a5f3c1d92bb20ca4229937b27ca2f9c9a9c6cb26a620ba9f2c0532a7219f4358853d04ae54629bdc45b04820d0419f832903b25764336866908a619f4358937b09c236a402995390a7a095c9638b1a9197202c40487eb23024d4490983c911954f3e25184af17a145d68ba953f29114dee101861302b219f435895e110061fcc37986590fb220b427684ef0ad21b2426d85bd0c4a55042dc8dc4a38f080c62d8453238d40666dd90190d864bae0ac95d906420c949da86632256066c26d896b02fa488e1fc86c0a38f080c34182e105da1d8c40a94810d39244e4898e16a03336ec43e4f258406200c6f5d1e32a1e0bca67dc15919f6193a6ddc15919f70c8433c845d113a576436994029817172c5c5487d8c9e07640298daf09c212bc43e8c0b2a62229a43ec64f03b236bc25784e102b20c9412086b30c16200c7f787b3079213744ae845309da569a327c74b00a637ec3a58de90e96303467d81d90c9e0b7c270874b1a0e3824ae1464f99f61d2c0ec84e11a0e38240ac8321064a0ca41208dbb0c9e3224101887c8c9f0564192824106420ca42708d070fe657847f7882d0c9e0f24ad092029b7757a46474da583b2347e33895d89a0f184c3058c0899f71d2c6d6487d82b21a24170887d0de6090427689549767080ca6082e10d1248043ac86e509da114c9c141d983b22ecc5dac0531ba92ece5d981d900a6367c2708bb517fa1acc67d8be2976b2ecc02981d91b3e12bc2708bb499f754e49b34bb59bea1acc30793df1ee631925d9c1d900a625be3a58dfa91bb034c21e48a7840635ba202c7db1e490766ac381d884af1a0c9bd41d983b2365c12b88dd0d66182c453840491bb2fcc6da8c7104061274a6648a78d72558429e846d04062f845cc849d08aa4dea236d4cb08d611b4a89440590064d9c8f18be12982318a12bc74b1bd107660299539114e10140ec84af09c205644b7945726c2095c08287870ce205ec0bf84dd035602341e9957906bd1de60a395b083b31d2c702874b080a138435981d9100612648f18c6d29822faa0ecc74b080a1384359853d1006478c3ec81d904062faca388b9e83b31acc3a584050ef252fc0ec8c50914f014c453861317662ed2453c40511ba229a614c80b1851237625784e12b25229e20284e10e96341c68f84550d66182c29e88032bca30d2202c74b1b5a237435c8cfb279e07660ac82570ce24e0c28582e903b2561404380e5114e101246ec0532a721d2c6d693cf2b55095e0ac95c52b1e2fec8e383250642548422d834b002a07d446e82569b37554c0624d0387220e3c6964cf782b21174ae384dd26ea574a3fad5752bb11d2e3fa80530e9637523dec2ef0f7a12423a5c7f50e96378a3e3c0a70f8e13e262dc2e125d52fee0139566979b16ecadb4911811a06020ecc1d92b091d2e0ac853d0c161acc3fa867500a61d2caba86c12bb2188c229866d0ce24774ac78321064a54841948341067e090422d801d018a0f3c4ae84ed085e10aca478bcd0d9a577c63b8dbb2bca1fb23a5c1590c161fd433a874b08ba211caec956d0d220414a0182df05de1d7c3ed95b70b76549c80c474b92221d2a5e6d3e51bd5244629e86b30fea0564ac1957d05be0ba45fd956d2b0a0c8c08281ab06520bbc3ac875b0f020d7c67b8c2b1a061a3ca73483f85c251b2418c20329c91fd63fa95db107e19d402981592bb21b04229866d0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x53ee1a286d9056a49aaa73c5030a6933d667a91c6a9cb06dc272852090e7173c5c24829905221ca9acc08526b1497e057925ea9b701b40398402a99701bc03984dca2eb3d3c8ba8f70a97b4ea499283fc9b3302cc05a83551b3152d60e7818093bf0cb44ef435383520d4a693cd2709c2139c694548789c63dba99cc0af267147860c0817d01ea4f6a692d1e11a4948262779208a903066c9da4bf7848609d24edc9db17ed445e76891171d194f3e17193cea8e3205434c51bd83fa46f2a36c26706b9443622f8480a1ab01bc03883249117443444590d4a8d306a4190540386560c429f2c331065a2e3a9e7c32d06214ede2d484da9b1b055c6c653b38a1a136a9c8c2af056a18029a4c243061d1136056844ca64f009c9a4412da64e3a5a000c12d00021f4a9bdc0eb02594c9e75a930b82723b62975c2b904c54b4622e955a8ebb1d7417643878ce219bc1c352cd857a08aa942c2c10c8d49c63449390a3c3337c1958c8ea38f0cb41af51bdaa924f049345175876e3d6289cd12d229e1b148a9512b88ca055c89595af09b944ae26b84d907be055c8de50c582a61362761c6692a9930d67618c34a15b0cb46094f259e4a3b9248dd56f123540660fe926881ff03fc3394fe587763cba792cf251e3111262108448993f0afc11541bd8cfa06f261acc9f067230d2189c32d24064a141894c319862189c6174f2584663bda724c461005a044c23f4c95a25a447c1ad90c494030cac5004a15942a3922613cc950672309a761c331065a3082704c769105d37de07b80f90ce5379e17f86aa92c319f44b04d599ab23c626efd37724e536f607a817c9b772ddc1108dde9b4b02140be4d8d88ca13626acc2371ded100624e84009a3f06a41aa4d07a59a4eda298c44b0a6133ee30d804899ef0cfc9854bb382a20c8a4e6c61b0d8125be04282d10525230e9c1895d08db118c1ef4053803a014c00f8497039e14dc9d8815908da05f433292dc90fb0ad436c4861a58e2d921fcc20325a1014e00e80532a7202ec1fc8861177a12fc4e84861894e12ac4e643f987f2218469f84bf1481218643085c9097e572c4f448618a7a1acc61c8683238d0fe625384ab143902eea2e8d8f095628da029d539003a014c05d8c0d092e230c1fc88610ce21994465846b87ea1b021fcc497003e14bc4b78e051c1205649da867105be199446586c107f22ecc101817f1226041423591fc8177007424b80bb10fa19a423e487d892e4f7205dc0bb003a21f45ed40bb803a125c9d880532a72007467d80bb092e33da67dc4971b5233de43082df0cd61aa42dd95bc976b36a405dc0bb1482126c50d487d90fa274424d89cc90fb12d424f8bbc817712d424f8d3e803b02ec33c86c1003a188a366ce1d05d9007600f80bb003a073c33c86c108ba2ed210acce31846049c501401d842a02ec00e86cd10161d6c16f947310f9302633e86831919301e1019536803b02ec00e825c97fb17245e049218406301a00ec01d017523ae1208c089197056426e425d803e11740ac95210056097200ec01f02b222741909521064a47844b78501003a4f5210ac0bb00a60854461c8c302b222744b793b4918719c423e425d913a4ecc26e4215842a02ec43e8bfc842b007c05d84c1022a2ff417382152bce0c0c465853d1186341c0ac801f09822484173866f0cd60b7c0828323048201c422d825d01860aec2ef82ef0b621d7c1d787ef11d630261e485ec97fb230c52fc1590641230e05d88c30ce2120405d867914be56ca5fdc0af015a0d5252fc8c30176045400f84c112420c6433888472ba61372461c0bb0cf21b04311805302b2007c9da912b038e230a4c6c52f0a6e141c9b548eb8cde19c408a8387870e5592029c01f131a014a465cc0919123724a8d8a5e914f14f42f3487d8ce212023fac5c90b962d3205dc01f01761fd433286c10ce2073c5da86228feb11b405d4685823a0602236c15910fa1a120a5c32911d502ee2368665029656cc338801f12d61a5c05d446daa72052c0ac805306420c943fa8329048201d45fd88a708da4dfc40588cb0e8a2354603446d981e381c6e682030d0211b2453cfd1114e303a5fdccfd1b5e2f6c101867d22e92efe198835c91872efc0be46cd91821a720a5c6cd118619940a595b297bb0e446c14bbf8d820fec29a414b8cca19c400f814b039e1b045dac1592ba21372389c1592b09052e3388bb501770ba4338801f02c20c2c0ac938309ba141403983d3026656d405d956506065614017808d0a5214ac7f2914b210642b489c8ec30e26052a5d9ce0917ba36ac62f8cff1b6214f45d94bb592d6007a461c8c32b75238610194da91870ba4461815911c12636338896b8a064e0a461c01f268a19ac3388159270613741fc817d0a524f723facbfb2a4205fc00a811c8d0b1a14a9046cd80a6230c5e495bb1b5a38243668dc91b02115427387f48d9b0564192845b048254840fa802b06420ca46d6801f12d613b428083df09ba114c3348e0b0d9a18943138e011b0616c427385bb2a01230e02988c292df054489549618d0e1a2463648e1803e073cac248c390c221f60ac8321067e0d04ac7801f02b254848f0801d018a0f3c280895c90c32fec00f8159276a071cac2485b869605441904817871e173442d47f59b5653d46c0474b839e55c2222c3492ac6) (ReplayFast.packedGroup 6 0x3c1436a8ef9054a0c340a787190e2e1e7c05383cd019603342f08ef5267e3c0227fc06f1d7a062c0398eff06f6104424684ff0f8a1e441cf83b71df52f3677985e51e11217e5e6885f132939ae3c883a090bf16ec34980b7016a217c83f4e1f816e02cc2864bcd9c3e2654038806f0b7626045e683230281387e70f85bb1302265270fc2ff06860502137ce6b1dc209bc78548b38d2a152cb33489b9166226c4ca497b861a3cfa44dc5bb0d261aac3498581016a01c4011806f0b7648bc2da866f11360c940a0489b816a008c9178efd00225a740388f13046a226c9258962913701c478981e300de3b1c0368e75016a02cc1358e1f04920c2c44d48b3ad3e25ec2e088b29ebf3d7c2c28efcad3f22b405a8011004608ac77e82352d3b084c7744f55ad1601c478980731eaa3d7c2f2898f287a25fab4dd45105e14ee62e58201277249cab4cc02b00520baab4bc61d0aed59b62a1966c8df31be491956958c165772b49c27d05660c940d080c4ad231aecb31c5cb2cc55a3e1e7850109ad5a3612a82e902ba0c92b45c07100e64c0ab44c25505b20a5406c8094863b0c7433956878c3e012243fc39110fd5a161e488a69343279c08789a09ecb10a426b4aed8cca008c038801100da43547b2807694fb2bb41008a7caa4f1a0c92894beaa2b549ca8a8beeac3f19641764d9baac2366a1fbc3f701b6587a93cd27929314e76309939cad07073c2994ad58d062b52b40cd9f0b7a369ab3fc5cb1b7d59f625b8a3eacf7043453056799356043c516567785c60c561218314aceb186c2a586009bbf08046ef5673a202421417a912ea93b06740cb949caabf0c74268955eace3152c3178600acdf13a48fe566d856e16e2b35c4dd0c7a135a486c62512194e761018bf2a3cb4e748f2566984a20c92b33c62f0b5d026e020809aaccb0af44a2566384022fcab30c61f0af1597e06e81d4aa2710bca89565d8c5e5312b2dc3d712b959662178427268551a60d19468acaf1a5431785b0ab430884ad05023a0463bbab2ac04b009e3aba0e0c5170381301e33e8613180d46cea6291b323e9594e02193a497532ea41008afaaca30ce4172830eac9f186c12a8323063e19bc2698604a1eb18742bf40f981ea03e426c4d1b80e20aeca984c9ba252161c87a4c2f9a36326c19c8c2eac9b061c0688704ac970cf4320842f0db5592615d8262ac8f107c1d7477fa2e20cac3bf5121ac8e438489082332201591eb238239046a43cab23d0d9046e4342b22d5010db5590e83682fcac8314bc0728532ac7f13a43f9563d89821aa297ccd0525f23732007c41906ee0ed400756398832003ab1ad6372c6a2e22b1bd6372c722df2b1dc20103fa2e6ab1cc5bd170558de2e285cb1be158d66fd85c11c0158ce2e68dfa9093212406247558512083a394c1c10e521d52b18cea7027a3c8ab17ceed027a3a82b16c0af089558ae6fb8116a68f07ac9a35629a80a096ab13c1a10636040ab12c1ed0b3a08aab11d40523b1588634b85deac3f107422553118a661084988561d8d061a0461c561b815a0304225561985ca0c42b0bd26d175958560d1815eac27069c09b4fab80d2019c7d5561182723e12b07c0e100c1583601f8213041a187c2bb4ae38c364d12559cae3135e06ec5594387870e0c7ab05c5430baa15e215bc1ed056e48bab04c86b007e02bc8d4527d81be49f2b03c19902f5581601e811ca63704dc09a80ad2635580e9a783a100170014005881ea3430ad495491a0ac03183c314451f8836103c28f45918c2e1642affc41b0c5957f6025804d05f54dee384800d08b24deaafdc3d709b957e628184d8a94f0afc11751118a02529c26b4bf3a222192c5f95111a2221a6aafbc409087957d62728270a6a7128c9a955f3820a11faa08c66d09b213741c295ae8f87504490144f989f2053438a87c2abe318649a255ef87ba135aaf6c4eb23d54eae1fb93aaaaef1274abb937eabd7162c2c29142abd32e14af3c60d16b1425634490950fed36063088d80abcb0c84332832300e21b0430c862123cd48de0cb806f01ca48daaf1c19702bd57861bd8411009e01ac0c587050f3e0f2aaefc1f1045900e61f18038abb7037429b55d980e20adc06241f584be096c0fa85fea54717ec95145918a8a1802136c59104da0beaad8d5b10f01575e3d88798a25b43fc17a912caba749b4ae8d42b1275565e19495968bc7460c181448b820a4e62136c48b0dc9081e15185e304da157410355cb8a964d8aae3c687212a1b2aae1c1590ce20c829aac66b0cd205649aa9382ab83138c3f955b58bf60f7aad8c76f2b4d56ae087900aa34b19a48d284d6ab4f0b8c18855a185ca0bdaac9c1470ff5563e3b7830eab0f04e476e55838d6a0b8c372557d9dee162c79746ef8dde1a62abcc2e506560bdaabbc80b0f62472aab7c61f0df215f2ab6d36304aa249a9b1c61b26c5209e35f88269ec70a847b1556781224cea453c60b114d558e30595de90ff182c43f52338c3a15f2041c0cb01051f5630c87d48e67012c919470b80961c2a007c58b0e66003aab0c2d1059e0312a16c85d05c650b2aa1c54d0751550634886d70582460aa9fc6950c761b62a9bd33f0db954d6087926caa6303949325529849a0c8aa8fc1d12a012b5656a869aaa3704248035519879e135aa89c2b527e554061a383450189)) (q (ReplayFast.packedGroup 6 0x3e0c1be8f8d00d63e3c20484351ef6033c394812b24ba3df24ddd30106fa3e2467a83ff13763e3c1e08d2c99eb4c040708bec99af32fc14c82a10f363e0a669c235046e3df494e8f82986b034461a4cbfa586399264cd40504c5325e0678c359ef610d4732481f80c239923f4c37f090109ee13d82d687572fb41d5479f80b208b207fc13301fa03fa384c22b005602c41d840018f561e9c38480008f37014406f80c48e8348b48ce4379a6463e0c3948715009e01ac20480d10dfa1e6c1bc8f8882574c142c085a302551c5614c829b053a0a847c08f7f2c4a3e5a21dd3e10875016602c80b100560ea2220c0d308811c161d98f88879b21ac7be414f854e1d02004c7050dfa1e7c38a83cd0012053a3f3c0691c411ca60c281830e523dda370c2331efa18a692e8e6484bf033c0c4825e8ba33e341be919c84bf161411b829d0ba201a403380031f023de478e822506360ae4132873504be1df42f086288ba30a74026881f0e0648740ee81e30f9209947c08629278a47642f083172a4113ce31483e10bc20f7a199c4d31ef10b4e8da8f8c85970a84069840b009e0eec61a83331ec608dc11c8e651efe3df496292191ef63e1c0c382cb27960dd4002837b0e0a0b4c3708f8d0efa145c1f08f211f261784ad742cb986a0ccc7b182391efa39949628f7b046e3dfc90c8f87030e034c15082cb04ca102c02787950f221f2437f8f2100d2178422d8f8086670ccc11b82391cca3dfc7be92c524323dec1ad8f86866730d42c183bb0542034c205804f1c4e0b2464b83a10f2a1e443f387c90f5617442e98f210c56580446e844109c6540c40d882d0fd24e7c37f833309e6484a64bc3771f1130d62c183bb0542034c20587530e9e1d5c3c887890f5a4f2c1d18f210c562374220837506f613bc2f083e11f1a56bc7c94729833e3de22ccd38d2b4d0b1e163835b030e1ca22c9c5990b2530be0428180985b55249e095509857184c3088bce983b12dc25e8d94979b30bc66b832b19092ee66408d170656334a5d7cbaf185a0ce464c4baf86620cb460d4ba3985e0cc41968c1c941f283c5c88ba306722ee2507d3e517420cac5d74a0191e6280450748f391e627ca59ecc351a4928ee8bb8c8093c330ac19c8c9693bf3a2409d8ea4938726d451d499f933e04240868a82933f273c087899e937726ec82783e91f1d26ee1f783e31f191476205851d077211024d7c01707611cce0758732931f131c725498787c657da4c2c9bf021e26724bfc675060239424bdd2350e1600241cf49759e723bdc11a8ee4929b0c940d0831e92675a643394909935e043456949039ab23ce2479c9df13c1239eb0787c4913708d4778489191362242466cecb046a3b32462c32d06623062456c4e109ca29ba44dc89b037606cc535489b967a06c45394891938626ec0db899c848b091406248239d16208c74d48658202057a411c2371d0d1f1681188230f8a208c771485f81c2487a421c331215920e66308cbf06563402411d023047208d477a47c5846e3b7a38bc61504ed191e1e091648c5b13a42758d6088031a0420045af88aa12742394525821e59ba208c61d29b50a968bb91ef22e109be08492408033210c00c4247ac863852122c0b7016601cc03793b2803302dc01283a900310596039807112990536335866f0b5d02d627294ac80f31a3c093941280430b8c67a4019804216ec00c8079054a01c403785bb016a08ecabf8343064a0d8c323866b0d56261a05ad41d00f101ee3ad94be80f30a94010807b048a02d40b28079068605320b2c06d00e21f120a6c011004616ec106814d2b6e233205ac0b5016608ec1a64079848a01ec010968b016e02d4059806d00e201bc2dd83550a4a4a14323866b1eaa261c03c86ab06ca22b4a148237112239b476081651d9d091603d8021016a008c2dd922f016a02cc038806f1f3218b434a8524829b01b403880a784de029c73382671cd9029e134826b1dc501ee010968b00e601b4031807100de208c152885f107223cc4c789092afe4244481886506563b147878e711e823c6c7558245048e032c208837b031603b4af080a724561c5c03d814c90bf008405a80230b76217c348889b0a8653ca44dd1f52d1602dc05a864090bf0084152889b130a191e05a80212d1602dc32380230456217c7af489bad1602dc05a864328792196038806f1e2625ec763485f8b0e01e2411c06d00e255fc03b87c58c3e0a4a00cc0a9003202cc05b80b510925a2c2a185b30b6a1a543214719816a02cc03b834c8c5b19ac41145639efa158c7c4402180420a9605480112351008642f889b016600840088023054a01e42c388e710ca04cc45682130f8a049c11a8ea089ff0ce43794079816a02dc32280b5004608ac0398eff082201b4734806f1d7a01c4779804f01662f34784858312fe180c303861b0c3219bc46289330a4a13fc03e80791eda3be2152c0b5004608ac152862d1e12160c4c2462d8d8602cc039802100e2161c4ba88e70f8a04cc38c8865024e3a947588ebb054610441bd85e50c5a53fc9e54959a7a23a923e2c58712b10a96152858713091c662e688ac89ff01bc75e80b3004203b427f42a5804202cc05a802304560a9427fc1331d450a9605a8023045601cc77f837b082201b4734806f1d7a01c477986c3009e018c076818b09fe) (q (ReplayFast.packedGroup 6 0x8e41e640ff80ba01647cb81311efe16ac2d38cbf1c4a0b2407f8f76859300047ca80df1f0603847c780391f160eec205805d0b020b2422087ab0f221e547c442c980ba01647cb80e11f1e037c7c180c70162160401c8f8b00023e5421a8f7b197e389c28785171f260b2414f92d91f0d0b260c283bb0816013c164878d0fa600141d042c9830a0eec205874f0f4e1f9416682c9087a174c0dd8615290e1c2c1d1413180723e2c0008f9501c23e3c1dd840b01be3e0c06380b1015e01742c08019086a3dec374829d05960b4a02ec0391f1600047ca8019086a3dec02e8f7f0b0e04c405780b1018e037c07086e91f063e3c169829d08160eec165c8dd2812580a098c0391f1600047ca805d1efe161c02c8f97003210d47bd8051197e0a640988f8285333dfc0008f950032014465f8299103e031214cc0011f2a08dc01c8f8b0b0e01647cb84351ef60aec1608f811f0e0b2c4b1427b80723e2c02c8f9700023e5400c84351ef6014465f8131873e0ad46928f8f018a3e3461a840b077610bc1bd8f930742145c3c887ab0875017602c94a71f2d00e601c805927de3e5a01cc0011f2a01647cb805d1f0609ec0708f8f192e006402883a50b0216b47bf829d046e00e43a987570e621eb411281dd03be3df401f802d06fa3e247c683c1130d00e614c8f8100b23e5c02e8f8300023e542d68f7f046e0a742c0827b01c23e3c64b84351ef604c41648f7704ca0ccc01c8f7c866700fc949429980b23e5c02e8f8300023e542d68f7f046e0a742c0827b192e10d47bd89630e621d4c0988f77030a10343f3427b80b23e5c02e8f83085a00047ca8019086a3dec0288cbf018a0a6415f82bb05823dfc7c08f87046e078c13d8581044a0b2e3988753103909ee21a8f7b00b23e5c1608f87030e0aec7c0806900ba3e0c0008f95057e3dfc11b804d0532325c13d8f8f103a1d3c3e984091f1a0df44a7405980023e5402c85831f1616147bf8581059602bc38442cb80023e5402c85810b063e2c2c28f7f23524f244d7427b81c20eaa02cc05904bf583c7c7405b855e09ea02cc0591f1600047ca82cb26463e0a02cc0011f2a016420f84251f1e3e3402d8f8304be4a747c483ff27c256642b183c11a55097e02c80011f2a016c7c1825f19a64f247bf425f970610947c6841f1f1e00047ca929d0ac60ffc9f0959916a9016e02c84251f1a01ac21a8f7b08563e4c0c4841f1f1e145c61a84070542016c45793e1087d016e05880011f2a08e491e8f7c80b300047ca801900a20e9402c805b1f0608dc11c8f7f1efa00fc0f2802d0702583202dc05900023e5400c8cbf01be4abc6698f7e80b300047ca8019197e016c7bf80591f06037c957405980b63dfc02c8e2100023e5400c8cd7086a3dec12f92311f0d097e20d86c5103a18ac3c4874e80b700047ca801919ae10d47bd805b1f26062412f8f8706ea3e0c64b833310390dd602d8f9304be3e1c36284351ef6062420d80011f2a006466b8051197e037c95a8f8112c61f9c39a8c350efa3e3caff85e50ba1097e20d80011f2a006421a8f7b197e097c7c182b30f350cce02680011f2a006402883a50ea61d3c398934d044a256c7c681dd1efa0df401f802c826310d47bd83a5103a04c47c342d3853a102c1dd858708821eac3c88731261100060008f9705a63e2c27e801723850b4e0008f9726463e0c38a960f1f1e30d421a8f7b0f163ddc0c2804b08160b4c7c883332c2249747c48f7d07660dd437f87911ac21e543948f7e86eb01a44518f8104663dfc2ce82308667583c7c784351ef60de47c6878b1eee0dd42468f9309e6019c19944f3886a3dec3c58f772c1e3e3c61a93231f061c54205818500961bfc3c884f3137a358492e8f7f04663df2279d60f0e0a3e3a1bac4351ef61e2c7bb960f1f1e30d49918f830e2a102c0c283750e0a25ea1bad3231f061c543c58f772c1e3e3c20584351ef6061461a80050e0a04aa169c40b030a04f41dc848906ea00144bd4001a6463e0c38a960f1f1e30d421a8f7b0f163ddc0c2804b081e0b4c7c584f31f2204f428e8489000113ce7c5960f1f1e13cc7bf86e10c510dd609e83b90f910b4e1ba8e212c1e3e3c61a840f0f163ddc02593231f061c5421a8f7b030a145c21f82d32c1e4f847c7479f8b461e7a710c05b1f25349621482b50f35237621a8f7b074a145c94b8f928f930614244812a8f2b102c1d992e689e710d47bd83791f1a102c9918061238635847c180af01623e2400a80170f2a1e4415083b304561f243d588dd0b0213ca314cf8b05963e547108f7f0c52162c7be895b0e621d4c6924e2185963e5469287530f2235862058061238602bc7c4801507660ddc1158581074134967b1835925023e1268bc4351ef6102c2178f930e0a145c220481f8162207a680c5450af933d60728423253526ee30d8296873f039c1cf49678d8a259a1d2c01323863992005d34f00160e924a0c5ef0d811036070805b1f1e10347c9482b818608aa374ccbf046e1ba47c1478b997e04da374c79b1cc9106620c858b074101762168cbf056a1e6c008805c80730a7406781df044a1cbc374878b00723e4c206894106eb01ac1694039885a4c148da83a90b363e347c4837500723e52394c5810b0e20ac7ca439f856a4992095c70b073d016e980801713763e5402d801700ba) (ReplayFast.packedGroup 6 0x138ca85524b897e129c5215235815a02bc281834d0db94866a9a8d9e99bf1ac435a8cde854737546df84ef1bf9092e6758ac5036e352a0f1c1e30546092a903c61b0aa6094c30051ef84aa4a628f3c4e9021e3c5a555c4292b6924b6038892c90cb068418c8864954b02b4060844e95232a945488aaaa3cb4ddc34c506b8096013483551d789d628828e6d1572bd644024d9c51d021e26ca2f9c66d0be613728e2c50109b546de36c95130db5447616a911ca317039c2274d4d923635342528a1ea2b3525c177512b963e2ca42578b1a9a5734ac7054fd380d201947e950f1aa5e05c2856c91b148a350c25d8db8a12319ac33785b0a10f184c3088bcaa0ff080483d85c12a5541b624d91cd2bae0f1a827c78d0b71408e0a38e80a01f177440c4fab8eb63e0a7cbc5dd1e213e563418eda9f2748449364cab908632aa7c8c4ed29c93e3e31793429f1b19fc2e2869a9f071f343c081bb1f06481a7c5d0df223e08cc87f4f83ab2e1482740d5b106bd2b660cd8730938704f474049b5936a270c0848ad8823f00a400b811e957332cc3088cd0954b2a94548cf8315720ce4548418b831a062c8434f89ac82074c29941b588360a840c481b524393e1e272940c887f10fc5304f85865658627c1c32d06562a8a7c0c2e304023c227bfccbb021e2aa2686cd150c163472526c263051d26c64d88d0d15ca06c45264f7d949e28340db89b29ef74444699414f8836053a7bcc8c709ad3dde0b191c697732bac6cf94af1bf52ebe5d78bb89edb0ce4a2c4f6386721b2a7afc3390fed323e4b0868f191d3d56abf91e699a7152c6694d7581ca35d2760d2c11d812fde3078bf69bbf172c6ef4ef9804e3be2029c55500a500762aa801c9e9713a49b4470b8cc21c2a7a0c42b25953c8603692b09e3b152cb2b4f1b883a4eaa789c4292545015602a95d880230094008409582f20252788c61726313c3e0328faa9e171ac4a554f098c165672782c69325e13bfe0ce8132803719fc00d4ef9802644aa77ac60f2b793bce30595cc91ab184c46a4ee38c26501a6ccc13b261500460088d989c33142ca71472389d252c20dfc0d7037d13ee9d8811a83b713ec0ed872292cb386446bc8d712c93b86260852e8e17199c337870a956b0454089854e94170af411749b1936206cc0dd8ab4936326c45054edfaa1e4902767c4e3072212bc8f24ec789da2272762c32b1cc93b068c3801e9cd713bc7354ebd865250e275dc6710cd2557426891c49d63206c92b96189d4b202c3b796189d13072c1b944ff89de13fa73ad2751e2139c60f396489cdb46b421080ad0a1939ae0db82469ccb0b94a1c4e4b8d0e0cb4943906d2405389e260847e9c4b4ef49c34e218c42485a6c4d1e1052d35d621182989ac3541c9764d33ac82112c2974d2b9c02189c7024d258846113a68bc189030e20a2681c50b09b6135c0d086690dbd340626d84d7020619a4336955d0dbe4f1c3034cef99ae0314285964499af142431a86d684f301f4275918b04f1334e31793430c0e186c4494a3d9b2612dc5234a2f8c0a17fc15d8644942b285451e8d33145e12a46c4473b80d21cea65fd6992459327e110812705f5050e0938142992f0d0c61ac62f23e92abe17182f0940353649dd4355857a06841aa47958f2a1b6a4fac1f1193d26be341927a930f0d0c3ca955c92c7185c680495b840223ca484c6b505ca1ffa479c8050d7a1f6c3b188ae91bb184c10187d70eb622beb0f856891470b2c33695fa913704345ea4887828e59da40fc49906e920766818d39071a35923f3c4e322b11f960be86d503520b043e9c15906ad1f26084810d155d1b3617186cc8f5b11741eb87abacd612023d3c3d72cd516762ce94a68a0f1a5428386390dad1e561b7836d2a261b623becf4d07ca3d2a375c6eb0efa2d52134c07504d2222a3c8c03100663b9a3c6d22d07511e2e15e930c8f1302bc989477da8161bac1c58b488dd71baca0547579212043c0848a328ea7035c04c474f89d2475a39ac6950db51cc697486da8e530cac19c8cee8e2b05f4020817a8acf200c32885668e1b0104a50409581ae010404a41438212050c386900a8e1748b41d645bf8b7e171c5be47098a0a4312382c619274d15ae100856b05e51bfe257935e8dd33b2c76782331d990846013801304211b869b9857a8c57186c12a82948c531f5c3ad88870ad1174e7ba889b1e1117461a195c88b5b19448c745ab8c9a192427493808ad751042b545a78c420a5a2b1c029002e045a28ec10d02122b5a279c07300aa0afc6ba444180e6109c9f8443f82122bd221ec04b009e403a21dcf351d5204ec74644258c42112a206c0e7235910268788ed0879b0b84a8d43ab84e60e9696f82ec8747187c2be43a1a36e54ea1c0c2f9090e1fda1bec2432ca10dee198954886f312741bac4550722139c2384333a706232ca34958885a706a428642cd8c36095430242cb87ae4c72164c6190c42007a14cc2c127e909ee08d911684bf23cc5008331067227d2098c33d0c8a10a430240ff81b209f49f6405d87a2016630c934280a34fec61793c48073461c22540019cca01742c080ff000209ec7c1400184be03fc02e858100723e2c02c8f9700023e5400c8051197e102c1dd8299057e03142148d171f1a1eac1bd8e6a81ff00047ca80af01be3e0c0988f7f01fe)))) (q (q (ReplayFast.packedGroup 6 0x14f44844d3f80123f0269ec503099214ba69dc6252d0934ce2818d3295832b0469c4d33882e34cc33491108c9b405c32693569583353c0048d2d1ab62b0427388030f660de46a04d31800e1a54283964490af001c34885032a82460c46783472c8a0764ac591c51142040a040c4e707223b3c325864d10ae0202694c0070cbe198c281968f119e591267cc2010a760b84a6e940099d3098cb2482b90db1339e30c8f8e99cb19d48c34ce3893a3502670c62101220a5200dc67f05c6494c2b2801a992f001c3ca834725b255847444c3f8bb626025eec54b0c5e181a58bc0db08952b063088d4e957f1ae435b8ede924f095449382cc920324042404aad8bea0c8a501d5c31195002635880091ab91ef63de831b2bf51ef630c83d70596180c2a592fe89874e14b2d866d1349057689684828013354c00484970f7a05746a595ad1a7100260048675280e057469c84c302ba280c69c4a17a3ea17c41914a03a7ca002433a92c102b24ba41bacd411782353c6968c41298250ac1ba49a587ae0b2cb1384da89871ae432a8653158a043ca1740099aa6002426186950c5e245c2c891b52cd9130e7cb8008825734ec5ee8d50801300240ae822302ba002426189a50d2a18bc09586d8934b58d42eb8e62919b001c94b95ef00591ef628184170cd24e147bd45f78a0619b433384d70bee0132004c0090a064f8418096350bae394a2fec95d299217d44ab415d88ba057424043278f8e19ca0aec8cd15561a44082800927ca1ae435b93b1092e2afc0ae8045008230fc4b187d50c562f0419387bd155a33946738ce100fa06cc2fe47bd8d72195435b82ef0eb63e0c5608d451a5201f40d885fd840643c2193c6b90d6e26920aec009119a2aac55f93b1092e4f94348810508ba19e435c86b7162e19cc08b815d293e13742768c3f271615142fe95fb064e2f0419487bd134b280c4d28a191422285c03e8203036e43c23dec6530c92325c61187bd19c5325e32a86530c9233e469e87bd187530fe00486b90d6619546748a1b1f56352258bc2e9022d2afe00388cd2762125c5558691020a211c22e867927ca1acc329864902b2227482c8113022a3b042768abf0ce655941ee8a1b1a7e1ef461f4abf908e1f1ca084aab8d22130420b48cd820a117400493e50d721adc46691b525a2140c4b595f91c32067c7c484970606391c7278e31091a49046a148cd88ba4f949b788cb0a06132c27d47c7800e4b8220bc0070a064054940804c8257002418087c727ca0d2c19486b90d6e233424b8d5b26c21e1c3b1835d06be06ac5558c971c9e04ac26194e7293e04cc7188417091a391c8da919d08c6135a20bcc39157e56ac698412b9c9e062406793e50696002432a949f0c7e4dbc09993c7236a38c47228e47162e0a6c20b926f0255325e3e383290d721adc9b0878706be0024281824a962f393c9b7848d236a391a555d3e50caa51cc7eb493188c62aac02648cd9c9a23342818d4c919b39349f2834b1c9e350424384851c62391c0cf8931236a137a3e3c00919d5123e24687c6831718bcae5404d8a061b5a004d3fb0a06001c9fd93e5068655fc75d85090a1623346a9848f0cea325c34891f52582577c31b8137088e031406380090646134c57193030bb6083c72b8e331c7e390c17a963b162d002698286b30d6a1e3c12a85f12abe485c2628a151cbe390472d8e5d1c6a395402682a9081601ac0c58008891f4f941a18d53119a132c6a68e631c1a185c2eb91a3091d383670686c09a9b35348564d538d66355a466d3e50686233435986950db218bc6ab48cda7f64f9475d86b3281619d434895df2c26233469f8d53169630fc50d8221024e38ba466c0070b7621c41a1957f098a485c8fa86910a16142431b8ae30c2e17bc677820f20b22d34a0993f30f3623346a58ac503662872a09c37101ba1f12a05c6b32c6a355ca04c677280f185c36053fba7ca46968d2955ca7eb18649f8d19927094fb628185329f573eac17753e58d6a32a2128c00712ae4e0c1289296a7c318bc44453d18bb621c2739c0e7255d1df63be8e729f433e847cd53cb820a3b6a377c6490ca61bba9e4c45527014ef60fc94cca1ff44fc87f858b22a54ece2769682a7570c141b553a78c3618029bbceb505ea3d123dec12705c21ef29b4cea304663a82374c6e92c6204f4b1782331d454d3e4668edca69b187c90b5319891a41a2989c2e1298d4c36195946d22e139d62518e749f2b0b847ca45a78122169a985c61f26893b3e3088ecea32f465c80b512d8a523f5a841d12d21054c2634986aca5e31c1433693849b4b072c6d2425984b20c92974c61b271619943604987868655fc4c352e78a1218fa96cd5010f292c8e33f868316450536337866b0ce216d4aaa814ca49b17fc30282bb2c511f2eb09925b230515e630e87ca8a93493417d41e58a9207942bc46f1865656843788f8ca41701bc90552cb9ca245b68b692c58fea353c961c5cf16f945b66ad9633171145a61338fc4a2c71b5c1ab4647876e191a864d16322d20ecc8b6497b891204ae4bd8005025506460c2819121913ed6032806b1f694ad624e8daea5630b1460652a380d201940358fd4a53719cc94bc46508c600b2949cc8b1a420cac66d4b69893a12bc5b45285a642030c8c552818db614cc6ba852ea4eb0b342149362a4cb) (ReplayFast.packedGroup 6 0x254348836506d24d1c8fa95c9000e031414786370c45213605e82150036247404a81cb022a19e436094c523060d941b391b108f6213431186350871213600d95410d2219e45718c9925ea0a3a3bec77d109a0f8c1f78e7692673f8c8a383e9226d24769cc801a92331a44719958b26dd085600d845d042910e638c8e22842b006c05e82150872556a463d31506e110e633c86c10867073c28194e707ea4dba1b0c6410db90a7e1829386842b006c22e821484e30c141b94215aab6006c33c86c10c12085414f86690cf61a5424081051a66125cb1a82711cbe2f0c7de8ba4853f19e436086230a0601342f7936e84e3328c6a8961d1f79085600d80bd0cf21b04699849704e219ec34a8ca91ab658d410a81051f25085610a94b484e319e4360861b039e4e6423d850329ce01349b78423118e24cc1ef4215851606561829248817b33ac0ca8d4b003619e410a80bd1d82353c7b98a1c832b006c72380bd842a006c05e8d4f19d628745e08d2f1dbe007c6a58d3709c634b41eb9058817b33ac13282150036353c6ad8a1d1dbe352c25e81bb017a3104a66868303f23b3c94840bd9232247400489311a5a598c271836124ce02f4138829f087210cc0ca921c84af551c12b4edf88ba25aa10acceb1dbe353c10a801b0cf232a450e8d4b03763dcc8c38bc1040649a43ad878125122d327b9c691001224c46968d4109c612943f98f829dbf085400d8e47898256fa673c6911c8e5312609c3d719cd2e9660994cf17493b3e16185a69d13464c10b86de9cbf2fcc6ad4215842a0c0c6a684cb0bbe45b48a845b58b6a5534650d6990f1908562818214987319b4338904e9787080c5e142159cbe1cd436e96350bae4fbc181912f22aa450c10a9085026e49dc0cf81c702f5085610a848d19420cac61c4e638076060272fc01b0612177c33c86c101660d3405782bd056601844818b4c8df722f446186fb018902ce05980bf018206840cd8557117a0fec0be4e5d821e534272dd69112b5396628191a4816b57d4adc80b49caf06c40a1492d824e4222003c00712593956003920a9c9f001c96c4e4d800e4a6a724c007252d261e00389869c8f001c9404e45800e46da55ac007156935d60038d749c4b001c7124cef800e33ba3cac0070f291b8600386e08883001c22048bd800e22f22a7c0070a9d390e0039238873f001c1cf4299800e0a62720c0072d25366e0038d9a9c6b001c9b94245800e0912719c0072c8938c600391b29a37001c68d4a39800e28e21c3c007070d212600388489c5f001cab04e23800e5402706c0072a3d354e00395309a93001c91b4cf7800e33da6a1c0071c91076600381d89a4f001cab24ac3800e560255dc00727a92a4e00393e29423001c7114909800e4d2a461c00726d51c960038724903b001c95e472b800e1caa230c007257d031600380c4805b001c0164375800e118219bc00722f9006e69c801b066e19d46a78ac509d2043c1ba9187178235041018a1d239221721bac01b1a9e20746a08ac5021e13a422a84770f721d8c8058c4080370cdc33a801b00120dd47608d271a9e24c44848d2c86eb006c19b86751a9e255440e88c315c62f041ba8c412982125c3af88710fb64012461c67512aa230a4c6c3911421230e281895d2b16230a2adc7c726c50cde19b855b1ab62b143918d4a8ab7350400d83370ab60b246a7822308aa2aec4c68d2f1ab62a4c6a54abb89c2352a4c6c337044626346ad4a9381224dc48bb8c408ab7353c11189310ab63502498c6111a59156e6938aba866f353c49883371a822ef469e800908aa156c2748ac71586127429e8257152534f63058d569a5f184c5e04bbd8c321b043318bbb8a064e122adcd5b0d0212740049356866f24c419b8d410e4e356c24e855b131b00247b943378a064f84498855b066d24c60038d4f003624c44aa86650cbe435442d844503b21324003898c92ab461c96080529263006c281935502b225ac4ae893112a92aee22a800915763dcc6974abb801253d219bcd4f001258d42eb881d1cb21b04304861b104246ec3db8203066d11b628195f908da136a469d1b50b71156e27484e715750de69b6804c866f2f0c5dd83791779006e69c801b11a60cdc42b8ca91a9613842ad4857a02a215a19bcd3d11a632a400d8675230e353c6a58bc10c26138400483369a6f002469b4d3d80361a4428186db0652234c33a8ca919d6461c5e091bd169934a60938d409583040c26d491f800e22841cf924891a732a44698d389213352c40187b3103e3502469cd2d09ce156e6a0942d1439155e00380c12c3622f200dcd5b1a9e32a40048d390036140c6a5945b1a821384620868108aa0b942ad91970aae157c469455b8d0211549af869910161ec4484855b2395006e00d8d391582353c65480091882247c6a5945b09c24f7c304860b27e2355a48fc00718820b9448f88cf1a5234c46aa8d3d0a76110cb229501007219a436e8bc12bf24e1431281472846355a00dcd391582353c00d84ed0a06350422a868122da352c270945b00121a649af84510c12184c1258bc101224dc200dd61d22da34e46548d4f1582350c6a584e128b600249af86090c16355c1eb93851f1e114c00d8d549a8b0d7412082c30b1d350e6718ceb188223048bb880b0ede3e148b88147048257e445184531aae)) (q (ReplayFast.packedGroup 6 0x150c67185bb225a150cb3081f918825174a66512d8b7659840fc85cf225a53345934ce399c634e467185cf16c9472e0a985030e61338e8e5923719c5472e962923718822f048e5923983fa533291bc4b30b9e4b148e5c5bb164e46f68e594cca36f007c6f18d0f18e62fd48db8cc899b31ad43598cd88c9b46f4326520b823600028e5c1f92b3147166ab860f178146f6329847094e713a42708a72a37713a4a6f51b784860a92803c68305c2043425b9006a36712fc2598a308b63153c2d851a58d6a1acc5d54f798cda140c7bc804c929f253c98386d6a347010c022818090e71acc4398008a22344446a55197a32e567c6cb519789c256928bed17d0b9e355c6548243178145f691f8b0ca28f2d442758a6ea26b139c5364b43968644b62598b6496d32dd42708b648b87170c5a685c51aa9170e2e785c317052d765b48b5c9fc73f8c5b251118b9e2dd2878c5050a69433e55981b1036e292a2bfd25d0afd42b62758fd09ee73dccb3e8d8a959b139c5665089949212bc51850598c2257026afc4eb1abd333e35a8ccea09f18fc2139004a02f139c6ca47e1838a054c3f041f583ea180a802c45d2cd53f8e27084e716a51b1e05686c69fc3072c0bd4fdf8cf211743394b5d96ba128c5af49c1894e12fc4e04fab8a1a068c26e4b458b6616c4215954296872d1424e8b429f27139ca784a3da56a28f26b0c45d1ac13e0e0d480c49ef73634ac242798c2a09e27b9c4ab093a28c2767c50109ae5a3c45083d907b6526a765c42f1b353a2631d86390189397e089802c9ac319e46b04e4589c613846af416d82da0c826fcc6b10d6637e2667c6b3199d2e968b68ba49c4b18642254ba59882006c5d2880b0eb6353c17082ed04022d326a8c30522a105760ae889c9a7f48ec8b84d3b87ba17fa69bc09102f934be09382e5067234bca1c4cab8672460492b8cab0fed34ce09395c69a5f1d9c6979094995713b46554d2f89da1dbc655d619028e18fa648c147186b13b431f4c23839e237c712968297874ecc4374ba58d3649cc3418c44908734bc6a746338c6218cc06247299086308c42187291921210e655832b10863112469c8d3268526f64de812716890986a0282609683142c8c181a10c7d02ae004845d015509be272927a8497189405ec2432ac5006e62080bd158a287400d8d4b0287350405ac1b3094a050a00dcd4f0496006c05a826f143a310434884c12c7a4f442dd8b4d2bba2d0461a8d5684df02d405e801b0cf2353c1378d5b158a13942758d4b1a5a39648c38b4b1782125ca678c40968335041948343195239943b3876f2c32051c5a0426f849602f46ad8ac5143a09bc498c4ab1a811e9eb2586d88497328c00d40b5816a56fc3d380b5017a24c40eb8d4f158a356c1258d4b143a12f45e18d2f1a7a062cb1a85d7219d24c605e87a7016a38642818f888f4f02d405e801b00122e946548d4f1a96287456284e505c604248fe845d090634f43d38930974b02d400d8b4b88ba120cafc850328f902d6675801b174a328c26080bd092e00245a5824b016a352a651c609242d2e965d284ca9787352c2728d5b22da34fa5d2cb4b1a9e125c00d86790012356c6a088c1143a45fc0d8880b102a1fac3c3835f065223949ab84eb1a5a140c22e8bbb26de1b7469d8d56969702f45624b49a0f62d325a0c45d2bf1104e3178412916702bc997441388260ea4459440d881a1b7250bc0b10182074a206c19b069902f600d80bd276103a600386d8817b02f40748343003619e4360840d0ba247d48c184c11d82213410a862302b2285a10ac883068655fc10a817d165b0544717484d83960714003877d82b20c8a206c0e9017a55c405e81cf099508561a1828b050a220c0ba832281d302f400d82150efa57c467280e927a246c443880770b76083c241805f24ee2f04206884d03fa231c48ec1cb038a0d94ae4953f0189231eb178eca881b2d245a58b2c81d3085405e801b0efa339434886790982247408a847b25da2f045a088c702fa051c07484d307fe10341b8837306521a9cb3288e7174903a600d80bd042a2d04463891d28521df46728679022a1a4423d92ed178257c4360936f1d120fd402f80e91cde3c341358ee4974b2d2459682031001231e05e821516821df46728087118e24661b9933506dd231e00d80bd042a00ec3be8087168224746728679022a1a4423d92ed1232231c8fa49198d22006c33c96650d4e0d8c48c4b4b96962d1e1718ef49683247410a80bd00361df46728679022a1a4423d92ed0d82072c9998827249e18fc8d7884707fe24ccac584411c9e388ca9f86a72bbe246250dc42307fd278e268936e92670d9c72249198f8a2d323bec01b0efa4ec2426ca1913c65a5450d477d803602f410a891d109a50a408a81130d2219e4360847b126605f43be837306de0d1448c84d30daa142464b86232c521f1c3034919a98a24649b782d10bde188a3bec01b017a0854426893302fa1304223891d2852017c07484d30efa34b2074d18312320d8c07449338036247423d82150982213408a8105017a1a4433c86c10c12002401d93c306e20dcc1a286a7128a4d1c3e28b2d16822d1c171957a909b006c9d8884d017a0854348801b123a07140e586790d8211ec4238ba50a12393a1f2c93317860f941f18fde978744d41f78fe0974b) (q (ReplayFast.packedGroup 6 0x2eb2112c0ab0d061a644588b4d16da049c112839d092523be8bb825701561a0c34c880b0eb652fc80581f9020a1be4ab7801f236e23bc91d5177967e095c05586830d32202c3ad953b176e11a680594bf020a07e4ab7425784ae11a40558a550d061a64405875b287e2baa12bc257015611a4341869910161d6c3eb91772891095e0558256940b3904389446988d2295405584690d2e0c1c6df81270bbe3ed4842446988d2182cb3144698156095c2348b649347018401d805f23e51f264d187c9140949be1169265802a470a8efc115022638d28bbc20108d226fca1f8a6e9f2713947e04bd993e23e4c62e49b393ae20fc5ec451d9366147451b44698c1645dc40486b30d060b84234935690bf217c79c464d8c2a139c1c5864ca2fb367441f8a528f131e2448448eb83f223aa888c4e3135d269e27489a69f6b04dc0cf92772c0d23be19588ee8aaf02fc2ab4d098fd20eb2112c80b0eb62024a5f82252015124e40487bb10161d6caa3849295cf2adc0dd8ae6935b26b4a4591df1a11215e80a911088730d0c21c425190f60942040c4af01011bc672c88568cff19fc3784c8f8d02323a2d6c6490b59070606881c09df319ac8be4e4180523be24fcc0671f690e06343838081e303c49bd47c38d621f0a37fc4e10dfd13e60368e40870f55fc1c3418f831e13e23a6c9f90e9916b635b85ac879b1a0c1e64269858609a2163c0cf058d498630d9688838306240e04bab8d6a50da570d4911e1d28e6abf8a38844b00d43b282e12bfa1acc11248eb99c223acab34ab186562eaa4d6cab1135a06ec570525385c23bd212bc69f10161d6c359853d04ad490689e914307664532827c6691871401680283df01820484827523f844645428bec67122fa57e291bd6490b6547461c7838d1441471631c8e4ea37b0e3c62351bb811a011a234c53d231a11a4372515998e6138462e4dd99b4613846ec4dd3810e06022a0c5411ba536f662c84e118dd2ba653f84e517312a4e1a5834915252b6656c86da8e5f0d0c3d346e3839e36f4a5a45bd99aa16f466840f782b23f5cac2802701ee5482112c107044915062728ae885532a9c2728cc6844b1d94093943905f6077c15482250e5e1b8c2a084590dc9451e51884e913591f8605687e0a26b05649da51118a06141c444863b117942b64c4939f12f10b7614382dc9f273e4c6275091acfe2db20ccc13724b606641b750898d062c724d3c4e7134d407634a8416a02f0d0c39a4ad395e250fc52e4acd98fa16f4641462d95a618b456645af821e16ba7decc6f09ca2a727bcca7509d62d5276fcc4b09d62a72761d53706e139162758aea9ad731f42e58b269abf31ac25589f099e7128c5b64ce38842108c8b14cc199822b5c2728d96998313842748ae6996b0b843944c278d021a0c6324839997620e41968c2698cf26b42758a2498930b8460f4c1d8ce219ac4a29090979b1a0c33f8c788e77179439d44df87be137a5d1cba317990536332814c97f31ad43598b3495a312bc65b4a8995122b422e1c67f0b852f3e72290171ad52b466af8ad095a718b45694ba5983a42225a5cbcf09c62fe2565ccf3065632d24dec9bd09ca13ac6244a95a376315c2728a9694db49945a984e514d92a2627484e7159529ce0e490f093f3544454449c1998212ac4fc4093802e024a4deca9509c62a6a474d14709d244d2456ca73115a2d7a443c2e1021e0e448ac45c38d021a0c63340ab8156170a439c14702dd1ca6274810f08f116d6170852488b7199c7bc40ab99c602ac9a6887306ab1a5c5d240ab99c602ac8e283551dbe338c22e88730d2e2e942a191c506aa141c34a85bb19c619e42da867303e20bac6fb848086ab27044398697174a150c67185bb0e52221c334867108be553422d831f06aa0c92443cec319c6221ca878e988e53221c43989c10e523b0c1708683299a23a480e8235137927060558ce310e61a5c44391c513821a5485686790d2a141c34b8ba50b76150c2da8219053e0ca47de849716953ef634188e89383338c8e288730d2e2e9405585bb039e221c7de89c1247d3ef634b8ba5222246f424b968323da1084225961b01ce02bc7de51c590e6338c34b88870d063534265950d2a3942b618289869d8f34b42758ac49d8721cc498c931143902ae4398ce30d2e2e9405588871d86270624b89c09d8716ec34b8ba52222490456240ab90e6471467180ab110d27062a185bb2b32120c8e89261230a3b0a443cc4110e7173c4e088730b9e16ec91b85432cc24ef459348738b9e2704856888710e6173c671926f1dbe2c9c59f8b8b06623b1c5f3517d8a06494a856c5cf138245f4443c5cf1382173c5938873110e42b40e7923f9d3204147eb50ada47e21cc44394eb0b9e39645ac8a79215a2e2a443cce3247e19e4ad985bb237a221a474c8e92b193ef61ab926a910f21cc93781cf1182321c5ce8c1f1f7a1a74082880b02f61dbc443526fa47e53ac67188730b9e48dc2a18b5914f213ac7e88b8b0d2a141c281846d1fbe494e43286daa4831a0c27583cd145548fe2e485cf0b762df4888c5432d2d21ce2e785bb246e150cb4b8b27170a21cc8888b590d06579c25c952ca2fb173c593917d167e0a9459b523b99b253ac65984e327bd48de2e492c29fcb3f94799512dab1e20b2671d2c50a86338c8968d39258a) (ReplayFast.packedGroup 6 0x2c3aa17cefd04663c7a469c54b11a54ac69588d209e3b16ec78e9636a857151430b86950c5e234aa12c6370c6a0312a11c12718b90c561728314a83b20ec1b842dd80860b72920d24116f95016a028ce8a8270d14a9f49358d060b9449a540b9afa18446f85403973a185462748ef88ba116c47749c193ee2702844c681211150063d7876505f54f5e3088c4e93ef12f425189f6a48318445ac4c55860e49020f2c617045a4cd40f2464f961a18545ac4417a7da4f5c20b463d98aa193a1b0c1210c7a0d829fdc34702bd4fde2dd8f11015549869308c0ca7e7276430a8a2a86c302fc060834706c14fc663e8a55024e36fa9a1ce050c1637ea8fbd1f712494906265934290bf217c9205329a6521b729f4d5410c812946528801aa7cb0e2c51246ef9992343ca018c7285a70b4c64a412b8dde04aa8c9c4290dad31de30285ff0c6e4fa210bd193042e1b622f8c5f118ed498630a8d82a18b142c8624d03a4c201043154d019a0634029f1cdd50c2235c26bdd145143930ae6158d7a9a774cb403887c71a7600b2517c42f145d4f5e33493332bf14f56668861317593e167c293d522e131deb1186d8977731642738c4a93c332cc2738cba934b140c2fb8bbb134a5382462c4e1198d147e66484e1197513c6276936e837b147c27881bc831f31dc46289e081db03b40c753d58482051c4514d81a94636026bdcd7b0c2a300a9a3c4ed0c4a4bc2998c4e729ed48de8d392368e131c2406253118e164cc279fc6c10a4e0fd426b4e7ba62230323c8c7911cf5324e9a38e9a94333d1c79e83b71e7d2636509898d1431309679e8f45076a3cfa60acc1506720cc46494c15982a0cb4612517b82b2457e23183dd09b9457606194829af336bc9eb8da89a2726bc6af4ccd9af237ea63bcccd1a260cac63b515b815e02c432250c98e1e0512323c6b122f50ef632383bd27aa45841dc915c8c8f4324323915f0776456a9eac3bf076a459a6bcc6111b051bbe3778d791b414c76b408dac84b7186498e825b0bfd35e61c5838f1af11bbe1c6838f1acd16ae37785aaa7a328ac3088a549413433c50453b38ade4eec1c88d7ca6f735c42578d6487ab0f5498e53738aa2181a9b5d59509b14d868438bff0c2a35da91fd23f13b14c463098dfaa47f184c52a4c99851e0a5c30d8c98a2eb177c8b684cc900f201c6dc4f01a55a462a528c5d714a11336266923e86af02b41ab4eb79e023c0a1e2d3110a6d0f0e9b5936107860f147a64589a2ea3adc2c453719d0a08cc743536ba6c23d4c1df8f6a816706a405953619e9e3d9c1e08f70a69710b436b5347ab0e3ae2761ce231d8545168a28a4ea66346d49985343948a454299ac2b70b3a16426a6c6f5003529165228d4ca5c34b846ab5145886e28aa522c91b14893bee7a78e7b07de3d9a2c3cefd076a3bea2c1c5830b0a161c8a24583a1f2160c881513da29a44f41f78fe6a6634fbc3034f019e020efc77d5105a20e44141d99108a37b04c430042bba37a312a12dc2bb04b54cb6300860300e61f1a114c22924620dc24a8cf0312a23bb298ac5c326bd4c1e05780bf03a94bfe21085329fcb039c9984db99e663ce41e08f2c94a33f9479c4a4594a212ec2508a4494a329442548db8a5eb187490b52f3888e2592976d30527de5312970d3f71ab94b6621b8d82a4ab030c92a52c3856a190295fc38f2b524bca95ed1bf259d4ae61b9836f25720acc996506d871641b295acedd2537509476c529787160e748365291822a4e62253c4bf094e28fa940c02902bd16ae2d5935e9eef4f3c7bb926ca47718448f551b798c213a4551517d89d22a72895d39d14fd3676b31912a9abf53b462c4ad398121a6a558c60b0c1a312a53bca77021e2d8a4e2c69b101620343eb8566936708fc53b48eb8d6a26ba32bc65708ed21fe35a927a8fb314f44759448865f1f6443f42a789c649ea0f0d39f114e4d4415381e082530cbc09482f882c70cac7c2816315a923be34a84939df219ca049c09307fd11a628188888437553c37240bb843602ec6af42578d061acc93d40bb843602ec34180ab044b1a6c405875b0a31086e1128c87044a02ac341869910161d6c10d89c504ae54ec4eb4257844a086c4e280ab0d061a64405875b04ae02ac341869910161d6c11f968722f9095ea5f900b047e07e4082956f14a5086e10d822501561a0c34c880b0eb62b4a10dc46904ae02ac3418699102a1e1c404876510161dbc3ad8225107e124c10d89b32a762d8a249d4bf0156124c477953b1561124e585930d1669086e05586830d32202c3ad900b020a11a40ae801e829f086c0a7446981561a0c34c880b0eb6089441f8da901561a0c34c880b0eb611a405586830d32202c3ad8225107e124c408c48b2015124e6ce823f16c5095e1128d1c847f0804a5f422584ae089461980ab164e2e7434f88110e6e0b140fe823e84af5a1c0558225164e31f429e860b04021012112c257044a124c05586830d32202c3ad91b7287e54ec54551f383622b9a8dbd43f14f10896112825784ae02ac341869910161d6c4e396872a762762477c683297e1bb4119958c844b089405586830d32202c3ad849311dd45de1628be891df20fc5b2953b17b5124eb438256844b0894477917704ae02ac341869910121d94405875b297e402ca9d81f9020a55bc5f48ec502ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c408433ba4e6202c5c28201037b122c31441b986b235dc185927310261f4440487bb0eca19f46ea897912ee295415184e3097a21bc68384b9037a14843e782ad1a2e06e4b2687030f2e1dec19d82e11b7e4fc48ed82fb092a116420c480782ba1f9c5f387c70e4e15bc939880b0fae201c5149273101619f43588c67172614f443048078f8e057493988130fa22e945e78dd5054614840d58a048f8f186c16c862b26b201b40458b2d19ee49d433787c702aa4e2a2b7cbe724e6202c3b7875b0fae1f9c0ae8bbb0cf2273439388071856334459b820117de1f5ca24856f071a329a615c1cf24da0414a5a817b028e569c194926b0516485a403c8df0d2e485c2ef8355032a0c14167828b26464e1ca5a8341100e217a5ddd27310161f5c3588bbb1ac632bc65c8c67185532e65b28ddf0402512465c4d6382ba32bc3938d7723d6139c6cf4caf97ce1f9c30d89cd26b2198c6578d03859e1c2646f8ecf0e1132be34b819494532d6410094490c5228a40868d6297771f9c5f394a111be2734332866117752d4e6578ddf16a5319e2738c669967184460592409963340c9cc4cad95d61c8c6cf4c2b96b22fbe6ef8201289232c25f3c7e702ba2f9c33c89cd0e4e2fbc615966316b130aeb3191eb09d629e25f7cd770cf227347228bee97cf05746158be70a3a4ee2633c6110fe530ae0ae8a890cfa1ac493d93d129e2367a605cddf19652ff655c921915d52f9e9208be697df19f4358872724f52d466568ddf16a12f9eb3188e923d52f1e931817c9777186c9ac82d90c5649d427c8b2c973719e44e64357815e0d5a5b9d4690a192d8e5b98b5701022d8a5c9cde31afe02046d4435786ae0dc2596c255124e0c8cab6842916592d5630d825526c6253431991bc96972ae46558c7c8fcf057496287e69623302c6fe4a879ee63f42472cbfd17fd1f9e472815d0fce2a1c8438b11180e1ac45828aff22222be2543c15d11ca1f9c5438c2b04024e742d68b4b11e52a1e0ae88e50fce49cc405875b17261ac472d47e78fce2d5458847e7973649cc405875b150e1f9c5e34a87a4e6202c3ad867d0d622a1c30a82a72a2a52fc6374a8797de138c92f40ed883603b2472c8e502ba2c4434b8305150e319a472c15d0d2e239410083050bbe4382472c8e502ba2e6e640947d180523965dd869711ca0c14543cc23270e492424b8b9a91cb2a1c0ae869711ca07fc182962121c1239633c88e497370ca45f384ed1fca2282543d27310161d6c0ae929124e620243b2869717362f1c1709361150e073c18289d517c63af41b74a87abda2a1a5ddc15d251a301c939880b0eb61f9c30a91eb2a762eea946d27310161d6c94692919726598a946cbd5178e139c92fd36123d52c46588939d17012d565b88b5509c651ca3f3d53b189512e625c87e698cf421c939880b0eb6319c46e89b714ca50fc57c48e591ca319a928ca0b12e9319e939880b0eb647ac76f8c67287e53a28efc30506d92e4e11f8b92a34b0b041b85179ad320e0a61cc0b124be30e2802c1fd21b1303e36b933d0a692f6697f853697871154ac14b1f8cda477c2404a3da00a4e623a5d61b02bd097658f84e316310576b43815d147a089622e86972ab5057651e946d24a208944b1869701760574a2a8c8d183e122ca2f415da4a2258c05d8a3d0d2e51b43a58c0904ba057416f93ca975b138c8f54a3d97b20896b43822490232784af4927a844b49444b18811044a51b434194eb003e2fe493d89e196ea138c5ac49dd8d2e4cd2408c81124a2258c24b80bb251a308a408d687102249444b180bb28da1a0c34c880b0eb6089434b8b852a2e073c3b7817b028e2c34b3b874b166d22f61829116902322f4a3686830d32202c3ad8810917b51b4341869912c6494405d81cf2946202ca75876f0eb6402c082817b028e22f43fd935b1c0e090c60748bd99ba27848f54225947a1a0ca368225147a211c928929112c6390471a88bd28da0e8c3418699101a484400f91a529d62fd4a188bca917b49444b180bb147a0b84341946d0d2e073c46f830506de492461183290566125c34c9211269a20249568fe50eca22f417c84ed10de51544ee4a3da85651b451e8bad22f248425d6ca3d2956258ca75868328da46945ed86ff17e928f69288963017651b434b9455175a54ec9088763102a49cc51e4bad8d2e49444b180bb28aa52aca368bad27be303c24b833917854f7ea558963234a53ac5e58bdb09ce4f7aa55d25112c602eca51c01f2943073c5025455839e539c7f2819490ef043c43b94550d31525e087944aa9231474925544781be0a5aa15c61f0d2e511a908c683242254ea4dec69b10161d6ca9d9551137a195493d5251ad0e51b4460942b24a251740fe953b05e62a84a45c10913e150ae53c942b0212271aa15c8c10f262c9a25fcb4d164e29e425f83cca4973b6c3c982e3183d40162b190049263492c4985335a66a50ac2ee548383460312a3ec1fd2a4d51765458b9d287e27625c9c6110c262e4a843d08728b951ce33e86b124e649ec405945d2a06184457f546d8b762064055545d960e18545aa45a58b261694a2dc0ef00354ac6aea8bf493b74ac45c443758076583c1ff41f78ce607dc1ba463d8c7a276aa2cd3e1099e2f72a20c62f0b211ea63a987a90a6d50de21184210db929ee53d8b5b00fa) (ReplayFast.packedGroup 6 0x195476d449d94aa2baca1f8c7c892b15546c044198cf24b021eac55107a90fb622f847c865f1a1c27f40f1809603c212ec359219d076e46f891e838321ec466414f8f7a130a0a6c0d909f10206940949a806305340ae814f01020974197834307da4f9c34b803106c60b4436a86d1068e0584361835910f612541cf91c5080e17648aa90c7229a062428b81db03810fb6197814d00621b4412e815d029e020434b941b07da18e41828c9687db05740a6814f0102097434b832f0062176436a834507da1904214842326de22841388365099900c60a6832f06860d141a3825d02ba053c040869707da3904099841905a24f9c01888890a121256a148e2280634f9c1b1826502c21764505823b20d6431c72890e12202455c8428e2f0d820aac0c2840704fe0a2c88a8fe700d200c406492a6883305740a6814f01020cbc1a1834504ba506c20c86951112142471193591b4a021435f84d1193110660ae814d029e020412e869728360cbc1a183290bb2282c2e18419093a388c973814709721a6c405876f2b4e2cda20cc14d065e282c34b815d029e020412e8345068612541f68727097a10647f18b5d1f8112f62ec84b9860a448224ec1cb04e112561f681cf009a539c281866909ae1c2476783df07ee0b440158a4c87db186c9ac86c1284e197c677432f84ba05740a6814f01021a5c8ef82cf065e0fb422c87350c72142c47c8d9a88b31904b258429085e4db21f6c15d04ba1a5c0a6814f0102477c16786d90cd21b7428585092996366a197c25d0d2e05340ae814f0102477c16887c7065e18bc11d9425038a4a3a197c61b26ca1b6212ec25d02ba05340a780810d2e1f841f68623242e1b0457684590daa125419744598c461b04576865f0d2e0c143ca43ed82ba05340a7808104ba1a5c31a862f0c6e116419483430872127418283ec893b2c8c19d869b1db6202c082876f1fc22c340a388dd06222cca24ac305123d116634b863723be0b5c0e5928e87db282c2ec83ed0ed6448212ec15d029a1a5c12e8623242e1b0432f804d065f0c14111898e84bb05340ae814f01021f8434b825d068a0d0c38c8305065e1b4c2848cef03960dcc3cd80d902fa134426984590bb23ce222ccf8f17ba1afc2f843ed8bb24942197c25d029a496c34b830502ba053c9f086d70bb2282c334910122ae42148aa84d72752450caf5848d1b89097634b814d02ba053c040945526c2477c36c86dd0d2a176441d83052c26394c87096732a2a58ec58e825d1edd0a9e6898fc084af52cc36b414f8d2e02acb1a8f1d0d2a18bc2a582b70db2516430086bf2cc90206040814d02ba053c12b8a6d24820a9c19783ed08331ad459b432fa48229b41a181b9065e2c9435983eda11249ea197d2410d061a6c405832f0d06122c3c9432f94da568c5b142a794da05745b88a7516421c8c4d78b610d6a1acc5998cb116f5095e0a68081029e095c10085ad2d220a9c9eb88f2854f0534040814f04ae0a8e100952684af0574a84825705461c9c66782a6854705745cd82a2854f309c93d4257868606e4393950918fa095c6fa42a3995a37520a7c081029a05740a79241054639641538bf9147a23a44d78803190e2c641978b1a854f490430d8b9b11d2422434b82a70a064f842ec42a3a4823de45908e590d0621fc599414f82ba053c15188c10d36202c100875b24d22ae4b3142a7a4f6383c360414f82ba05340408e59184e1a6c405814f173628f20a7c75b15122ff4a06814e83730954b2788f0810306e40ae82a726c2598c9ce8b0515f22bfc3418793010204149cc8b00854f06e40a6815d05464d8420c83ed054e23a49ce8afb11d62be220cc15d26c20a8c0dc83ed273a2bec5848aff14ca1ad4275927887db05749b0966303710cee17082e316250c3e0fe8bfe837305740dc8c2716fa4d844de8bfe854f19e447741b982ba4d8415181b916663de435a927b0d022daa0dcc15d029a06e433c88ef02ba1a5c2ec815d17fe35dc63e8aeb03fa01f49088fc9092e1ea2151ce59029906e663e8bff1ee648420a7caa7196e330c24e8876829b05743f381b90156053458886b10546172c0a787c719660a9c4f0830e829f06e415185cb02ba1f9c58886b1029a02ac34b814f14da32cc153830f9ede2db2151c15d03722c4434b815d0fce06e4055814f029a37546688d6b06724d4c848414f80320b6412a82d12c6a152cae592750c6633dc0ad8322829b06e405587e702ba1a5c5cd814f16221ac40a685cb1ad62d9453c92410b69053e30d89cd26b206543318d02829b1f9c0dc80ab17360574544814d150e490433e80ab1736178413285c519a22ff46b58d9f15d60b8c3ac8339021e46043b2925724260c3cac6814f1ed905363f381b9015600642dd815d0d2e0b6416782d12c6a152c1668b55236a05320dcc2a303720cecb318b8a867718446c242a3837205746fe41b9837205741518cb306762eb46058b58867706e4151856f054f33246ef8b74854705746bb82a709c60a8c0dc9273101205745a591ea854f15bc0ae8dd4854706e42b7867d0d6205741518cb3054e2d4437f8b52854f0574659867d0d620a9c35892731016319c91d969116bd0a8e2b7815d179e37546bb867d1b3e12bc8f582a31b7e1f3c1f69576837315bc5f387e702ba1f1c3938807037219f4358833b0a7a)) (q (ReplayFast.packedGroup 6 0x2f6a0a7c3051ca1007600681cf0d2e053c00e81bc829f00340ca86970c324b048cc81e7029e199452f41e7839e06f618292b8832b00c40fc819503ce485c304891b0d3e06f440541e7806207e40ca81e70d3e202c3ad803103f21f5c28c88ae835b134c0bf41958aaa0294018800d0d2e06b490b8289032906b60068555014a00c434b81ac83cf15445f941e380564e220dac96f19ed06b60e7830523c20a1c924416b839e4fb20b1d26d0ef2569a0a6c28d23c105260d1855681e3079c67440a5841e00c2047c0db0fa900363fa849d001a02ec052814901e2549c0fc808f0d061a6c261880a829303c4341869b10261f44405876f2a4e3e540a480a5093a003405d89a5029a05ac0b18f7f1992331422e826f09462afa0b5cc9d1f0e343a0a6c49d017626943b7820105c21a0c35b855d0ffe114c9c295fb09da051c3778b3f02c627dca72414981e21a0c00680bb0bc21a6c9ce9527101608040fd876f0d062adc554917106562b543a886ec81e302940a48aa101e20532047c61904aa18ac047808907aa01b46938a39129a2a4ca1283d10c0505369ce800d017612744d2814d0be22ba20a6d39d0972041408793990be22e52078c00d093a02ec35d80f1186505264608aa1079a522c76d40f1954226941eb8c73118231ac39181b7094631742788450814b003405d849d014a03c40a4952703f205343254149814a03c4341800d0d3620243b282e12bfa4e7440a87872302202c3ad80bb093a549c11f81f9029a05245db88c91c2a2efca3381b505f9053612a82d90c560f54036808f1a4e28e48ae814c82934e7454540f1991a0034052939d154230cc05d9273101620543ad8787173a522c17782f305be07e42d640a5801a02ec24e80a504ca05ac34182e12a4e3e5434d82011016202440a876f23021d943c3822501e2058c66e86832bfa2efca3382fd1c2a473c067829d083606b447f921c81e31a0c34d880b10121d947ca952703f6081464e8d230ede24f435a875b287e0b8434185e106720d44b2887fb2b1a0be429c81e302921ffc078873c844b0034341869b102a1e1c405876f2a4e080405d85e115222adc1af835d019e34fc554416b95a605ac5508c1f0c5232320b5c00d1865029600680bb093a029434d880b102a1d6c3b78787273a283c1128bb706be3e549ce85551f0a4f54540816b0f5a12f2112cba114fe2e447bb8b8e83c3519c9a38e14814b19f43418648801b1fd405282250019029624e800d0cf2461c3408e59001a172424e80770d02178422e8503273257e44678d3106c100362e486ff08de12dc006853d0c161acc0528683258e22b44d740a58c161acc34b8c570e322a5a006c265061614f430586b3093a0f84202868305c21a6c8c7918d1016202410281fb07121fac3ff8765273e115cafe800d03c21cf43ce83cb014a105494585e8880b14f430586b3152a525c54d84af0da6101225bc46f0b92182c359852488df1bfc72c846f0b9216d4630969516cd11be37f8e590b9216d42378aa30a7a1a0c305855514fa463a237c5b508de12da38ccd9d1f251bfe2e486ff0e3211bcb4a8b648e33182c35987192cc62c6a38cc4e9292d12de8db84b68dff172437f8ad708df1a0c30586b3135e1e4c237918c8dff2a3c1718f090da7080453345258da64e7437f868305c209bc2928bd28dff2e643918b948da7182c359912b0d060b8477a8a850dfe2a0a2e4c6d30b9219e48c3849c8b931b4c2e487188ef726cc54f4719990e1a0ca938793040229da2e4c5c903722304a4845c9893a1c6431088db0d82199433085c88e3316d46d78c0915ee043c92541b9868606e2381c62107ae4b043ea94270cbe19840448605049e33ba369d39d173a573ca9346818b6a192e32488312a4d12de6308877096e27ca324d39d174116d6324849d0c42485c324849d0c4216d43604649980e49cc405875b28b917c61eb82cd124e19b40a745c984aa4d7493a93cd19ed16d634b8305023614747164351a4e6202c3b783512ca2189412093d2893b155424e4519aa4e4f5a24ec5190b9612745ac4519854607e4a9382a303f24f5c5f9449d854607e430885b517e50f361718c48854705741518d770c92057401882a3184e1274a8483cd0d2e146418181d7135a38da28cc80326ce521c9ab91e31b2a1464637449d806205742e4849d162202ec34b850327c258d224ec15d054612722e4c5c909d6057415185f1079a1ac47e8881b1b7e192c17083310701192e0ae82a318f91926151815d1b7d0e068c0876507010f360ae82a30b9231f46df83cd27a118a640588150eb61dbc3c38f768be300c40ae82a31a291726151815d15d511de1c884768b5b4d7490782d88acb043c17985652011124e33c845d08b6124a151c5ad0b960a8c9eb96628b5b2d640ae85ad0b6b17241aa45ad8c2200c405d815d0b5a2fcc2da88e909d6299c1c98cb114d20cac4ce8a71024e24d22dac61123d616d41c685f1001226ba2f8c15d0be116b601880bb162a00c453584eb0c224e744d785ad15fa1ad459d8cb1165517c600d8c448b6b27143258649283d16b62758611110d16ae35888028adf043c2d545518c224dea27fc9a723ae26a227cd1d113190f3625583cc893b309c52a849d1b7e1d8c255947089871d6c46e945c897b47ac25c8bdf021e2a3225cd44b0c92) (q (ReplayFast.packedGroup 6 0x244d381431aba15246a786750a462b144aa8ca913521d646558c40801328740a18d5d00f2352c10d8d3900122b1408588691a81002669c80791a9613844d38a1d0a92353c33a80092be2255469e810d282e32a24d3c0791a9634b42a48d4f0286357410d800920b220b44d349a98a922d246a7407980f22b14291cc4105c2086c50e943f0eb21d94a1c8d4080f319d42a48d4f0a4625546548d4118820b9410d85491a9e2d3450e8079047d148e291884389824ec2291cd410a92353c69680091a721154998849f14390f9e0e791ed2d060f14210837119ee056406d817c843715246a781431aba19d4620833919520f9c4d4821b12aa56ea10dc9a91aae15246a781431aba31041f38bc104060b843448009158a148c6a588431a72130410d81091439086e29e820305e2086c3ac48438a7a002408782f10eb21b9422a8d408a4715246a78c4107ce2f04101884305c200242728522935326a4af88ac507ce2f040a18d5d18820ce465483290a92353c6968ec700fa2874084816f29de3b8a4d4c1431aba310419c8ca906524d14501815915590f9e1f38ac518822d342a48d4f047e1d8c100800915c634f48f386bd1a72388476343e78286357462083290a92353c19c8ca90cea2554696877d0a92353c30881431aba31045a6823f0ebe1fbc3ed876304020ce46548009048209546ab8e1726a20f9c35e47198d261c624d3c6cb1a810bde34482f71c121fda2a4cd41133a35540a18d5d18821a2450e812726162f045a682e104421524a9d499d8baa566448acf610c3e4614435c5430baa1a4caa6886b01860afc1d4943c85f74b842e94143803631041708b4d143a4c2c5e0953b0eb21d940a189ad1aa9050e48a8ceb05f632a43488c4100364c2c50e83430db2504c3178f551cb205646a58143158924565a68915134e2f0248ac675122a006a4c7c75b0f62263a17dcc4100360bec2ea8d55169a2874346822105c6006c4ce87590eca26a217dcb4d05c60c2c348801b0cea310450e899d0eb21d946a0868f2872049c19482fb2b92086411088af1f3235524d6c2210d1a26a669482fa933b20fc4ce8d38934f0d646208691003654ec0fe82c51bce1d7c2dd85d50e6e45bc6aa499da0324d345e045658f621d6cb1f84e90ac926660fc8030931f0bbc32d94f8931b0b144c648d38c3659d415b88d2931b07f45fb92df20311bfe37f8d1492ff3bb477583b91dd125de1dc8e9302763aba2aec55d14a925be3c387630eee3dda4a7c30514f639ba4a6cf1f1eba08dc77e4935a20e121c832425d8ae220da07ac18102fa03d4b0241b3956609740d98d0a924f2b9c0d991f31a1d247e2ea9660923726645ea48ef956a1202475c01d017523a61e193250b11236e76983b71da9233662f84e118e922be65083a8915b166c9f7487f8236406a430c86110fe272a3cec79d115a08cca1784891d4522b677484891d41221e0cd819d230504b609688871b3204fc74f488793863a0a43fc2c513b1206e40d907320ea3e7c113907090df43b489382332215206e09e881a90c30b14506485ba45a253a3cec79d09123a9a40dd0bf1f7e42ec11390bc8dd31ba44a848119e8e3d0c1e08f3c8e8314a4af184d88ddf1e343a086ee900f2db43ffd1771a091fd603091c3015e25b23e7c2d52642039c3e747e981864aa21c1c38329351f9e7a28e8f02763aaa3f0c8230fc21f9c09d8ea7046e3a8a3f3cf03046e3c8a3f0cf7102763ae23e7c0c308491f1ea4083208b7f1f1c2df85cd1be11f1e2df8b828f7b00eca2380608f5b018407095da8f532524967479da85e436a3cbca0b294e47d23c9c3af075a02c45f64751a60a4fbc36b473d81ce4852391cbcb086e2fd2217c42f24491c662ea86aa8dff2df41628bfe8ddf10ac29a46eda7d253122dac5b506dd1b4e8ff8aae8b5f13a42d7469fa25a1b22340c1f912c5192e38585768c9320cc365463d95e6043c6d546299bd217262708dac8b6b4acc1b643d18c260f422d6c14d1931146e68784e119f9145610195ce8a27146c28a85132169146e85b851b21d515761018201136d155e2b187e88aa314041e78ac08a4b37b42708db08a331ad435989fc87db0fb46a18115090513c667f84e11a21130e3589208880746d420144bd9bd24b646ad44b9a70a1c1416595fb0d8e068c00344b788ba4daa24ec50901890f46358820307a111be12981c088af19948c34451a33e0ffa222d4cb2d1e03120b1c75b0ede058a219c01d0176186434b85550bbe1fd44bf86c0883728bc2ff44058bbe3152112c619233208920e0cd8d038100763fa801c87ab19a476743d1900654948dc41e78a1254620cad22706dd00760ca801d0cf2461c0f343618752467421588a083cf1a5c1e8801d001a19e40ca895506c2079a1e8c69725a200721b0c01d032a003490b843306c10f2e1ff817909010e26220919286c30654006801d083219e44aa83610d2e2704a3d8b470c790d8600e8679001a065434f89550916202c3ad88dd2c2d0d461a1885b088a557476586d885b3163c07885a6853b142431c888884df1a5c1374287835206847bd401d8d2e0074137c555060a45d2112c3d7119506f61eb815309b500760ca801d001a2ef40a7c50311be073c45088cf1a62110c761401d832a1a5c2aa801d0bbe053c8c3401d8aaa00741aa84b3273a) (ReplayFast.packedGroup 6 0x3a240e58dd280eb06b433491dd0c42571421c86db0a16186426786d90d7e053c760845d26f2083c03a821711f6031415f82b513e6023492180a686770cec17740a78676029c4db8b0287a724ac26a83fe835b4de43108619029e1afc31481ad23ba051c0e5808703020414a6580af08ae083c1e984fd218a182423084d7298a460c1e483f50c4a0ca42898b0b160e2bec45394212b4d144e2928b31166a2ccc101851311291496ad387710ee6478c3f78aaf040617ac5bd4461830204140a384d307fe11841b8832906230cec17787590eca495c1888b13137250e459744fd89fa2c3c5c38b390a462ca4369831489fb02ac4758f951641115e117869512890f4e0d680af23ba021ca6590c503ce4de422b80e70f360ffc1e984d30a4a53148c18363130213f46a645258c324de429283630bbe25d2292c7350cc9115e0d681cb0c32053c9bc837313461f142ef86a708fa29a20d6c6bf299643140f38619029e388c062953f08ae1aecaa091f50d22189415f92c31c9e03c40d685250e061a9c23e8a148e07149435389508963362c51f84b11b6506b690f803b035a0dd2378cdc714ba12946f146bba99603c40f390c52996388c062953f08ae4de42ec963523be4abc3108305026e59ccb1d90e08ccb1b7496191de88af079c86294cb018a388ca9f8457079d18a64b58ec0879f4de41e7843316f9115e0f394cb1c464de48fa86f1059618945be862106762c3410182ed0ebe1fbc59b80bd25550f3e30c86210d7e4de4b1a8b0f170e2dfc4aa8b4716710d4667085a70c42559c9d0935923120abc8628e4281e34de410780910c42559c381918908ae4d941e790c506a238bc07882928a4b1f144fa851f9e523dd411c8ef08a37078493d4449993644ba18dc31b25d50f8e2958448874b0fec21293a484eb535426c40df886e002206ac3b90011025690d92d30129020e77b8061001209d487e808322020f0487b4083874a22b4881827521fa103c1d280c7016202b48da90f721f60ea403583e30052005c77b87c101be035409990b921e63f2c83080830542012c0c29244874b09d487e90f9076643da041c08324ba434213ac0e11ded07860f082750a49078666081e104ca09d400f851e84eb07841329197198229941d282750a3d0e968cb81e104ca33045329159074a147c28d8a2f1f0a1dc48f194c0859719d4760427596d215148cb83a503c21aec0fe90190ebe1d24165824104ea0b1428d452596d214941d281e1131a146a1d2d19700eb2da49bc80752d2228ba03ac0750cee4b8c8cb407580ea28ba16cd5c50e4901d603a93450c5101d6314919703c2080c1328cc114ca186428f82e30a4a090c03a832925f501d60f082431982099453282030d760e94161837105b2071499b875f028e1d243f7827726a2558c03a83c90c4a0ffc26d91f50b510e9617181e104060e945fb45c997ee50ec3a342d983c2080c93494c105b114966d484e11bc50b6660b84e1183107868cb92b11982078404887d483c3465c958862103c233042929187284e198c332865f03ce43141a88e2f05b114960f092b12d0e29342e48dd9003a14922e4ca4d03c2172400e86288b9333048cb92b12d0e29345378dbd015619f45d28699101620243b791810b9223140ac8d3719824ac40ac81e1039620a427687f706520c8c501824d088123164628cb69053465c9588621297117263108339105213b43fd8147297107860f091968a2305fc120947889e3056497441e1949a13c42e481e089e34ac453886bb2cc62da20f0ca4d256229c42198cc109e2233428888cd09e229c40f08cc1044a05649ca8de51a6e041477981ab201607e43ad85a70f0251aa538d687145d29be6d084e11bad07860f086288a2314442dec32b0cad144665e84e11995078628d80ab03c2144467d8bce8a2307842e58fe283c302acb4385bd086633041128dbd1bb214440f08cc7105a1dbc7c245bd815633041129687182616f42198657065636f2536c0c10a161bb2526ca4d256129ae3538a69942a2542533c15708ca57ea532c225003d2936672919688df186c14b92e5011611ba517cd9f09c23752514c5a71ce2163a50ec1f928d9284e34984c894131a4c35449fd9cba284c0848abc93ef0c142da49bf94de04244df4927924e3df20d9c1b3141127ce26e89691c91195e32b810524da1d643ad92570f02351497e465781224efc0bf81ab20450bc617894a50ec215b41bec7b70cad0b96172837d06721dc43b4943887cf1f7c17094b686af0f141f383570895272e0a6820e936f2c04a6389b68f3b1e744a84445934a140c31086630cbe136402686db03420b0422281d901124644a7380e3052527162ef92ca938710847c149c1824e270c35389c513824c6c7ac49c58f260eb401481351d69270e4e18793075a00a409a8eb89387270498d8f5c93834234353908a937b005498f49b39916007463e49ad839603124d4d1a30419269ea3b81808a47548c291454992ca0022291cb7f03fa30021aac1a9157500260048d5b0a460d5405585bb103207e462086830a9244c434e4549801224c46ad45238012356c62085231aba006c33b92e302ba07e4a9345238012356c1aa80091ab649cc405875b0a4607e4a5f8c408a4700246ad821ba6f205720a1d23302b9042e35e917324f501e6a32926c8013)))) (q (q (ReplayFast.packedGroup 6 0x1b6c36e8669056a135c214811881330204281809901c65a1c98b932881330204281809909b6135c0cb86690db61cc4043804d278e05649818a170c810266281809901021b7402686692bf24f1c2c8814d037e03749bc8bed07bd06fe040850301321b7402686692bf2531418193c70b2202ec0cf81bf0a5a10ec53042bf82ea1e220dfc503013253140e1852e829b030c50b81590819026633b842901320d9a08cd0150a06395414c94e12bf10266b4380af010e19a4afc819f0a06550431b93a9057e0b043c788f1010202ec70086770d820c0c04c806113b63c9408c8b28813302ec2ba92930891020680a85031cb202640408e0d23061b6c33495f92666053429784810991053604c85030102073c72c81c91582405470686dd03a2031431b86db0cd257e4af1802907be197c23540818a0639649f681bf0102531412b86dd068e04840e14081837e539c04c8e590a06053405688cf06a24f84040846c86cf250432043518a0606fc72c814d015a2b0405780990c8217bc9f69217268a13220a6c503029a026421c91832756539c0a682b5265506fea738503037e49ac36d86dd056a039c1a841bfa9ce02640a685030872039c92481bf298a0c120dfc1bf0132140c0a68439119e116c72c86d106ce040c90b8fdf0bde16b21b3d4e7029a026421c80db02fa06fc26a8503119e116c6c6867515561a14339801527fd06fea73814d013210e49f69015068a140c1a386fb119e039c924845b01c236349b784d70cca51dc264811d27b60134aa586a7002a08a419b88e70af61bac00d816b8b7e3d4a04cc5031cb2030c05880c10132539c20e943708460f3c5604099853a030405880c3029a140c72c81cf0aa22b0404c841d0852562c1c4852f0dba19a43a0836506ce009c00992cd0f824c9c15185ca829b140c72c90152d0e1bfc0a68703088a135c0b580c1083a0f6c214815f29ce1b740138013037e0d9c9758837051d05ae2818e590dfe053438184d7202a111438489cd0cbe1b6c043804d19de38342fd82d129ce036c94c414d8dfe140c72c90151142054c378834507aa38bc924814d0d220c120a6c503029a405445086ff02a61bc41a28e5907aa1bec71792491256073c0b583048b5b5a641ef416b8cea2aac2d6414d82d6405428188a10dfe054c37883451cb20f5437d8e2f249224ac0e78d8d0cc619a422e89cd115e0534264811d181e0a3c3538015246d0f561ea8ce2888b396422291868e13140c72c86ff0e06135c1ef802902be578c0568a731a623b0a381c66908ca4fec36d46ff8a0657e426d82570cc6118c8c48429139a0f7a378d26b286e38ba372c50908524dba2add4250ab51b4e215934a8d7f117426c93992a0e51fa35dc5d51411199634884c8820713249f640818102040a323c9fd0eae0e74b3c463389ce50d4482838b1a8118a611a8e688a8f151c2be45eb86820dc22e5cf25129d160e2c191cc8ab338045b7839d169d1496b1d8af904062c82291c831170207f460145158a464382289c4e910ed14460e881c92826141c06244718dca156423844fd8c66572a248c437189d1046b4b8411163d034634384ef08aa126435894952792130c41086470de6061c06887bf081e0ab4399849089634aec90544ab87823a42230c17d0e2a0e9606d83a487a706a43e943cfa2c60d463348708859b00ec07a420b8cee18bca0993e10d2a0d42104c545059a0824105968d07ba00b219fc24d067e0c8a1bac22101050d4630b94412cb2224c8279628861302442888ce08527022c14942d9aafa3cea13ad25d0f7906b60cd965e829f067cb09827481e3083c0788bff0612053a078c1ad01e2145416c952717390b66078939d035b03c410788e5060235ac0a785cb299e271c2559090829f0b5437f900516f903c616a89db041e148c18490d8814f230c043c503009a0b0436d4075a6f201d49a292170d824664a6d81e7218a021c0e581cf018a504c2ec9635098e088c730408780ea536c07883512332079c9a2827129b64d9439e82d71c4621f203ad3790d7e188430c814f035a3b04334866d0ce2085c107808700ea4a84956940f1266029c4b48e4d0e2a244418283d301ce393a053c66912660ac47398f2108c20b6203ac08704e2021c03a862126f218640d686bf029e3b041078669042e1174338866d0396071447d84c70446029c4b489511c9a490c26a8374814f029c36c8e89294d029e711829d1415021e0d6846508ba23ec0539413053a0f3c9178015096213f41b88685010e388a27ec1cb038a2122258c3cf014e0a74a0981ad08ba188430c86bf029e3b0447d8669254224cc7398f210e4a11861e98180879f029c14e9413035a117431086190d7e053c76088fb00ea4de41078669042e118c338866d12d23c1472689a323760c449508933073e0f4c39243118f8a29ac79240a7835a117431086190d7e053c76088fb00ea4de41078669042e1194338866d0f2e216c53689690266393404680a723ba571492187151c9e24cc3e285bb0d4e25443ce84b10de25a5463540a78cd2134426a86d714361bb203ac62126f218640d686bf029e3b041078669042e19c4336807500de051c0a984d109aa1b6c36b8329014e0c447198e8908461e5c1ff8969011a3932188c1cb010e06040828310814f1afc76086190c424de427e83cf020a) (ReplayFast.packedGroup 6 0x198c82741c3ad16070a181c4e708ed04a6060812885bb03f409a42c181ca0f8a123c543123d0176318805c82b7211c0f0414f89661932094c0c319c502063478128804304240104049810e2e2c0248b3f164e053c4e3404982b60c14040815b171201245b2867924924e1c15986c1003a2df4a04968725ea05742ba80ab26562d6416e913c82b7056c260804916c9056e02493b116c902064e3824702b6210c08d404996da02045c4804905822d64004849b138e04346729379161a1ed45be408196da020453c85af0f721d8cad58b268103119c5a188c116da01240408303170a02ac34c880b0fae1fac2008b5926f22df446e87d916190c0e1818b89003a50245be4303858257c45ac42c189ce0b044e342fd87160022160cb2702db0b84a638b6c809301240b68b7c80931824024416d8c1200749a28b8881031ac40408b8a8043091c53c8359058200845b28e47171651345934021858229e40d8816d166e00840438b8a82db0bf43c0816c85fb29e43d8892516d905b653c81b106be0ca45b684e9124a531c3dc82df0e4205b2160cb7514f22c9c143c0b516d9091e25f8b8882b72c9c53c8b6d287e1d843db8925275e2d920a7cb6d029e2d941238e15105e1da40939270829f2db40a78455093e316a0a7c24709da056c0d88a7903560cc41ac86c316da049c0a78d8d05fe41e4389834e848f13b40ad81b114f22db444e8d2f166d056e5b6833102b62dd425284ef1a66196c62d415b86620d643618b6d024e056c1438b37048e13b4282909505be44d2143d1c7240a3b12123c15b06b21b0c9c18159113a19c49da8321038e0a1a0adcb6d06620d6453c82fd048e1e043c184ed0f6220343b4892522fe39945b28b89166e130431f815b1f110afe2ea959884174c8caa98060827b36ec63a40f386ca282c7668f03027e04f474380f31d450636505808282cf18bc34a884b0415032eaa98371033a3a22047c619011e474a01bc2030a7a183c171824324d24cdc489875f0eb200dc3a487ef24ae23545fb85e90bda4bf4065816707d20ab420a818d248d08262208cd3085d074e268831c817b02f44869348838708244b141bfa76254cc9cc411790c2271a081d03d0d4e414207ccf190d4e3c9a053c38d0c2217341008e1d047d0266705832d1a41021e0439399014d021e281808726de029a043c08701f2215c04c81c3203903e604380f90a861a5477c8fdf023503e628180f9010e11a40df81d31df2045c08d803d0cf2117408185a483a706fc04c8087203a215c0e1c10308ba13220dfc503010e1a54040936f09b6070c08d4103810e11a431d850327c21cd434a8081202a57e40d0873103b225ac0df40a78132021c264901c8133021c040850308d24054283863b0206031404c8695014e1cd46ba80dd1df219d43c682ff0e32353204cd015010e141c234863b0206031480e8aab29ce038404c86a703a6046c28e8e8c83a7021c2348103202a1a5431d94e703b2141c28193e108da02040e1c1592395026604c89808207021c44390f10a061cd40d084db2c3619d42354087810e026604082fe810f021c04c850329ce040c3768193987e185c9a240878132021c0e193ec8207140c20e842306f1021e281809929ce03e40c98087134a040c08d874b0c7d040e0c9810308ba046a081c0870bee064c77c81030cea1a44339410383a6021c28184d70bde064c04c94e7134a1c3480a8e19073e47bc04085f701f2040c08b890101e1074e2818081010e17dca62804d0dba19a4afc93c70b224e9c07840878132539c9f681d30886021c334865f1e7d074e0c9809929ce074c0268423010d074ea7385030cd2135c0dfc5632935021e04386410099064e04c93ed29ce020428181930cd2197c348935509ae107479f9365037e074c91a844a83a70264a7385030cd2135c20e86d12c5a11620dfc0810c2e065e4e680f08327140c36d8081032606840ac87308327026404385030db6020460785fd25ee021c04c94e70a06136c721804d0132539c21180870a06303c0de844a813340542818099032607340b995f909b619a40438389014d064e281809901f202040c98ad9082e19a43a041938a06065c33484d72bf2064c2978d4906921b743c788f08327140c0cb866909ae4ea433380990326493c04084970a5a0c0c08d86bf0dea29440a18d411886287c5638e5719d9065e04c8081010e013450b811b0926106432041939556046a0a6d1c908e904660778008818f1bd400440998132020480a8503018e460c36d86dd0cd2135cafc819f032e0464a1284f30bc658d40a685d92ce5053605d8c8a8233031c28186db0cd2135c9d491830132020407280dd06062942063c09902320204281819b029a02bc05880c7039a039406e80d725ee527c099819325da006c2ed80ee83270204281850f060606fc02686690cce135cafc93a9278e59540e9936301764e640c941d3810203c20c9c4b12576019481e903120664034820903b208a103c0c941bf810219048f780f083270a6c0c9848e829b066c04090150a06053414c82c108520d344ae81d2829b066c04c81190102140c02686690cce135cafc93c7029a030c0e982bf037e4e9c2c7828f03c60f7a0dfc50301025314078414d8a06013433495f9010240540a680c48233020480a81190fd2284208cc0e30a06)) (q (ReplayFast.packedGroup 6 0x27f2079c5750bb503ae6a08dc501d627a43468221027e103407981dd0f2611b20eec0eb13d237143468221027e10340798d4107a2017cb07845881e70ca44f48797046207bc523831f01e504fe10580eb135604140878483145903ce19c89fe81d735046e2820b047a124c11080eb00c21e4c98d960f015e03741179105027e04ec82d40eb820a350415780f3096a08c40f7822d106a08bc41d83a3063e009c0ee80af017e030c0af81350fce59549a2830d1eb23ad47918f151dda3b241cc80eb00d2099c01a86e704910c360828d410276277c48789771d3a3a841338eb3061a10945d344b59e0604fc09d8ecd25b63a8a249c10915311166816902f077e40aa11ecd411b8a171c22c8493047a2e5a249cae318d212d4179875f0fb6512424944b58402124eb438c6488b335046e285c704420b84b4d820108b25a1c6df445985c235042e382212d3607f45f4444580be120a178c4e7040218441c882f087cf11144a84357841e04b42238009228a15747754261990629646f88da72816080408683e72765082e10582610d521a4c6e242619a8216ec1ab95f1134609849a286210c3a083c25a849309763bb410084588927318c6da96951b6509869a28357039e19d48f68bd92d060abc7da89a32be21a8c2dd8d410c42187423083fb07ea083c2ed94b50dc613440ac93b112a622bc130801504520bac1e8859309260d8c61284b5118e58ec17a937712b22ed225ac9e913a228fc9298a408927083c3748a4286af0d5c0e7968323da2f649a283c508c2112c1b880af08ff021c1e943579a82082c6e285d506ae27a451180a7147d0d5e2238d41134636dc25d8f67086e35a2105c5811a82082c1ab847f0bb50d5e33a8871230e0ef422381cf11be2f641ab43bd87861e4c1de447fa616082e2c08a4308fe19a4a6a86a90bb64de410581cf0f5a4d141e284f30aea1ba2105c47f0b0219a435485db26f23504521844709262e5c5f08723044212ec10544938b8e07f4635822128a254ea23fcd41055e290c2e384f908fe124c11e447f88fe35042e385810cea2e5c5e88221096a043482b902f0d46577a27ccd410b8e04145f4823d83fa0bcc3af8737047a088463544f394165072105d1091ece282c10544c3978e0a3a247c20118ba3594110848e896755fc0a04493820a0434259448f8c224eec3ef8739047911b6b238eb6855f0abc23686ad0cd619a48d8816d0926123c1108c6b13e240fc23e8c5d0236308c27c942d0666307a247d309091d124e0b682af08da1ab433493090926308c23e811b09860dd463589f1093e3172261c22d045e005405791a91d19124e0b6849318d627c42528c72897f20dc9ed44b9893624e21e8c5871e050e8e1d683af005620aa157d309098637748d8930908da130c70182af1b8a13bc250903f229e1b1c982921f1cf90abe8d8930908da0f4470186ad0cce19ac3348c3d1a820e8c1948339055e32921d1c86908fa34d2157c31f06da0dbc15780e305ae016c1d143d18d5a19a426184f908da4c2435791b109e6099410783d1190a37cc29182e10c2638ec8fe43d1a3621ac413285bb0cce19a41e88c7916f20e8425f860f1ae612e46f744f988fa0782279c16d2612320c261846d0d5e16ec356867b0cce19ac98491b109e608042db946f105a1d7c3ac87db24ae512427c8de117e2376c2818cc906724bf41209445274d140e93a936325de4d7227cc4f30d5e16ec100846d28de1d7c3ed9449261246c427c8503094a296c27982010d5e16ec23685b7105a51bc3b087b70ebe1f6ca24850312764c243658f630652141c9d88bd68a0f1abc2dd820128921ab49848dff0cd64d7466a4503a6122f945718dc289f3437c41b846d207e0114356866912a513ce9848df089871ab4334847d2612369c61193091b8a320c57784e92626296225fc615180911d61c895a9060511b62368475261229640868da6896711fc6c7447588ea4c240b684938442123e0418477941620ec1b6447588da11a62348c5c88db1ab433495f288d304344f84467931631f222dc557075111660fe8be288932b7c2748d92888b1114487813b26d111169b88e8a8877166c98094c4885f02dc2a7842e88331f140b644179036430483b813920690bde1709201066241bc11982f6882b3d9c02f81028827128426141d586861cbc44186d9015e21340ea440d85c249648054401ab160f7a1f4c68323c62034a5f8a1d0d350f8e29d823f04021704a21437d84020bcc2b5837d0ec1091e48a824687ab1844271895a879f04344df438990a60e341c784f902122b221a8cf2502d90a1e3098baa8497236c76e416d964e05b41438a78804300840b6c16d0496490432795e719f62e120b6cb2706a2041480587590f7601245ba816d166e092c4f0959b0ca61acc5c285fd16da13b48ed89c686f32c9c5c4833b80920d440828b7519e63a620b6cb27138e01241a881050d6a092c4f0816d1946566a125c351020a01245ba8379166e2c9c4e3833b0ebe1d643b187ef0eca20548cd8b892be22e141c4832906722e2c672937923ea2c341258b7c8713271c7328b6c86f30d44082804916ea0b2476092170cea2d940f094a917110a1e024828716e9008659f89c7004229e21b3c6f901e10d469cc89c702db2c9c02481e102da2d92143c287138d017602e8412863b) (q (ReplayFast.packedGroup 6 0x4ec401986bb00be03ac93b8037009a111c50a830d1df63d3c15d8c3680674ec40e880f501d60744049812f2c1e1e5c02693b102d20a1c98d803b006e05b4079822700024044828902f208e412c21e8065024a049c09180cd07de00cc2058377189a087410f922a81e7074421a8e62812703ac0b6804d03a205a49d88287263600ec8e1805f00c24974991960f086a04bc00a86c7082e024c11680f304664c6449a426194b2170452a416983a24ec4026803706b2470c92e960f025e28540048015077a08b48828d7b086a583c991803b082a40048749125219605a441241d1a762013401b816d01d6098450a84470716365c0e880091af627ac17d8a4a83a3078442e810d0f5e1d940e88c3b1a8e1a3c1708c9e83a30744a3b838887170abc075816d006e01349d8838b0b76285422383c300120f1446b89c0878b00242238d7b14b20bee110839d22120bec8b243c3871616ec6418037009a4ec40f080eb001231746278491252d0986075816d006e01349d8838b0b76078413083c50a760f441e9845510ba0f0c3d786b729ba4f5a1e9d3b102da00dc1c585bb04c2123c1e243d1a7a20f0c51b43c594aa4ec46cf82af01d605b401b804d27620e2c2dd83c50d460784233942d09da13bc668955d1bf909860b6803727620e2c2dd8260878b365c9f18455078a37446b68a4b0402043423a43c5a7c6078434583c3149231bc42e82e1024e0884a0043c383c216343ee87df0f6e1d8c42e823f13e10e2e01b804d07150e6600482fb12c90e2e004844707850e2635d83ad25e50bee1d186930b461aa2096c4a1001103ce437905f091a4392026d3b1006e03cc0e791ed17b2013458b94b4809b0abc00480f3039e2f644d191ed2d0600dc33a947706c2162436083c508961a8c2308371015e036c3f2804d07a503ce01b80f3026e4b6cb0980ad018214c2079c03702da03ac07986930d761aa42dd80a7025a27f40ee8389095224b2096c0eb02da00dc07986bb0d261aa42dd80a7023600241c580ea814f046c00493d1025a0bec05389e685f7126c82391d127c9029e51080a7146104b627f885303ba080495f80a7144103ce07993052c8e14ba079c11b006e03ac07987570c5a04b417d838b8f5a074217dcd35262630f20e8c4a91d2d04b631687570012289c4f78a3305c20e2c24d847881e70bec1cc82af05f6583c08d816d0cea04b41b486c103a203cc41a847083a30abc08d82fb2c1e04b40e8803702da0924997822e8733583c218803702da03ac00484ff073a171c1c3822107a222cc117438793ca41b44f342fb80121eb44b2422783ba1d5c110812720d241948318f9b044e419a15bce7f0c52399a10cc5d31076147a09fce87046a3a12049d055211e04e4866403799ca024c17d9379006e103415780eb092605b433a813f2c1e110c29986c106ca0da40e492dd07ea1e7410c82b7090611f408283990cd20bcc354875f0b76513a15bc79d056e046c02383871581110e01b809305f64de420680eb092605b427693b10236110c28e888e827f024c17d9379006e1034075849302da14bc29b84ed086a4ec408d8443027e223a221c20107261574b1d8e1b1235024e17d8037236a110c2978537260207440494443855e03ac09782fb26f200dc206849302da19d42219647233a116c3498563245a1aa416f85bb256e4b0412480090aba0bb43b087b7093e214c51891470971127e176875f0fb600244ec8f09102e28d217dc0eb006e124c20693792be2073cb4191ed134619d417d86930d5216ec0b686c107f652d41cc88c714aa3bb44aa89d927622ed45a389fe85f705b407584f30bb64c143ce88710b124cfc17d4493a5b6584c299440da6f2083a01bcce5006e10349d8816d01d62854249849f016a129481381dd0eae27f41ce822121ca0e8c86944a583fa267c81a82331d2e49bc81740b58d7612941c9855d2c7602d4a8a44a58a3a409a24fd3b1081a00dc6728493055e28540f083692646127c2dd84a50baa4a8409b812d247e15748138e3d11e6214a252c40d19ca4ec450a803709264c8c0b68009255a3c041d7897f03fa267c74b449fa646002478083c28927083c30e934488e3253441187e10c8d11164748008850f127c2528d96806f33949d8937901d619d476095f1081a07840b68445092612d428c89ff05c649a43ac876124ae1edc49e803708aa0a1c4e989c913aa275c24c868f08e23c22143c9ff050e295201bca31139e28d44288036896b05b49d8937901d6103433a8ec11f6a1114249820f021a365c252942320bd124e0fe820111361572236c6750d22216a222c20f088a28548134459975627fa07ac11b0076493c07a444583fa0804a8a8ba92ba62f52206d3b126f219d420680eb24ee05b450a805f19ca3bb41ccc05f07321572206d3db230e4c9a1ccc1fd2c7647c45e0431f83fa08045ff430d824e3ad2105c1e1016a4c4c6cb41099cca058c3b340eb82da0c7c18680eb0d261aa42ea820b073204221f3c51d1d09042610782011a820f9c742810914850f9e097960f088a1eb450a90e521c60ecc874439981d61a4c35485bb063e19d44e68c6b2d2a371a18fc0eb0d261aa42ea8dbe861b082c27d426784021704500410982122b72124c12d06d20f9a11ec61118f907be11881ef14160c7a0eec9a10212043454b413f92fe) (ReplayFast.packedGroup 6 0x156a007c00b012225c44838937132e002421b800f066223b2007c09100aa0214045806700d601a485890a7215e0a0413e82b9001e094421381a90489003e007835308dd015678d844d276d01264b8806700d20564483899711fe4e5c196895f0eee1922007c4e300ce01ac0328069120e265c4c488ff0c1a4e5c1f887a50ee9002e0bb8675000b1b049cc81e107e5000633a816900ce01ac0348049230e4d1400082850016429400280f680174d14142800b09a6019c034803b1d7d002e9a2800b104e4ebc131400b87ee14d2000c67515c6461c032806900023c3c95194931fa6134c7ec819f1f3a12344af40018002001626082628003003c4fc806b00ca2b8c9a282831f8e09fc7ee8675230e018c7fc80011ff614cc297964119ce071c68d8fff27d63fc424280051f9a07b418d89671fd5001603580651fe20274051809f014208cc9a0800a80030194035800f13f22b8c9a282831f8e09fc7ee8265278e3fac0008ff102da01ac032823304723f3473b879f1ff900064fc81a300ca01ac7fc80051f9a469c0aa800117b214dc02a80e11ced00064fc809d0146027c050806b00ca05cc2958eff00023fdc7d183b9027625ea002c50f02c201ac0328233000a0b1c7e1400593f2068c002800300d601940e6852b000e3fdc7ff83b92c71003e5719345050609fc33a91870006019c032949302de3eb40be8fa71f66071c0e681c1234e3ea411981750a52001c7dc8fbb001e3ec20bacae30cea461c0ba81d1a936118c26c41c1839a071c12684411c8605d20b7c15902dd05d6770826282df2b8c33a91872616469c043815309aa134c789937d033e05d499985330a6a130420e816e82eb389c131416fa92601941ef8385291e260c0b7895f02ea3e847d2417580ca12347f68ff51fd235e497086c5071e25f20b7cfcf2006162c7f940f782ea14dc5ec8b16809303dc9a283f30cea01249d8816f03a2070449b41d180ce019427388bb1286242c101838d02b2425c7088fb082df4de41134049a68a0fcc436816f042601240e8416f89ce05ba0e8c8b702f204149d7404991fe019c034933703fa012207bc4c10cea4d141f980f70426139c0b78841109e4de496081d082df04340bc88b711ea4de40b7421380ce01a445d88f7266e07f445241d1843e05be0328069021a3b8c0bc88fc81ef4d141f984c10cea03dc294816f09ce24dc9bc81c192aa25e20b7d3451176070404381590bfa25744ab862329263c4c3f88ae081ef03dc45d81c102b20924ac289430c2e390207bc30b07e6019403484e701ee22e44278213021a185c771892e81ef4b0407b416982d2264c33a8033098207440b7826311762104086934502f20fcc45b84e71172255410e42638cea4d148c383f3044f252c273893682df05a44c9816f03a2098c672822704e9098e033806510ea210413188be84eb019c0328881109e24a4131d1f71e9505be0b489930066130408d81d10a1e019c03288551176221446c816f09d6339442c41d1806613040e8894a8493019c032806904063b8c99b81051fae23da0e0c61926f2251c0e0894283a307449a283f309ce213c30c9379043f219c0e0886283a300cc24b81d104ca0194034810d02f23b8c10f87b90ec620fc43c821d044f139c1f99344843f00cc24b810d02f218cc10e888d26f2220210ec0330982073c9a2821d11fa24bc30c80f6843b073ca049379042703dc47a41d189d2074438e91e30f66043c84e41d180ce01947a541b5a4ea186c12a81b483830194034939f0e8623520bcd38d127905a64c9897102f219d40c88169242d06460f083f30d8105a61f984e509c624dc67282c902d105e60bc88ff127a0b8c3b891e315c62324aa888b082f319d4360897111fe0fcc271893d126e1dcc30e87ef215905a630e86190e99049634b80f0824711bc12780850a16127207ac46f23460702079c45d22f60ccc075d3751a4d033600e869704ca155407840b59bba088463940a7a52a0a5a049c6bd24f61d8ca5f8acc80af00b4693966880a338bc1b9404da976084a020c55d10a6267c0ff83ce806f25846478dce806701043fa80330d261aa402085a3006e01342238548808300cc35d867500a2083c146805124ba00dc0268447276228540208d7b1ecd010607580330d76014441b813524ba010401b804d088e4ec450a8eb51df63a5c093810d188d0146020809300ae10d40c0803301d6010402693b1142a05b405a80330d26015c03080af2386004c00a84352646024c020804d0cea09d414783710c36014413188830d8e30e426c4057809a4ec401986930d5200dc0b686750622015ca6a819f05ba04d409b96130b2600a406092a111a6137a02bc2af276205b402680eb00660c441b18369142a024c35d80370f22010434986a90b76111c1ac824906ae35ec05382651d6a3b6473c81610322015a049c04100661a4c35485bb006e013422393b101d60abc50a81e102da00ec1888363012604d412480f281274ec40b6804d00760c4401b867500264f0c3604041809a4ec40198a150d7600dc0b6811b00be12fc04981792aae01049a28027278608a44a84093855e4ec401986bb097e017c07592770d261aa42dd8037009a111c50a81e102da0334188809306c603ce0048d7b1e8a3ad446b8eb705ea0e1a066c04d00be00dc22383988127))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc1b7836d01c61a44333865f0cd25a1c36082d7255a187430b82b5014200c405585752ab61332050ce01014246142ba83b10b0502862ee857a813b0f34176406b80d61a5423b836f0d221764b1a92db2ce501ae043869508ee020c348867b0cbe19ac0358a5f0d8218242ec80a1003a521404e8c65164231e460d85c50d6a479426694870a4a388462540a19c0231fc594907f184101ae043869508ee020c1b6836f0d220284700813d18fe2ca463685c1040201ac90b85d90eaa4382050c08701c606ac34a801d013a31945908c79153a3ef473a84a30b8a144c2768c590dba18fc37282b51ca902766e88b71044231ba035cc5f2cf601a6ae882f280cf1084a414065817e0d040a885eb02f605f4af293fd0645018e0318cdb113a0192031c06500c6019c45081cf06e2039c46f8d31286e485c7128ec280cf382cb4188a1039e1324033818102fa04140a385990672322a033c3f726dd01966d6967b039e019466d926d19161d6492b80871ef6564c7054065839e05647bd40638652372c0e78c8b02122982010c1e11755003e12a854b09fa06d45d9400b810e088a001c10506110006001889f00020cec001c00f132e0004051800b101623b406b8f8d1306152c001882d0f02519c1bd862526c62322007c0d701460004005880b1f1a260c001818b1192003c476400391fe01a405188ed22e21dc48f180010efe002c40586830d361d9cabc8237013a000c050802129325304396402180d2000405188ed22e21dc41f4800b10161a0c34d877f0ece55e411b88aa80171dbc49e88ff00161d6c03280210002002c15180d700c64e640ac917b022a044c693825900590086005875b004201960fc848b05e5008601082e101ae258c000843311c5008601080a30002002c3ad83590d2e0bbc08283668043035c5cd800b8ede035c03580f30016248c49e85f111ed002e03580f30016008406b85f10ede000421980ea8043019c3b7871b01ae019449e8f4b11ea13c4440400b81e61dbc010855501ae24f4005402181ae15142f8802081e703ec07981f9027603dc0fc87450146000434b806500d209cc162837882771d14051806500d222ec13982c5114903ee3a280a300ca25e407d88bb066a229207dc9790e8a019403488d501ef22e4033876f0e36035c032893d1e9622dc112887481e7258c06b406b80020f8403580f701e605744bc40f38eb61d140fc80f3297e22d207bc3e10ede03ec0fc80f681f7035c000815d054613c407540f78eb6035ca5f8cfb11c503ce03280690e2d01ae3d0876f0e8a028c000806500d21844035800d11b245c447b80f3117609dc0ff88a481e713c406bc00101460d6405d40a38002028c0b688c10d36173c00440a3920e028c06b406b80d60194308939a81d724f447e40d7800200744bc40a390161d6c00088ed2d0e2324a9d833a80431dbc49e875b00022344a5f81f90285001608d86792c5500060b48907000200144644001800205a4010400183fa0b14000806500d209cc05181b1001e2112051c7490f0a4a22024c1fd02d9006e3b69286801f0b840328069058a07f41d5400b91ea070c49740018002225a002c0050c364d144c94005800a262449b800100d601a444b84eb1fde5a1c4bc400599ca264a000c99302d2000400281590016007c8bd867500c6003c34886c10be60fcc0f0845d01d63f7a007c0050016007c112890700c603cc0f089711192003c4cb89370d621854402400f80d601943d1899711da24dc19886890c2a1bcca6b8f0a800b00140338069001e265c48388ff06261a1c4af400f800a25c44cb84ef12bd0016005806300ce01a434880052b16003c00d9183298a012485492f70532424c787806700d23c6c853851712e101262fd82168037003c002800b00ce01a400d8f0f0092028c84980d726721102051c06900ce427c033806905aa426c1ad89068093003c005800500363c3c02486d52b161a4433a80a324465042051c4cf0cea19cc034806721565a643c590991e0a260c9d4858b21450126002800b001e006c36a84cf00d2019c8558f0f2bf6012430083f303c24dd497b80968093019c034854b0aa6260c9d490a30b164b3484c401b8d2219d410b85fb23ea133cb11400f800a134c8c1954103420d32002c00b0cea003c00d81770009006e00d800b0d2219d4033806b00d2429410b9623057201240fa83f308ba0782024c06b00ce01a4852800b0cea012200dc00b0cea019c035806923ea006c8528049a32a1b0200dd1830016003c33a817709a21b041f9848103c1003e348867500d601940348fd513f2085c007918323ea13448ca85f92499003e348806500d601a47ea821713f219d48ec962303e613447fd965d10b603ec7f882d51f4612347ee87ff1151002e005806700ca003c0ac84f113f205f416594931f6625247d78fb700923ec405183b3269a006a024c2cb03c2018c9c9815913f20fcca3b95af02b205f49c98d8d09b24f6c338829714220c82007c6750322002c0078049014705f431f819d096d003e22e86750d222d044e694051e1e4a8c2698730801719d4033806b00d20244005800f0d820a141f990a503c23c6c8539399214204141f5817911e9027e1d98008801f018c33a800b001e02140458e190d820944142850906460d240624055a716095417483230696) (ReplayFast.packedGroup 6 0x115406580a11c0a1acc29f87fd0f6e11cc9aa92ba81431a44645816d0d2a38040f2837506020d0c05040cb8d22372c0848cda811302243488dfa811302243488b890d221a5470080cb0ca61704100853b0cce035c22a83e32d2a03443088dab0c4a1c146b340d78d22372a065ccf90d6e0f8a044c691191501de348822280d7021c00c834300ee01acaae407780320d0c03b884d0db201ae03591de80ef0d0ca4e89f680331a4400c955d0066261c2948369068647d42e888870cea0224160843500ee213475d930708b6115c34880332aba261c35381d51f32516a03bc0330d22261c3538bc4803310d406580770582006498280c6819700cc03b852900320d94ae486a7260a03aa05cc17501dd01dea62801904761a448c18365006610d403b8e33085a33d40634077a98a550400c80890162190200cc88728260064a6291830c724f9c1b280f313021c6406e80e500ed006601985290d22022407491f52b92470400c89330196035a03bc59b1a99006600c814100ee02e438c859b086a3532074d413110e4f9c074829d01e70314a0d843881d300cc04481cb01af14a451e84c48113022434a94130a964f8431786d9068603a405880d70cea03cc457948e81e7334c267845681d31a5431786d906ca0d0c0b293e10a96504c1048e4e81af022434a862f0db20d940b285110016029e2658447097a29148a540a5911603cc8b48fda8113502404480a5014e58d40058e51139a083c28a40a7811250242ec40a5860a0226a0480330d22221c04483432afe261c3cb86d91266509435381b901ba028e10784188113022431b88870d2200cca04823b294e24cca128d5301ba064c35384190c6e221c31a8909041e20dc30d80a705d611b4a2d4089a3ea50241b28c3e80d70da40354075856a4692005c00b00ea021c00e808912620a8c0fc9509024102260058087003a070406b8c270146142c28486211c42509c9b28ba51c5e1a74405875b014a07e496a82970112388c07440a38016021c00e80a2814b49a4a668c1a80eb23e406b850b0a121a5c03a8e2f04e2072c71191de80eb002c03a80a482bf50a471740f589a605ec082948c81af035c9fa800b01ae057c0e381e7014a072c056887b0c3638bc04280a701e9079e0e3887b1c4638cc36e8669218a50920e3c3db26da335a0afc01d0016035c9f08bcd0382021c0af93f5054654240fc81c726c2358404941c78382035c9fa82a303f2002c043801d2a124f845e686970c36485c04993e301c612bc6af931d2a4d024e6b780930d6a2b44664415f8142035c33493850546199c0e0800b068e1b440e394b3274e057a0e3c0d70da234040058669270a0a8c0fc8087003a54242fa9217174a04866b780e3a99a08f462540d7838204840f3801d0016021c06b81470c7e038c43d81c681c7078405582a303f2549c63d8a9d1abe3164558856e81af070409081e70016007466780ab010e07d4334865f0cf61a5449886991016035c151950903f207cc9af40d78ede021c43d81c70d82182466895a7281a0ca40f080d701c64e64999837083eb070409081e7003a002c04386db0dae0ca40fa821110f607fa108cccf0156021c14e86e503c224c4393931483ff0ca400e81c10016388c0e58c2f020a166466841f581560a8ca8481f503f207cea938ab118f5079e8c3887b0cc6197c0f384d90db61b5c71182d1279a28a48c841218382002c00e808700ee04840e3814703e62f24311921726ca078436d832903eb333c35e8777015626bcad38c1a83e701d409041c789b2095c26d866908c610a436d83df23ba388a090c1c1003a002c66780ab010e54e40f984d9028e135c1e481c70c4a0484a0985c312621a649af880b1f7a1504154876f0fd60c545d885e6838f007400580870382333c05586dd1112309c4988329262a1a647de8ea505510486043800b003a02ac0e08ccf2a7207cc09081c682bf08440af41f388ba0784153412183820d1c26c8121001654e400e80870382333c0558697184e556428d41c78e6a1b6c320866901ad07061a1957f0d2e0c140e040a381462df20e0c0a10f29002e10d86770d824fdc0e08697001615d404384c703871a5c6a841c1a7621a5c04384ca836b1a2c5e1417783c205da0d8d53b27824a220bbc20302ed06a68fe865b27010346110868b05c252fc3af87590fc61d941364001800203420d1c00124510676000922a8333000437e4191800248720c2c3910402184417886590cb615b4a30830282f34de42ed41778c2623ca0bac6a70de905be1cf8e3082d33d643538f5c82871304019413d9c42111a09dd1b100660bfa084d42d14c103e607c8f2281f704344c740f3911609a413590d880b70ed4004403d8d5620f433380b901e60dcc41d82d10106016c98d929d2352598401e816d046a0984859905d0272407a02dc981107a1aac33380b901e60dcc16882cf0332016c7548dc51906049c52c405b9076020c2c2816d12ea016c14481311e7503ce41e843508ee03cc33a843501f60a2436040fb907a11dc07bc97502d902e679c843503324214132835906e6431c16881851e7200ec8d48fe7005e00f48218139017103ce481816c81d7002496780ee81c70b3c1688641018a142c36e40d78a123d9436e40a398fa37546df8bff094648e2050c691060a01ae03580870d2a)) (q (ReplayFast.packedGroup 6 0x5243718031006652d4a3b8361134600240128087023a00540cd8f2d0d4e08a408f84c324d5047e1cf85b302d500c607481cf033600c44d1916d0bbe04ac7a940ef8fe61af45d587810eee4c3200dc01b279d02e602a862a8083165c2d080ec804b14d42608087017236e407786a5260a46d4980842b06fe51dc0158025002e070c0cc8193119626d40ee811f10220cc43e4837101f60104114861b1c5e1c045a2411f90ca137205cc6a70982075405c93052602175408f8e8d02da078c42982011dc9075635080b9236a4c041bf819911965a62020c041041a0afa020c20f0236070c42981c70082173477741d391ce05b20e3c3cf1309070e74d84ab1d2907060048017260202e20dfc0090bb61d440774003a4d249b40fc800281430284aa241bd814245e20dac0a1197d068e05081d2833702844e5419981421bba0cbc0a108d5064e05088ae82eb02841c14165814207da0aec0a10b3d05560508f3e82a7028460e415181424b020a7c0a11d8100e6050803882830284b324125814237da091c0a103e104460508944821702840f540fb81421b02076c0a10ce5033678b959b0a4902ee6fd952328910076470891a801724c4005801d03f22304a668469291102ae05085750d810236201841f2ad1002e050800b280e007405581f9037d007610d800b81421a5c00581970175002e004810b024a0074005808d1902295c8038da2811b028400e91b300160504405875b0f6203ec358867d011a27b451889d51d32053c0828a25247e4d5c0f081cf25823f5c0558a5301da27ea046c01d23660074005814110161d6c07d816110121d948c0876f019a143c0e7811118b20b8474c808d020a3f5c65b4111821a048a07dc8530222402c8be9456819b002c00e81411016078407d80cc82834dfc51d4125803a0024253848b02471a5c74c89b28217042c00e8697290a45b42ef84cb0385042e050810b01d227340558697024649cc405875b0282041409289b28283028407481cf03020a340184125933251ba091c01d001637f2085c0a10242461c00e800b1bf202ac15181f92a4e31ec76f8ab10215048605089cc8223402c62c410f93463aa2084c12703fa3a8207acc2d02d903ce37b819881db49cc405876f28be1de4b3b408d8d120ce47af808d0ff61b2407682f881d70e3c00440e9a30e028605086770cea2712071c3bf0011032e18f816c814319d418240939bea189c6fe408f849e4e4494c408d8d0e0ce48fd408986620b8422a82ef0eb21d843ad83810f6e1e04239835f09d2020619887670f0220b48e7943901020d7470a94670556033c27a81a280d3109c964400da1ba4c8c7774007800e00346f28da9000e18f46e4938f00d100366d4800d0066125c39f8089011a2b94a698ada811b0784ad587610f6e11cc0468455148102361058dc6811331c45928c69040201a2038c4c5006500366d4800d000e3812006c00d0b7621c40eb849703c22bc408789b1023638ac0d485610abe1d3a006c00d0aaa001c9a1800d0d6e15548878d0d1bc615940db87810f9a0d7c1948dc7230612647c8400d800e00340508de4801b19d40f0800d0ebe1d8c8f187db0d7a159c32883910ad20804490918716ad0036006810f0ef5003680582f304022c92003c089000e151430b89dd0aed001e043800703c200345d280e880db0b9c12c4007800e01b4044800b0d2e03c4788800b0d2e03c499a808880db13c4044405580da0214045805502aa05442ad4007811e021c13780cb184e0424044861b00e2363443d8007010e002c0658077011a0f74075967101ea024c0fc829501e602140458f1b284a00b486293a912d20e5493e945a812709bc0f080e3012503d630d8d8d0dbe1804996866d052643149ec40eb8c3636342fd824f04a61b7c69d834d0342066c38a408d8016136c0a9873080e3021c13780cb000e309c5d2869d10161d6c40987d103c213b407a8521035601c4a468105185e023a038c0cb010e09bc5d28c270d3a204c3e881e109da001c40580f50a4206ac284850b011201c40759429284901c6038808d018903d666493e3281903ae043826f0196309c5d2869d10261f44405875b09da02240f085210356023c30d80f50c05023e06580ea811b09bc6138ba50d3a202c0f0824f26c250346684007810e022403b861907ae299c0888509011e001c2ff86030cda19bc3308071064e0234a0c40078a12142c31b80c5000e01bc451411190f64bc40de808f2849032e34b80890a8a185cb4380cb07ae304c63b900e8197021cb43815d03f21a5c111808703c2032a084c08704de2e92066cbdb019a367a079d2e5024626ea075c00b024903a634b8bb881975334a018d6e8113002c05d4077810e022403b826f01d2367a03bc0cb011209bc03b80eb08aa03cc0ae93bd18d503ce22a8dbe81d7078403b808904de032c07580e900ee022433d869d10121d94405875b03c2515c088869104de1a546df8bb91be231f49aa94bf19a219fc15281b5281a081cabc40eb801630a400587b108e6043c68a800b0cf605749fb8ab703f247949aa8c9c8197022400580cb017503a63488089001602ec34a8f9680d701ac44140d7819e0672068c06b2ae5032e33386690e0a1b3c9c240a19912372431e94d281131a446d680890d221a54700807703c219ec6458dcb05c2) (q (ReplayFast.packedGroup 6 0x22c02b808500d1015e6c684d908c6015a034c00f005e5a1c074824525d214041aa813f03d5003e0a79687001604840ff853d02b207ac4b081410652003c4ae84dd09da114c3e182e10291003e0a0832902b201a419f8da52d0e002c090824f03fe07ac1e4807329264a949fc8cf704aa0f64213800f1b1a19a4336805712da16e20a0c0692d0e002c090824f03fe05640f5957f064219c426e84d9001e0f24276950504a901a60ac80fb02820c8c19082850ce205f426e806909b10506b43800b0242093c0ac81eb027e0a1418b87c702f904fe19481ff02b20c94338866b0cde137426c83c9292604fc70993f9057a16e412a400f867e369400784dd09b2524c95295af084e00ac2a694fd16e504fe68f832281ff195c10640d98352194ca19409bad0e024e04d80e92c6a0954005800d047a024a04dc00b048a05b412a800d04cd024e29d8092812f002c1fc818680ef117402f8480807300e401b8087060a065201cd2a10392141429a960f04c20c141b592490342069431f827a806f00dc10381cf02b200e40be403781f6021c006803703fe054430b816101760c1410780cb203e026c03b8fc481270fe40984037806e4de4021c305054900de0b080bb01f618240438261001a0c140a4900b05c21d643b087650e3e025c2768037012605c40d5836f0652010a049c1610176024a04bc00d010e05242f081610176024c0b080bb04c221cc04b4077812601da04bc63f09b609640e887530a69024e124900b23c6018c03e959b0d6207ca03bc1d500fa082a031c5ab03cd010e379943903c9003600682a30a390036082800d005e073ca5a853501b65a0c07d828b07f600ec04b9653002a010c3538fe504521062021c00d00c500e60e783050515003608281cf02f652d400680af01b211fcaa9400d820a073c0bd94b5001a00e40cf803b117a098201cc1cf296a0a2c15389a3039e237c395802f296a0d8c35386a501f600e420c8a0b02820af40a9866d0332505201cc20f0086187404b400d820a0a9c0e7817b005e237ca5a82a3270e0dc40cf82c305ae0ac415a80fb00ee00ec14f86a70d4a2d140ac84d102ae134c0b68039012604fc006829514b1024e2b9820e801b1a9c293800d0aba070471a403981f6182408294b501fe00bc46f81cf054603b430382eb002a07a49e186e1043204fc01c8d79012615744ff80eb0d9901de03b94fa854f308c0198304854b032c2ef820f22da4382145c37301f60364145891885470a9408282a3296a49249c3802f24410a960a183048547050c119429da10204e4861410189ae1374080961483a704440e942998402002a14bcc83052b09f40b642938992284c355425b87ae096c26e84d7004e5852146c3d709b500261e38008850f0e5c004428387360022140c3bb001109f62e3800884ef1734004427587820022139c3b7001109c6254800884df0e74004406f8d1a47e2032c1c500c9019e037806684db021c165400189c20002135c6b51d6109a626583ec849718bc34a884a817702ec125408186621e04040835e8177054405d9379001502ee05d87df0ec608cc8058148817715540ff916d0aaa03a405d424b841213ac1034235801215e4182885e84070e3400441bd8496002209fd34f192604fc09c8ea1046a3a8a085c691037a1002026c10b009902f610192690ebe1d643f7925705c602f20ecc2e305c207620e1c1870486070a131c4130011002e0058dfa8177002c05d40a78016029a031c00b00c509860058a60806f002c01b40998016026212cc00b0961095e005855884ab002c70042538016548a128c00b0979093e00584948493002c93042458016333211ec00b1cf508ee0058cde8473002c4ed423780164aea119c00b087d089e0058d2a844b002c59e421f80164d0a10ec00b1329086e00589908427002c4cd42118016372a106c00b1a41082e0058c508413002c6c1420780162bd20ffc00b1c0907de0058b7683eb002c5c641f3801630420f8c00b1bd107ae0058e0a83cf002c6c341e58016373a0efc00b1b61076e0058cda83b3002c61041d580162e7a0e1c00b1671066e0058b5a8313002c5f5418780162c3a0b5c00b1b59057e086946280a7002c02993791bf5034618280d082ab54a406241498016322a098c00b181904ae30e85468127024c6f8408f8c36154c9038253011e04c208fcc05058a346208ec2c5186503ce47780ec8193305456540b380123d0416086f4804b00cc0048143039e237c9c3924901660b3401282b303b101fe956925506d900e62dd8033001218740a181cf059a00941fd81810dc651dc08e919d002a055419b85be806346d49b7402fad0e00bc018803905164d1201cd26b006200cc0e789a3001203a40a18025005e021c04281210072281492a4031805e0c14924828b01f500be4d1802f028645b42ef83051e7100be0e794b50dc6047400a822901d2268ca5a9477006200cc1b088df039e05f40a486e3026659540908009004a526c293819b01f6099401792491dca39bc02881db1da23cdc79d808304fe032420381890556077c786873b1e6100be074811f0dd6268ca5a9477006200cc1b088df039e05f40a486e3026659540048025023a00bc0cd826502c21a9c12588e7056e057c1cf83630192101c2e98a1900fe0ab40c380f2823f237c07481cf02fa) (ReplayFast.packedGroup 6 0xe49bc80531cb255d480b84d12ab5014e00780370d2a00e403580e9042e07fc10780cb22da177c86b81c3007207fc034800a807300dc03580e9001e01740b385de806f000401b968722da177c9cc830500be3ce201bc053006e00e413081ff00f204c40f5821103b60b940a44039801e152c03c823b00021174029800d026200e40b680bb04b607f41248f16807301e402981cf007101e60008b9b2d0e07fc005816d00d3076c8b68f8080c711740b981cb0c7e137402ac0030881014e968800080a3092405d804783d6084413181f0802311746f5400f801e004404d861f04aa177414a864b008e014a008c011001e09542ee829500a2206419e822721de0154385857a80ab095414a85dd02da45ac13781fd0311014612a82950bba003c8c283ad008e0154028800d209a017c7ae405584aa0a542ee8053888e09448b3805184de0842023c23500010046007800125ea01aa007d6350bb2003c03580e9047a004412a800b00d603a411e83e30291004612a800b0a76032c107800104ae025c87381051a11003e0f5800f01761ac412a9635001614ec0b6829900a246e2007c6b101260954b1a85d9001e002c0008047043a07c40b681db07aa3e0410481ff0122023c134400f801614ec065820f047a38fc2b491b90fbe02ec3b180470139000e05f920c800301f4000800300aa003c0f881e102d6014435888210f6e084411b893a8007076c0b5805303b61ad400781e10002014435e87630eee000c00780110016076c0f0805104a62eaa008c05103b6003c0f096870d6a1af43b18068801f00049bc8001001e05ac00881db01d200da008c01100a702ec04a82108023002c00680e900a6073c0a8813104a6076c0ff82430b92052c03c400180c6003c132816b0412139c028806b03d61ac40428011005e076c0f8815f00020842042c05102a9018e0b5820909ce014403581eb0d62018c098400f810a003c05d8051046e518c0ed80b901d201aa042c051001e05ac103808503fe1acc098804923cd0216078800f046e081c0b580bb00a21a048f380d90256088a040c0b901e1015605380fa801f058402880550616011c07d80850a1e029c0ff800f0d66086c0b5820d029207ac104821105c2139c3f9808080ab05ac02a822503b202a410680f5026102ce1eb8619051a1374336841a8153083402a822503b601440a480ff0412139ca318105015101560ed86b500a201ac1068149016602dc00585bd00a902de0a4820d2d0e04c435a80ee8167021c0f040598c320f5c2a580590c0a1894120869e81531ad4135953d24cd00061978000812b50b4130407d83d608440b5808703c20984989814880a70544029406b80d6143c03e81e1001e0b8c0b58211298e0982034c069026101f603e820880ff041c0ce407d80d6138c287800f00a2518c265950c80d7021c0f84069a03205b2007c00f03b608240688069010e011a034c06905aa04c40b6820703fa09e403e94c31c7101a6161806b0471003e09081db03fe01a400780bb0d6601440a94069801e08ca028c60901f5011e042800f003d00c60a180310066111c6728f010d4e1a4c1b98447257a46bc67a92cf029e1b5c03f403180a2011c0b880330d4e00640598031018d014601986a702e2031c8da85a3115a011c0a18ce507fe0254240910d063a10ec8df814f00fd011e028817100661a9c34980c7123238841b9836f0566011c23d8ae305160574034856310ca01b2034d42902fa0c640d080c50da64952023c0330d4e011c1458180808f00cc353869302e2014406385a30b2a24641b9848108b64d141458671016e0a2413f804702c901462ea817100661a9c0a180a9015e02b405880c7115a46d41d4845b0056485c034817500a20a2c1ff817d0c464f149b94175816202b405780a90b6a01a41b7417180661a9c21a932306e5056e95a8ed701aa3b52046d1b507fa023422341579e5a027c797406d80da13720aac0bb029208dcacd40b9801e02e20a9d59b029105060618111085d04fe098820909d609240958f1704f2003411c412b8d62021c0f5407d80fa0b5411c8e2904f102e610681eb040e0524a268260810b502402b4073a0f607d2036d5af09b1018e0a483a102d9015e02b806d029e0044036800f003e002c309814902da54ec1f180b90ec21edc8f18763025601b40398011001e007c00586130422018c35e881f0d62084c04281de825701b40f840b984960952039c1e1001e007c0ad808480db03ec05380b9001e056407d806d21aa0c841928085057217d44ae84dd0a021194461958480db0564036915f001e19c417484dd00e600b438a81cf01e102e6007862301f5029e007861900a5022e8c2812a810b11749ba815922be01b472f959080d307144d64057801e03c202ac14904a64e8a008c131001f03a400780110686015418380a680ab021c0074011801e00440ac83210cd61b62008c1592d0e002c008860b0a7a1df412086250bd21fb48f1832105be03ec14294748023003cb4381ff031602e402a96350bb247bc0dc8301253a3ce2007c15901d2015c0bf800f12ba363431f84d927b6581433486710c5605d4a4984c90a91003e007802f0022015c0be8085039a01a2042c3230642093433888c30a02136202bc00f005e0044045808500ae140409f850502a904fe007802f0022)))) (q (q (ReplayFast.packedGroup 6 0x1ae03582e102da0434a1a82f11b7d01ae0078c5d021a50d46354021ad0e003c0f0801f00d600845ed810d286a2fa200fd409003d01ae0078cbb021a50d4662402182da07f40348615001e0082034c00f03c23594515810d00d250d46b44069989e28ac0078d65021a4b5a00ec00f0039019600086b90caa194ca298032809f03ec0088159009e05ec0bf8671050a24fa031c0010f721c440198497024e0512027d4cb01f6186c074815900ca0cfc6d284dd00da0f6406240118002003c008811b009e00cc262800d00bb3a3402cd60f00c2470c81c903d0162005c04f83b12075013e008800f02361474746960f025e40e4027809f2075015e075837c809f000441e80110066125c007804e80a7000434881292b91014661f8000809f046c0814049989e061463e4047949e531c6db402589de3772008c001004a073c00840258002003c0198025005e1312012c36f06e60acc3b5800f004a0dcc7f292ad06de488406389a70751010e3839136804b0004007802500e100f600086a7025e583c01e904d04ea412201ec273013e414a01ccfe511cd00960008025268900c601880010c3a582c045886a8063091c0004019801e3642008c071001f0004019801900224c8c353800f02860dcc0d6836c80234e640008033003200c40078563075a1a9c0a18011018d006603b80010066003c00c86690d261a9401e8481137a1fe411680f6806b55ac2234019801e006408c91b50072116a00cc001001e050c95e8001001e050c9a280190086116c02395f10c3a03a4227918b041e02bc4418643006a1062023c0010286111a021c0010286030c20f8423006a111c30e80e9255a028a00cc0010286003c00c91bf008604a41b8813d1e01010e00c8119236a00e6215936e8033006401c4035800208bc088866d28290066000800f0286111c0cb845d0f55003e00080330286003c01a86a5134600640608065154a00e60c98118806f3d341398f568037006c13a82811e91006e7a9809f1eb900660008033006a268c0078497003600e47a980191ed6027c0b440198072006c4d1800f1ed600040a18033001e00d435289a30032011c0a791b51f6a00e401b8d7b1926044c08a847b009100e6000801b006600d44d186a51f6a050c0218f4d05023d247568047029e0a546bd8039052e049c6e24039800200cc0078fb5006a268c00c801b00863d347698ead02861a94a1482811e92011c0a78d7b02723a44089811508f60144016804f242e00dc1d385b10a1a01d432180391e22186c28b81e32a2a3b9a028c02b05ce03cc1d6404f824608a2021c001006600d44d1801b006e1a940a1827304ea3d5c8da80430052005c22f8049a6de4c140a08faa808746d40214047a36a06d4021d30126dd006e00092170286111c00080370286006a01bc001003250a401980350d4a003c0a18037008605bc223837101d24e641a2820f08f6074a021c001006e485c019803513461a940078143037e516c3698193042a092c00f40378002485ca148033006a1a9400781430c3e4de430b8b1f0af6007c08591a3014211ec4f1817a80330004019803513461a94007814306ca072c2598037123a1b6c00c92ed235a1044a2d40399ed209d47a840378002050c0319398806b0004007814313021aac41e8669006a00dc0a789a3007206541e593a9018d00e6000800f134600d441e80c1075e031a01bc001001e1aac3348481022a4d9401b81c506de0dcc0d093c302f900de0008035001e1aac3348481022a4d9441e8981028600dc1b78373032a46ac9e1817d24c600f40639311003d00de000800f0d5619a424089810286018a01ac001001e1aac9b289810286111c552801b87ea16a49b7400f8002050c018800f002305e4223400f800200cc4d186a70062031c8da930526dd002e0eb892710fd002638c8001800200249a6800b001e00440988207009204fa008c00b04a2002c0358051001f00049cc8001001e045417f823905aa470c78c400b80124bd400040098016004413b800903ee002c0088277006e066c005861101be138c0048039008d00460078405001300e4007808100d200240ed8053065a002c000821104a647a40088147105e013a004c05904c201a40ed8037041200040058053065a099401a82030422086c343801b00861e044168009238e1b2402780d3081e06bc150814703220a644004043865a00043ad876f02c649b49e7950d028e14a431f40098d0e09c419687810f3220b48e380090d92480c06781af04ee0a8427a8190806b00e40f5800104c2010c007800b0422083419680348087010c02b81da809f1a1c61a9202806b006c343804f05060a1c01a92030d9213b427b82a10c7e051c8f48e810b3207ec10280cf00fd006e7258c91003500d641688330eb61dbc3c3926924da4bf4ad391c703f600d4083829b0306035a021c00f0072010c05c805980b202ec1228053040e076c005803904761af440191e312de01ca02cc04322da01e403e805d001e00e405c8001017601a417185d700b2087c245946280b311742a5805907ae19ec08080ec80fb01e401c800f013101760078039017201740ed40798072003c05c81da80bb014c02e832d00d300e40f5405d801e00e405c800f069e0c048974053801e083201cc06b006f03a4021400f8002003c01b806b01d2) (ReplayFast.packedGroup 6 0x8e007802300d2004a011c0032c8e008a001c003001f01cc01b4003812a003c8a786c700060204035915302da01548898025005e011c8a480330bca381a012c095001e453c363800300d602048a9816d00aa444c01280472292012417b85e5190d015611880ac8093245c01982311e6a3e2c01f9122808f0254363842700aa0b4a019c6070cce00da012c095001e453c0409153004a004c02380330c4e01248ea808500dd009604a86c7000601ac70f85a91eb6270c033881d034e02cc64a822f2106023c646400f812a003c6e280251c05003e14a9151001e05b404a859d22b6025c056cf35247a3e2a007c4ed015a44fc87f800f141644e2007c095001d02b6276809507460ebc05e913902da0dd464640ab84de44fa040c003275901a679a80e31e59008e797805b1e59005606f80b68023499404080110bb6005401180271c6a02ac2be801100d20204058802b0762152405184472c8202b400a802b02da032451c8ac303da068c94f8f248193021c04940ab81560202000c01f000102b6058802b00220ec4073854881030044015844480d3020401380ad015e01a406e813301c902de06480b718a5039600c8f2b0812027a000c5bb00010046039801081bb00ac05883a901ca03742a440a38c3a176a04cc09901d6028a080c12527b50036006811c8003056c00040ff801a047a064c00d019103e600681b281ef267400040f581f20002079c00d261d03c6006880681df003408b40d984da000206bc00d0f51034e00692f681a300343e740cf801a1fa2066c00d2505032e3cb8000818b003494240bd801a457205dc00d031d02e600692f8816f003460a40a9801a1f22053c7cb0001028e0068bae814300345d1409f801a097a04ec00d141d026e00688908133003441c4097801a468204ad1b10001024e0068bfa811f00346184085801a12b2040c13b000101fea47800080fb003493f407b9302000203cc6af000101d6350800080e71a4c00040718d220002037c00d19e101b6006834e80d7003416d4069801a0d32032c00d03ad018e0068a06809f00345064049801a3472023c00d1a31010e0068c32807b003416a40398d56000201bc6ad000100ce0068d0e805f003469140218982000200fc00d124d001e0038a96803b00346824013803e004c00e401fa732017c79940139e6610d402f91c300c240f400980ad02660a7200ec01d001a045c88e401dad0e03a4021401b8002125c94d81bc8033003417f4011800200349ee400f84de3732003cd8f001e001c0068cfd1b2e39ac62e4007801a00046c7800f1b2e04b46d7869119fa06dc62e816d03622f6c0038d9f00220ca419591830db2572465d84ed2c9e539400c87cd03f201ea003c00d000233f40d88bdb05c2080413b875d2d2a0ca419580072306593c65d400f810e36bc006800f19f90066000861f2c164b0cb25824d05210046006800119fa06c45ed861f05c20d7c3ae878303f21da4b05806f1b4d003e51b944d18b9002e006851d0015003600d800d2d0e00040088033092e007400782e10e520bf40758d76801f003c00c851d009205b200ec00119ca0032008c001001e006428e800d02da0044575818519ca2b3a008c00102da004400c800f0a3a003408d80330d4e187c2bf8e9b04fa091c577400d800200640b68033092e003c28e800d0036007454581fd029a115456e401d800205b401984970e521d3c17081fd1739006e000800f00321474019849715ae28dc62e943f0ec21c3c0a281271b1d00360008033001e0064008800d0a3a006c08d86a7007a007474d9185122a09cc1d68e9280370004006816d00660044353800f03f207f487a8bdb05fa2f2a006c16d063e006c107800f0032046c006851d04ea3a14b079024801b0004008820f001e006408d80330d4e38fc814800d10a605dc4cf401b841e006c007801902361474810401d801e006408d83e68037000400c8033092e149400e8cb50725006600f816d009e011c4d18fb5005e00649bc820f003603ac63e8bff021236fa00dc0010022007c01780330d4e00649bc820f02da268c7a98ee704ee0c3a00cc001003e05b40238011134600cc35381cf005e0034007802105fa3a447a9947700320d844d48229003600e401b40218002007c027800d0066125c6b48021189d013e000801f001a011c032802f00660044353808702da125c4f889d914c6290c170900b03fa1a2422a8763029a197417e80eb0a7228acb4b8a54808f000400f800d0066125c0078a3718ba363c010d00b024e43243b0401f8002003c0f0801f26f2053caf880e92a72008400e8bab19750086000801f01d200cc00895f1029e4de43528021008e27c452a89ff14ba276405e889914c5011e000801f029e57c466c80e926f254e400781e1021a0332010c01f029e0f3400781e1008d007e034816d001e008451b89f1149e007c52a8201030a0414521881f0f721d8ca9d926913b2013c4ff401f8042003c0f0816d2d0e27649f9801f03fa1162010c069001e05b401087b90ec6018c62e810d030a49b463e8c1f2d0e007a031c16d00421ee43b1953b001e018c41f968717b5018e0b6802105c201a4035810d05e2018c6df406b82da00843dc8763001e08fc6cf402180d2003c0f0802100d6367c6cb800102da00cc00886a7088e080c13b80df22c1)) (q (ReplayFast.packedGroup 5 0x1cc0078023041e0134310866d011a01fc69280c6804705b479280e90079007e03b80b1004202c4001910d0752019400f801a804301dc00180650ac6203c1d480c700360314792809a80031fd4003800b0002005e4de922f015e030c22d844f018d00060038065222e003c01880170b46000406280e90021005e03980388023083c2ae80ef21b1003e2238d7b0025002e00580078006143c0438021001e046c0088009002e4034025800702da27c4011901f0402018c51f8a310112295a011d25d1d19001e0018021001e046c0088017201a0a4c2dd8009010e008c0128007207203ac63e4025824e0074198816d1b82364c22480568047005c0018021001e046c0439037005a024c030401780060084007851c8023004404380170f260ebc05e8f2a802f000c010800f002e07743ab8011004600b43239129004a0632016c0030042003c043827b1e56024c079402380060084007801703ba1d5c0118083004b08840e34023807608c4b048973014a0a3c4cf401780060084007811b00b2000c010800f02363a32008c0030042003c08d808700ba26d40ee83310151003e4d1801102da000c00b8013018e003c8da8fd70a52257200bc0fb02da000c01080870a4e14b4068801700463cac05e8025012610946c887f924623c92012c087017a000c29680fb0302036c7834017a33a107c00b9477074a0602011c00300363aa479b8f191e5e0d6c246801c8023000c01080870022149c29680230172027c88b8f371d5251dc246919d1e5d008e043806d1e5500460b68013000600840ab801105260ebc98283a3018614d403e89028023000c0098157010e01b40108075036a0eb407b8f2b01323cb2007c003004251dc0ab83ad075201cc14985a3018602c4035859502023c92001c011001e000a008c0230079003e011803d005a1eb4b098ea91e6a003c01284890065003e008802d0a561eb4b098409004600f4007964701de446a016c023007a003c0168025006609bc07f816c8067008c0784025804a447a016c023002200f40079647005a03c488d402d8022003cb239141227e00dc334848720fa067c26c4011801e05b40118011007a000a008c013004601a4019923d20264614993803f002200b2019c023007a00cc88f8f8b01e203fc1d180aa8067004c06a80e322664c14297402f85b203e2011c00f004601e2012c05b2231008eb4385da8007008c0018025088e004c06a80e3007644cc8da83e51ad204b46b84025804600ec00180950066009406a802f1cda004a019d1b508a100be01d80d500b6004c89d911901c2121422780f1083a4cea012c023000644cc071960f0025) (q (ReplayFast.packedGroup 4 0x4dc09a800700060004a6a80fd00ea03b400280cd04ba0d42003c001026a03f40148027026e030405f925b014e067c002803900e608ac32283b10642160c0508f2a800b4c6c000c0050002268c004800f0026001c0058001001a4e846bd8ea918e6049c6db400f800e002c00280730002111c062960f01ae002400686210122169c6c4845d0099003610795151dc9002e0008007001a111c007801301be35a40058c4e801b000c0038005001a05b426280311c4200f41078011063e06ec85984351dc900360218001003a013c005c127021d00160028007001a111c009800b0106032c50581ef1e56005405d400d802e05b40008007029e001c002800d045e08b405780c30056113c1d880c6801b03a4041806d0006125c01e8f2b1ab2028404e8221001a03d200bc001000e001403d805101d2028c0458017297a031a00bc0d900e2014c2278035015e034c1eb87a68017002c0b68d7d0442313a005c0df016a05b2002c05f0076000421a81808003002c03b80010006002c0038065002e02bc058822f075e007c01080c70036031404d8f25120601142b880750009007e9cc800a802f0004003800b2732000c0328563002e0eb4063801b089e108c01740018016001c0328001001201dc00f8023222e203c01080cf1e4a026c76840238012) (ReplayFast.packedGroup 0 0x190002535409b8135017e009c07e80070006010411540038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33516 : (runProg 6 (evenMask 217) (s33516,get4 s33516 0) p33516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h107 h109 h110 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33516 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7027,(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R Z4825 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1974 u110 110),Z5301,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2767 u125 125),(R (R Z5866 u56 56) u120 120),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z269,Z4079,(R Z7252 u28 28),Z269⟩,⟨Z1108,Z4923,Z1108,Z1108⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z5498 u91 91),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u57 Z3021 57),(R Z6731 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4412 u56 56) u120 120),(R Z7595 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5063 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2429 109),Z5616,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3386,(R Z6813 u4 4),Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4698 u56 56) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5182 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z5748,Z2613,Z2613⟩,⟨Z3615,Z6889,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7087 u98 98),(R u65 Z28 65)⟩,⟨Z926,(R Z4849 u76 76),Z926,Z926⟩,⟨(R u71 Z2012 71),(R Z5429 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2818 126),(R Z6014 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4142 u84 84) u100 100),(R Z7335 u98 98),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R (R Z5523 u100 100) u107 107),Z2247,Z2247⟩,⟨Z3105,(R Z6750 u4 4),Z3105,Z3105⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4506 u100 100),(R Z7695 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5096 u84 84) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2477 u64 64),(R (R Z5650 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z6834 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4736 u76 76) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5221 u91 91),Z1788,Z1788⟩,⟨Z2648,Z5777,Z2648,Z2648⟩,⟨Z3672,Z6910,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u76 76),(R Z7134 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4872 u76 76) u107 107),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2874 u120 120),Z6435,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4220 u107 107),Z7440,(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z4995 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,(R Z5552 u107 107),Z2280,Z2280⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6768 u4 4),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4564,(R Z7751 u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1582,(R (R Z5127 u84 84) u100 100),Z1582,Z1582⟩,⟨(R u57 Z2524 57),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3525,(R Z6850 u4 4),Z3525,Z3525⟩⟩,⟨⟨Z782,(R (R (R Z4759 u76 76) u84 84) u107 107),Z782,Z782⟩,⟨Z1830,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1830,Z1830⟩,⟨Z2670,(R Z5806 u107 107),Z2670,Z2670⟩,⟨Z3750,Z6937,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4026 u76 76),(R Z7217 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1074,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1074,Z1074⟩,⟨(R u121 Z2119 121),(R Z5472 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),Z6694,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4346 u91 91),(R Z7529 u28 28),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5036,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2360 62),(R Z5587 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3318,(R Z6794 u4 4),Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z7810 u98 98),Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5151 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z5712,Z2573,Z2573⟩,⟨Z3569,(R Z6869 u4 4),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4800 u76 76) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z5278 u107 107),Z1924,Z1924⟩,⟨Z2719,Z5846,Z2719,Z2719⟩,⟨Z3784,(R Z6995 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7039,(R u1 Z16 1)⟩,⟨Z897,(R Z4833 u76 76),Z897,Z897⟩,⟨(R u7 Z1981 7),Z5308,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,Z5871,Z2772,Z2772⟩⟩,⟨⟨Z289,(R Z4088 u107 107),(R Z7268 u98 98),Z289⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨Z2198,(R Z5504 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3031 57),(R Z6736 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 Z452 26),Z4464,Z7623,(R u26 Z452 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5068 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2441 109),Z5632,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3425,(R Z6817 u4 4),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4711 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1720,Z1720⟩,⟨Z2626,(R Z5754 u107 107),Z2626,Z2626⟩,⟨Z3620,(R Z6893 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7093,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4855 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5434 u91 91) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2848 u56 56),Z6059,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4155 u84 84) u107 107),Z7340,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z4976 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R (R (R Z5529 u56 56) u100 100) u120 120),Z2251,Z2251⟩,⟨(R Z3118 u128 128),(R (R Z6754 u4 4) u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z512,(R Z4519 u107 107),(R Z7734 u28 28),Z512⟩,⟨Z1553,(R (R Z5100 u84 84) u91 91),Z1553,Z1553⟩,⟨Z2487,(R Z5656 u100 100),Z2487,Z2487⟩,⟨Z3472,(R Z6838 u4 4),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4741 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5229,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2656,(R (R Z5783 u56 56) u120 120),Z2656,Z2656⟩,⟨Z3690,Z6919,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z3996 u76 76),Z7153,Z88⟩,⟨Z1044,(R Z4883 u76 76),Z1044,Z1044⟩,⟨(R Z2078 u100 100),(R Z5457 u91 91),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2938 57),(R Z6551 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4243 u56 56) u120 120),Z7456,(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),Z5002,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5569 u56 56) u120 120),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R Z3233 u64 64),(R Z6775 u4 4),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z602,Z4576,(R Z7755 u28 28),Z602⟩,⟨Z1594,(R (R Z5132 u84 84) u100 100),Z1594,Z1594⟩,⟨(R u121 Z2542 121),(R Z5689 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R (R Z6856 u4 4) u98 98),Z3531,Z3531⟩⟩,⟨⟨Z794,(R (R Z4769 u76 76) u91 91),Z794,Z794⟩,⟨Z1871,Z5264,Z1871,Z1871⟩,⟨Z2680,(R Z5812 u107 107),Z2680,Z2680⟩,⟨Z3756,Z6957,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4036 u76 76),Z7223,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4907 u84 84),Z1079,Z1079⟩,⟨Z2141,(R (R Z5477 u91 91) u107 107),Z2141,Z2141⟩,⟨(R u121 Z2956 121),(R Z6718 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R Z4356 u91 91),Z7557,Z386⟩,⟨(R u121 Z1280 121),Z5043,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2367 62),(R Z5594 u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z6799 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4620 u107 107),Z7828,Z663⟩,⟨Z1649,(R (R Z5158 u84 84) u107 107),Z1649,Z1649⟩,⟨(R Z2582 u58 58),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3575,(R Z6875 u4 4),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1931,Z1931⟩,⟨Z2741,(R (R Z5850 u56 56) u120 120),Z2741,Z2741⟩,⟨Z3801,Z7002,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z7049,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4838 u76 76) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z5312,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),(R Z5958 u4 4),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,Z4104,Z7294,Z293⟩,⟨(R Z1124 u94 94),(R Z4953 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R Z5509 u100 100),Z2212,Z2212⟩,⟨(R u121 Z3045 121),(R (R Z6740 u4 4) u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4480 u100 100) u107 107),(R Z7646 u28 28),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),(R Z5072 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2455,Z5636,Z2455,Z2455⟩,⟨Z3439,(R (R Z6821 u4 4) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4721 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5209 u91 91),Z1729,Z1729⟩,⟨Z2639,(R Z5759 u107 107),Z2639,Z2639⟩,⟨Z3645,Z6897,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R Z7108 u28 28),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R Z4862 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,(R Z5439 u91 91),Z2030,Z2030⟩,⟨Z2863,(R Z6195 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7383,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z4985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,Z5538,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6758 u4 4),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4532,(R Z7740 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1560,(R Z5108 u84 84),Z1560,Z1560⟩,⟨(R Z2502 u110 110),(R (R Z5663 u100 100) u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3501,(R (R Z6842 u4 4) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z770,(R Z4747 u76 76),Z770,Z770⟩,⟨(R Z1817 u107 107),Z5237,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z5788,Z2661,Z2661⟩,⟨Z3708,(R Z6924 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4009 u76 76),Z7163,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z4887 u76 76),Z1054,Z1054⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5462 u91 91),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z2942 57),(R Z6562 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4315 u91 91),(R Z7491 u28 28),(R u7 Z343 7)⟩,⟨Z1222,Z5015,Z1222,Z1222⟩,⟨(R u109 Z2334 109),(R (R Z5574 u56 56) u120 120),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3255,(R (R Z6783 u4 4) u28 28),Z3255,Z3255⟩⟩,⟨⟨Z628,(R Z4594 u107 107),(R Z7764 u28 28),Z628⟩,⟨(R Z1602 u91 91),(R Z5138 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2550 121),(R Z5696 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R (R Z6860 u4 4) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z804,(R (R Z4775 u76 76) u107 107),Z804,Z804⟩,⟨Z1900,(R Z5268 u107 107),Z1900,Z1900⟩,⟨(R Z2689 u56 56),Z5838,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3762,(R Z6972 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4046 u76 76),(R Z7240 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R (R Z4912 u84 84) u107 107),Z1095,Z1095⟩,⟨(R Z2157 u58 58),(R Z5490 u91 91),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2963 121),(R Z6722 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4362 u91 91),(R Z7568 u28 28),(R u1 Z402 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5051 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2409,(R (R Z5605 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3339,(R Z6805 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4663 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5172 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2590,(R (R Z5735 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3593,(R Z6879 u4 4),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1948,Z5293,Z1948,Z1948⟩,⟨Z2749,(R (R Z5854 u56 56) u120 120),Z2749,Z2749⟩,⟨Z3809,Z7016,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7070,(R u65 Z24 65)⟩,⟨Z917,(R (R Z4843 u76 76) u100 100),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z5424 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2806 126),(R (R Z5998 u4 4) u98 98),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z297,(R (R Z4112 u56 56) u120 120),Z7320,Z297⟩,⟨Z1129,(R (R Z4957 u91 91) u107 107),Z1129,Z1129⟩,⟨Z2243,Z5515,Z2243,Z2243⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6745 u4 4),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4501 u56 56) u100 100) u120 120),(R (R Z7689 u28 28) u98 98),(R Z488 u76 76)⟩,⟨Z1485,(R (R Z5091 u84 84) u91 91),Z1485,Z1485⟩,⟨Z2467,(R (R Z5644 u56 56) u120 120),Z2467,Z2467⟩,⟨Z3449,(R (R Z6829 u4 4) u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4728 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1768,(R Z5215 u91 91),Z1768,Z1768⟩,⟨Z2644,Z5772,Z2644,Z2644⟩,⟨Z3653,Z6901,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,(R (R Z7129 u28 28) u98 98),(R u1 Z45 1)⟩,⟨Z983,(R Z4866 u76 76),Z983,Z983⟩,⟨Z2045,(R (R (R Z5445 u91 91) u100 100) u107 107),Z2045,Z2045⟩,⟨Z2868,Z6359,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z327 71),Z4211,(R Z7413 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z4990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,Z5547,Z2259,Z2259⟩,⟨(R u62 Z3182 62),(R Z6762 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z547,(R (R Z4544 u56 56) u120 120),(R (R Z7744 u28 28) u98 98),Z547⟩,⟨Z1566,(R Z5113 u84 84),Z1566,Z1566⟩,⟨Z2507,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2507,Z2507⟩,⟨Z3515,(R (R Z6846 u4 4) u28 28),Z3515,Z3515⟩⟩,⟨⟨Z776,(R (R Z4754 u76 76) u84 84),Z776,Z776⟩,⟨Z1823,Z5246,Z1823,Z1823⟩,⟨Z2665,(R Z5800 u107 107),Z2665,Z2665⟩,⟨Z3715,Z6928,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4014 u76 76) u107 107),Z7173,(R (R Z188 u76 76) u84 84)⟩,⟨Z1067,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1067,Z1067⟩,⟨(R u57 Z2097 57),(R Z5467 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2946 57),(R Z6622 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4331 u91 91),(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),Z5020,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5581 u56 56) u120 120),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6789 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4604 u107 107),(R Z7798 u98 98),(R u109 Z635 109)⟩,⟨Z1606,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨Z2563,(R Z5703 u100 100),Z2563,Z2563⟩,⟨Z3563,(R Z6865 u4 4),Z3563,Z3563⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u109 Z1908 109),Z5273,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5842,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3778,Z6979,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z263,(R Z4063 u91 91),(R Z7248 u28 28),Z263⟩,⟨(R Z1102 u30 30),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u58 58),(R Z5494 u91 91),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6726 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4384,(R Z7590 u28 28),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5058 u84 84) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u45 45),Z5611,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3380,(R Z6809 u4 4),Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4683 u56 56) u120 120),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5178 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z5741,Z2608,Z2608⟩,⟨Z3610,Z6885,Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z4819 u76 76),Z864,Z864⟩,⟨Z1960,Z5297,Z1960,Z1960⟩,⟨Z2758,Z5859,Z2758,Z2758⟩,⟨Z3825,Z7023,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7035,(R u1 Z13 1)⟩,⟨(R u26 Z882 26),(R (R Z4826 u76 76) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5302,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2769 u125 125),(R (R Z5867 u56 56) u120 120),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z270,Z4082,(R Z7253 u28 28),Z270⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u57 Z3022 57),(R Z6733 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4416,(R Z7596 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5064 u84 84) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u109 Z2430 109),(R Z5618 u107 107),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3388,(R Z6814 u4 4),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4699 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z5750 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3616,Z6890,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7088,(R u65 Z29 65)⟩,⟨Z938,(R (R Z4850 u76 76) u107 107),Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R Z5431 u91 91) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2821 u120 120),(R Z6018 u4 4),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4143 u84 84) u100 100),Z7336,(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R Z4965 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z5526 u100 100),Z2248,Z2248⟩,⟨Z3106,(R Z6751 u4 4),Z3106,Z3106⟩⟩,⟨⟨Z497,Z4515,Z7698,Z497⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5097 u84 84) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2478 u64 64),(R (R Z5651 u56 56) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3469,(R Z6835 u4 4),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4738 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z5222,Z1790,Z1790⟩,⟨Z2649,Z5778,Z2649,Z2649⟩,⟨Z3675,Z6911,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R Z7135 u28 28),(R u65 Z67 65)⟩,⟨Z1032,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1032,Z1032⟩,⟨Z2058,(R (R Z5452 u91 91) u100 100),Z2058,Z2058⟩,⟨(R Z2875 u120 120),Z6443,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4230,(R Z7448 u28 28),(R u71 Z332 71)⟩,⟨Z1182,(R Z4998 u100 100),Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5553 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3211,(R (R Z6769 u4 4) u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z569 u28 28),Z4567,(R Z7752 u28 28),(R Z569 u28 28)⟩,⟨Z1583,(R (R Z5128 u84 84) u100 100),Z1583,Z1583⟩,⟨(R u121 Z2535 121),(R (R Z5678 u100 100) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,(R Z6851 u4 4),Z3527,Z3527⟩⟩,⟨⟨Z783,(R (R Z4761 u76 76) u84 84),Z783,Z783⟩,⟨Z1832,(R Z5256 u100 100),Z1832,Z1832⟩,⟨Z2674,(R Z5807 u107 107),Z2674,Z2674⟩,⟨Z3752,Z6940,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z194,(R Z4027 u76 76),(R Z7219 u98 98),Z194⟩,⟨Z1075,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1075,Z1075⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5474 u91 91) u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2952 121),Z6695,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4347 u91 91),(R Z7542 u98 98),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5037,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 Z2362 62),(R (R Z5589 u100 100) u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3319,(R Z6795 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4614 u107 107),(R Z7813 u98 98),Z653⟩,⟨Z1637,(R Z5153 u84 84),Z1637,Z1637⟩,⟨Z2576,Z5713,Z2576,Z2576⟩,⟨Z3570,(R Z6870 u4 4),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4801 u76 76) u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5279 u107 107),Z1925,Z1925⟩,⟨Z2726,(R (R Z5847 u56 56) u120 120),Z2726,Z2726⟩,⟨Z3789,(R Z6996 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z7041,(R u1 Z17 1)⟩,⟨Z909,(R Z4834 u76 76),Z909,Z909⟩,⟨(R u7 Z1984 7),Z5309,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),(R (R Z5872 u56 56) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,Z4096,Z7274,Z290⟩,⟨Z1118,(R (R Z4934 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2204,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2204,Z2204⟩,⟨(R u57 Z3032 57),(R Z6737 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,(R Z4475 u100 100),Z7627,Z453⟩,⟨Z1447,(R Z5069 u84 84),Z1447,Z1447⟩,⟨(R u109 Z2443 109),Z5633,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3427,(R Z6818 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4712 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1723,Z1723⟩,⟨Z2632,(R Z5755 u107 107),Z2632,Z2632⟩,⟨Z3633,Z6894,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7099 u98 98),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5436 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2850 u56 56),Z6111,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4167 u84 84),Z7342,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z4978,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R Z5531 u100 100),Z2252,Z2252⟩,⟨(R Z3119 u128 128),(R Z6755 u4 4),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z514,(R Z4520 u107 107),(R Z7735 u28 28),Z514⟩,⟨Z1554,(R Z5102 u84 84),Z1554,Z1554⟩,⟨Z2489,(R Z5657 u100 100),Z2489,Z2489⟩,⟨Z3491,(R (R Z6839 u4 4) u28 28),Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4742 u76 76) u107 107),Z758,Z758⟩,⟨(R Z1814 u100 100),Z5231,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,Z5784,Z2657,Z2657⟩,⟨Z3691,Z6920,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4002 u76 76) u100 100),Z7154,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4884 u76 76),Z1046,Z1046⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5458 u91 91),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2939 57),(R Z6554 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4244 u56 56) u120 120),Z7479,(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z5006,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5570,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R Z3234 u64 64),(R Z6779 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z620,(R (R Z4579 u56 56) u120 120),(R Z7759 u28 28),Z620⟩,⟨Z1595,(R (R Z5134 u84 84) u100 100),Z1595,Z1595⟩,⟨(R u121 Z2544 121),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3533,(R (R Z6857 u4 4) u98 98),Z3533,Z3533⟩⟩,⟨⟨Z798,(R Z4771 u76 76),Z798,Z798⟩,⟨(R Z1893 u45 45),(R (R Z5265 u56 56) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2681,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2681,Z2681⟩,⟨Z3757,(R Z6961 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4038 u56 56) u76 76) u120 120),Z7225,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z4908 u84 84),Z1082,Z1082⟩,⟨Z2147,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2957 121),(R Z6719 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7558,(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5044 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2368 62),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3328,(R Z6801 u4 4),Z3328,Z3328⟩⟩,⟨⟨Z665,Z4652,Z7832,Z665⟩,⟨(R Z1653 u94 94),(R (R Z5159 u84 84) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2584 u58 58),Z5732,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3579,(R Z6876 u4 4),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4806 u76 76) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1935,(R Z5283 u107 107),Z1935,Z1935⟩,⟨Z2743,(R (R Z5851 u56 56) u120 120),Z2743,Z2743⟩,⟨Z3803,Z7003,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7055,(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4839 u76 76) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5419 u91 91) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),(R Z5962 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,Z4107,Z7295,Z294⟩,⟨(R Z1126 u94 94),(R (R Z4954 u91 91) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2213,Z5510,Z2213,Z2213⟩,⟨(R u121 Z3046 121),(R Z6741 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R Z4486 u100 100),(R Z7648 u28 28),Z473⟩,⟨(R Z1471 u30 30),(R (R Z5088 u84 84) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2456,Z5637,Z2456,Z2456⟩,⟨Z3441,(R Z6822 u4 4),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4723 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5211 u91 91),Z1734,Z1734⟩,⟨Z2640,(R Z5760 u107 107),Z2640,Z2640⟩,⟨Z3647,Z6898,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R Z7118 u28 28),(R u1 Z42 1)⟩,⟨Z971,(R Z4863 u76 76),Z971,Z971⟩,⟨Z2032,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2032,Z2032⟩,⟨Z2864,Z6227,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7401 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z4986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R (R Z5539 u56 56) u120 120),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6759 u4 4),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4536,(R (R Z7741 u28 28) u98 98),(R (R Z541 u76 76) u107 107)⟩,⟨Z1563,(R Z5109 u84 84),Z1563,Z1563⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5665 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3505,(R (R Z6843 u4 4) u28 28),Z3505,Z3505⟩⟩,⟨⟨Z771,(R (R (R Z4748 u56 56) u76 76) u120 120),Z771,Z771⟩,⟨Z1819,Z5241,Z1819,Z1819⟩,⟨Z2662,(R Z5796 u107 107),Z2662,Z2662⟩,⟨Z3710,Z6925,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),Z7165,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R Z4890 u76 76),Z1056,Z1056⟩,⟨Z2083,(R Z5463 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2943 57),(R Z6563 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4316 u91 91),Z7497,(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2336 109),Z5576,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3256,(R (R Z6785 u4 4) u98 98),Z3256,Z3256⟩⟩,⟨⟨(R u109 Z629 109),(R Z4596 u107 107),(R Z7765 u28 28),(R u109 Z629 109)⟩,⟨Z1603,(R Z5141 u84 84),Z1603,Z1603⟩,⟨(R u121 Z2551 121),(R Z5698 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R (R Z6861 u4 4) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R Z805 u76 76),(R Z4777 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u109 Z1902 109),Z5270,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2691 u56 56),Z5839,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3763,Z6975,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4048 u76 76),Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4914 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2159 u58 58),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6723 u4 4) u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4364 u91 91),(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5052,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2411,Z5607,Z2411,Z2411⟩,⟨Z3341,(R Z6806 u4 4),Z3341,Z3341⟩⟩,⟨⟨Z679,(R (R Z4664 u56 56) u120 120),Z679,Z679⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5174 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2593,Z5738,Z2593,Z2593⟩,⟨Z3594,(R Z6881 u4 4),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4812 u76 76) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,Z5294,Z1949,Z1949⟩,⟨Z2751,Z5856,Z2751,Z2751⟩,⟨Z3818,Z7019,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7072 u28 28),(R u65 Z25 65)⟩,⟨Z919,(R (R Z4845 u76 76) u100 100),Z919,Z919⟩,⟨(R u7 Z1997 7),(R Z5425 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2807 126),(R Z6002 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R Z4122 u84 84),Z7332,Z298⟩,⟨(R u7 Z1132 7),(R Z4959 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,Z5516,Z2244,Z2244⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6746 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7690 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5092 u84 84) u91 91),Z1487,Z1487⟩,⟨Z2469,Z5646,Z2469,Z2469⟩,⟨Z3452,(R Z6830 u4 4),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z4732,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R Z5216 u91 91),Z1770,Z1770⟩,⟨Z2645,Z5774,Z2645,Z2645⟩,⟨Z3663,Z6904,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u76 76),(R Z7130 u28 28),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R Z4867 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2052,(R (R Z5447 u91 91) u100 100),Z2052,Z2052⟩,⟨Z2869,(R Z6363 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R Z7436 u98 98),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z4991 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,(R (R Z5548 u56 56) u120 120),Z2260,Z2260⟩,⟨(R u62 Z3191 62),(R Z6763 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z550,Z4547,(R (R Z7745 u28 28) u98 98),Z550⟩,⟨Z1574,(R Z5117 u84 84),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z5670 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R (R Z6847 u4 4) u28 28),Z3519,Z3519⟩⟩,⟨⟨Z777,(R (R Z4755 u76 76) u84 84),Z777,Z777⟩,⟨Z1824,(R Z5247 u100 100),Z1824,Z1824⟩,⟨Z2666,(R Z5801 u107 107),Z2666,Z2666⟩,⟨Z3716,Z6931,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4016 u76 76) u107 107),Z7189,(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,(R Z4897 u76 76),Z1070,Z1070⟩,⟨(R u57 Z2099 57),(R Z5469 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z6639,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4332 u91 91),Z7515,(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5025 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5584 u56 56) u120 120),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6790 u4 4),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4608 u107 107),(R Z7799 u98 98),(R u109 Z641 109)⟩,⟨Z1614,(R Z5146 u84 84),Z1614,Z1614⟩,⟨Z2566,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2566,Z2566⟩,⟨Z3564,(R Z6866 u4 4),Z3564,Z3564⟩⟩,⟨⟨(R Z810 u76 76),(R Z4782 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u109 Z1911 109),(R (R Z5274 u56 56) u120 120),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z5843,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3780,(R Z6982 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z265,(R Z4064 u91 91),(R (R Z7249 u28 28) u98 98),Z265⟩,⟨Z1103,(R Z4919 u84 84),Z1103,Z1103⟩,⟨Z2166,(R Z5495 u91 91),Z2166,Z2166⟩,⟨Z3018,(R Z6727 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4388 u107 107),(R Z7591 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5059 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u45 45),Z5613,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3382,(R (R Z6810 u4 4) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4684 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5179 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u98 98),Z5742,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3611,Z6886,Z3611,Z3611⟩⟩,⟨⟨(R u26 Z873 26),(R Z4820 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1966,Z5298,Z1966,Z1966⟩,⟨Z2761,(R (R Z5860 u56 56) u120 120),Z2761,Z2761⟩,⟨Z3830,Z7024,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3841,Z7037,(R u1 Z14 1)⟩,⟨(R u26 Z884 26),(R Z4828 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z5304 u56 56) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R Z2770 u125 125),(R (R Z5869 u56 56) u120 120),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4083,(R Z7255 u28 28),Z287⟩,⟨Z1112,Z4930,Z1112,Z1112⟩,⟨Z2194,(R Z5502 u91 91),Z2194,Z2194⟩,⟨(R u57 Z3029 57),(R Z6734 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4422 u100 100),(R Z7608 u98 98),Z440⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5066 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2431 109),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3390,(R Z6815 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4700 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z5751 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3617,(R Z6891 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7090,(R u65 Z30 65)⟩,⟨Z940,(R Z4853 u76 76),Z940,Z940⟩,⟨(R u71 Z2016 71),(R Z5432 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,Z6030,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4151 u84 84),Z7337,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z4966,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,(R Z5527 u100 100),Z2249,Z2249⟩,⟨Z3107,(R Z6752 u4 4),Z3107,Z3107⟩⟩,⟨⟨Z500,Z4516,Z7723,Z500⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5098 u84 84) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2480 u64 64),Z5652,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3470,(R Z6836 u4 4),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4739 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R Z5223 u100 100),Z1791,Z1791⟩,⟨Z2651,Z5779,Z2651,Z2651⟩,⟨Z3677,Z6916,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3991 u76 76) u91 91),(R Z7136 u28 28),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z4874 u76 76) u107 107),Z1038,Z1038⟩,⟨Z2071,(R (R Z5453 u91 91) u100 100),Z2071,Z2071⟩,⟨(R Z2876 u120 120),(R Z6455 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4236,(R Z7449 u28 28),(R u71 Z333 71)⟩,⟨Z1193,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1193,Z1193⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3231,(R Z6770 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4568,(R Z7753 u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1588,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1588,Z1588⟩,⟨(R u121 Z2538 121),(R Z5687 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,(R Z6852 u4 4),Z3528,Z3528⟩⟩,⟨⟨Z787,(R (R Z4764 u76 76) u84 84),Z787,Z787⟩,⟨Z1835,Z5261,Z1835,Z1835⟩,⟨Z2675,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2675,Z2675⟩,⟨Z3753,(R Z6949 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4032 u76 76),Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z4904 u84 84),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5475 u91 91) u107 107),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2953 121),(R Z6713 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4348 u91 91),Z7548,(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),(R Z5591 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3321,(R (R Z6796 u4 4) u28 28),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4618 u107 107),Z7823,Z654⟩,⟨Z1638,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨Z2579,(R (R Z5714 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3572,(R Z6871 u4 4),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4802 u76 76) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5280 u107 107),Z1928,Z1928⟩,⟨Z2735,Z5848,Z2735,Z2735⟩,⟨Z3793,(R Z6997 u28 28),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7043 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),Z5939,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,Z4099,Z7276,Z291⟩,⟨Z1121,Z4936,Z1121,Z1121⟩,⟨Z2207,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2207,Z2207⟩,⟨(R u57 Z3033 57),(R (R Z6738 u4 4) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4476 u100 100),(R Z7633 u28 28),(R u26 Z456 26)⟩,⟨Z1461,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1461,Z1461⟩,⟨(R Z2452 u107 107),Z5634,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3433,(R (R Z6819 u4 4) u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),Z4714,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5192 u84 84),Z1724,Z1724⟩,⟨Z2635,(R Z5757 u107 107),Z2635,Z2635⟩,⟨Z3642,Z6895,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7102,(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4859 u76 76) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2022 71),(R Z5437 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2851,(R Z6130 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R Z7358 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z4979 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,Z5532,Z2253,Z2253⟩,⟨(R Z3120 u128 128),(R (R Z6756 u4 4) u98 98),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z515,Z4527,(R Z7737 u28 28),Z515⟩,⟨Z1557,(R (R Z5103 u84 84) u100 100),Z1557,Z1557⟩,⟨Z2498,(R (R (R Z5660 u56 56) u100 100) u120 120),Z2498,Z2498⟩,⟨Z3498,(R (R (R Z6840 u4 4) u28 28) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z761,(R Z4745 u76 76),Z761,Z761⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5232 u56 56) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2658,(R (R Z5786 u56 56) u120 120),Z2658,Z2658⟩,⟨Z3696,Z6921,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u76 76),Z7156,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z4885 u76 76),Z1051,Z1051⟩,⟨(R Z2080 u120 120),(R Z5459 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),(R Z6555 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,Z7483,(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),Z5007,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5571,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3235 u64 64),(R Z6780 u4 4),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4580 u56 56) u120 120),(R Z7761 u28 28),(R Z621 u45 45)⟩,⟨(R Z1600 u91 91),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2547 121),(R Z5691 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R (R Z6858 u4 4) u98 98),Z3534,Z3534⟩⟩,⟨⟨Z799,(R (R Z4772 u76 76) u100 100),Z799,Z799⟩,⟨(R Z1897 u45 45),Z5266,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2682,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2682,Z2682⟩,⟨Z3759,Z6965,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7228 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,(R Z4910 u84 84),Z1083,Z1083⟩,⟨Z2149,(R (R Z5479 u91 91) u107 107),Z2149,Z2149⟩,⟨(R u121 Z2961 121),(R Z6720 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7561,(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5046,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z5596 u100 100),Z2401,Z2401⟩,⟨Z3333,(R Z6802 u4 4),Z3333,Z3333⟩⟩,⟨⟨(R Z675 u30 30),Z4660,Z7844,(R Z675 u30 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2585 u58 58),Z5733,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,(R Z6877 u4 4),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4807 u76 76) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1936,(R Z5284 u107 107),Z1936,Z1936⟩,⟨Z2744,Z5852,Z2744,Z2744⟩,⟨Z3805,(R Z7009 u98 98),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7056,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R Z5420 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),(R Z5978 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,Z4108,Z7298,Z295⟩,⟨(R Z1127 u94 94),(R Z4955 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2214,Z5511,Z2214,Z2214⟩,⟨(R u121 Z3055 121),(R Z6743 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,(R Z4490 u100 100),(R Z7650 u28 28),Z484⟩,⟨(R Z1472 u30 30),(R (R Z5089 u84 84) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2458,(R (R Z5640 u56 56) u120 120),Z2458,Z2458⟩,⟨Z3443,(R Z6825 u4 4),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4724 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5212 u91 91),Z1735,Z1735⟩,⟨Z2642,Z5768,Z2642,Z2642⟩,⟨Z3649,Z6899,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3895 u76 76),Z7124,(R u1 Z43 1)⟩,⟨Z974,(R Z4864 u76 76),Z974,Z974⟩,⟨Z2035,(R Z5441 u91 91),Z2035,Z2035⟩,⟨Z2865,Z6279,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z325 71),(R Z4195 u91 91),Z7406,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z4987,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,Z5541,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6760 u4 4),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4540,(R (R Z7742 u28 28) u98 98),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1564,(R Z5111 u84 84),Z1564,Z1564⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5667 u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3506,(R (R Z6844 u4 4) u28 28),Z3506,Z3506⟩⟩,⟨⟨Z772,(R Z4750 u76 76),Z772,Z772⟩,⟨Z1820,Z5243,Z1820,Z1820⟩,⟨Z2663,(R Z5798 u107 107),Z2663,Z2663⟩,⟨Z3712,Z6926,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4011 u76 76),Z7167,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1058,Z1058⟩,⟨(R u57 Z2086 57),(R (R Z5464 u91 91) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2944 57),Z6587,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4322 u91 91) u100 100),(R Z7502 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5017,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u109 Z2339 109),(R (R Z5578 u56 56) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3257,(R Z6786 u4 4),Z3257,Z3257⟩⟩,⟨⟨Z631,(R Z4598 u107 107),(R Z7766 u28 28),Z631⟩,⟨(R Z1604 u91 91),(R Z5142 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2560,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2560,Z2560⟩,⟨Z3548,(R Z6863 u4 4),Z3548,Z3548⟩⟩,⟨⟨(R Z806 u76 76),(R Z4778 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1903,Z5271,Z1903,Z1903⟩,⟨Z2694,(R (R Z5840 u56 56) u120 120),Z2694,Z2694⟩,⟨Z3775,Z6976,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z247,Z4055,Z7243,Z247⟩,⟨(R Z1098 u30 30),(R Z4915 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2160 u58 58),(R Z5492 u91 91),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6724 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4379,(R Z7588 u28 28),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5054 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2418,(R Z5608 u107 107),Z2418,Z2418⟩,⟨Z3372,(R Z6807 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z680,Z4676,Z680,Z680⟩,⟨Z1659,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1659,Z1659⟩,⟨Z2599,Z5739,Z2599,Z2599⟩,⟨Z3595,(R Z6883 u4 4),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R Z4813 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R (R Z5295 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2755,(R (R Z5857 u56 56) u120 120),Z2755,Z2755⟩,⟨Z3823,Z7021,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7073,(R u65 Z26 65)⟩,⟨Z921,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z921,Z921⟩,⟨(R u71 Z2007 71),(R Z5426 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2815 126),(R Z6003 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4130 u84 84) u91 91),(R Z7333 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z4960 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R (R Z5518 u56 56) u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6748 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z7692 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1490,Z1490⟩,⟨Z2472,(R (R Z5647 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3454,(R (R Z6831 u4 4) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4733 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1773,Z1773⟩,⟨Z2646,Z5775,Z2646,Z2646⟩,⟨Z3665,Z6905,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R Z7132 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4869 u76 76) u107 107),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z2053 u56 56),(R (R Z5449 u91 91) u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2872 u120 120),Z6387,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4216,Z7437,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z4992 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z5549,Z2261,Z2261⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6766 u4 4),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z553,(R Z4554 u107 107),(R (R Z7746 u28 28) u98 98),Z553⟩,⟨Z1579,(R Z5120 u84 84),Z1579,Z1579⟩,⟨(R u57 Z2512 57),(R (R Z5673 u100 100) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R (R Z6848 u4 4) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z779,(R (R (R Z4756 u76 76) u84 84) u100 100),Z779,Z779⟩,⟨Z1826,(R (R Z5249 u100 100) u107 107),Z1826,Z1826⟩,⟨Z2668,(R Z5803 u107 107),Z2668,Z2668⟩,⟨Z3718,Z6934,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4022 u76 76),(R Z7205 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1072,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1072,Z1072⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6659,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4336 u91 91) u107 107),Z7520,(R u71 Z365 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5585 u56 56) u120 120),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6791 u4 4),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7801 u98 98),(R u109 Z644 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5148 u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2567,Z2567⟩,⟨Z3566,(R Z6867 u4 4),Z3566,Z3566⟩⟩,⟨⟨Z811,(R Z4783 u76 76),Z811,Z811⟩,⟨(R u109 Z1914 109),Z5275,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5844 u56 56) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3782,Z6986,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z267,Z4068,(R Z7250 u28 28),Z267⟩,⟨Z1105,(R Z4920 u84 84),Z1105,Z1105⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u57 Z3019 57),(R Z6728 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4399,(R Z7592 u28 28),(R u65 Z427 65)⟩,⟨Z1367,(R Z5060 u84 84),Z1367,Z1367⟩,⟨Z2426,(R (R Z5614 u56 56) u120 120),Z2426,Z2426⟩,⟨Z3384,(R Z6811 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4691,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u98 98),(R (R Z5744 u56 56) u120 120),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩,⟨⟨(R u26 Z875 26),(R Z4822 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5299,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2764,(R (R Z5861 u56 56) u120 120),Z2764,Z2764⟩,⟨Z3833,Z7025,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7038,(R u1 Z15 1)⟩,⟨Z887,(R Z4832 u76 76),Z887,Z887⟩,⟨Z1977,(R (R Z5307 u56 56) u120 120),Z1977,Z1977⟩,⟨(R Z2771 u125 125),(R (R Z5870 u56 56) u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,Z4084,Z7261,Z288⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z2196,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2196,Z2196⟩,⟨(R u57 Z3030 57),(R Z6735 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4459 u56 56) u120 120),Z7614,(R u26 Z443 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5067 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2435,(R Z5623 u107 107),Z2435,Z2435⟩,⟨Z3424,(R Z6816 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4704,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1706 u98 98),(R Z5188 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2623,Z5752,Z2623,Z2623⟩,⟨Z3619,Z6892,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7091,(R u65 Z31 65)⟩,⟨Z943,(R Z4854 u76 76),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5433 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z6031,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4154 u84 84) u107 107),Z7338,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z4973,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R Z5528 u100 100),Z2250,Z2250⟩,⟨Z3117,(R Z6753 u4 4),Z3117,Z3117⟩⟩,⟨⟨Z503,(R Z4518 u107 107),Z7727,Z503⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2485,(R Z5653 u100 100),Z2485,Z2485⟩,⟨Z3471,(R Z6837 u4 4),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4740 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1803,(R Z5226 u107 107),Z1803,Z1803⟩,⟨Z2652,(R (R Z5780 u56 56) u120 120),Z2652,Z2652⟩,⟨Z3689,Z6918,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3992 u76 76) u91 91),(R Z7148 u98 98),(R Z87 u98 98)⟩,⟨Z1041,(R (R Z4875 u76 76) u107 107),Z1041,Z1041⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5454 u91 91),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2877,(R Z6543 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z334,Z4240,(R Z7451 u28 28),Z334⟩,⟨Z1203,(R Z5000 u100 100),Z1203,Z1203⟩,⟨(R (R Z2291 u76 76) u107 107),Z5566,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3232 u64 64),(R Z6772 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4575,(R Z7754 u28 28),Z599⟩,⟨Z1589,(R (R Z5131 u84 84) u100 100),Z1589,Z1589⟩,⟨(R u121 Z2541 121),(R Z5688 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R Z6854 u4 4),Z3530,Z3530⟩⟩,⟨⟨Z788,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z788,Z788⟩,⟨Z1839,Z5262,Z1839,Z1839⟩,⟨Z2676,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2676,Z2676⟩,⟨Z3754,Z6953,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4035 u76 76),Z7222,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z4906 u84 84) u91 91),Z1077,Z1077⟩,⟨Z2136,(R (R Z5476 u91 91) u107 107),Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z6717 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4352 u91 91),Z7550,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5039 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2365 62),(R Z5592 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3325,(R (R Z6798 u4 4) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4619 u107 107),Z7825,Z657⟩,⟨Z1640,(R Z5156 u84 84),Z1640,Z1640⟩,⟨(R Z2581 u58 58),Z5715,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3574,(R Z6874 u4 4),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4803 u76 76) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1929,(R Z5281 u107 107),Z1929,Z1929⟩,⟨Z2740,Z5849,Z2740,Z2740⟩,⟨Z3799,(R Z6999 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7046,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4837 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),Z5947,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,Z4100,Z7287,Z292⟩,⟨(R Z1123 u94 94),(R Z4952 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R Z5508 u91 91),Z2210,Z2210⟩,⟨(R u57 Z3034 57),(R Z6739 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4478 u100 100) u107 107),(R Z7643 u28 28),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R Z5071 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R (R Z5635 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3437,(R Z6820 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5208 u91 91),Z1726,Z1726⟩,⟨Z2637,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2637,Z2637⟩,⟨Z3644,Z6896,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7103,Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4861 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2023 71),(R Z5438 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z6183,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7365,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z4981,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z5535,Z2254,Z2254⟩,⟨(R Z3123 u128 128),(R Z6757 u4 4),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z519,Z4531,(R Z7739 u28 28),Z519⟩,⟨Z1559,(R (R Z5106 u84 84) u107 107),Z1559,Z1559⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5661 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3500,(R (R Z6841 u4 4) u28 28),Z3500,Z3500⟩⟩,⟨⟨Z764,(R Z4746 u76 76),Z764,Z764⟩,⟨(R (R Z1816 u100 100) u107 107),Z5234,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2660,(R (R Z5787 u56 56) u120 120),Z2660,Z2660⟩,⟨Z3707,Z6923,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4007 u76 76),Z7158,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1053,Z1053⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5461 u56 56) u91 91) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2941 57),(R Z6559 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4252,Z7484,(R u7 Z342 7)⟩,⟨Z1210,(R (R Z5009 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u109 Z2332 109),Z5573,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3254,(R Z6782 u4 4),Z3254,Z3254⟩⟩,⟨⟨(R Z625 u45 45),Z4588,(R Z7763 u28 28),(R Z625 u45 45)⟩,⟨(R Z1601 u91 91),(R (R Z5136 u84 84) u100 100),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2548 121),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R (R Z6859 u4 4) u98 98),Z3545,Z3545⟩⟩,⟨⟨Z800,(R Z4774 u76 76),Z800,Z800⟩,⟨(R u109 Z1899 109),Z5267,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2686,(R Z5816 u107 107),Z2686,Z2686⟩,⟨Z3760,Z6968,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R Z7238 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z4911 u84 84),Z1088,Z1088⟩,⟨Z2154,(R Z5488 u91 91),Z2154,Z2154⟩,⟨(R u121 Z2962 121),(R (R Z6721 u4 4) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7566,(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5048 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2407,(R Z5597 u100 100),Z2407,Z2407⟩,⟨Z3337,(R Z6804 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4662 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5163 u84 84) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2586 u58 58),Z5734,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3591,(R Z6878 u4 4),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4808 u76 76) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5292,Z1937,Z1937⟩,⟨Z2748,Z5853,Z2748,Z2748⟩,⟨Z3806,(R Z7011 u98 98),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7059,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4842 u76 76) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5421 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),(R (R Z5990 u4 4) u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z296,(R (R Z4111 u56 56) u120 120),(R Z7312 u98 98),Z296⟩,⟨(R Z1128 u94 94),(R Z4956 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2242,Z5514,Z2242,Z2242⟩,⟨Z3071,(R Z6744 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4494 u100 100),(R Z7688 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1484,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1484,Z1484⟩,⟨Z2463,Z5642,Z2463,Z2463⟩,⟨Z3446,(R Z6826 u4 4),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4727 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1767,(R (R Z5213 u91 91) u107 107),Z1767,Z1767⟩,⟨Z2643,(R (R Z5771 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3651,Z6900,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),(R Z7128 u28 28),(R u1 Z44 1)⟩,⟨Z977,(R (R (R Z4865 u56 56) u76 76) u120 120),Z977,Z977⟩,⟨Z2041,(R (R Z5443 u91 91) u100 100),Z2041,Z2041⟩,⟨Z2866,(R Z6311 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z326 71),Z4199,Z7408,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z5545,Z2258,Z2258⟩,⟨(R u62 Z3181 62),(R Z6761 u4 4),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4543 u56 56) u120 120),(R (R Z7743 u28 28) u98 98),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1565,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1565,Z1565⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5668 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3512,(R (R Z6845 u4 4) u28 28),Z3512,Z3512⟩⟩,⟨⟨Z774,(R (R Z4751 u76 76) u84 84),Z774,Z774⟩,⟨Z1821,(R (R Z5244 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2664,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2664,Z2664⟩,⟨Z3713,Z6927,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4012 u76 76),Z7168,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R Z4893 u76 76),Z1060,Z1060⟩,⟨(R u57 Z2093 57),(R Z5466 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6595,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4326 u91 91),Z7510,(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5018 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5580,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6788 u4 4),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4600 u107 107),(R Z7768 u28 28),(R u109 Z632 109)⟩,⟨(R Z1605 u91 91),(R Z5144 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2561,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2561,Z2561⟩,⟨Z3551,(R Z6864 u4 4),Z3551,Z3551⟩⟩,⟨⟨(R Z807 u76 76),(R Z4780 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u109 Z1905 109),Z5272,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2713 u100 100) u120 120),Z5841,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3776,Z6977,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z261,Z4056,Z7244,Z261⟩,⟨(R Z1101 u30 30),(R Z4917 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u58 58),(R Z5493 u91 91),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6725 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R (R Z7589 u28 28) u98 98),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5055 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2420,Z5610,Z2420,Z2420⟩,⟨Z3373,(R (R Z6808 u4 4) u28 28),Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R Z4681 u56 56) u120 120),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5176 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u98 98),(R (R Z5740 u56 56) u120 120),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩,⟨⟨Z859,(R (R Z4817 u76 76) u107 107),Z859,Z859⟩,⟨Z1954,Z5296,Z1954,Z1954⟩,⟨Z2757,Z5858,Z2757,Z2757⟩,⟨Z3824,Z7022,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7085 u28 28),(R u65 Z27 65)⟩,⟨Z924,(R (R Z4847 u76 76) u100 100),Z924,Z924⟩,⟨(R u71 Z2010 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2816 126),(R Z6010 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4131 u84 84) u91 91),Z7334,(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z4962 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,Z5519,Z2246,Z2246⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6749 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7693 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5095 u84 84) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2475 u64 64),Z5648,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z6832 u4 4),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z5220 u91 91),Z1787,Z1787⟩,⟨Z2647,(R (R Z5776 u56 56) u120 120),Z2647,Z2647⟩,⟨Z3670,Z6906,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3978 u76 76) u84 84),(R Z7133 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4870 u76 76) u107 107),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z2054 u56 56),(R (R Z5450 u91 91) u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2873 u120 120),Z6395,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4219 u107 107),Z7439,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z5550,Z2262,Z2262⟩,⟨(R u126 Z3204 126),(R Z6767 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,(R Z4556 u107 107),(R Z7750 u28 28),Z559⟩,⟨Z1581,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R (R Z5676 u100 100) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z6849 u4 4),Z3524,Z3524⟩⟩,⟨⟨Z780,(R (R Z4758 u76 76) u84 84),Z780,Z780⟩,⟨Z1829,(R Z5251 u100 100),Z1829,Z1829⟩,⟨Z2669,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2669,Z2669⟩,⟨Z3722,Z6935,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4024 u76 76),Z7211,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1073,(R Z4899 u76 76),Z1073,Z1073⟩,⟨(R u121 Z2117 121),(R Z5471 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z6675,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4344 u91 91),(R Z7527 u28 28),(R u71 Z366 71)⟩,⟨Z1235,(R Z5028 u107 107),Z1235,Z1235⟩,⟨(R (R u109 Z2347 109) u125 125),Z5586,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3263 u125 125),(R Z6793 u4 4),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z646,(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7808 u98 98),Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z5711,Z2572,Z2572⟩,⟨Z3568,(R Z6868 u4 4),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4799 u76 76) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,Z5276,Z1920,Z1920⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z5845,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3783,(R (R Z6993 u28 28) u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z268,(R Z4076 u100 100),(R Z7251 u28 28),Z268⟩,⟨Z1106,(R Z4922 u91 91),Z1106,Z1106⟩,⟨(R Z2186 u98 98),(R Z5497 u91 91),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u57 Z3020 57),(R Z6729 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4411 u56 56) u120 120),(R Z7593 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5062 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2427 u45 45),Z5615,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3385,(R Z6812 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4696,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5181 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u98 98),(R (R Z5747 u56 56) u120 120),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3614,Z6888,Z3614,Z3614⟩⟩,⟨⟨Z877,(R (R (R Z4823 u56 56) u76 76) u120 120),Z877,Z877⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5300 u56 56) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R Z2766 u125 125),(R (R Z5863 u56 56) u120 120),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3835,Z7026,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33516 ok33516)
