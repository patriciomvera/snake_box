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
private def s17498 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 94563771940908) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 108860778528836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15101321425) (lf 3309935)) (node (node (lf 81605370723245044590002182) (lf 1053967664244621366) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957843482) (lf 1044939579503476798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16644907238) (lf 442379)) (node (node (lf 18143619768341) (lf 704584) (lf 18143619768341) (lf 18143619768341)) (lf 13758980291) (lf 16712130791) (lf 1026932871938015256)) (node (node (lf 2886000675) (lf 9150639026026098540640) (lf 2886000675) (lf 2886000675)) (lf 52232775720983) (lf 3211559) (lf 139648446742556))) (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 828747003226963980) (lf 7449600047) (lf 7449600047)) (lf 15504007363) (lf 3219847)) (node (node (lf 1187857) (lf 12482838586) (lf 1187857) (lf 1187857)) (node (lf 140200686117051) (lf 8560262136579375169606) (lf 140200686117051) (lf 140200686117051)) (lf 7315742821) (lf 13690830859)) (node (node (lf 18143888236565) (lf 8412724216084984234060) (lf 18143888236565) (lf 18143888236565)) (lf 13960323274) (lf 1007709) (lf 15301640216)) (node (node (lf 6778363941) (lf 139654620758136) (lf 6778363941) (lf 6778363941)) (lf 48934106505241) (lf 3522869) (lf 12482723880))) (node (node (node (lf 1237127) (lf 1116994970222805046) (lf 1237127) (lf 1237127)) (node (lf 105564995961004) (lf 855785094336987158) (lf 105564995961004) (lf 105564995961004)) (lf 61029942616135) (lf 3624075275)) (node (node (lf 1543675923) (lf 9150639005135377612858) (lf 1543675923) (lf 1543675923)) (lf 12953526433) (lf 1144045712696787118) (lf 16643981319)) (node (node (lf 6375612447) (lf 1117009263874195540) (lf 6375612447) (lf 6375612447)) (lf 16040714443) (lf 2089209) (lf 1116978477548240924)) (node (node (lf 88859811120685952352403462) (lf 1071975466825269336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 136354476007636) (lf 3473729) (lf 1144030862041055272))) (node (node (node (lf 1155085) (lf 116554004594742) (lf 1155085) (lf 1155085)) (node (lf 20669825044) (lf 855785095276511268) (lf 20669825044) (lf 20669825044)) (lf 9076870068535266164902) (lf 3624206347)) (node (node (lf 5704458261) (lf 9150593972437638709312) (lf 5704458261) (lf 5704458261)) (lf 98531217785703672605851654) (lf 1859795) (lf 94562832187416)) (node (node (lf 35736342732825) (lf 1053965465221333078) (lf 35736342732825) (lf 35736342732825)) (lf 14295916691) (lf 3211535) (lf 8412580074508629049372)) (node (node (lf 102815948431523) (lf 101166076723236) (lf 102815948431523) (lf 102815948431523)) (lf 69825498701903) (lf 3490135) (lf 837764092583657516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161729380396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 127552476479556) (lf 95119232770189) (lf 95119232770189)) (lf 123709622460577) (lf 3391859)) (node (node (lf 1433745) (lf 1144040757645852726) (lf 1433745) (lf 1433745)) (node (lf 104466155454618) (lf 114361557975108) (lf 104466155454618) (lf 104466155454618)) (lf 59930565173291) (lf 1026922976333217803)) (node (node (lf 32437673631771) (lf 1117015860944044104) (lf 32437673631771) (lf 32437673631771)) (lf 15772278987) (lf 206716307161192) (lf 1053958868151468056)) (node (node (lf 15235063971) (lf 9372063005305799114848) (lf 15235063971) (lf 15235063971)) (lf 103367511432038939215151174) (lf 3244331) (lf 1008900880973791272))) (node (node (node (lf 2483200005) (lf 9150611975841031946284) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 828752500785184780) (lf 16040468655) (lf 16040468655)) (lf 1876069) (lf 3441021)) (node (node (lf 5436088337) (lf 9371864826031473524794) (lf 5436088337) (lf 5436088337)) (lf 1144019871287689390) (lf 7315693613) (lf 136348502523990)) (node (node (lf 51129505521685) (lf 9150611993433217990732) (lf 51129505521685) (lf 51129505521685)) (lf 13960323212) (lf 69826438225983) (lf 16643981336)) (node (node (lf 125905692565637) (lf 101165808181280) (lf 125905692565637) (lf 125905692565637)) (lf 53332287332377) (lf 3522871) (lf 1116998268757737512))) (node (node (node (lf 79174032212100) (lf 1008911876090232886) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 7674611231267590848538) (lf 1466419) (lf 1466419)) (lf 61029808136231) (lf 125353386082328)) (node (node (lf 10134659219) (lf 12885491776) (lf 10134659219) (lf 10134659219)) (lf 14161600707) (lf 974931) (lf 85764591550488)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (lf 53331750395977) (lf 2040001) (lf 94568469331996)) (node (node (lf 126455515504774) (lf 82472499445782) (lf 126455515504774) (lf 126455515504774)) (lf 14899888282) (lf 3227975) (lf 15033172008))) (node (node (node (lf 81000834017446539126980612) (lf 14227767350) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 101166210383910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273498665) (lf 837764092583575563)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (lf 1035941177349128326) (lf 2023543) (lf 442392)) (node (node (lf 53328528744465) (lf 15301640278) (lf 53328528744465) (lf 53328528744465)) (lf 51133264076869) (lf 3326223) (lf 9371810766343270563868)) (node (node (lf 129205167055019) (lf 936839991085629478) (lf 129205167055019) (lf 129205167055019)) (lf 17114603743) (lf 3514795) (lf 1008900880973873196)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 999907978054975558) (lf 95119165653132) (lf 95119165653132)) (lf 6913040483) (lf 3375481)) (node (node (lf 1695883) (lf 17046683702) (lf 1695883) (lf 1695883)) (node (lf 35738356244535) (lf 1071965575314260038) (lf 35738356244535) (lf 35738356244535)) (lf 109412288167125515646877738) (lf 1008911876090232843)) (node (node (lf 10671595675) (lf 1117021358502264904) (lf 10671595675) (lf 10671595675)) (lf 44535388921925) (lf 136905775456473) (lf 704536)) (node (node (lf 12013887651) (lf 9371999957110039068772) (lf 12013887651) (lf 12013887651)) (lf 53332287348821) (lf 3457325) (lf 1144008871808172072))) (node (node (node (lf 10000375941) (lf 9371999926323713490988) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 855785093665898508) (lf 12819226791) (lf 12819226791)) (lf 13134568226422340206628) (lf 3359103)) (node (node (lf 11879456909) (lf 12482953274) (lf 11879456909) (lf 11879456909)) (lf 1144019321196232862) (lf 69826438291535) (lf 15033171979)) (node (node (lf 86322065875085) (lf 9150639015030982262860) (lf 86322065875085) (lf 86322065875085)) (lf 7449731143) (lf 14093884496544365527102) (lf 837755296490520604)) (node (node (lf 125355399856260) (lf 108864000188486) (lf 125355399856260) (lf 125355399856260)) (lf 53332287234073) (lf 3473723) (lf 1008918473160097832))) (node (node (node (lf 106507) (lf 12885426230) (lf 106507) (lf 106507)) (node (lf 3691405331) (lf 828752502127362080) (lf 3691405331) (lf 3691405331)) (lf 131407277777095) (lf 136348502523928)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 1007667) (lf 10469212184)) (node (node (lf 12819095707) (lf 9371972926716181774420) (lf 12819095707) (lf 12819095707)) (lf 123159329751184) (lf 3227907) (lf 954848888547098652)) (node (node (lf 57727649128487) (lf 999881589775908886) (lf 57727649128487) (lf 57727649128487)) (lf 6510321749) (lf 3391821) (lf 15301640232))) (node (node (node (lf 95118293049477) (lf 128649974693942) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 972878685722574886) (lf 16644571321) (lf 16644571321)) (lf 66527500738633) (lf 11543085067)) (node (node (lf 116558702747780) (lf 136352327729216) (lf 116558702747780) (lf 116558702747780)) (lf 48933703852103) (lf 8121147447) (lf 1035933474257109016)) (node (node (lf 106113677893777) (lf 17046683734) (lf 106113677893777) (lf 106113677893777)) (lf 12544200349672429731860) (lf 3162395) (lf 1116978477548617756)) (node (node (lf 8633913991695749628042) (lf 1071953477465129008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1144037465621381278) (lf 3506533) (lf 7084387488397454164012)))) (node (node (node (node (lf 1335435) (lf 1053936877918928940) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 1044949471886901328) (lf 7449485359) (lf 7449485359)) (lf 15772459235) (lf 3473785)) (node (node (lf 1433759) (lf 8412580091001303466042) (lf 1433759) (lf 1433759)) (node (lf 69823216705591) (lf 999917876880851032) (lf 69823216705591) (lf 69823216705591)) (lf 130857656139946) (lf 1105992)) (node (node (lf 12550660251) (lf 8634031101774372962380) (lf 12550660251) (lf 12550660251)) (lf 44535388872717) (lf 1040507) (lf 1053965465221333016)) (node (node (lf 6778298403) (lf 139653412798566) (lf 6778298403) (lf 6778298403)) (lf 53332287348809) (lf 3391797) (lf 442408))) (node (node (node (lf 188423) (lf 1008908577555300406) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 972878683977744396) (lf 35737416605737) (lf 35737416605737)) (lf 127558718603428) (lf 3506559)) (node (node (lf 14026940553) (lf 9371954898024021098554) (lf 14026940553) (lf 14026940553)) (lf 175926223028256) (lf 131407411994831) (lf 15435874315)) (node (node (lf 87971467526284) (lf 1008922871206690900) (lf 87971467526284) (lf 87971467526284)) (lf 14966989007) (lf 17114587327) (lf 85767678656540)) (node (node (lf 30239321546787) (lf 118755510911044) (lf 30239321546787) (lf 30239321546787)) (lf 15034163412) (lf 3350935) (lf 1008922871206674472))) (node (node (node (lf 1155211) (lf 1026932871938015286) (lf 1155211) (lf 1155211)) (node (lf 169328146415636) (lf 1044936279357980704) (lf 169328146415636) (lf 169328146415636)) (lf 9076870068535266394310) (lf 918820090991050763)) (node (node (lf 14161240211) (lf 8412724209487914467392) (lf 14161240211) (lf 14161240211)) (lf 47833655337027) (lf 13651140118577370775602) (lf 123151745089560)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 5839151171) (lf 3383707) (lf 1144000075715231772)) (node (node (lf 58827831877675) (lf 87970057584672) (lf 58827831877675) (lf 58827831877675)) (lf 6241820701) (lf 3424597) (lf 15704342568))) (node (node (node (lf 6346382602072256233604) (lf 1053965465221333046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644571321) (lf 972878685991010346) (lf 16644571321) (lf 16644571321)) (lf 136904835916005) (lf 123154362794038)) (node (node (lf 84023517546408279781031942) (lf 1035944469373550664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 99135754527527676485877828) (lf 7986798679) (lf 123151745351704)) (node (node (lf 8265006124671624773776) (lf 9371972933313251541088) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14497259730) (lf 3440925) (lf 123155772080156)) (node (node (lf 24741897609229) (lf 114361558433872) (lf 24741897609229) (lf 24741897609229)) (lf 12986944728738600517664) (lf 3441003) (lf 8633941012189639344172))))) (node (node (node (node (node (lf 548875) (lf 11543314476) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 114358336749636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 123710025113761) (lf 3342703)) (node (node (lf 1187979) (lf 15301640246) (lf 1187979) (lf 1187979)) (node (lf 11585104749883086422042) (lf 1071961177267748926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16644907236) (lf 136348502523958)) (node (node (lf 48929945346069) (lf 136347495612488) (lf 48929945346069) (lf 48929945346069)) (lf 129206375243971) (lf 17114783975) (lf 1053954470104891416)) (node (node (lf 11208532131) (lf 9371999954911015813216) (lf 11208532131) (lf 11208532131)) (lf 48934106488855) (lf 3227943) (lf 94561624227880))) (node (node (node (lf 7158066364012550996100) (lf 9371954890327439704108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 7010456379322219577356) (lf 11879702699) (lf 11879702699)) (lf 15504007331) (lf 3375485)) (node (node (lf 3288473613) (lf 7822338323837052616762) (lf 3288473613) (lf 3288473613)) (lf 140200551866543) (lf 7315742797) (lf 123154362794070)) (node (node (lf 18143888236557) (lf 123158993305676) (lf 18143888236557) (lf 18143888236557)) (lf 114362968260748) (lf 893021) (lf 15704342552)) (node (node (lf 6778298373) (lf 108860778963014) (lf 6778298373) (lf 6778298373)) (lf 66526426882073) (lf 3359031) (lf 954868679756480552))) (node (node (node (lf 1368199) (lf 918839882200645686) (lf 1368199) (lf 1368199)) (node (lf 97318457409680) (lf 972878684648833046) (lf 97318457409680) (lf 97318457409680)) (lf 61029942616103) (lf 9060286488)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 12953460897) (lf 1144045712428351662) (lf 16643981323)) (node (node (lf 2080595991) (lf 8412724220483030745172) (lf 2080595991) (lf 2080595991)) (lf 16040714439) (lf 2089185) (lf 774704901438930972)) (node (node (lf 95668720124038) (lf 101165002981396) (lf 95668720124038) (lf 95668720124038)) (lf 14966939803) (lf 3506497) (lf 704552))) (node (node (node (lf 42334217805837) (lf 1008922871206674486) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 972878685588357156) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 116553870016523)) (node (node (lf 5704491029) (lf 9371954901322555981888) (lf 5704491029) (lf 5704491029)) (lf 113263053914246) (lf 1859763) (lf 94563771711512)) (node (node (lf 53328528777241) (lf 15033172054) (lf 53328528777241) (lf 53328528777241)) (lf 1728707) (lf 3244303) (lf 8486367050803601473564)) (node (node (lf 129204227498147) (lf 936838891574001700) (lf 129204227498147) (lf 129204227498147)) (lf 69825364418639) (lf 3318163) (lf 864785690750533676)))) (node (node (node (node (lf 1106053) (lf 9150503889449974857772) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 909835985507401798) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101206689) (lf 3424627)) (node (node (lf 1695889) (lf 15704342582) (lf 1695889) (lf 1695889)) (node (lf 104466155389082) (lf 118759604551748) (lf 104466155389082) (lf 104466155389082)) (lf 61030076604459) (lf 12482723851)) (node (node (lf 85231410240267290920763402) (lf 15301640264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15772246211) (lf 206716307161176) (lf 14227767320)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 103367511432038939215151126) (lf 3260715) (lf 1026915279751708712))) (node (node (node (lf 9463472261) (lf 9371972904725949218860) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 828753600296828940) (lf 11745452199) (lf 11745452199)) (lf 59930162520133) (lf 3473789)) (node (node (lf 5436219409) (lf 8412670162993851039802) (lf 5436219409) (lf 5436219409)) (lf 1144019871287689374) (lf 7315497005) (lf 139647037456470)) (node (node (lf 10478164982626875817996) (lf 9371972922318135263308) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 5436465223) (lf 14093884496544902529118) (lf 17046683672)) (node (node (lf 94569074278532) (lf 792723702625468452) (lf 94569074278532) (lf 94569074278532)) (lf 66526426865737) (lf 3359035) (lf 116553870278696))) (node (node (node (lf 9195012228) (lf 1026926274868150326) (lf 9195012228) (lf 9195012228)) (node (lf 450611) (lf 972878684917268506) (lf 450611) (lf 450611)) (lf 108203214755541699262988326) (lf 128652189450264)) (node (node (lf 10403094675) (lf 112163071557696) (lf 10403094675) (lf 10403094675)) (lf 15235342531) (lf 974899) (lf 1026906483658555416)) (node (node (lf 12819112095) (lf 8634103163766457532500) (lf 12819112095) (lf 12819112095)) (lf 123159329751244) (lf 1843393) (lf 9371720694350722990108)) (node (node (lf 1035923583015338118) (lf 891795198718820374) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14899822746) (lf 3260743) (lf 1117015860944044072))) (node (node (node (lf 95118293082253) (lf 1117009263874179126) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 891813892429758502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66527500755017) (lf 918828887084204043)) (node (node (lf 85771907383428) (lf 9371981922920320254016) (lf 85771907383428) (lf 85771907383428)) (lf 44535120453701) (lf 8523817079) (lf 102260353220632)) (node (node (lf 53330676293657) (lf 15435874390) (lf 53330676293657) (lf 53330676293657)) (lf 51133264076821) (lf 3227927) (lf 10469572636)) (node (node (lf 129205167022243) (lf 101166882029616) (lf 129205167022243) (lf 129205167022243)) (lf 15101321375) (lf 3391845) (lf 11543167020)))) (node (node (node (node (lf 1597573) (lf 9371900847131911159852) (lf 1597573) (lf 1597573)) (node (lf 96768634421388) (lf 1044943974328762438) (lf 96768634421388) (lf 96768634421388)) (lf 7181475939) (lf 3408249)) (node (node (lf 1302663) (lf 1144050653250650166) (lf 1302663) (lf 1302663)) (node (lf 69823350956091) (lf 936859785516154954) (lf 69823350956091) (lf 69823350956091)) (lf 109412288176132714901618730) (lf 12885426187)) (node (node (lf 102814874558611) (lf 16643981384) (lf 102814874558611) (lf 102814874558611)) (lf 44535388921869) (lf 16712016089) (lf 136347495612440)) (node (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (lf 48934106603593) (lf 3178801) (lf 105557411676200))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 101164465553420) (lf 16040452263) (lf 16040452263)) (lf 13134568224772871192612) (lf 3383707)) (node (node (lf 14026940557) (lf 8412724206189379584058) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 13503516619794991923246) (lf 15301640199)) (node (node (lf 87971467575444) (lf 136353133035596) (lf 87971467575444) (lf 87971467575444)) (lf 7449862223) (lf 17114783967) (lf 864776894657396764)) (node (node (lf 1026915284114751620) (lf 118759604838488) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526963769369) (lf 3506491) (lf 1026932871938015272))) (node (node (node (lf 221195) (lf 1116998268757737526) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 828753601639006240) (lf 12550824099) (lf 12550824099)) (lf 131407277777063) (lf 139647037456408)) (node (node (lf 12013723795) (lf 9150539929242110165056) (lf 12013723795) (lf 12013723795)) (lf 55530505183301) (lf 811091) (lf 94560953106456)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 123159329734800) (lf 3449251) (lf 1008892084880850972)) (node (node (lf 57727649128485) (lf 1044917586049695766) (lf 57727649128485) (lf 57727649128485)) (lf 6510321741) (lf 3457357) (lf 1117018059967332392))) (node (node (node (lf 112710479093893) (lf 704566) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644571321) (lf 1044936279760633894) (lf 16644571321) (lf 16644571321)) (lf 66527500738601) (lf 102258474139659)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 57729796874311) (lf 8523800679) (lf 1053947873035026456)) (node (node (lf 123705863938193) (lf 8634103170363527299168) (lf 123705863938193) (lf 123705863938193)) (lf 12544200348022960848916) (lf 3277083) (lf 8412724189696705167388)) (node (node (lf 1417261) (lf 104465953783870) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 3457383) (lf 102266124582956)))) (node (node (node (node (lf 1597579) (lf 1116987273641639980) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 999917873659625560) (lf 3154468903) (lf 3154468903)) (lf 15369789635) (lf 3506553)) (node (node (lf 1695903) (lf 8486367067296275890234) (lf 1695903) (lf 1695903)) (node (lf 96111964126363120197550110) (lf 1044953873154637912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 130857655943338) (lf 954875276826345483)) (node (node (lf 12550627475) (lf 116561923440716) (lf 12550627475) (lf 12550627475)) (lf 100344827939109294114947084) (lf 1007723) (lf 15033171992)) (node (node (lf 3020234789) (lf 136355146301546) (lf 3020234789) (lf 3020234789)) (lf 66526963769431) (lf 3424565) (lf 864793387331960872))) (node (node (node (lf 319495) (lf 1026922976333217846) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 828747003763834900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15369781412) (lf 3539327)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 175926222913568) (lf 131407411994799) (lf 15704342539)) (node (node (lf 2214846491) (lf 1026937269984608340) (lf 2214846491) (lf 2214846491)) (lf 16040730831) (lf 140204310257855) (lf 1008892084880736284)) (node (node (lf 30239724216359) (lf 972886379418288198) (lf 30239724216359) (lf 30239724216359)) (lf 136354476007636) (lf 3375425) (lf 1035944469373550632))) (node (node (node (lf 1269899) (lf 13690830902) (lf 1269899) (lf 1269899)) (node (lf 20669939748) (lf 828753601907441700) (lf 20669939748) (lf 20669939748)) (lf 9076870068535266394278) (lf 1008892084880637963)) (node (node (lf 1220629) (lf 8486511185782886891584) (lf 1220629) (lf 1220629)) (lf 47834058006599) (lf 2023651) (lf 128649974317080)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 5839151123) (lf 3178765) (lf 7084387479601361141788)) (node (node (lf 90068884478223274941366282) (lf 891800696276959264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6241755165) (lf 3490133) (lf 16643981352))) (node (node (node (lf 7526974222789667537028) (lf 15033172022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1531963) (lf 855785096081817648) (lf 1531963) (lf 1531963)) (lf 136355080093924) (lf 125353386082358)) (node (node (lf 86871553228934) (lf 1053958868151468104) (lf 86871553228934) (lf 86871553228934)) (lf 1663051) (lf 7986798647) (lf 125351037042712)) (node (node (lf 1008911880453079184) (lf 126458870415456) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14295908500) (lf 3473693) (lf 125354795368476)) (node (node (lf 59926403964965) (lf 118759604944984) (lf 59926403964965) (lf 59926403964965)) (lf 12986944727638820388896) (lf 3457387) (lf 105564659515436))))) (node (node (node (node (node (lf 286739) (lf 8412634126500250615852) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 118756383326276) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15101321377) (lf 3482023)) (node (node (lf 1187975) (lf 1144039658134208566) (lf 1187975) (lf 1187975)) (node (lf 105015911211163) (lf 108863999754308) (lf 105015911211163) (lf 105015911211163)) (lf 1925227) (lf 918836583665713163)) (node (node (lf 1261056276323049492) (lf 1026943867054456904) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 15772262603) (lf 2039929) (lf 13690830872)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 47834326425623) (lf 3457321) (lf 864785690750451752))) (node (node (node (lf 1089541) (lf 8634103141776224976940) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 7453178237092054122508) (lf 11879702695) (lf 11879702695)) (lf 15772442819) (lf 3391869)) (node (node (lf 5435957261) (lf 8265060181606887161914) (lf 5435957261) (lf 5435957261)) (lf 140200551866527) (lf 7315742765) (lf 1106006)) (node (node (lf 15944730714125) (lf 8634103159368411021388) (lf 15944730714125) (lf 15944730714125)) (lf 114362968260748) (lf 208915397443676) (lf 1117021358502264856)) (node (node (lf 88255274378863047984037892) (lf 792710508485935116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53332287332425) (lf 3408183) (lf 1008911876090232872))) (node (node (node (lf 1630343) (lf 954868679756480566) (lf 1630343) (lf 1630343)) (node (lf 105564995960976) (lf 1044936278686892054) (lf 105564995960976) (lf 105564995960976)) (lf 57731273252903) (lf 9060401176)) (node (node (lf 3422740499) (lf 139650460008506) (lf 3422740499) (lf 3422740499)) (lf 4765294659) (lf 1007735) (lf 16644137080)) (node (node (lf 4228112411) (lf 8634085149367948017748) (lf 4228112411) (lf 4228112411)) (lf 16040845519) (lf 2089153) (lf 6862963500321660567580)) (node (node (lf 1035923583015338118) (lf 720658412878430230) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14161633435) (lf 3522881) (lf 1026943867054456872))) (node (node (node (lf 80999653353768227677749252) (lf 1026937269984591926) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437260579116744491030) (lf 1044936279626416164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1908841) (lf 9060401192)) (node (node (lf 5704425477) (lf 125357211287616) (lf 5704425477) (lf 5704425477)) (lf 126457193447558) (lf 1728691) (lf 1053936877918584856)) (node (node (lf 35736342732817) (lf 1117015860944044118) (lf 35736342732817) (lf 35736342732817)) (lf 1728659) (lf 3260687) (lf 8633941003393546321948)) (node (node (lf 129205167038635) (lf 101166210940966) (lf 129205167038635) (lf 129205167038635)) (lf 69825364418591) (lf 3440993) (lf 918828887084285996)))) (node (node (node (node (lf 1138821) (lf 9371864818334892130348) (lf 1138821) (lf 1138821)) (node (lf 96768634470564) (lf 936857583271673926) (lf 96768634470564) (lf 96768634470564)) (lf 1013431976446263456) (lf 3506547)) (node (node (lf 1302667) (lf 1117021358502264886) (lf 1302667) (lf 1302667)) (node (lf 102816283967642) (lf 972886383511928902) (lf 102816283967642) (lf 102816283967642)) (lf 109412288176133265261609034) (lf 105562176553024)) (node (node (lf 10404098780955983101962) (lf 15435874376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 8634004080183119200394) (lf 206716307046488) (lf 1117009263874179096)) (node (node (lf 12013854883) (lf 128658162139236) (lf 12013854883) (lf 12013854883)) (lf 103367511432038939215052822) (lf 3326251) (lf 11543085096))) (node (node (node (lf 10000343173) (lf 128654404042796) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 828755799320117260) (lf 12819226795) (lf 12819226795)) (lf 59930162520101) (lf 3506557)) (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (lf 9371810785588751483038) (lf 1957999) (lf 1026943867054456843)) (node (node (lf 10478164980977407000588) (lf 126457528238156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 7449747535) (lf 14093884496544902529086) (lf 774704900767809564)) (node (node (lf 125355869642914) (lf 101166076616740) (lf 125355869642914) (lf 125355869642914)) (lf 66526426865689) (lf 3391803) (lf 589864))) (node (node (node (lf 9664798854) (lf 1035933474257109046) (lf 9664798854) (lf 9664798854)) (node (lf 483379) (lf 7674701303260138422298) (lf 483379) (lf 483379)) (lf 108203214782563297027211302) (lf 1105944)) (node (node (lf 12013707411) (lf 9371864829330008408128) (lf 12013707411) (lf 12013707411)) (lf 14161633475) (lf 1007715) (lf 1035913683047514136)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 1008921229322190992) (lf 139654621561024) (lf 837755296490635292)) (node (node (lf 26940786663461) (lf 936831194992607254) (lf 26940786663461) (lf 26940786663461)) (lf 14094516378) (lf 3342663) (lf 1144037459110920232))) (node (node (node (lf 112710479126669) (lf 123151745466422) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503480342) (lf 909828290939273254) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 66527500754985) (lf 954857684640038923)) (node (node (lf 116558702747794) (lf 128655746220096) (lf 116558702747794) (lf 116558702747794)) (lf 48933166964805) (lf 8121147495) (lf 1053944574500093976)) (node (node (lf 106113677910173) (lf 1117021358502264918) (lf 106113677910173) (lf 106113677910173)) (lf 51132995510293) (lf 3277079) (lf 8412634117704157593628)) (node (node (lf 6862972516324592599178) (lf 972874285662797872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 17114587343) (lf 3424613) (lf 1116987273641377836)))) (node (node (node (node (lf 1138823) (lf 1008900880974135340) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 972891877848842320) (lf 3288719403) (lf 3288719403)) (lf 7181492323) (lf 3424633)) (node (node (lf 1433735) (lf 7527136375461634375738) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 972888582535184458) (lf 69823350956087) (lf 69823350956087)) (lf 131407411765419) (lf 9060401224)) (node (node (lf 10537361555) (lf 17046683720) (lf 10537361555) (lf 10537361555)) (lf 42336231399437) (lf 136904835801273) (lf 1026943867054456856)) (node (node (lf 8338730055520019054755) (lf 139653278580836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 66526426882133) (lf 3211569) (lf 116553870131240))) (node (node (node (lf 11074183301) (lf 139649520484396) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 909828289194442764) (lf 16040583343) (lf 16040583343)) (lf 128108474425509) (lf 3408255)) (node (node (lf 10805715081) (lf 123157785346106) (lf 10805715081) (lf 10805715081)) (lf 35738356162593) (lf 110621361574202983892762670) (lf 15301640203)) (node (node (lf 87971467575436) (lf 139651667968076) (lf 87971467575436) (lf 87971467575436)) (lf 14027448523) (lf 17114718431) (lf 918820090991149084)) (node (node (lf 125355869642884) (lf 122058139721822) (lf 125355869642884) (lf 125355869642884)) (lf 66526426767385) (lf 3522875) (lf 13690830888))) (node (node (node (lf 352267) (lf 589878) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 936849888300892192) (lf 12550824083) (lf 12550824083)) (lf 135805324288167) (lf 774704900767711243)) (node (node (lf 14161207443) (lf 12885606464) (lf 14161207443) (lf 14161207443)) (lf 55531042054213) (lf 811059) (lf 105557411561496)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 1728595) (lf 3514795) (lf 10469425180)) (node (node (lf 1333122667527872548) (lf 891797397742075930) (lf 1333122667527872548) (lf 1333122667527872548)) (lf 6510321693) (lf 3490125) (lf 1144039658134208552))) (node (node (node (lf 112711552835717) (lf 136347495612470) (lf 112711552835717) (lf 112711552835717)) (node (lf 2031801) (lf 1071957877524906022) (lf 2031801) (lf 2031801)) (lf 57731139051561) (lf 105562176487478)) (node (node (lf 84022336846697872777953286) (lf 9372062987713613070400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 48933703852101) (lf 8523800663) (lf 12885426200)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 12544200349672429617172) (lf 3375389) (lf 8486511165991677591580)) (node (node (lf 26941055131685) (lf 12349145156) (lf 26941055131685) (lf 26941055131685)) (lf 53332689952801) (lf 3359083) (lf 9371783753541599313964)))) (node (node (node (node (lf 1335443) (lf 8412724198492798189612) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 828743704692031500) (lf 7449468971) (lf 7449468971)) (lf 15369789603) (lf 3539321)) (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (node (lf 106115691405487) (lf 1071975470918910040) (lf 106115691405487) (lf 106115691405487)) (lf 129207784521898) (lf 1008918473160097803)) (node (node (lf 6862900449933387776138) (lf 9150539935839179931724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 100344827939107644646129676) (lf 1007675) (lf 1117015860944044056)) (node (node (lf 55528357437477) (lf 139653681234026) (lf 55528357437477) (lf 55528357437477)) (lf 53332287348761) (lf 3473717) (lf 954865381221548072))) (node (node (node (lf 581639) (lf 1035930175722176566) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 828750302298767380) (lf 106114751783085) (lf 106114751783085)) (lf 15571132580) (lf 9059893259)) (node (node (lf 14027071633) (lf 9371972912422530613306) (lf 14027071633) (lf 14027071633)) (lf 12953575601) (lf 140203773485263) (lf 1117021359509012586)) (node (node (lf 2214846487) (lf 1053958868151484500) (lf 2214846487) (lf 2214846487)) (lf 13893198023) (lf 140203773386943) (lf 1026906483658653724)) (node (node (lf 56628540153895) (lf 972891876976427088) (lf 56628540153895) (lf 56628540153895)) (lf 16644776148) (lf 3408193) (lf 1053958868151468072))) (node (node (node (lf 1400971) (lf 1117004865827602486) (lf 1400971) (lf 1400971)) (node (lf 20669939732) (lf 828755800930730020) (lf 20669939732) (lf 20669939732)) (lf 8781695141208057757862) (lf 10469212171)) (node (node (lf 1677893651) (lf 8634085138372831739968) (lf 1677893651) (lf 1677893651)) (lf 56630687899719) (lf 2023635) (lf 327704)) (node (node (lf 35736342749213) (lf 9372062998708729348180) (lf 35736342749213) (lf 35736342749213)) (lf 1745107) (lf 3195149) (lf 102265050841116)) (node (node (lf 102816082665643) (lf 972865489569775648) (lf 102816082665643) (lf 102816082665643)) (lf 1826911) (lf 3539285) (lf 17046683688))) (node (node (node (lf 7527046280383705464964) (lf 1117015860944044086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11585104751532957909034) (lf 972878686393663536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 136355080093924) (lf 125351036895243)) (node (node (lf 10134634630) (lf 123151745466440) (lf 10134634630) (lf 10134634630)) (lf 13893214411) (lf 7986667575) (lf 589848)) (node (node (lf 1008911880453062800) (lf 9150621011627589025888) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14497259668) (lf 3522845) (lf 128653330300956)) (node (node (lf 26941055082509) (lf 127555697967208) (lf 26941055082509) (lf 26941055082509)) (lf 15101321433) (lf 3244399) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 548883) (lf 8633995055385167888428) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 122054918258756) (lf 97318390292621) (lf 97318390292621)) (lf 15101272273) (lf 3359091)) (node (node (lf 1302673) (lf 15435874358) (lf 1302673) (lf 1302673)) (node (lf 104466155454634) (lf 111063023042628) (lf 104466155454634) (lf 104466155454634)) (lf 61030211084331) (lf 954865381221548043)) (node (node (lf 1269787) (lf 15033172040) (lf 1269787) (lf 1269787)) (lf 13893198019) (lf 1693419988264484952) (lf 1026937269984591896)) (node (node (lf 12013838499) (lf 139653010145376) (lf 12013838499) (lf 12013838499)) (lf 52232641372183) (lf 3195179) (lf 918828887084204072))) (node (node (node (lf 2483134469) (lf 125355869110316) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 828750301761896460) (lf 12819243183) (lf 12819243183)) (lf 15772442787) (lf 3416479)) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (lf 864796144299262110) (lf 7315693645) (lf 704523)) (node (node (lf 18143888187405) (lf 125358016593996) (lf 18143888187405) (lf 18143888187405)) (lf 13758972044) (lf 2089087) (lf 1144042956669141016)) (node (node (lf 125905692565667) (lf 101165137092630) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769429) (lf 3424567) (lf 12885426216))) (node (node (node (lf 79174032212100) (lf 105558888153142) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564995944592) (lf 828750302701420570) (lf 105564995944592) (lf 105564995944592)) (lf 61029808365607) (lf 123154362794008)) (node (node (lf 5570224147) (lf 9372062984415078187066) (lf 5570224147) (lf 5570224147)) (lf 13624729795) (lf 974947) (lf 17046683659)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 1712209) (lf 2040033) (lf 8412490002516081475612)) (node (node (lf 126455045701766) (lf 101165137199126) (lf 126455045701766) (lf 126455045701766)) (lf 14899888330) (lf 3547567) (lf 1053965465221333032))) (node (node (node (lf 81000833945388945089052676) (lf 1053958868151468086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 828759099599880230) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66527500755045) (lf 94561624227851)) (node (node (lf 117108525670547) (lf 9371972915721065496640) (lf 117108525670547) (lf 117108525670547)) (lf 126457663250566) (lf 135255098540210) (lf 11543085080)) (node (node (lf 53330676293661) (lf 1053967664244621398) (lf 53330676293661) (lf 53330676293661)) (lf 51132995625029) (lf 3293455) (lf 105563585773596)) (node (node (lf 102816082649251) (lf 891803994811842598) (lf 102816082649251) (lf 102816082649251)) (lf 15101321423) (lf 3490145) (lf 954857684640120876)))) (node (node (node (node (lf 1204357) (lf 954857684774584364) (lf 1204357) (lf 1204357)) (node (lf 96768634470540) (lf 972886380290703430) (lf 96768634470540) (lf 96768634470540)) (lf 1859683) (lf 3252619)) (node (node (lf 1433739) (lf 16643981366) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 1044943977549987910) (lf 1564735) (lf 1564735)) (lf 109412288176133265261609002) (lf 105562176667712)) (node (node (lf 102815008792731) (lf 15704342600) (lf 102815008792731) (lf 102815008792731)) (lf 1679437) (lf 16712130777) (lf 123151745466392)) (node (node (lf 15235080355) (lf 9150639028225121796196) (lf 15235080355) (lf 15235080355)) (lf 1777753) (lf 3391789) (lf 1116987273641295912))) (node (node (node (lf 11074084997) (lf 9150638997438796218412) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 828759097855049740) (lf 16040452267) (lf 16040452267)) (lf 13134568226422340206660) (lf 3539325)) (node (node (lf 10805715085) (lf 9150539925943575281722) (lf 10805715085) (lf 10805715085)) (lf 1144019871287591070) (lf 69826438324327) (lf 15033491552)) (node (node (lf 10478164982626875768844) (lf 128656551526476) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 6375989319) (lf 14093884496544902398014) (lf 85765531172892)) (node (node (lf 1026915284114751620) (lf 101166479269930) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526963769417) (lf 3440955) (lf 954875276826345512))) (node (node (node (lf 1138699) (lf 1053947873035026486) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 7674755346455666966554) (lf 3959873587) (lf 3959873587)) (lf 128108608643239) (lf 196619)) (node (node (lf 14161191059) (lf 8634031095177303195712) (lf 14161191059) (lf 14161191059)) (lf 15235375299) (lf 1007699) (lf 1053928081825431576)) (node (node (lf 10671579287) (lf 9150611997831264501844) (lf 10671579287) (lf 10671579287)) (lf 1008921229322190992) (lf 3195139) (lf 864776894657511452)) (node (node (lf 57727112241189) (lf 972859992011636758) (lf 57727112241189) (lf 57727112241189)) (lf 122059885199514) (lf 3408201) (lf 1053967664244621352))) (node (node (node (lf 112711552868493) (lf 125351037157430) (lf 112711552868493) (lf 112711552868493)) (node (lf 1573049) (lf 936849888703545382) (lf 1573049) (lf 1573049)) (lf 57731273269289) (lf 1026915282100977708)) (node (node (lf 116558232961156) (lf 9150639008433912496192) (lf 116558232961156) (lf 116558232961156)) (lf 57729259987013) (lf 8121147479) (lf 1026926274868150296)) (node (node (lf 123705863954589) (lf 16643981398) (lf 123705863954589) (lf 123705863954589)) (lf 12544200349672429731908) (lf 3490073) (lf 116558702215196)) (node (node (lf 8633859947400709554314) (lf 1044931879700856880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 17114587295) (lf 3457381) (lf 1144008871808253996)))) (node (node (node (node (lf 1335431) (lf 1026915279752052780) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 999913475613114448) (lf 3288719399) (lf 3288719399)) (lf 15504023779) (lf 3449251)) (node (node (lf 1695879) (lf 8265006138411358617658) (lf 1695879) (lf 1695879)) (node (lf 34638576148527) (lf 972891881070067792) (lf 34638576148527) (lf 34638576148527)) (lf 130857656139978) (lf 123154362794056)) (node (node (lf 12550643867) (lf 8412670172889455689804) (lf 12550643867) (lf 12550643867)) (lf 59928820162629) (lf 1121531562716496056) (lf 1035951066443415576)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 48934106603545) (lf 3375413) (lf 123151745204264))) (node (node (node (lf 1105927) (lf 918836583665713206) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 936849886958714892) (lf 1450033) (lf 1450033)) (lf 15571132642) (lf 3441023)) (node (node (lf 11879456905) (lf 9150593969139103825978) (lf 11879456905) (lf 11879456905)) (lf 175926223028272) (lf 140203773485287) (lf 15436144742)) (node (node (lf 86321998758028) (lf 9372062994310682837068) (lf 86321998758028) (lf 86321998758028)) (lf 14027448519) (lf 17114718399) (lf 954848888546983964)) (node (node (lf 1368103) (lf 972881981371777086) (lf 1368103) (lf 1368103)) (lf 136354476007636) (lf 3309887) (lf 1117004865827602472))) (node (node (node (lf 614411) (lf 139646433034294) (lf 614411) (lf 614411)) (node (lf 102266595197074) (lf 972878685319921696) (lf 102266595197074) (lf 102266595197074)) (lf 127008828350631) (lf 85765531074571)) (node (node (lf 12013756563) (lf 1116998268757917760) (lf 12013756563) (lf 12013756563)) (lf 55531042086981) (lf 679987) (lf 116553870016536)) (node (node (lf 14966579351) (lf 9150639019429028773972) (lf 14966579351) (lf 14966579351)) (lf 5839167571) (lf 3547567) (lf 1116978477548355612)) (node (node (lf 1400875) (lf 101165808287776) (lf 1400875) (lf 1400875)) (lf 6241820749) (lf 3391829) (lf 15435874344))) (node (node (node (lf 112711552966797) (lf 1026943867054456886) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644571321) (lf 828759099868315690) (lf 16644571321) (lf 16644571321)) (lf 66527500509225) (lf 116553870131211)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 57729796874309) (lf 8523800631) (lf 5771952152)) (node (node (lf 1008911880453079196) (lf 9150612004428334268512) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 119311307530389) (lf 3391773) (lf 8634085118581622439964)) (node (node (lf 26941055131661) (lf 108864000294982) (lf 26941055131661) (lf 26941055131661)) (lf 12986944728738600517712) (lf 3391851) (lf 8412580083304722071596)))) (node (node (node (node (lf 1597587) (lf 8634085127377715462188) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 6272586616372495335436) (lf 4228243495) (lf 4228243495)) (lf 15772475619) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 9150449853951027707962) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691405471) (lf 1071984267011932264) (lf 106115691405471) (lf 106115691405471)) (lf 1071985919098699946) (lf 1026932871938015243)) (node (node (lf 1286173) (lf 13690912844) (lf 1286173) (lf 1286173)) (lf 114912724082829) (lf 1007725) (lf 1053967664244621336)) (node (node (lf 6778331173) (lf 9372063010803357253738) (lf 6778331173) (lf 6778331173)) (lf 66526426882121) (lf 3506485) (lf 1008908577555300392))) (node (node (node (lf 1122439) (lf 12482723894) (lf 1122439) (lf 1122439)) (node (lf 106114751766673) (lf 828753600967917590) (lf 106114751766673) (lf 106114751766673)) (lf 1892455) (lf 9060024344)) (node (node (lf 14027202705) (lf 9371981919621785370682) (lf 14027202705) (lf 14027202705)) (lf 12953575585) (lf 140203773485231) (lf 1117021359777448042)) (node (node (lf 4228128799) (lf 14227783764) (lf 4228128799) (lf 4228128799)) (lf 14966972619) (lf 1148553160883421374) (lf 10469310492)) (node (node (lf 88859811084653856798556166) (lf 1044953869060997208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16644833497) (lf 3440961) (lf 14227767336))) (node (node (node (lf 1663115) (lf 1144026463994478646) (lf 1663115) (lf 1663115)) (node (lf 169328146415636) (lf 828759099465662500) (lf 169328146415636) (lf 169328146415636)) (lf 9076843046387410583718) (lf 9060139048)) (node (node (lf 1946361877) (lf 123158187999296) (lf 1946361877) (lf 1946361877)) (lf 98530627489893313900199942) (lf 2023603) (lf 864785690750451736)) (node (node (lf 35736342749209) (lf 1026943867054456918) (lf 35736342749209) (lf 35736342749209)) (lf 14295916739) (lf 3162383) (lf 9371783744745506291740)) (node (node (lf 129204361732267) (lf 1044923083607834656) (lf 129204361732267) (lf 129204361732267)) (lf 69825498701911) (lf 3359063) (lf 1144050653250650152))) (node (node (node (lf 7527046286980775231620) (lf 1144037459110920246) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11585104751532957909018) (lf 972881985465417790) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136355080093924) (lf 1105974)) (node (node (lf 10604437638) (lf 128649974693960) (lf 10604437638) (lf 10604437638)) (lf 129206509478091) (lf 17114800375) (lf 136347495497752)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (lf 52232775721031) (lf 3227941) (lf 136349911810076)) (node (node (lf 11068262641749675245580) (lf 130854232850542) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 123710025179297) (lf 3285391) (lf 9371810775139363586092))))))
set_option maxRecDepth 524288 in
private def p17498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae25a5c17302de027a5a4c0e302592d1e1ca8b3a968b079424c4b438a4a13142854b419622141a59fc1e5050d0a0e1268282967b015c02a8b3496772c442854b398a760a22095c05300a2059c0954b378c2a142a59ac41309210ac6116828505612cce01a81b08eb7053405e875a9663107c24b40d9823a03641e34b2d884e2cb2597c33907e10b2e16582c909cd2c0e19b82e895e702fc1224aef803a03aa565caef056d2b060078ac09587106421b4633853e027a2bfc1590c6506960bf81db0afe0692315c3450c5518ce11a8ac28c5f106424e462b8a7a18aa316c24d04f9019e18c80668c5708d42614587814e161a313c5510b2d0b1616282e08c4b14f411a82ae8b0f08542c346218a4a171415c4537846a14dc15746178b46165a307c21503ea05fc2c3c58703b515fe2bf8588869b18a42f383f6847702f41a64065847601922acc5190ab1160628c858085571464155460b806a2b2a0bcc0bb02f106fe10d81be8c0b147431046038a3a2c0a300c51915e5124e28d84928923146c248448f8a36123a246c51b0919042e029810a80d3014403441db80aa076a086c05302190b8601e82e080cb014403242df807a0b7a0e0c03b038103de01c80f680cf0144033452b8a3214aa13ec51d04f90a0e28e828285031474140427f8a3a09fa296c5190a5914c628c85308bdb185c30545a78c2e169a2f4c6170bd9174631386248b8f189c2e8458f8c4e163a2bbc6270aed002630780088aff183c2bf45c58b8e17122dac5c70b6916862e385a08afb171c2be45e78bd2179a2f0c5e90bc1176e2f485da8bab17a42ea45fb8c0a17ea2f9c6050be5174e30285d28bdf18142f745518c6615422fac6330be916e62dc86028bc7178c30045258c5e1492314c62d0a49189631285248c1b18ac29246078c52149226cc60d09b1154630384d880131544004452f8a3214ba56bc05d15ad2af605c8abc80ff016403f407d80b201f2186c05f0619071e02181c6838b010c0e241c9808607220f8c05d03e107b602e81ec83df01740f7404d807e013203dc05900f501e602c807881f7010407d411d80b60472172c04505c90b9e02282e6958b0b1c56241cb8086072a596c42500452cae2ce85918c0a1642594c14901fd0ba602282e8964f02f41a8461f8a2a0efa2dbc3ff0b1705341f845738b1615ca2b8c5e30b6d156e2ad861f0ae101260cf8ab8808f00bc024402b805600fc023475b8672027a3a6c74d052a1d6a2b2c05d0446027a040c0810aca03da592c08b04892c8e1a084c08c1308d426045698ad20202121c0870132090a2b0c6270c1213622a7c009010215842a74b1f813a0d42064c04101922c7a590c185041d03f602080fc963f052407d45cd8b7217322afc55f010106ae0198209030a06aa58cc09916312c7611c82ba96370a4c15b45ff8c6a16b631385ac8b1717fc2c54b19810e091258bc22504892c5630a85be96271424588c5250c26189c31245858c0a1612587c041019203f2586c4eb0a11185630b86148acf159c0404b0b8bc217a431c45d78c4e175a584c10104b92c1e126825c8b770adc2d5c5bb0b5514be27a83df0a5d2c16126825a9607093c14c827e8c6318cc3188af8856305441584621849a1882580c02f1599160e307858295ff055407fc04101fd012e01f802d009503e601c80810aca03e2310c25b15d209fa2cac6330b55102605e840902f5157657b8508847708ec2ae45878b0e08ee2ca823a8b27164c11d45598ab214ba2c0c55915f106fe02a803b030206fc0ed85810c42161a2afc55f0c3e156a57ec02b005a04da2b1c5630101172630785c8837f06040df4ab3805e2b022cac6210b2903d607a80808ad7183c2b545658ad6183c2b140f58aca15b407a41c38086070a2b0c6210ac1011e05680468bef18d40dac6270bed06b60d680110369164e04085930c3e157a311cab10a0d156631885590b53188c29242ab89d62aca154c2ab01320aa22abc5570b512ba657485aa831f06340c784e684b3036c0cb825895f701b41944af989d62bb2571cae30b552bde30985998c4e16622a9c6150aa616fc15b4af5846e0ada2e1c09d07e115562f385550b860ae22ddc5590b752bce27b852e95e30ae41348aef8b76168e31985a295db1464297459b8b360ae42a985be95d718c4574c6330b2d2b9e12e81898a4a06242cd4ae581e609a2305c60b09b1176630b85d88adf15542b74ae38c661842570c5530b4e09a22efc6330bbd2b7e144828b04a607ba56ec6170b352b6e036817302692b6627e839d01e60e2a56bc22b03dd2b5618283208bcb0fdc1a9c6150c2e17921a5c34b01160d4a569c4f7052a099a568c35706dd2b3e144828d00ba061411681ee959b00fc0254acb81d600740d84ac98a8e120a171c04505c515b62ff856c958f024404b80228313185c3144187830e06242734ac5808a0cf41714ac3868a027a0bec0b5158105de0be808702ed05e6122809902f1012601f80b700912b0601f8048957f08a42614abd866e0d4255dc4f10766142a55cc50908622ade30985eb8c4e17aa55ac5250b2218143154ab38a1214b4558c611155f18cc3184aad89de0e8c2854aa99552251c555c39512c52aa61cd83a7127d2a9e278850a86c30d7c1b08022954b142c265825a95471474127829104f9072e0c5822b0395) (ReplayFast.packedGroup 6 0x27d4175840713f1001607c8045007e0014500800b0b06284a005c045007e0bdc2038a0c800b03e4002800b008200fc4e482eb080e27322c1c51504f2152c1df406983fa01a2223c417086d0e2630c850c87071684130435b8a122bdc12e40f9800a0114020803f01f2283c00589ce81f300140228041007e03e44e583810d4903e61bf86a480170e1c3524005800a011401f800b01f2087e5078a0d05ea280207cc03f01f2070634b8a1481f300fc062c2f105da280a021c6311619002e005800508020e0c35240058016101c01f80050086285c1758a0680870ff4005403785e6286a002c045007e283400282f71401001601f804513ee284c28a800b14220ffc4ed80a90082272c09e804313ce268c01b83e907120d6c35486ab09d62c343098611155e2bb4295821f04c60cb407c8563000a031406385830ac2111c0e0435b871e00fc02280411396010c4f389f7001628441ff89db027a02a4509851507d20d6c0798683007e011402089cb071e010c4f389f7001628441ff89db027a02a4509851507d20d6c27785070c2618442cc85df13a200fc02280411612272a1c4c045007e015c0298a0b078627521adc0370c7a1944322865309de2c343088aaf0bbe2bb42958389043e098c196835b01e9002e00586ae8adb132c12e40938c2616645e540018b9617242b68563000203da005c3f3001619d40494a1b85de280a049c00b0126025c042803f06a20efc50a4a058826128421849e9890612044e9c417087511862cc826088bb118426d845c93a3135c2658388938b13ac29546a3860a125a049c00b012619d61d783990d51024e0228675007e024c507467f80ee0ca233ac2f105d600fc0498a048cbf184c326c59904b5190e0cf8b0488bf2f542864093877e002e005864308be14540498bff007e0bac4fa463f8b362c1a049c0930a9202140bd864308be145401f865f13ad117e31f80930a9202140bd8041007e117c32f89c488bf18fc326845f0cfd18fe0498549010a19340bd800b0d4618fc4e880f30ce927460228041007e274c17989ca8d47011401f89df05e6276a321c643007e27a450d469785d62812313c62704b51a565e7825a8c8f025c04983f08017002c321c6430c8e1a8c1d886948c8f0e741d086968c87191c32183990c89002e0058097010a00fc1a88a1487070114020803f143627441c18a1093d3025c049854107e1002e04b809300160fc44f44af18202271a4f4c03f15e2285a35bc2950c021a3e15b868d8b8a18ea33cc117026519d633c816b0ce919962cc825c8cbf1a5c321816b0d1918fe351816b0d1d002e0058af1008200fc31f89cc8017197c28a84ff012e02141a8800a88bf03cc34a400b808a010c01f800b002e19940d8845f141a28644f484450d6d278e5da8b068ccb00fc33289e3008600fc0e789e88ccb00fc50c465f812e021401f835113f118fe31f866501e6197a22fc0450086105c22f4bff808a00fc4fb4af1812e02141a841458022070a0a1c143028a2bc25fec4e109ca06525fdc09b011605ea5fcc4b9083e11620c7c18f03852fde01c81470acd2fd616784e697e7035407d458d83b616342dc84b297e300d421d4bef82d62d342864bed89de13c443945f58bea165a5f5c4d504bd2fa6209842e977313242658bb897cf13ac2834be5860a0c9a5f1c329080e0de25f0c077041d2f7e254819d047208125eec29505712f6e3038add04b528b60fe8a2c97b30f741e54bd780be016c1e54b8d971a0fe251dc05f00b20c9a1b7c5db06dd2876256852c824728f451d812314392f563098599160d2f4e12e85a10c3a142a5a9c0db16a52f462188bcf8bde16725e6c24b01be09725e5c24b04b92f0602c805b17812f2614c82aa978f06245824bc58c2616645824bc3882610c25e0c17502692d4e1e883a70c52181c2ed8b52977f03bc09b4bbd81b604da5d8c05f00b62ec2572c4fd15c92eee1ab839706e12ee61b88bb784ba2ed62d085dc9767016402d813497630d741e64baf8c1a17bc2174bad84d2155c2844bab8a3a1742570cae10c6d155e2ab861c97530d441924ba7849a2b9a5d2c5ed0c6d2d6e5ad860696eb2dd41b741918322064c2734ba384a62e86273819305192e7e1f88087069d2e76279852c973702ec0a5809e973302ec5cbc14d013d0d0e1a182e6972b06140f64aa5857216f42df85990c2a2a925c9c46b08ce242a318c6310c212ade55b85088867104c2194b119716027c02d828c84db2c44553426584ca132c1364b91806a03ba085c1430186042a5c7c227054d2e362f3862897170174116809e810300e40404b89847e01bc107414f829e034407d4b79867a2de2123c151050a08b41534241848e02241204b8795ba16fa5c2c07702712e0e1ab839106e118e62f3863881e3032c08e40ed81e2003c0764b81845a0aba5bfc35d06f12df61a284c296f702cc1a74b79858e0ba25bbc24b0b42096a5bac5db0c512cf62508b3c89a7175c2f5842f09a60dba5b9c3d705ae0c725b8c35d06f52dbe149828096db01dc5b5c117026d2da6125829504d12d9e30685fb09212d962d78add160d2d8e0f2828c96c3106424b4b5f860a0f1a5aec11707912d6e2ec837096b313ac2854b57845a0ab25aac6130a152d4e30a83710992142a5a8c0e906f504ae1ea812a969f0d741e34b4d962a)) (q (ReplayFast.packedGroup 6 0x2eca387cc8d00461be60898c6c8d331a641d183b511f91a6637c839f0e1d00160028698991b094c12a80228b3f323c649835d17621cb408b83ed07de0de41bd83dd079a0e3c06d80e701d20bec5cf830d004231b4124854519360a3c63c8c9d04ba167c2d085e711960f4c2928c8d07ed327612e859d0b4216642e985bd0572056c0b5813500c21c141e9831b0a4a323628d8c8c908f142c27884ef108d326e56f828b0112268c0bd813499330e6c1d98710992f04cc09b80af02f52d0e30e8b42992b02cc1a84c93991e324c2a089849927323c1ae8bb10e5a045c1bc837b07da0f341c780db01ce03a45cf830d004231b41248bd3174713bc278886c973f045c18085330a722e8c5cf8ade99230efc1bc4c8f86ba2ec43968117079a0cfc64383f098f331e425184a5101132361a4890e9917266c25288329017322c25184a51015322e41784ab1261145e23c8516990b0d5426b8c848d1f1a3c2964c898336096a643c09902b22b7a311c3df0736188a642cc1f06f5320e02f833d18662efc04f4bbd8c0e183456e859104be080c0308bbc9903036c63fc15b026531f60cd8c4298f717442de82ba98f324bc255882c98ef2634254882c95af2b5c26284d117a531d6586864d9572184c26a864c8d2b132c34a446181b60e3c230850c932320c425489908af315e42be8add0a4a134412e48ff87360ebc47f4c73852a14ba638c1a1033e1e222cdc0df02c2166a3c7c1a1033e1e3a637c073065131b61468289045a07ba635c26d110931a61a483f698cf138c1434c6580921e0a56bcb3b0c0e132c56b4c4f83361f12219cc4f08651fde25087f698c7036c1bd4c5f871e0df45e5476d98be0f4c1ea876c86fb036c1be4c6187b61cea62fc92107b61dca5f4c35d173b00d41bd448d895e12342fb8b9c8aa7154c2844ab789422adc5f44c47846e311a62ec48d0bee13ca62dc4a90ba117c65f4836f86de17c262cc4df0386118a62bc2d716e913ce25784f30a552d56125856116a9315607089288fef12943fb4c53976e0dd2628c19f0f211d4e1e8875289f7092c27d855095eb0a3c57a4c4f979e0982626c117079213842728acf087517762ee89e69897068432fc65f154d0db628586130bd61664219836d04c12efe0368bbe98932edc3574c4782b60aea03fc03300fd31160d08c438496096a5fac2cd17e90e0e1c1852492bf0e541d3895e96ef1284621448d882a12bc24649d193a227544d18117177d24965bb8524900f249425484a7100d249641284ab1249310e25284a31009274600e801f13a131061d38c3f81c624a261ec03300f5302614a862092532ee4604459b852a166a2fac4a3094224a2248c5f5092130ee0cb825a98730d9408d83c8986f0cd418643738b3e16842ed8525099e0dca61ac3df171930ce163833d061930c62578b9c8cbf092c32f4c2f8a02118a616cb0704ba092c41d4c2b82ce058438a490588c2142a377c6ef0ec11bee37d8905076a1c5237dc3af07661bea614c09b055d1b3e0b386ce86a70fe41a98506966f13ac59b4c27871e0de25cdc295173527a64f4843c940f13bc5034c25844607c2611c1070505308600f801301dd307e06d825c983b0d5c2f64c1b81c2097260cc237057524ee1cd893a966b128459a4347868e19fa60bc4f7052a14b260ac0db020e04da609c10f02692ba6574862c982314745d34c0f8a06118a5b3cb670c6d30361d3839512c10eae1ca83ab1201302e575852c9813142c507c6130b32175c5074c0789ae0dc22cdc59b17952ac628c8ab08adb1744303861315ba15b4284412f82ce04ba50aca1506e1301623c8446980714544eb4c018b2e096a4a9c4af12f51bde257895287530ea437b446188c2184a5ffc0e302ce2f2c5c382ba97df104c024c47300912f5600981b0977708fc1094bb585062ba45824493882a12bc2494b9f812a008a049c093154d17762ee85a117952e6e5a68aa6970706a421d4b678c2a2c3257bc77f01c6256256bcadd04b92ac62e886131619286e14986049433088c1224a178c26141a377c1630ddd28565da82609427059c47843a5874a0e9c1c889028def0e941c886f6942306140d84a0d8a3612845064a0f86e2135c12e4a0d88262d9a505c51909d62cea504c4ef1675281e1cd8b3a94070ecc5f7468386722e7a052c4a10d0501a6013806880cf0294033463d844e2e6a0c6c18d038d0896112863c886712842194a01852a1802312c1590c49279e1e88b829347268c03e89d58022004c4e8c1ef013a0c324e7c1170795273608b89cb8792139414649c980a6015414149a38112022c0f7802106191d1e1a2822f013d1cf60d082028e5b045c32946af81c22eea355c22503911aa600e800f03611a960c181c68d2f106421c468385ae10ca33ac675131a129c497467589461284493465386ba0f22078c15301e1188e27586230a5519460c58ad68c8b02d4026463d88a6072230fc4250606125a2e5c5cb0336067c3a345cb8e5a068439e415582aa0aba2c1c1e50419051e1cb839d0746252204bc4a7085d02162958ab10a15011609e80a7010100fe0a3838701ed002e270837a800b025c042800506a2011401f800b01f327dc4fa82eb13f1002e0058045007e00de01b8a01141a0bdc5094037806e28241758a18801703e430f800581f2011401f800513ee) (ReplayFast.packedGroup 6 0x31e41aa838909962e8c20984a10a3601240ca87968bd301243dc83ad0db114ee27a80f314022c2c1c541ef83de10c2265c5d9102a14ec26584eb0a32029437c811718f20a24636828d06aa004400b85e907360e9c4078861127a068420986268bd3029463c828f06aa17a43ca88190a5e2cdc31b4795874a31dc27585190826065463245e98ca2075c14f829d051e029463c84e109ba0d5427585190bd20f444aa83a518ee104c0ca80490f2906d63098611036a2abc59a8af905f62f62407c39b074e203a40bcaa5190224122f4c1a10952045c2758519194e181c2e8855909aa17a431a83dd07be10c429683cb08ce12b4641846312d5205640a85270a5520562ec84ca8ff3068430385ed95ba318c130453b822e14ec1c445d9822e14ee144835d0e5a31e429d8ba089fb11cc3ee44cb871202941d2895b07a20e9c265883113220daa265c389014a256c1d383d1022e0a340eb851b0942181c50685d905f60f344e7835507ba25221c4c531074a264c29889850a6220cc27e80a5071209241e885310bee267c5c0438989fa14c405283d10bee267c08b8289051a0a3c0eb85ed099622340d083888997045c14681d705120a3c1e885f70ba2329c506863509960bec64e8aec8bdb17b444947f7814a1fb62728c788bef12a4250882e89fb14c44ac4389822e13dc1258bbd0ab2075c1ee89ca814b02941c48433874a25d21c4c389014a0e944a683d10866209428d84fd102d10ce1c483a5014a25341d383d1086513f663b8b468867263428d84a504da28244374389814a0e941b6c53113250dae0d087ba83df17bc1c440a58a8a02920cac4f116a902960528947032a0db428d84a106d607ba1b6c81f12c221e40d083950cbd0dae2908ba308260da40d088150fd20e541ab8b5486d30db41b4836b086507be3038b4715ba2054622886c832b14c44c240a5874a31dc27e8845014a0e9c1e8811711f224a45a1819501b617142728133026e0f340ad8073060207bc15c417b820e328a052c531133614c442283d10a36104c3038add0bd202940d0881b0bee1fb2052c531108a0294621817b10b913f61d284fd09521fdc3fc44fd908a233c27e48478c26211a467c3a707a2233a27ec84507a214c446b88ef06ae146c25084130c0e13f442948458a622564422817b822e06542728b5d07de09540bd80bd1271065608b8b8d00321be4567828d051231b432882a50022064c5df8194976f045c1ae8bb7079a2d445ed4c518a8a31e2313c24b0c4d1be600e86f882f705ec49c495392a6261a60dc24b183530760d08c508bdb06841258bbc89fb092c27e85ec8bef092c27e8c1c8a631524650448f891e17dc2984c7798ee12942508826994f06845de4aeb94022bac621448f8826123a652c19f17852e865d08c6c99431504295c52b18f1274608b89d1079531e608b8b5d079a1c3464d4c4d87a22532624c3d1102107be14781ee97b70c04646452b86ba14aa5e7c19f0f192f0e6218bcf178502d605a8138976f2e3400c8c6d051a0a240088017003a08b40c882a5013e0d745df4b8d87da0bf41e54b8183422f6a3e7c19b0f9d201e5bb880696eb0b2c17445f185ae17c25a9c0e1176d24e60998135006203ba1fac3f50635035606a80fc869f026c1a743a5874a152449c452b822e14aa57dc349119124e61d28541127125261b88c81171924e608b8c4d0e1a202c27288f799360f32405c28d17020a222cfc0e1189114ae272836518da004447b44f381160fc21d2c3a50b3e202c2a28c4d07ba25244c2899f18f2045c49c895907a2174431a899b1342223c30084f309ee0a3c4cb852b05160a24256865109ca137c2318c3307992aae2e886350a5525264058c4d07ba0e944a4811718f2167c55583d1074e2bec28d8b8d02b62d4c0994afb874e0f442a28c7914162672555c91b07a62aa46504949874a31e457d894912fe21ec28d8aab04d9252657d83a5193d202e2cf83a51292202c652895907a2266c499896f0a360e441ab8b7505a2244a56fc2af15bd267e28c851b133d32964a4898493ab0cfc1864949874a167c63c8949108a0f441d388f913a9328e06d813293ab0e9c1e88c79119d21165548c79190e21124a4c3a518f2167c5d18afb12460f5c5548b3b11f2146c46e48cf91da2524428484591f2233c4a4884491f3045c56b8b4301b6171447c81330022056c63682b909ca0a3c1e689d5051532864aa894910d1327e1eb8922993b0f744e74c8787a6246a63fc10718fd31561258ae697e30eb462a4b4789de2d1a5cfc24b04d12bee2cf89469293146c13645e58bca142a47cc133026e02bc03e47bb9686168412d84d109962cea3d5c7bb08d611b43d547bb91f211dc3dd4941849613c4133493989c6107463641ef85120a2c00a825303dd23de0778c968e1f08e415b43a5822e31341d2853905120a2c27284e304aa01741e68b9f00e62fc409b43a5822e313438683a507e11c360468c86874b0ce417e8320802b016c00a8c9283cf32341434195802e06540f3809e828f1c3c1d28c990e1a051c4a0470f91ee2aac64e41ef83de1c3a47bc93912920e7c47b445d85c6117200cc05b003231b205ec0bd15f53276484839312c9326e19f83f083df02540f74c97992e0a240a5813299270a24145805d1919323e02d805d051523f6041808d02f6))) (q (q (ReplayFast.packedGroup 6 0x1b363ba86cd02d61d8a23cc41708f210e20c5c18b0456070a0a4c0b7162d03be0a48132805b00b4077493b81fe03f40438ac0845308a45928abe87ef0ccc19683f681ef00e401d826a801315ac004835901ed199618283cc846708cc0e4464d81c219922f4c64d098e17a2326c64d0a11213e5d28aec872b0c2c1e3431f863e2dea068c395109e2d62020c04119260344011461789ee185a49cc44908862a3a498c7d909461ed2488c4f715c21802467c4a7126107a60f481dd0149113620c849883f711340fd826a8913233c2de426394e2098c53f438581b62dc20fdc3850aa1069610d848903f610b40d248ff883e2d1247dc4f515c214ba47cc11711df139414448d789be137408b8b3916b9233e2d6888c9127038c5e5488d849a09fa440c24f04cd21c62d6827c90db1474126855090c3279422489f690bb093c1488266909f184c422c5d715a1002e005843a906b2d140f28c668c7301dc1934069814601a207ac03901e9050e09d8142800300e4000423f87ee18e4576423d847e08f404f46af8d5e09345a9483181c62c1a417c1dd051520b65a68508904b093440fc0df17a5206e0b383d507f1206660688fb075e251240bc99b094624ca318c63117cd0abe0358bba802b023404782af0029106e20d8436855b056415645ff991a17fa40ac3d3140d203e5ab814b02a204d22ffc5ff00451a5634a88f4900f008c0898c9290070a542a9434d87be0d32400c14b10151fe61498c0b16091fde0ec82008fdb275c57889c28df3093437c47cf8c3a141a3cbc1f5056d0d7e1af837a8f2b29dc5168a5c8e4b0564144470d852209fa380c29505261f8237cc29304fd1b8e59783ca8997045426546e187e20f2a35fc223045212621a7c087069d03de06080f68d7b0d74648469989ee2da234ac8c70522224a33dc293057119be18083208a5329fc54c852915390c361b28115061a27541e6430d878e0f241868115158d185e621861716d1192608883c88bff039c0898c968b0316042ff45f78bee2782323cc990d3118ce0cd8b048bef17dc4f5408589d602122ffc89f0532214a140c29315da17fc1404627909e12bc42645f7839a27922f8c3dd0865176603b8324856b29fc53e82b514ad160614a82931081033e2d38636819b033406784e6803313ac00c41d183a227aa2bfcbc51619156e0de8ad28a631f2c0de897c8a5701ac09a44cb86ca0f220e8c1d113c90eae20c81e509320eac08b89cb0c4a0a2a247c159055d10ce5b389c4875710640f28499093a017c2a583aa881b0a7431943ab86d6045c4e5828b0a8a191c2bf43a5821e0a2a1b5c06b047e083a00bc0170a9602920d9c0490f7d05be0b78801076a1b8a0b7c39f07461b82085c3ab127e0e8c3854017802e06cc1c7836b071e02940858401074a13945ae410b814a045c0b7880b09ca2d74202810a82df0294386816f0819005e052854b002d100e27584f111210e260d08c7486db11c44014193822e0f3200bc0170366064c1b5c36b022e1cb414f880a86d713941bc4369822e0a220dac089010e0aba0c9c017014a0ff4396402588e211cc3d64017814a152c0c980170806139405283890a0a00920c9cc77002e045c0d98289051a064c14781d700c20db41b5836916b2184c0da858f0e7a20b21b4c835133a25c40d084ef06d10dae505836b10690db6468895b10220684275881680cf0a5415b4017802e0db40338403814a152c2a184e5022e2d741e683eb07ce101402f830d026a2b7c009808900f9019e052854b00cd042e12a8095822e24e2033c4e50866009612a84e5014a047c13d811716ba0f341f5805f060203ec56f8095191a09cc49c802500e60ffc2018a39152e290c5258a8b00ce156c0854433814a0e261f48b5c83271be46368137002203ba00bc1b3002e201c1b68959133e064c4b6893106ae0f5c1c44193822e0a3432881d718da064c0108289051e256405289d107ba0f9c18683cd06aa13744d0848f095a12bc4cb893308b60f5c23285f0802f06cc00b429f821e1c3200cc4f509ee21d200bc3a5022e0a2414e829f0032029408b8c6d15b6005c04f82fd07ce273a1d2c6f9014a045c405816f12710e264ab8c5712610db62a380a48367150c052c1b3086606cc29883a5014a263c1b6839b12cd0db61d28531036602944c7882511021f3c32f40a5871202942728c50814b17640d983a5189a0e940d9836d0996029428d811705120a3c63b8c6b0b0209b41ef886e87130e2429544cb92be24ea1c4c0a506da146c0d983a506ba17645d8824909be0dec06d825d0b4218741c48ae707a6132c5db870115762162265c649157619ea1c4c0a5176206cc1d284a516ee19bc5db436d874a0db40d9c4cb09ca1a5461383890d2a06cc265824909ca2e8c1bd80db17a506ce2988627036623fc39283b1122106ce34a8627099606cc12484e506f6036c5e984ef09e221c20d9c1b30fda132a0d9c6270a6220bc0d086bd0bee1afc34a84cb04a6137c27283a5176e15141bd893101d20f4c13981b3135a1fe234ac7f70995189e265824909ca045c3fb8c7916ba0f3417d837b01b609742ce85fb166a075c29c828a8713132c27283890a6232422f4c6950861132e2ec84cb0bd2207c0d084a9071202944c184eb18ea11cc3e345e98c4e104c250838909962e8c2f44627814a) (ReplayFast.packedGroup 6 0x23fa37fc6ff1205243e28d890e9143147445045558aaa0fea50cc005139a2d740f08ba2817702ec50c4a7186ae2d6a224c1970cbd0a5e5468a7108922a720ddc24f03760a5c1334bbb8496167a3cbc2910f2e2a8a5b3c24b16cd290e03b821289a7129c269426384c6290a5dbc41f096e303a5d8c6a309c22d7a295c1710a5528a60f5828c8c1307945b1828b09c6056429b8b44883b10740c184388aaf0a44304855716b1001e0038945804a242c0fac4770fa1001e48989450fb5000e0fa8a288003001c0018000944b014402b8a24974f08e44194ba589ce2e8e1b2836300452e5e44788f10522230a5c6c02f03612e06579809d017d2a7e426834116891c4601981b0876b0f4c630439f876a0e7c38848c78a321474463476b92ea25a41ef8994843723243b58167120d06060c0821b03b5254e21381e309311d7e0f2820e87070f6407183828e9f254c4bf474780ba1d1a3a6c74d0e9e1d7a49ccbc50a0d242654f893914e51d6652580e30da111fe23f8758817f02fc1a846ff8c8e24241ce86fe86e70dcc12e4adf95be2682481c6470e26240c1d88964901312a4253880896f70c1459842cb8596118a5bbc10709111a5e240869696d3120456146bf8d7e2bca5b3c4f106b52d9625b8b3096b313b4236850892372554251891a96af298c53e81cd14e1122624482b896ab1d9c06f86f496a7229c25388ba8ed312ec598474d8e9e1d323acc94915351d3e3ac876905321d3a0b2c333043205040b28592969b0f545d548e791ce1ca25a4c29104fd1d6614982910eb12d061ec80e3174d2ce64ad83d1130d2cde015876306512b865708b5891bb22b4071875c8eef040452046cf8d9e23743bb81610e312c5e38d86f502ce1b42509c98514261dfa58ac19714351fde090867a8feb1dec4a68c3f13251fc63f887f48e7b12943fb457f88e615fa10fc01d043d005e214801688b70f645a441278a7a049a18fc41f08b5006e19a831e801b006c006430d8a32302210fc00f061907062508bc2802b12a439e400d801a0052051c3d9188101960518064818b087c06281c08ecb08c40e446cf8d9e058c0b587648d9f1b3c3794ad798c62b5a269c3d305ae0e9c269423f87be08fa585c5a704cd2c0e2d4859504fd285e1ef8a1695e3093c572468d89ea0a4c58d868d15d92b8658a867a95bf265c257899a956b0c04193463186760d42211c141027e18c2102c06307b62ad410241f1883e108c0f84ad1893a125c11784c2958f13c458945ef833e10c630685250bde168421844d5895206842f58599086313542184a1d881e131c50e8498958317242708664957f0ecc5ac445387a631a2078c35d060a03c41bd423388a608ca0fbc06103ee1e52165c2cb05c52aee09a80310265133601a8033026d10be30384cd085d2ae61f58648954b0e9c5a041af803a003c0d74a8b83ca084253fc5eb0b322fac2184a77899a2ae252ec01f002603aa525c0e101be1dba4f1c05f067e2e5a473c0df0efd207e125881e86eb0f6407189e306e922fe0ff8b2b04b506260c48c7c8ae709a41c08600821b15cc086489983b209f2387c2950e1d225e5ae889703251936125864d0c262ab244bc725193522260ac83f0909b079424e45c9860a12722c6c0b300f10cae053832a8ac70bfc59842c58b920b12195c2190ac50b1619582eb05890cc620c843a85c302740e242df86621124170400180020b7a0c8c19103e10b26164837a843b08742c641bf839a07d40df484b96ca2232424c06b027120f63878b8719110eb625484a7101904961d683b31285048e09281228fff213445f829111111fd644288e7052222f23f8c7f110960a6444c47f1852a0a4c41d4701909a0a54149883c8d2b1a543f187f105321ffa34ac7010fde0a443fa45818b021a5207ac8490532225a040c0c101e9001e0408001000e0b7a0e7c9fd13ca073c4f04a47851a054414346d983a227f236ac6d90da920e6149829510711e961e883d50e6d1b6636c816b02c61cca36cc7a502c21cea36ac6d90daa059c3644a398dc2027a516c4ab0405289e5538ae315451b86048808d00be016c3704a2180b201741074a1785321562504c091011a0fc222cc503083e1162503cb7916060c924c1c417130527462508ca4844f081c113828d02a2027a4e5c52311d711cc47549c58046046c64949c383ca095408d828c8c5f017402f862e80f707942c18211016201ea2dbc41d034e10ea204cb7f0cfe18e419a80770e5a045c09a814d081215142db4235846a12622aec4f10aba310a4d6cc71189e207226ac4d504b525f6254897c933f02ec109499189e220b24c7c47312d115fe0cf857e931b107c25b84989307062c23140f1879a03c41e3497d834217a2269c4d3142d25860f0828c88b312dc22c48eb833e17a244dc305139d220614c84f108da18242ab8b0c8e4b054c392445b8a0612dc22d4609837a22021c4c4eb09520e2213ec299049e09f2093c3450c110496093812512c1049e0938960909b23ac44d8299109925b609f80a90ad1259e19b82e68b772a8c14885ba92c3289c0908a20824b0494523494992be25243ed495f92be1f4423387d692bf11b4239898a9293264c2348996928b11d44c9493d819a03aa0f6c19103d903660a8828501b109fe127827e823b054c08e477582ae03fa3b1c0b90099)) (q (ReplayFast.packedGroup 6 0x1c14251826c820319340ec89e30a8607d427885070c22168c309859918360402326c9e30c99246e5c280bb948602ec1db41d993c607d427885070c3a171430985990a36193460d81d9121e246c4df8b3a86cf0d9c5e549e3832a07d427885070c26166436bcbcb18860d9e06d8197001506560ca836703ea1c8427885070c2616645e6877a832b06540fa836709e2141c30985990bd61b5c502419583ea06524dec21f01290d9e1b3872103ea0d9c282827712d203cc24180ef14890d9e1b384a111d50d9e0fa819506ce1efa4ddc211184a084a05ac04d0056012c05a4737857608dc0e6820d0316294a36bc19f06ce1b5c5e68736931f0efc52b48cd907e221c44882931861117e374883f10d2038422f47818dd2233443447598eb2292c385472396aa2f2a0ecc0a50a3613c40fa89e303b225e425287230f021fca080c95b02021c2a1b3c4a1154e184428d84f104960d9c59d48d987a62b1a077c0ff029e2c3c077464d8c9a23423c0c29114051de63b3816b0ef11bbe2a187808d971b2c61586ef11b1155e5eb8a18812f0e9c04b44ed89da155a40fc4c5103d087e00f821e8ae7014c51240c789ea15ca004c0c70011213e28c884e92f30f44552422780b2089a40fc51f14ed201e278881e83ef08dc0fb4773991e201a020cc8f00811d8628e8bc683cf323c0f346cb8ec21b2c0b58772832b143430985990a36104c0ca42cb89ba0b2a2a8c14715350d9e2098ab706ce15424a8c87b07a221a20ecc8d110d2255440881d9115924864a883d112f1219643283d110ed1fa63a183d50fd1245e14c8af089f70a9415184fa8cf319e45b5815b00e20fe41ee8a18921b197c374464d8c9a2352466c9bb10b522a64c787c290f3220c4a687210c9a25a2437c87b074e21a2233c88308ce221a433c88308e61e62431c87307461ba2411c39b0f851dbe411876f07aa251a411c3d107b21de2277c4ef09e221ba406c24b107d14de0a88536823304643ff83cb09ca1c923ffc11907991c0638087fe8faf0e9c4554707922e26f44904125824a1c1a3d2c80d07a6208a3a9c8cd052222a23a8c87907a2219a39ac75310c60f543a843b5876a1ec41ea87348e7724341ec87d688d71cec3d287b886e7092c07182d706e507d60fa846a8e2b1c54106490b87b2038c62940af815e083a22cc5051215111e22c86fc83eb07d42328505088e242a0fac465088e07d2136c3d304d907d623881f4946b02cc107487190e218d2519c4eb0a59278e052897f11be21ec41081d911691cee1ec83d10e751d4e1ec875283b30764513410197961a640808b9a938b2b8c44c49c1806600d409c47238e46129437349bf937e321c4a349bf87a2327a486c7af07b61cda3ebc3d70e691eb63e483d10f7d11ae23587ad08da2432235c47708d61f5a38bc6cd02c2059c38b4715987a083a21ec46508791c1e38a83a70e0d26f61eb894289e7021c2794711841a1c4410749bb87ae2fc24dcc159013d08162558204935f2c145c38b1a922f0f4c1e889169217001c42a8747135e184c2cc890b0496096c0cf87ac936f09d454d460f8c1e2a8a4dac30b092d244603b81348b4b03cc12782990b4a2b9213fc299155e165413f860091f703cc47d45a58b4a26d4488427f87ba09fa4dac3dd0b5a09fe13f81070ca526ce08389b187ba194a4d7c509161a13c442b44bb897212ec04f433d89722fe419e8b3087f70fec598461f87aa2c4a22cc3a312010c6625b861f05c6116211ec10f04790c5608b828a86270c5418c8313062228ca18cca87063228d218aca3715260c5454447478a8a1d1a487cc431796065c06d890e832b32140ca47478a821d1a4d3c30516c9243e5c28c4714851d1e2a182730dfe0efc241800715350b2e27084e5059517be4e585ee800b00143a348f9800a2e92450c00513c5089e0028226900f00144e2475b800a28e20f3c00503cd08f6002823c8c7f001440345ff800a17fa206c005081918f60028c8c8c5700146494565800a15922fec005173114860028b8a89f7001458844d3800a18f2264c005169512d6002875a813f001404f4023800a008a1b0c00506c1127e10d8b4487f72b1423143e982c2037c31f436f856e075c11b8be0812f0f5c16b84d3098e13241b78096868f0d1c1fd43cf833e104412584fb18010ede03b8210872b107c25b849e870f148428f8ad687030794633884c858b23e40c940018a32000448a4285858a0a1433242c5860a172424d841f0c5503665af889b09c20362123c34507e100062a0800081b30c142e480d9079500064878001048e140c25b8b61089a2b144c1424796d200062a18247028e091c2a183b70a3614641c0843f083e12dc35189c1069626e44de832d000226dc1108b31096a2b142fe82c513750e064a4847b137d0dfe0028ba3072a008a197c21b09cd091e2a085430d79086e0028b2c800315141388b5d051e148428f837f071e244c5a185c50b420adc15c815b0702086c0008543076d00064da8141014e2284152854509a230e43298b4f01f6091c56289a7135e26c41c38215065e2c24000421b96ba0a3c290851f1686171415c854507d2086a1c3c9b5169e0e1c56289b0870322842688c1f0cf10dfe4d9837f07d21bfa1bfc9b311420a944da890107020dfc4d389b1029e2fcc56283ce96bb15144644903896e) (q (ReplayFast.packedGroup 6 0x22942bf87b088a70f5c22943b590fe152c27e85ef076a1dde25384310eed17be3b68ab10dfe16141d984eb16a620943bd44fd8a962c343098599071221fc27e85ef076b2ac447583b48bdf1ddc082878089fb13ac28c887f0eda13f4589887f0cea01ee03d8b7089fb1db4275851916261bfc3bd80a3129912a6275873f17de1df2229c4a70ba110c62bf88a687e3228c2bf87ae85630ac409a43418e4a0fc204bc97f125e025c4aa423d83ca0e041458835068208f213fcb5304fe220a1c4c87f128a0e221d6c4fd13290db61b688268713152c43f8453075a1e2c3c883890a321e243c388d90f050eb643f854b08a612a41d6819f12fa207c3d28430895321fc2a58453161a184c2cc84a90a3217ba229c4530f661e42229c7d5161a184c2cc87c508a620123e2cb0d0c26166427585190f8a12ac08689ad188621da3e2c81d07a61f123eac88510c620aa3e2c44515611e463c8897d0fa91ece3e287b307a6210a229cc7d10b10ebe1d784528953041425448cd8336297a436c35710d923061ae8505192122e61e98ab0916722cc4988b1291671f241e987b4912b14141fd489381c62ee4507850690232044449874890ff14144f4444781be1ba2217cbcb04ba301c434439f873e111a1fdc42f07f612020a9c153013d218e0cd855c90130c143518ad106760c823f2c7490fd62f3437344a9894e12a43f2478b90121e2a421c4eb0a322c3458986130f16316c25387868f171e2c25587b2806f00dc3a343c595e60f142ec48219892208225bc4b70fb520e6041808f048a28821a3c3470e8d12de5d388f087f7106428184b707f512f625f84bd013d1dde3bb87d0906f13c41278bac8fef1fac255885a8fe70c1433283cb09c214d435147c189c2125a3c0c4a710b51bae1d9839b0dd51dde25387b4888309dc220441d838e10bc20e471f8e3e20ca3b4c8830e4203cc4b4474f933612844c947378efe0f544c24441877e1102386c8b511be1c3443d472b91120ad2393c49d092e12fc5ca47238a3a146c460471f895624ca324c3ef0c9101ee03d803115151bfe4ba84a71245102620486fc875b0eb437f471d86ce017410d89b500451c661a28ad08e2722ec25487f28e172d243828aa28e130f4445943f7916a0f4445643e187ba2d3a042c3f707c2021236bc4a70a4903d636b883901e91c160eb8107158117d62fa88ce8dff24ac255882a8887110c41946f7883e1da45ca849c8de71bcc14c829511291bce41b829310851bc608b86ed86c60c2c1e646e5813a30a236dc6db07a21d3a36dc95b0dee2552325c64b13251b5e45c88e3052221fa368c0890116130a367c4f70a5a2c2c31b46798a322aaa325c4a71265161638284a70e4115be38b86f08aa30c0c24e450d91ee0f2222fc2c30269111640488270956249a221c4a913250f06241800707821542204c4090e35110610f8a9a885f062c119844c843f087c37f440986921c1210fc647043d0ec61d88443088a2a421d8ca6b088229d21b3c4990936017c10d434785c60312136c9f913fa0bdc4fa421f843e0ec41cc8712843f1c741d0896483df0d2449941db980627720ecc4c9157506ee52183b7044606420dcc6f90fee2c1a0cac4a71561050e20185088243142430986150bd610ba08fc0db032e246a086c3d31625042e4098c7d0f8104061488b4902422642061c0c310c6030c08584f103ea1424309859918bd030e080888b020207d427885070c2616640ca86db018631f437240c38202065437986db03ea13c428386110b46184c2cc826d052a1c9c2a181f509e2141c30985990a0a09dc08081950de61b6c0618c43032e18742e286cf02ee1cda061c1f303ea13c428386110b46184c2d6811f03b21bb412782911692217451381bb04d2050c0dc81db018604320ecc1f509e2141c309859903b21c2432581f509e2141c30e85c50c36179c30885a30c2616644878bcb04da1c0c06d829507ae1c9c2a186790e3107666218bcb020a065c06d800b0e3d06560fa84f10a0e184c2cc8101183625540fa84f10a0e184c2cc86d703ea13c428386130b32040460d819503ab0e145e5419592961ef4082c19f1885040608086e9020a040442881f50f321fac28686190b0a08e40cd81d4820b07d40ec81950202143430d856f0eaa058406f8104832b04040fa81950a1a186c2b7845f10d21e0408b80e100ee04d40ad8104832b076408081ef032a150c0fa81d90a1a184455786130b32040410f885b081220fc4668b05032e274a10fc30f03b204042a181f50a1a184c2cc850504ee22441ae821f157203ec1a3883f05522c1c57082930eed0d1e1ae872d07fa0de20f7c1f50a1a186c2f381ef0a46128c43d885b02d60d1a0f7c1f50a1a184c2cc851b0ba207bc42d8409107e0e1458341ef87a621ea0cac1f502021e640ca888283b304044284195882612840cf81ee82030764080819503ea13c428386130b321b441b388930e150d9e1b3890c8ddf1ac4095865c83b304040fa872b09e2141c30985990e46076430885a3179a09b414a86ee8e57141413b84f10a0e184c2cc872302ee263c326c1610ef107665e6873e820304040fa84f10a0e184c2cc86dd03b231f437341d98dea1b7427885070c3a171430885a30c2616640ec85430e560a54136c4f11886154c0e6894083b31c6c37a851b121e) (ReplayFast.packedGroup 6 0x1032042cb0702f6223203ac29b0c7d01be0598be480cf26340c5831e8013009409081d50186002403a80670aba065c03784f10a1209fc309407580ce13c4284861b0bce184c2d6855d16ce01d400481d50a86021404b810111ba22d4458835d0c3e0e6c1c34097913a2d3446f40858242030c2a185ad033e092c278851f085a15841aa8b5f0cca0f74083870d0f4e0404375881a80eb019c27881d501861214284897d0aba184c0cf81990b5a13c43b3875d15460a444c885870aa5019e00480850eaa019c04b406f83ca2a2c03a806f0366016431e81e7148e13ec25e82ff0935025e4be81d5018604842a1809701b21fa204bc97d047e036c0718b7101b21f9a033c1d50242030c291806710a102165f687550092111c1ad40678eaa150c182887b17da21cc0518167073621a41f0835280130754061812100120214033855d032e025c14240678012021427881d50a1218442d1824b01ee25f430e85c5155e184c2cc80c3024215740828197012e03c43fd86711402019c60b816517b9025e0f28583151606cc02c80750c7a079c372809681e325f43a4408591220754004897d0eaa21440618b0d0c2618742cc85c50fd6111c12e82610492065c042400983aa030c07881f3025213c4125855d16ce14240cf86130c2218742d68aaf0b4617140a180090202231427880f700ce305c5ee8a0115a6029c10b833302ba1a2c2c9400989e2142430986110b462d9c2ae81990346227447985ad139214742cc8bcd049613c42428299047a09f4301894104d2103c0c081090ac200242c4414383aa13c4284861d0b8a184c2d6855d033e030c242874d0ece0ae415b80a70c1e1d72094c14302521d5441f8317112104a60ea885081e30754061812104e61424309861d0b3216b42e2897d0d2a0abc3fd82b916ce25f4214870b0e261d1409480f104d50abe3f787430fc606e43f0429b83d6079a139c4eb09e209ca0eac02503aa1514448855d033e1f72142c273183a1572139c97d0fdd07565868613050a12842cc8273055e152c0ea829b10f50abe58682850c26128428c854b0ede1742139c285094209cc254429b87aa2ac2142c273161a184c2cc888b020a1f6206cc305109a0e0427080d884e704845868611155e184c2d6859909d60c14139828506ba2d3c33283dd020e2bb4219828f095a20d424d81d7050620fc08287a0850b09cc2a58b0d0c261664142829b020a11aa14dc28502420c1458686130bae166414d84e1109a08f455488dd085d0a6e5868611155e184c2d684eb0cca2d7c08383dd0c062bb4219828f095a20d445a875d014622b2142c7350eaa21a4437889284e7152c090829b083e09cc1ae828485370484182854b161a184455784eb0a4e20242708425084e2d7c1ee8aed051e0a14078832706f600c43b94285850a1dbc58686130b32146462d8810850b2c3430985190e6a316c3f542738d462d7c25685f0847b2c3430985ad179209f425681d709310486214823d08e604843da423d8002065c2ae8001032e1e042f441218002065c25381210bd10126126880c800321fc000892706e621fc024800109de08f43b682850a0a0a6c13981770d9626a214dc607168e205459d8add1286317c43b423d90fe0a6c11e8543075908f643f800104790a6e14d83db10fe000415782850a32282c2d4896906fe092c14a835886ff21fc000888286e7000443f896886b32abc2d180c6850b21fc000829b110625a41428584862f184c30e82df8b3216b42e281b8855f012443f800111c90a6e000887f0ef5021659f8af50b0500060008473010a1e0447540018f6a21fc000812188e21162000c4a70092030c43f829b0bd2000439d83db0e5e172c03d873105221b2439c80f3106d00062538ab102420b4c1578001158d0abe43f82ae85370124061879300921ccc1ed84a712fa2b1c14d87850a3a1e8c03d879a855f1d1c42b41218242131c2628bae85370f6c2538372850b0e8c403423d89de1c8411e89690b420e8c3e7427f8b3213543f2426b956208fc40980e30e9508fe2b684c509a20d6a11ec7210ef62f344414227885217d20d9c4250aa1065627a8a16801300e4004416985661c5a086cbd706fd036614280d881a313d411f40978162089a042c19f0ab901262a281f5010a012404b88eb0fb9025e2538934810b012443f89948093012443f80850eee025c45c84310f69025e02480850a9622d42bf87c8810b21fc493809707a602140248b0d0c2221fc13f8ab0812f152c43f8974810b01242a584eb0a3221fc0428777012e0fc44bc84fc812f21fc3bb84eb0a32043428c8b0d0c26114c0ca89cb0f7102162a5887f0e0e25d449384eb129a0e9c558876b12d2179418b80d08093152c1da838910fe08f433a8097010a13ac28c8169082601244594169961a184c3ec819f070a29fa042c2b3124e09ec586861b0bce18442ef85a309d625d435a86b30e421dac1e983b3008610cc1d7808507f21794110842302d225b42b385cd0ae20a6c12589690ed22b64135838d06b20b7a04bc87f07120ed411e86750a962c3430985eb055e17bc586861309d614642298097082606ca157c23d10fe2c3430d85e7024a1c1c4ba876b07f2056c4de423d8b062a2c157805900e208f42068a9f09c6086c0898b628bdf1ed40cf8a0514fe1c0c070891889fb))))) (q (q (q (ReplayFast.packedGroup 6 0x296a064c0b913c902ee05d810b019102ee3b780bb03e6042c05283f6821702ec0f989bf0ede0ca4085817507ed042e4df80bb03e61dbc194895102160fdc13483730e1616bc56e8c4482eb1eb420c89bf021602ec291819b0c6616742c885c903ae080411c826881931eb4064810b01760dfc134410b937e1514115876f017607cc194821b0a0a079c182841f093a1bdc0eb8403044610f40a385070c2616642d689510ede02ec0f9832918fa05d413e87cd07a2042a111c22b03ce2dec256821b0242151443282231241079e10d81f5017609ac3a888190cbe066c0f3426b8a8a1dbc05d81f30652086c1fb8b3912a22714586422b84d61eb2111c76f017607cc19482c10532086c51982230c6a08ac2d6889884d709ac10d89cb06e509ae3b780bb03e60ca41fb85451672086c05d826b12f611b458686130b3218ca135c54516720a1410d83d10f56188c49f422b92e60f444a5421b8a9209b20f3c7c707a21ef20bac79f07a21e72064c95507a225fa05dc0bb0a8a02ec3b789bf104205d40f380c91242048410d40c98dc2079c05d80c9024209b20b8c8a1096a1762064c0bb0ede26fc410817503ce0f8443281f509d6049428386130c2216b4557826b0582045c48889bf0ede20845b68117017605c4064822b07ba1804147828b058a077445042c18e1222aa115c0bb0ede05b40b889bf1042079c1e582fd07760b0c15f82c1013e098c1158be084d709f430181d7020e2f84161891083cf152405dc0bb137d078609b81d71845070608b81e503c102ee05d81e704d607020f3c82107e2148c47587ac838302ec41083f1004a1dbc0f3836107820d840f383f1078a1dbc078811716da260448880db0382056c5e581970b32290c2de8c1887e31dbc0c8837287c3253c1e88976878b07d413643c187820a46148836e878322bc1e888b6817702ec4104115822a0d94332432981e2029205dc76f137e150437080bb137e15041e040bb8322045c48880bb0652028c266863c82bb084c106807102b90f063b7826907ee0f041e883af130d0f061d7895a86e725341e88974844713dc14c852d0c6a16b413e87050c0507be1b98b1682c7058c2b741eb92b223c4447877f17fe26120c8c1ef170a2444065805b00ee0f840f78b851222032c02d80770782290c11181ef12222e1406583f103d605d408b83c503210fc626d843b03de2e1448880cb00b601dc1e043e187820eda0f7c1ef0607102c33f41ef82ea2fec593867e82eb18e433f833503de05d459341ef860607bc03b8b851222032c1e0cab506ed0c0e52182c3122201dc2db8117060507be02f808301222f041a885d883d70cc431781ef06ed078630489cc802f07840f58016876b01ac4cf884886df0ed406d8b070b2e16642ca85bd06de18b21dac077170a04dc0ad8b76875f0a4c03b83af0b7a16642d68b07182a22321d7c67b1636056c11b89111486041c58a43a7867226e2008c01115dd0e6e0b8809e872b1e3c1ca40c5818a099a1cac7d3033620a21c6c1590a410e1e280851684cf099c48981f5071a24543a38267122621fc1338913032e0e1a1c6c267122611641338913161a184c2cc838d032e310c42a41ab835604da1c6c26710fe244a1c4cae9160d0e1e2ae885484cf1bf42a389070a82245442a8267052a152446442678496150448a88fb1201033e27b8267019e18021bfc23903361cf45958632862f0c5c472423f847e1c820dcc5c50b4216d40dc43778352069c0114169886a1aa20b1c6cd02d2058c46d43738ef2058c32688de86d7090458c856504210bbe4ec82ef13b50d8643583d110f904665b184e3109903de63781b080db0c1407b889b02321384200806c868711441a140ed81da28f21adc35b0dbe08e4373435b84721bd21acc395158a2eda1a9c04d159a02240a2434d813a2c9219ecbf5186d0ca64008288864b2fec5934323847a0b9218fc3770fd90c5e3e88239104d0c0e19889ba85ff13845c18360815f02bc38a42c996f2259c19042af90e214b214dc19706610a1625682850db509fe180827e850b1064351427f86c619bc59783c684e718ec297426d930a09ae1e8895884d3237c1e888d0848f06845e7423f8342067c369423d94ba0b2210dc98907a225720f7c3030c71079e46983d111c1075628c834c806700cc2c641b3958a0c9a0c9c98503de244a0c0c35d0a1905be1f6809e82bb078c0864129867a0c6208fcabd064502162cc85ad0109009609080c3001210a408f802500ee20e40c0815d08162e1409a89c10196086c35f812882bb0c142ec402582ba00944be816e82bb0484282815d04ee064a0aec00902ba047c03b840706510576090800908520574282827708b2120c0d9876313f906ce6378acd04d9064e28284290906009454d406d864a125c24e806d00090616089828c82f71c6424b411f82420024214817b030a219c323811e830b05ec323815c830301dc1db8a4303be2bcc194417b82421414214816589061102078c16501e1047e32f811f012503c607b84e101e1059608b87f2821b132c086415d88e610a44338c4b0f1904862a585050d7a04820a1c3bf08fd0426282810882532f84521818516650486282854b021310a413a83c082030bfc20640f7860a064a078c3050d46226c08c824681670c1408883ca814700845ea409786d6) (ReplayFast.packedGroup 6 0x310c4e481810cfa0eac339419d80a2015451640578b8e16b42c7813f01d6014402a84a700ae002433b8aa30d0e0a043368203033a198a140c273027e0acc0e0427381d604fc15980c2827f03ac09f822317da142423b8266827f1a4c09f827280af015c02884a716e509fe4e4868884e703ac09086b4827f184c2cc813e8303014c028865708b619da09fc681027e03aa0a6c5ad139216640758673027f04fc62140eb86c21a4c0a680eb0ce10536111819b04720534028805503fe06040b0812b0c8106062c885c1163905660cd8222825b16ac58d412b8496014402a8239033622fa075c0eb0d8e150436140eb86c21a4c09681590a32014c02a814d07aa04ac2ba857d0b2a2dbc0c086a10dae1a2c07586b48303014c02a812d029a04ac2ba859516de056406c868a82bb1a14075869e829b053432e412d8d860d8409685470d2104b60ac85190d8605340ae80d901d6151c34e86ad094e196c1ed805300ae014430685250ba615f418e812d05ae036c5b8894682bb1a2c149814d0cba0fa432741598d7605740ac89c90d1505760ac805700aa16c42fd8b3d09261ae434586b50d86014c02a8479032e2ed20acc15d02b21aec0c086c30a8e1ac20c0c14d06b614640c0865d025615f4292418189461a820aec3610d2505661b086930d86151c0ae836506c605620aec52702ba0604361854704aa046c392850c83031b0c2a3852702b20c043ff827e82bb1b0c2a38c39078e0c040acc6c3029a013c02b80550cba1ac435d86ef07aa15ec50685fb0d6a124c1bb815c829b1b0c1b085470a8205640a680a500da1a4c027831101761ac433881810d8e1a8428c84ab0c19060602b80510ba61b1c34086a1052a13dc255855907ea0c320acc54100a601540ac86c70d261a2c14084f50d4d05662a086b10d8e0f7c353414d82b2060408b81c1026a2fec1398541029909ce02781170ae60c6c0278b6b022e15cc61089d504e50c6e08b81350a820bf40a6858b04e7045c09a8b6b09960f245c884e50426134c14441818a820564029805100aa1a4c1398a1f101e288c36382930d15053609a8653029a06020acc54102b10bae1758266855b2d8c0f2825505160a940ba415d88f21ae20acc37300ee1ac434986a10d8e099c1a48159052a1a020acc077069e01ac038805300ae01545278a49149a0824103822d02ba155c19f81590eb5057618d82ad02b90d3e00d834f0dc50dce2a082738d62014c02a81170d261b1c3458b6f05261a9c2da827286370f4c029805700a2015434986c70d761a2c2518b6f063617542d9436d953e025e0f2809686c31524361435b87aa0f4c32c434391820422194c505014105be0ae81df00d60fbc0b7431992a605744e0810c86230d74378889716a218f217bc97b037a21ea178cb2104250bbe2928b130b42310c23342e1804618f44b041b1973a06c2168c5fd02690b163d4874102ce1f2a097c8f1130a04bc3bf42c38e9e205c0c88c8a85830e6413342bb881a0a22158c18b0d56083214ec089163d0a1e0cd819f104d0a162538882831b072c0c68765050d082e158820a84fb0e4c133426d85ca0b9c01082e0847b21a407086e8839b08f417140cf84962bac14a86b7039a033a0eac39903a909ae20d80a284d313c430a81f50a1104162088105033e11a45e8422b8bee088a04ac2ef13bd024e3cc87db00d301a404a80db0f92208c0494223812a036c03487c904461e9c11587db0a821f743cc8bcb0b2e2abc63987c28457025406d80690f921b741d980930f31088e2a287dd00d215243ed87c90dba2afc3098599012a036c111400b8016028204acb710dba1e6403480bb012a1efa111cbcb0f310886110831881e313c45cf40eb8c5e03aa036c06d01e1088625c856280d3150c3ee854b0f4e1e6403486dc841f0b4413340958496167c3e140698f8601a43df8221140218dc2d380f30d3101a63e1806906ae0e5c29d406984420f7410781610e7e056c14a82b30a4e1f0c0798069099609bc5208095055108861ee820f02c21cfc3e1872d0b4a1e82107c7c3052a083c3e4839d07be086e47d84d70a75083e3e18bdd0b7e185455685470fb508064278635085621120f5c53110f901be0378ad481d703ac198407b8e6e284c03d8c7b11e101ee4788a130a3a134428d88c31336036415d81eb0b7a01ec2cc8c3a83fb2dfc2308b7083cf0d6c36e41e193d614544f7417d93420a4c47840f981f2099a0bac4bd093d04fe0cb887e82630ec448440a9897623fa040c4f507be0d5c1c88519186a29c40ea86290cf2156409f80a90bc20cb41108081071503ae20c884d034e06a44e1830b0045032e0ee829d051500c601880cb026203aa09ec1bd0025042e03b81e1076d03ee038820e819321844ff4069829e1dd403440a1835a028441382790191028607d80a1048e042c2ae87ea821702844be80fb814206b41b6827110ce03242398c4b0dba0e8c45440c984820c5c46687d08143090425b81ad072a09e452f406981aa0f22032c1fd03a60864032404d8692099a01cc2f104cd004e4f2804d04ce0324537801314e60bdc534401382160d0c53a80c914de0cb408580a10116021c5628a6914da0b8c02b8311003e004c4f2817d016e02b407d8a5314ce28ac51f8069043200e409e855e821703245378a6b05d629a2034c0691602)) (q (ReplayFast.packedGroup 6 0xb7401dc271151d000601d8049075a0002024c00108ca030c033895e800300244c580c30aba065c0008505007e010e2818483025100fe00489950077251401f8295018613c428482ab0086184430e85a30b8a0adc10c8333052a12145ee8141014e12cc2dc85e3025604fc01d8264807f01240048295087e030c2788505129201a418b86b30ef614241558043110206f430c8611096222ec41685f3155e168c0f2814102c2054c2ad8265143a15ac01f4049887e13c42828949100500fe128803f0895011629387f111760124022805d8a0a0172022c88311ca030c5c984eb090a262c20f8081015218b41c48a270b5e16d42d685a70c7616f44a080f10a5a2be406382b9042e040c0608333008902a624281d7093212b43fc81bf0d9d0206275868f135e16ec35b833302fe0872039c2f504cd01be143822280bb07cc050400581c6001420c8895086d00162a1800501760024092815480b3094c5144005800a00dc07185450a0a028456185450a0a02841fd80e2806f038c2a281c0803701640358071055a044c0878174800b01cc2a18109010213bc0d280e300ba132c5eb80050a8604242a280810152142c309859900de0c2c059898d019a03940cb821102de01ac038801b097a008c3248b7917fa08940a4803681cb042405d81a903c10336265853f09320d9c27080fb0c922e3a059c4cb092a077c0f1853f0e3a0a9c0a8814b157501be0718bd707960f1c08884e1092e12f40f5806f185901762a181090102001427781250a16184c2cc861b0bce02ec1ee80cd07f2056c02e8c2d01b62124039406f832e036c1da405d8102150c084812509de142c30d85e701760f740028613019a0fe40ad83ed07de038c02e80b3176612f202ec05d00de027a066c8b50dfe2eaa059c5430212020427781250a16186c2f386130b320f7407180bb07f2056c099849a80e702040ae406f821213bc092850b0c2602ec0ef8445175622ea002c54301c602a4182811501660fb40378005092e126c27084e300ba0cbc0398ba8800b0fb41f784bf013e001402d8ac081672f5c5d880b300de12f2040c50501c602a420c8081019a0c144d387270d2d03360548543010221fc0cb8505028e150c05d80e48103038c3178419010221fc0d3810d11f214d412b844d16c20f0c06681aa834b150c084812482df08340b7821282bb151419441558a0a1fd2072c65f0fee1eea071c545018502a62a180a901c604240ae894c81c702a408481f701c60d5c072887f089221ca072c35712d1038e05d81f701520424071815d03ee02a4274850b0c22168c3098599017624a407284ff0212140c4b487f51316220c46b8c43117613b451381551756069442e40e38a8a211c2a285d706e2038c472854509d221fc0fa8767032e24e446b889c82bb13fc05485450186140c5b44105814e0532054c4ff12b2041427f8503132e07dc05d84e9111e25bc1258357015205744cd851b082a13642ed837111ae2bda0aec4ff111e088c2818997083a04f42a28270815313fc4b780a91185041608284ff132504160fc84ff0fb613fc281899703f6133c234819f0822136c0ff8357020a27440ae84a712ae12b4351891c83ff13fc4b741fb879e147c08241f989fe223a0fbc4ff028d01b61df834b0326087c54b40038f2a01b40018a2e83d72c1432f883a82670f0c09980db185907863dd82ef0a3a1f5c45a41a98cbe0a1442c419d8a0a26da0aac4f910d901060aa804082cf0b144cb81eb037a214c0b3875683032b9c26b8b5a82bb06f427c824b188616742cb85f30b4607ea040c1a910fd002e005808082a7002c195414d8016153a022c00b008904fe0058bf68257002c2b4411b8016164a085c3450a7a2222075c6a50561039e14c824f09ee0d5c1ef852f072208040ca40a98d5e1ca2049c1e113d901b63ca81f703f2297a02bc2c7059e118a02ac2ed04cd014e1788b8c80a3120421c404f8672054a018c1e5083e02a41b683a4804b036c085401597c60ff401886528017002c33080eb00d2002e01286c701d604fc00586130d0209cc5ac86b9083e005431a85bd182e1c3c2568b450ce10096139813f01d6002c3098b590d720054481867102561a0200ac68b00aa03ac09f8681154609a42d7400b8b5a272434580150b32009400580eb002a0004139804f16e2045c37880e901ce18f45148022801700542cc800b004b065c1c282608017002c1258273066203ac012867c8017014409f80eb002a1664159850504ba036c005405180a20364139405184e6166400a813f01d60acc02781c10002065c5f4825b04922d8c59f811b0a6e127a00ac5ad04e6015c00a80510d36272406c868680a3015c00a806d00a209cc06c85ad01d6009413f405180a616b42bb8273027e0acc02889c908b61a140e0865880db00542d6806d085209cc4e4815c80db09cc06c814c802b00540c08197033a01b40cb858f027e03ac282805100aa07fc11c8092833b163c09f805100aa19b40ff82390cc500562c7813f00a21ad400a866d17be198a00ac6b50b1e014402a801500db19ac02985ad0aee09cc02889c908b619a4036865483030cc4139405781d6015c0c0819d10fe1ad20cec5990b1e065c0ce8c430ccd060618785ad0406065c0c0420384e604fc15980eb10fe00040e0827e830316b42cc857704e6) (ReplayFast.packedGroup 6 0x18f4044830100f901764d18adb060214843154017803213941468acf18da005c21d800080af152c00d809b07ce0f24272880a8063006c00c80a500ae00c418489cf079a0d143e0405783d20a3414584e3046900c600c80a50dda01640188abb0c7e18f4011828d099613cc1c640318a9a05b41cd401b8032150c052801b022e01643768057060a0c2402f803115762bf4266823b06620eec1a34057822e273c1e6853911dd00fe06f81bf124900c603a80230a72132a016c0190199006e2a18019014a151447e811706ba0f3402c8b51061617fa00cc117005a244400c854300360a9415182a1006223f405e809e806300b4488801b00320a842a18bfa805b006400d82a1005a09dc036402d8a86006200dc3150036323c0ee8207006200b400c811707da0b42018c4df06d100b600c802d0a7d006e18a81dd03ae323c00d801900ae000408b828909ca09241e483cd07da0fbc17d809f166a01ac2fc8213026e2b7412c402d803214d408b828909ca0f2200dc01900ae04ac481805d0036252423e875f0a8a09c402389fc8033045c0188071026e00644e784cb0ca60f245c8802d09ba1394545833d18660ef406240198032152c0068071026a025c0b9803e812f0a2c14481dd09ca13241f383c880e300642a5800d00e201ac04b83e701960fac07240cb8032152c0068071012e01ac01f409789960f241b182e0807f00642a580570062069c30483e7071a04640874031842e006608b801900ee153422f8a21007d006602b8001012e04ac2098117021e00640b8828f0062273c1e683dd06aa213c12580de806305c414781170a9a032c29580570002025c0d5812b021e0bec02f8c331646123420681c1060e0cfc01884cb09ba1384170814508c505c62a680570002025c0d5812b022e043c647828909ca0f341e4803105f60f7462e81c082330a3c0958117051a139426f84e3079a0f2417d8c33030a1894246823108c6070204bc11703ca0464145805f0612025c2a64031819614ac01883cd079230cc59189d5067e00842108c59068100fe03b803f022e2444065852b02e2027c17e89ce830b123c1454057832e082400683ab0256038c08b821d07ba15341f583e7080a2aec09a806b013e07740c2828d05160b8427284df024e08c41e682fb00ae070462e810e8413065c2a58117043a2824104833f079a13941b1836505120ddc17082bf057a01c41054209843a152c08b80cb0a56282404f82bb081a00fc271828b041210ea0cbc3ab025606440718117043a0fb41f785390a6a14cc647828b0512075c0ee84e50492138c04f83cd00d60bec6198137130610ec06d81c1032e097c20a8490843b045c4e784cb0792017c27082cd06ee10ea10dc11709ca0a34144822d014a19442a183e709820b2a10bc11706062442108c527021205f4101c36f027d06060c084cf142901461bb8050823b0d74025837a80df09d40378483035a001c53240d7878e0f3406b811c833f067c0004201873a0f7c14a821a83eb07d411141ff860a0f2a0fec2f904cd07ee16c826683f30b6c13341f785e6099a0fac46f04cd07ae23a826680cb0e84133405b85ba099a013c02700c9013e02d804e80170f4400541e18a3a2c0a054c1f503d607840548b7083eb04cc1ed812c83d703ec1ec812c83c304b41ea811283630b4c1334095812a099a0c3c1870361040e126824b0205061612a818483ab075413340018002264a004c0010011059e000816680db000403641df80021ca2097c001025d05f6000817c80f7000403d41c18002265a0dfc0010f1d064e0008192836f000439141ab8002089a0d4c0010e3d069e000864a834b0004221419d8002231a0bfc001096d05d60008b9682df0004509416180022bda0aec00111cd056e0008ade82ab00042c0415380021d3a0a8c0010d89052e00086c0829300044b74143800221d20a0c001113d04fe00088f082670004499412d80021dfa095c001133504a60008852824b00043e5412180021f7a08ac0010ff9044e00089848223000447a410f80022682086c001126d042600088c282070004420410180021eda07dc00112b103c6000881681c3038460840e5905e027a071c0010585037e000888e819b000441940538056011c02940c784722142054c0a916fd030e3798752818320d40f2849b17120402059cacb15c902a61ae80148103174429287610b7a16d43cb4069825a1be202ec01b15150116227845509cd00965828b07032e0092004c0df0ee100061cf80090002065c5f6865f047a241201bc1b3066e3252004c00103ea065c0fe400190fe1414133800108e200241a1806904ee2b2405a89fc800301a44728883008a01a428280c309e2020400086fb0a16289c30881d70b4621740db835904ee050a000c05d00d2011400088bb006e209a02ec06900b902062a1804580d20ca403480450002220a022c88300d2030c0e0808100d201144ca4081880601a406185090c26184430e8aaf0b8a0204416815b03820adc11b80a9010a22f2054c60105560f742568318810321e403480c3051e1fc459f84e518c62d9a034c54b0242141437d800709060efc0ce4067816a271a024c83d044500fe0b68c12800b0b541334001800200244724001800210fc282847d001225a401f80050a0a00045c98b6701b60d7c21f826705ca))) (q (q (ReplayFast.packedGroup 6 0xdec1bc8015077d0006000801703d6001c0928001002e07ac00681010002129c02683d3000e0024012401780a20594003c00900a200fc01d80070212017c1498001000a05240df8a1b0046041c31b803c800f001c0ef803b0212003409980050002017c14981f3003606c40a4814b09ea00c401485bd0c6a005c33d852d007a02ac196815f0432041c08d819f0c0900a614980050b3216b40428b070df20df408383ff0ca5005e27a8065052616f42e786350cf607f42968aed014e057c0f5821907c6046a006c0510012005c0378057001a0ebc01d400d801a00240288111042200340288141049a002408888d5000204540d081df04b6165c2d180288037002400d810e8053245c094401b800a077c00d80510002052409f82930051006e00d8057801a042201ec4f513622bb2014c03109ea00f40fc81fb00522bb429683dd07ca086432981071436122442581990346029c04b40318d1a26cc03440298c6a18ec2cc85ad0b8a2c14583862d111a19ec0cc802901ba085409d810480370144004801780de015c003c0070152069c02f812d02120004004819d0a4a181c56e81b90035001e037800700c201b400b80510012015c00280a90076093423d803102a60e14608403186ba107c018830509d2035c273406d80c20024028817c802f01440048057002e0422030c00900a2010e02b8108802f017c00b829300770024087401780a2002402b8051055209c454040098012070400b8009003211ec4a482c90a860efc10f8aa08013140c00c803b00de0024021812a8013121400c800500120d740c381ba80bf014409f403b8152002400c84830442054c0db860715ba04240ae8b06801300640048043001a00140e0847b12920c8c0a4805100b600ea004c12b0a36054c0ef800d0152017c0a1800918a9017e02f800d03be01942a18051077e023a02fc27900a3152c019404980162282019c6bd000900b60d480a9004b043c0a481d50225008e1ae85ec802f016c0a4400b8132170a002c0330016003400b8113017603ec00285190c52176c0a4816113cd002e08480fb001604b428e80051681002e084851d002e02ec00580050a4a16842da8025002e008c0008109017600140df8760804700140058109002e02ec0c8851d0a4a168402840178a96008a005c017004607cc07d813307ae001400c810f0a320124016854b0212044c070800b029101260028070802f03ec09983d7000a00640878519002e0332011c049004602a40028161182215e408480570a8601ec097823700c21d7c095851b00d90126002802301f604b4024812b0a3603340ac8382809302840118161025a03ec054800505360e0c0c0805f028d00fe02b80a08047003407d803f02aa040c011813f0092033202cc30503fe0f34270817a804704fc01f81550212001406f820302660f5c60880db004500fe084851d000a006409f80df00b201fc0008291007d01fe06f813f00320644066851d010101662a180ba80630c1420f8b31093a12b40eb82ae804714740f08c7f0c41002e0ca800a800b00140d48149000a02440118057021203ec29186af03bd008e002854b022604cc048810f01f6148c06f820f0752064c125890b025a0034084829901a20522002c0230002128409581a5000a152c07d805902a2148c01880de800b008c0d28059021e015c108812d0212000407d800506ea09f40a44031860a043c0a4811301ce042402b80c1109a0e04270810b078d008e01880230292038c07d811301be05842ee4031804604ac2528149019a038c2a5812d00fe04242a1810f02fa13d404f852d090e00c204fc13f0c6a0b7c31d407f8a86015a019c059021d008e011830516c2106424e822f08762b541938b95001a00ca011c1910c5e03ec06c812d021210645c188310b2e0c142ca849d03ae078c14181070dda0f341b2802280b3052407d85430176077c5dd80de803301641f9807f0176006412680fb0292167c0ef405180a2033203fc07f0265025e06e814c80ff01641e983f30032024460883bf06f901662a1811280a318cc1114019803204240998545001a014412080cd044604b40cd820500b201fc4d540518a8a05fa00cc051021204ac04b80190152146c048806c812f00640ae40518a860144084800d12060794075894908fa1514138801302ce29640bc80ae80a30424317841900a102460a881a701e206a420c809102120146426890313860c2c02840918a8a04fc13d85430226148c0ef816b027e05240898193058205d42aa408f82ee05bc52b408d8e22060c1064083958a0c8401bc037069501f64fe81f713f101d617589f680e302a406f816118a9015e00c805680db315406f406b81b6212a031c0cd0266017c102854b02fd017e28c805d8a86043a02cc063048205fc4d2820480af04fc087812d01be166c0ef403182c20e2200dc6430241005e06f81890445003608b801b002e020c046808f012200342a5875a802f006c018854b00ae005c02c86ed00ba13941b28289051a008c11681d880bb1bb402c801907920f342028305026a2aec03e81b50c7d005e00c801709c2138c26d8ba0802f00c402b8017139e0f3420284e5026a0a24146838d016202b4093854b0036006410d815b02fe27c200bc03100ae152c00d8019002e0f2414f8405026a2aec02e828d030a) (ReplayFast.packedGroup 5 0xac5428ac50626247c16089228037005c015800b005e009c00d402f958a047a013c02b007200b405c8351066a0c9a00dc01700162a1403987630059005e0058055005a00dc013400b8016005c05089fb14fa00ac0188a630426091c0554017814e027c0168055016e011c01580ac8017006400b8a9909e6002c0588061153a088c0248a79003600fc0218a950936122c4ce401b8032005c54c84f3001601840588a9d0446012453c801b00862a5401780cf0916222a024c1cb012d00be5b0849b039627ec5ab802f1421010e00c84f3067e0124395401b8032005c54c80b1153a006c0168057008612bc02d8ad500e2019200dc01909e6002c0308a09165e1a0c1d3804f096a055c02c82b50392098c03d8890802f006400d896b002e266200dc1f51536006c111801904661b4403f809793f62acc5ab401b87ba025c546829700361d94294401b8032006a04bc3dd003209b417380970a52088c09e88908163002c5be405593f601cc4fa402793ee01544fa4003804e000c0428a7a804f000c0428a6115022a0c0138a3081230134058809110bd005600a80c6800b005400240b1802a030a020c0150081024e00a81628003024c00040af802a079a056c01506d502ae00a83168153005419240a7802a0d32052c015163102861c38000813f00545c04097802a1b9204ac01501e9024600a86f2811f00543804085802a1a52040c0150da901fe00a822880f700543134071802a2bea037cc2f000101b6288800080d7143c00040698a020002032c0151195018e00a82a880c30054122405f802a05da02ec0150de9016e00a88ec80af00544744053802a2142028c0150481010e00a88de807f0054479403d8a26000201dc01503dd00ce00a88d48063014c0d6402d805a02d44fc402d800200540168a550a8e07ba016c0150002151c0bb40298a8e0002004c015001227f2012c001071e076c04a4023802a09ba00dc05b12e1003600a8759001900662a08000802f0f7c4bd40158a920002006c17703de03b2004c001001215040fa800d03d6001c3b588e5132a033c441400d800215044cc88e912d6080444340098002237c2a0898712c621ec125829501e602cc0e98616800f3014000400593ee1b645c0807c8003014409f8001000e0a4c002835d0012041c035837a801300140198b7f07fa194a003c00700a2000429380428003000402e811280030fcc0008007000a00240068a3b0b6e0bfc648400d80320432004c30f0019001e0038009002a0334096815900c500560038193000e0064004802c801b00640874009800a2dc4002805101d209bc0bf8241159a27aa003c00506ba)) (q (ReplayFast.packedGroup 4 0xee40038069013e0a743b180a917c2063c18f802e8027014c006803300ba004607980668013002c01e80b500110006008802900020d2c0168017002600643b2818d13e6024404a40018032088c0088029001600040c6803d039e001436c826b014e0ba2000c00d0052004400081c9038e022404e802106a20ba407c40018016000403b8191007a073c00280a3140d0006009806300160e3c02889f303a2023c04281bd002a000200bc017044624b40de885a802f013417b82228023012c015800d0c8a04e2006c00d023a009c005800d0052017c0088089011607241738017006203e4012809f010217dc36c8035086a01b449e401796e20032008c027005200345b8800b00be297400882e501f200941a8833b002d009e006802900be009c003811d006e00e43f6860b0062029c2fb808113ad00e60038069003600e40c384e1010601bc31880f88073088c005803d039d00de08e808b0062022c005835f05c6017c01d802480630474005805f14ba182c17180f9004a027c2fb8080804f0d4c014800d004e004600881c3011202740e6835101f1009e014805f0fda001c0c58027013e0234017c1ad047e02bc52f40278052017c3f6801b010603e200dc34b081200b2006c0290019005e0648092801700a400b800b00360d2c016803900e6) (q (ReplayFast.packedGroup 3 0x26c06a806b09ce00340f8814f161e2ca40778417083e130400180290012115c00280068007007c0078001003a0264020808701aa090c03c81ed035e048c001400d800203f400f800f003a03fc04c800b003201040358aff0136034c00481c509862dd4098808f13e5002649d8000800f01f401680751509001605f8a3506a10006111802900020034004871a8003003401480010696006c016804d123e004442d4001801a002c01480010026088c0038017166e01dc00a81b3007a001200ac0010026088c0068007002e062c00a83b7030603da00bc051035a00bc143816b14a219144f040158316002c014800d0002) (ReplayFast.packedGroup 2 0x8c00080d501fe03f404c801d01a6000c00280450389001600080ff01fa000c005800101aa034c03684e7001202940b4822a8007000407e801f01fe026c06980990016006406a806b09ce003420f84c108ba000407e801f001e007407f80990016006402080d315fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17498 : (runProg 6 (evenMask 217) (s17498,get4 s17498 0) p17498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s17498 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5249 u100 100) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R (R Z6856 u4 4) u98 98),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u128 Z2488 128),Z3824⟩,⟨⟨(R u7 Z317 7),(R Z5495 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1471 u30 30),(R Z7739 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4359 u56 56) u91 91) u120 120)⟩,⟨⟨Z547,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z547,Z547⟩,(R u109 Z1902 109),(R u121 Z3046 121),(R Z4853 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5848,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2196,Z3500,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5295 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z6922 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2547 121),Z3868⟩,⟨⟨Z334,(R (R (R Z5529 u56 56) u100 100) u120 120),Z334,Z334⟩,⟨Z1583,Z7828,Z1583,Z1583⟩,(R u62 Z2777 62),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z653,Z5732,Z653,Z653⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),(R u62 Z3182 62),(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z882 26),(R (R Z5872 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2251,Z3570,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5429 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7248 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2619,(R (R Z3991 u76 76) u91 91)⟩,⟨⟨(R u1 Z389 1),Z5582,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u128 Z1651 128),(R Z2875 u120 120),(R (R Z4721 u56 56) u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z5759 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2019 71),(R u128 (R u126 Z3291 126) 128),(R Z4919 u84 84)⟩,⟨⟨Z943,Z6699,Z943,Z943⟩,(R (R Z2294 u76 76) u100 100),Z3617,(R Z5156 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5464 u91 91) u107 107),Z247,Z247⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7522 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2664,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u26 Z456 26),Z5636,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1788,(R u121 Z2961 121),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z770,(R Z5798 u107 107),Z770,Z770⟩,(R u121 Z2119 121),Z3384,Z4985⟩,⟨⟨Z1054,(R (R Z6796 u4 4) u28 28),Z1054,Z1054⟩,Z2409,Z3722,(R Z5208 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5265 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R Z6861 u4 4) u98 98),Z1108,Z1108⟩,Z2498,Z3835⟩,⟨⟨(R u71 Z321 71),(R Z5502 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7743 u28 28) u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2726,Z4399⟩,⟨⟨Z602,(R Z5691 u100 100),Z602,Z602⟩,(R u109 Z1911 109),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4864 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5852,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2210,Z3521,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5301,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R Z6949 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2560,Z3876⟩,⟨⟨(R u7 Z343 7),Z5541,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1601 u91 91),(R u62 Z2790 62),(R Z4614 u107 107)⟩,⟨⟨Z665,Z5741,Z665,Z665⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3231,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨⟨Z909,(R Z6311 u28 28),Z909,Z909⟩,Z2255,Z3579,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5436 u91 91),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,Z7338,Z1235,Z1235⟩,Z2632,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1700 65),(R u57 Z2940 57),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2041,(R u128 (R u126 Z3303 126) 128),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z6756 u4 4) u98 98),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3645,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5470 u56 56) u91 91) u120 120),Z270,Z270⟩,⟨(R Z1364 u28 28),(R (R Z7589 u28 28) u98 98),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2670,Z4199⟩,⟨⟨Z484,(R (R Z5644 u56 56) u120 120),Z484,Z484⟩,(R Z1817 u107 107),Z3018,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120)⟩,⟨⟨Z776,(R (R (R Z5804 u56 56) u107 107) u120 120),Z776,Z776⟩,Z2147,Z3390,Z4990⟩,⟨⟨Z1064,(R Z6813 u4 4),Z1064,Z1064⟩,(R u109 Z2430 109),Z3763,(R Z5215 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5274 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6866 u4 4),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1554,(R Z7753 u28 28),Z1554,Z1554⟩,Z2744,Z4443⟩,⟨⟨(R u109 Z629 109),(R Z5703 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,Z1925,Z3105,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩,⟨⟨(R u65 Z854 65),Z5859,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2243,Z3531,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5309,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z6992 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2582 u58 58),Z3880⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1605 u91 91),Z2842,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z683,Z5748,Z683,Z683⟩,(R u7 Z1996 7),(R Z3235 u64 64),(R Z4907 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6543 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2260,Z3594,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1251 57),(R Z7401 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2645,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5614 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,(R u57 Z2944 57),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5778,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2081 u100 100) u120 120),Z3321,(R Z4956 u91 91)⟩,⟨⟨Z977,(R Z6761 u4 4),Z977,Z977⟩,(R u62 Z2360 62),Z3672,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z5477 u91 91) u107 107),Z290,Z290⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7593 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2680,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5650 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1823,(R u57 Z3022 57),(R Z4833 u76 76)⟩,⟨⟨Z798,(R (R (R Z5815 u56 56) u107 107) u120 120),Z798,Z798⟩,(R Z2159 u58 58),Z3441,(R Z5027 u107 107)⟩,⟨⟨Z1075,(R Z6838 u4 4),Z1075,Z1075⟩,(R Z2452 u107 107),Z3782,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5281 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z6876 u4 4),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2538 121),Z3862⟩,⟨⟨(R u71 Z330 71),Z5515,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1566,(R Z7763 u28 28),Z1566,Z1566⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u109 Z641 109),Z5713,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1937,(R u62 (R u57 Z3125 57) 62),(R Z4885 u76 76)⟩,⟨⟨(R u26 Z873 26),(R (R Z5867 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2247,Z3564,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5424 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,(R Z6997 u28 28),Z1193,Z1193⟩,(R (R Z2608 u118 118) u122 122),Z3885⟩,⟨⟨(R u71 Z367 71),Z5571,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2863,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5754 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u71 Z2012 71),(R u128 Z3247 128),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z919,(R Z6615 u98 98),Z919,Z919⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3613,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5458 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z7451 u28 28),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,Z2660,Z4079⟩,⟨⟨(R u65 Z431 65),Z5632,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1767,(R (R u57 Z2948 57) u58 58),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z5786 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2097 57),Z3341,(R Z4965 u91 91)⟩,⟨⟨Z1032,(R (R Z6785 u4 4) u98 98),Z1032,Z1032⟩,(R u62 Z2367 62),Z3710,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z294,(R Z5490 u91 91),Z294,Z294⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7648 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2694,(R Z4342 u91 91)⟩,⟨⟨Z519,(R Z5667 u100 100),Z519,Z519⟩,Z1839,(R u57 Z3032 57),(R (R Z4842 u76 76) u100 100)⟩,⟨⟨Z808,Z5842,Z808,Z808⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3454,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z1082,(R (R Z6843 u4 4) u28 28),Z1082,Z1082⟩,(R Z2477 u64 64),Z3805,Z5243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R Z6858 u4 4) u98 98),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2489,Z3825⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u30 30),(R Z7740 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4362 u91 91)⟩,⟨⟨Z550,(R (R Z5678 u100 100) u107 107),Z550,Z550⟩,Z1903,(R u121 Z3055 121),(R Z4855 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5849,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2198,Z3501,(R (R Z5058 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5297,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z6923,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2548 121),Z3873⟩,⟨⟨(R u7 Z337 7),Z5532,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1594,(R u62 Z2780 62),(R Z4594 u107 107)⟩,⟨⟨Z654,(R (R Z5735 u56 56) u120 120),Z654,Z654⟩,(R (R Z1972 u98 98) u110 110),(R u62 Z3191 62),(R (R (R Z4898 u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z884 26),(R Z6003 u4 4),(R u26 Z884 26),(R u26 Z884 26)⟩,Z2252,Z3572,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5432 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7253 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2620,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5584 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u128 Z1652 128),(R Z2876 u120 120),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),Z5768,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2022 71),(R u128 (R u126 Z3293 126) 128),(R Z4922 u91 91)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z6738 u4 4) u28 28),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u109 Z2336 109),Z3618,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5466 u91 91),Z267,Z267⟩,⟨Z1358,(R Z7527 u28 28),Z1358,Z1358⟩,Z2665,(R Z4151 u84 84)⟩,⟨⟨(R u26 Z459 26),Z5637,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1813 u100 100) u107 107),(R u121 Z2962 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z771,(R (R (R Z5799 u56 56) u107 107) u120 120),Z771,Z771⟩,(R u121 (R u109 Z2126 109) 121),Z3385,Z4986⟩,⟨⟨Z1056,(R Z6801 u4 4),Z1056,Z1056⟩,Z2418,Z3756,(R Z5209 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u94 94),(R Z6863 u4 4),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u128 Z2500 128),Z3837⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7744 u28 28) u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2735,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨Z620,(R (R (R Z5695 u56 56) u100 100) u120 120),Z620,Z620⟩,(R u109 Z1914 109),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5854 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2212,Z3522,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5302,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z6961 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2566,Z3877⟩,⟨⟨(R u7 Z344 7),Z5545,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1602 u91 91),(R u62 Z2792 62),(R Z4618 u107 107)⟩,⟨⟨(R Z676 u30 30),Z5742,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u7 Z1984 7),(R Z3232 u64 64),(R (R (R Z4902 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6359,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2256,Z3589,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5437 u91 91),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7358 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2637,(R Z4036 u76 76)⟩,⟨⟨(R u65 Z418 65),(R (R Z5605 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1701 65),(R u57 Z2941 57),(R Z4745 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5775,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z2077 u100 100) u120 120),(R u128 (R u126 Z3306 126) 128),Z4936⟩,⟨⟨(R Z969 u91 91),(R Z6757 u4 4),(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3647,(R Z5176 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5471 u91 91),Z287,Z287⟩,⟨(R Z1365 u28 28),(R Z7590 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2674,Z4211⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5646,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1819,(R u57 Z3019 57),(R (R Z4817 u76 76) u107 107)⟩,⟨⟨Z777,(R (R (R Z5808 u56 56) u107 107) u120 120),Z777,Z777⟩,Z2149,Z3425,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨Z1067,(R (R Z6829 u4 4) u28 28),Z1067,Z1067⟩,(R u109 Z2431 109),Z3776,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6867 u4 4),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨(R u71 Z327 71),(R Z5508 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1557,(R Z7754 u28 28),Z1557,Z1557⟩,Z2745,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z631,(R (R (R Z5705 u56 56) u100 100) u120 120),Z631,Z631⟩,Z1928,(R u128 Z3114 128),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5860 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2244,Z3545,(R (R Z5089 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5310 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R (R Z6993 u28 28) u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2585 u58 58),Z3881⟩,⟨⟨(R u71 Z364 71),Z5566,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,(R Z2848 u56 56),(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5750 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u7 Z1997 7),(R u128 Z3243 128),(R Z4908 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6555 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2261,Z3595,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5441 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z7413 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2646,(R Z4046 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5615,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1724,(R u57 Z2945 57),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5780 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2082 u100 100) u120 120),Z3333,(R Z4959 u91 91)⟩,⟨⟨Z983,(R Z6762 u4 4),Z983,Z983⟩,(R u62 Z2362 62),Z3675,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z291,Z291⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z7595 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2681,(R Z4315 u91 91)⟩,⟨⟨Z503,(R (R Z5651 u56 56) u120 120),Z503,Z503⟩,Z1824,(R u57 Z3029 57),(R Z4834 u76 76)⟩,⟨⟨Z799,Z5839,Z799,Z799⟩,(R Z2161 u58 58),Z3446,Z5036⟩,⟨⟨Z1076,(R (R Z6839 u4 4) u28 28),Z1076,Z1076⟩,Z2454,Z3789,(R (R Z5232 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5283 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z6878 u4 4),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨(R u71 Z331 71),Z5516,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1574,(R Z7764 u28 28),Z1574,Z1574⟩,(R (R Z2769 u118 118) u125 125),Z4515⟩,⟨⟨(R u109 Z644 109),(R (R Z5714 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1948,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z875 26),(R (R Z5869 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,Z2248,Z3566,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5425 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),(R Z7058 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3886⟩,⟨⟨(R u71 Z368 71),(R (R Z5574 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2864,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z5755 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2013 71),Z3256,(R Z4914 u84 84)⟩,⟨⟨Z922,Z6639,Z922,Z922⟩,(R (R Z2291 u76 76) u107 107),Z3614,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7491 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2661,Z4095⟩,⟨⟨Z440,Z5633,Z440,Z440⟩,Z1770,(R u121 Z2955 121),(R (R Z4764 u76 76) u84 84)⟩,⟨⟨Z758,(R (R Z5787 u56 56) u120 120),Z758,Z758⟩,(R u57 Z2099 57),Z3372,Z4966⟩,⟨⟨Z1046,(R Z6786 u4 4),Z1046,Z1046⟩,(R u62 Z2368 62),Z3713,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z295,(R (R (R Z5491 u56 56) u91 91) u120 120),Z295,Z295⟩,⟨Z1447,(R Z7688 u28 28),Z1447,Z1447⟩,(R (R Z2713 u100 100) u120 120),(R Z4346 u91 91)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5668 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1871,(R u57 Z3033 57),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R Z809 u76 76),(R (R Z5844 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3455,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z1083,(R (R Z6844 u4 4) u28 28),Z1083,Z1083⟩,(R Z2480 u64 64),Z3806,(R (R Z5244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5262,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),(R (R Z6859 u4 4) u98 98),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u128 Z2490 128),Z3830⟩,⟨⟨(R u71 Z319 71),(R Z5498 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1487,(R (R Z7741 u28 28) u98 98),Z1487,Z1487⟩,Z2719,Z4379⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5687 u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,(R u109 Z1905 109),Z3071,(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z5850 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2204,Z3512,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z35,Z5299,Z35,Z35⟩,⟨(R u71 Z1161 71),Z6926,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2550 121),Z3874⟩,⟨⟨(R u7 Z338 7),Z5535,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1595,(R u62 Z2781 62),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨Z657,Z5739,Z657,Z657⟩,(R (R Z1974 u110 110) u118 118),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4899 u76 76)⟩,⟨⟨Z887,Z6059,Z887,Z887⟩,Z2253,Z3574,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5433 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7255 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2623,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u1 Z401 1),(R (R Z5585 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u1 Z1663 1),(R u57 Z2938 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z5770,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2023 71),(R u128 (R u126 Z3294 126) 128),Z4923⟩,⟨⟨(R Z966 u84 84),(R Z6749 u4 4),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u109 Z2339 109),Z3619,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5467 u91 91),Z268,Z268⟩,⟨(R Z1362 u28 28),(R Z7529 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2666,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u26 Z460 26),(R (R Z5640 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1815 u100 100) u107 107),(R u121 Z2963 121),(R Z4780 u76 76)⟩,⟨⟨Z772,(R Z5800 u107 107),Z772,Z772⟩,(R u121 (R u109 Z2128 109) 121),Z3386,Z4987⟩,⟨⟨Z1058,(R (R Z6808 u4 4) u28 28),Z1058,Z1058⟩,Z2420,Z3760,(R Z5211 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5267,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6864 u4 4),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2502 u110 110),Z3840⟩,⟨⟨(R u71 Z324 71),(R Z5504 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7750 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2740,(R Z4422 u100 100)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1920,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4866 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5857 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2214,Z3525,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5307 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z6972 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2567,Z3878⟩,⟨⟨(R u71 Z361 71),(R (R Z5548 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1603,Z2825,Z4651⟩,⟨⟨(R Z677 u30 30),(R (R Z5744 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u7 Z1987 7),(R Z3233 u64 64),(R Z4904 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6363 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2258,Z3591,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5438 u91 91),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7365,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2639,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z421 65),Z5607,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1703 65),(R u57 Z2942 57),(R Z4746 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5776 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2078 u100 100),(R u128 (R Z3315 u120 120) 128),(R Z4952 u91 91)⟩,⟨⟨Z971,(R Z6759 u4 4),Z971,Z971⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3651,(R Z5177 u84 84)⟩⟩,⟨⟨⟨Z288,(R (R Z5474 u91 91) u107 107),Z288,Z288⟩,⟨(R Z1366 u28 28),(R Z7591 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2675,Z4215⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5647 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1820,(R u57 Z3020 57),(R Z4822 u76 76)⟩,⟨⟨Z787,(R Z5812 u107 107),Z787,Z787⟩,Z2154,Z3427,Z5006⟩,⟨⟨Z1070,(R Z6835 u4 4),Z1070,Z1070⟩,(R u109 Z2441 109),Z3778,(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5278 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),(R Z6874 u4 4),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨(R u71 Z328 71),Z5510,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,(R Z7755 u28 28),Z1560,Z1560⟩,Z2761,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,Z1931,Z3117,(R Z4883 u76 76)⟩,⟨⟨Z859,(R (R Z5861 u56 56) u120 120),Z859,Z859⟩,Z2245,Z3546,(R (R Z5092 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5311 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),(R Z6995 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2590,Z3882⟩,⟨⟨(R u71 Z365 71),(R (R Z5569 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1614,Z2851,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5751 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u71 Z2007 71),(R u128 Z3245 128),(R Z4910 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6559 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2262,Z3596,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z7448 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2648,Z4055⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1726,(R u57 Z2946 57),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5783 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2083,Z3337,(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z6772 u4 4),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,(R u62 Z2364 62),Z3677,(R Z5182 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5479 u91 91) u107 107),Z292,Z292⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z7596 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2682,(R Z4318 u91 91)⟩,⟨⟨Z514,Z5652,Z514,Z514⟩,Z1829,(R u57 Z3030 57),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨Z800,(R (R Z5840 u56 56) u120 120),Z800,Z800⟩,(R Z2162 u58 58),Z3451,Z5037⟩,⟨⟨Z1077,(R (R (R Z6840 u4 4) u28 28) u98 98),Z1077,Z1077⟩,Z2463,Z3801,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z6891 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨(R u71 Z332 71),(R (R Z5518 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1581,(R Z7765 u28 28),Z1581,Z1581⟩,(R (R Z2770 u118 118) u125 125),Z4527⟩,⟨⟨Z646,Z5715,Z646,Z646⟩,Z1949,(R u62 (R u57 Z3131 57) 62),(R Z4887 u76 76)⟩,⟨⟨Z877,(R (R Z5870 u56 56) u120 120),Z877,Z877⟩,Z2249,Z3568,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5426 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,(R Z7072 u28 28),Z1210,Z1210⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z3895 u76 76)⟩,⟨⟨(R u71 Z369 71),Z5576,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u128 Z1641 128),Z2865,Z4714⟩,⟨⟨(R u7 Z710 7),(R Z5757 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2016 71),Z3257,(R Z4915 u84 84)⟩,⟨⟨Z926,Z6675,Z926,Z926⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3615,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5462 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7502 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2662,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u26 Z443 26),Z5634,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1773,(R u121 Z2956 121),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨Z761,Z5788,Z761,Z761⟩,(R u121 (R u109 Z2115 109) 121),Z3373,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z1051,(R Z6789 u4 4),Z1051,Z1051⟩,Z2401,Z3715,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z296,(R Z5492 u91 91),Z296,Z296⟩,⟨(R Z1469 u30 30),(R Z7693 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2714 u84 84) u120 120),(R Z4347 u91 91)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5673 u100 100) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R u109 Z1899 109),(R u57 Z3034 57),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨(R Z810 u76 76),Z5845,(R Z810 u76 76),(R Z810 u76 76)⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3458,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z1088,(R (R Z6846 u4 4) u28 28),Z1088,Z1088⟩,(R u128 Z2486 128),Z3821,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z6860 u4 4) u98 98),Z1105,Z1105⟩,(R u128 Z2497 128),Z3833⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7742 u28 28) u98 98),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2723,Z4383⟩,⟨⟨Z599,(R (R (R Z5690 u56 56) u100 100) u120 120),Z599,Z599⟩,(R u109 Z1908 109),(R (R Z3092 u58 58) u64 64),(R Z4862 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5851 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2207,Z3519,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5300 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),(R Z6936 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2551 121),Z3875⟩,⟨⟨(R u7 Z342 7),(R (R Z5539 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1600 u91 91),(R u62 Z2789 62),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z663,(R (R Z5740 u56 56) u120 120),Z663,Z663⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3211,(R Z4900 u76 76)⟩,⟨⟨Z897,(R Z6195 u28 28),Z897,Z897⟩,Z2254,Z3575,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5434 u91 91) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7297 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2626,(R Z4022 u76 76)⟩,⟨⟨(R u1 Z402 1),Z5586,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1698 65),(R u57 Z2939 57),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z5771 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2030,(R u128 (R u126 Z3302 126) 128),Z4931⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z6754 u4 4) u28 28),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3620,(R Z5174 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5469 u91 91),Z269,Z269⟩,⟨(R Z1363 u28 28),(R Z7578 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2668,(R Z4195 u91 91)⟩,⟨⟨Z473,Z5642,Z473,Z473⟩,(R (R Z1816 u100 100) u107 107),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨Z774,(R Z5803 u107 107),Z774,Z774⟩,Z2141,Z3388,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z1060,(R Z6811 u4 4),Z1060,Z1060⟩,(R u109 Z2429 109),Z3762,(R Z5212 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5268 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6865 u4 4),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2507,Z3854⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z7752 u28 28),Z1553,Z1553⟩,Z2741,(R Z4434 u107 107)⟩,⟨⟨Z628,(R (R (R Z5702 u56 56) u100 100) u120 120),Z628,Z628⟩,Z1924,(R u128 Z3103 128),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),Z5858,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2242,Z3528,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z6982 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2581 u58 58),Z3879⟩,⟨⟨(R u71 Z362 71),Z5549,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1604 u91 91),Z2836,(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R Z678 u30 30),(R (R Z5747 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u7 Z1995 7),(R Z3234 u64 64),(R (R Z4906 u84 84) u91 91)⟩,⟨⟨(R Z913 u84 84),(R Z6455 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2259,Z3593,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5439 u91 91),Z194,Z194⟩,⟨(R u57 Z1248 57),Z7383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2643,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z422 65),Z5613,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1704 65),(R u57 Z2943 57),(R Z4747 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5777,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2080 u120 120),Z3319,(R Z4953 u91 91)⟩,⟨⟨Z974,(R Z6760 u4 4),Z974,Z974⟩,(R (R u109 Z2347 109) u125 125),Z3653,(R Z5179 u84 84)⟩⟩,⟨⟨⟨Z289,(R (R Z5475 u91 91) u107 107),Z289,Z289⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z7592 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2676,Z4230⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5648,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1821,(R u57 Z3021 57),(R Z4832 u76 76)⟩,⟨⟨Z788,(R (R (R Z5814 u56 56) u107 107) u120 120),Z788,Z788⟩,(R Z2157 u58 58),Z3437,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z1072,(R Z6837 u4 4),Z1072,Z1072⟩,(R u109 Z2443 109),Z3780,(R Z5221 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5279 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z6875 u4 4),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨(R u71 Z329 71),Z5514,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1564,(R Z7759 u28 28),Z1564,Z1564⟩,(R (R Z2766 u118 118) u125 125),(R Z4486 u100 100)⟩,⟨⟨(R u109 Z635 109),Z5711,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1936,(R Z3121 u122 122),(R Z4884 u76 76)⟩,⟨⟨Z864,(R (R Z5866 u56 56) u120 120),Z864,Z864⟩,Z2246,Z3563,(R (R Z5095 u84 84) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5420 u91 91),Z88,Z88⟩,⟨Z1182,(R Z6996 u28 28),Z1182,Z1182⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3883⟩,⟨⟨(R u71 Z366 71),Z5570,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2862,(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5752,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u71 Z2010 71),(R u128 Z3246 128),(R Z4911 u84 84)⟩,⟨⟨Z917,Z6587,Z917,Z917⟩,(R (R Z2289 u100 100) u107 107),Z3611,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5453 u91 91) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z7449 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2655,(R Z4063 u91 91)⟩,⟨⟨(R u65 Z430 65),(R Z5623 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1729,(R u57 Z2947 57),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5784,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2086 57),Z3339,(R Z4964 u91 91)⟩,⟨⟨Z1023,(R (R Z6783 u4 4) u28 28),Z1023,Z1023⟩,(R u62 Z2365 62),Z3708,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5488 u91 91),Z293,Z293⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z7633 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2686,(R Z4331 u91 91)⟩,⟨⟨Z515,(R Z5665 u100 100),Z515,Z515⟩,Z1830,(R u57 Z3031 57),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R Z807 u76 76),Z5841,(R Z807 u76 76),(R Z807 u76 76)⟩,Z2166,Z3452,Z5038⟩,⟨⟨Z1079,(R (R Z6841 u4 4) u28 28),Z1079,Z1079⟩,(R Z2475 u64 64),Z3803,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z6920,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2544 121),Z3866⟩,⟨⟨(R u71 Z333 71),Z5519,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1582,(R Z7768 u28 28),Z1582,Z1582⟩,(R Z2771 u125 125),Z4531⟩,⟨⟨Z652,(R (R (R Z5722 u56 56) u107 107) u120 120),Z652,Z652⟩,Z1954,(R u62 Z3181 62),(R Z4890 u76 76)⟩,⟨⟨(R u26 Z879 26),Z5871,(R u26 Z879 26),(R u26 Z879 26)⟩,Z2250,Z3569,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,(R Z7217 u28 28),Z1222,Z1222⟩,Z2613,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z370 71),Z5580,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u128 Z1642 128),Z2866,Z4716⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2018 71),(R Z3263 u125 125),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z940,Z6695,Z940,Z940⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3616,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5463 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7512 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2663,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u26 Z452 26),(R (R Z5635 u56 56) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1787,(R u121 Z2957 121),(R Z4771 u76 76)⟩,⟨⟨Z764,(R Z5796 u107 107),Z764,Z764⟩,(R u121 Z2117 121),Z3382,Z4978⟩,⟨⟨Z1053,(R Z6791 u4 4),Z1053,Z1053⟩,Z2407,Z3716,(R Z5192 u84 84)⟩⟩,⟨⟨⟨Z298,(R Z5493 u91 91),Z298,Z298⟩,⟨(R Z1470 u30 30),(R Z7737 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2716 u84 84) u100 100),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5676 u100 100) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1900,(R u121 Z3045 121),(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5847 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2194,Z3491,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R Z1097 u30 30),(R (R Z6847 u4 4) u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2487,Z3823,Z5246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17498 ok17498)
