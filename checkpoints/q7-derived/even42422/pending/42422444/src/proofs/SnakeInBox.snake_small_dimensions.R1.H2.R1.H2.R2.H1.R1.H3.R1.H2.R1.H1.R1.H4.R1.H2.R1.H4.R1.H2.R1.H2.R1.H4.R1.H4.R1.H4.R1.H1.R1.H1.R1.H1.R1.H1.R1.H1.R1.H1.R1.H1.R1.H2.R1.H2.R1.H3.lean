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
private def s38614 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 5903651740395191353366) (lf 90117)) (node (lf 3422871587) (lf 139647305891926) (lf 8191264204709729747014) (lf 3422871587)) (node (lf 5436416069) (lf 15033172008) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526599) (lf 1026937269984608340) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 7305676349792728727578) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 139646432886808) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 9371954890327439704108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 134704670924888) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 9328836632) (lf 7969786163542802956324) (lf 14161191059)) (node (lf 105564995961004) (lf 1008892084880736284) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287332377) (lf 15301640246) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307161192) (lf 5682272791614206427148) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888187405) (lf 9060286518) (lf 1044936280431722544) (lf 18143888187405)) (node (lf 140200551866527) (lf 139648446742556) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025113761) (lf 12885606464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 6051207677487115059220) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3342661) (lf 828753600967917590) (lf 1138823)) (node (lf 6778331173) (lf 1117021359777448042) (lf 6778331173) (lf 6778331173)) (node (lf 129206509478091) (lf 1008900880973873196) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498665) (lf 9150639019429028773972) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 3473779) (lf 7674584212968361459744) (lf 385041)) (node (lf 11068532857727317475340) (lf 112155286896664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1026922976333217846) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 1103490771094913056) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 85765531074571) (lf 8560181053094384680996) (lf 117108525670533)) (node (lf 20669825044) (lf 85766739247132) (lf 20669825044) (lf 20669825044)) (node (lf 14967005387) (lf 9371810782835944980538) (lf 14967005387) (lf 14967005387)) (node (lf 893021) (lf 693631312992616460) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 954865384912748602) (lf 936853188446388286) (lf 4228128799)) (node (lf 869299194036617376) (lf 105557411676200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 139650862661696) (lf 15772459235) (lf 15772459235)) (node (lf 3293467) (lf 7010483405318030360596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 972878684648833046) (lf 1409392645)) (node (lf 56628540203047) (lf 10469212184) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 9371810775139363586092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16644907236) (lf 16643981398) (lf 16644907236) (lf 16644907236))) (node (node (lf 1433735) (lf 3441021) (lf 891813892027105312) (lf 1433735)) (node (lf 1062946280693858444) (lf 1035944469373550616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544200349672429731860) (lf 123151745351734) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 679987) (lf 122058139721822) (lf 679987) (lf 679987))) (node (node (lf 10256777044239291965458) (lf 3624206347) (lf 936849888703545382) (lf 10256777044239291965458)) (node (lf 1531963) (lf 8633941003393546321948) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 1008908577555529786) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204243140798) (lf 8560036924712169029644) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966579351) (lf 589835) (lf 972891881070067792) (lf 14966579351)) (node (lf 42336097181763) (lf 1053944574500093992) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139018789) (lf 1035951066443415624) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7674593213570546450452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885655154692) (lf 3162463) (lf 8191291199919214952470) (lf 1188989885655154692)) (node (lf 7046766631) (lf 1008900880973791256) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 8634031084182186917932) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 9372063005305799114848) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436219409) (lf 9060024344) (lf 8560199065293870940192) (lf 5436219409)) (node (lf 11745452199) (lf 1053967664244621336) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 14227767350) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 94561624227851) (lf 7969786166841337839658) (lf 32437673631771)) (node (lf 35738356244535) (lf 9150539909450900865052) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690051161) (lf 105558888218688) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 7305766414088694906892) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954589) (lf 1026937269984591883) (lf 7969930293024530235454) (lf 123705863954589)) (node (lf 12027736550504451858498) (lf 1026932871938015272) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 61029942616135) (lf 9150539935839179931724) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244337) (lf 7674701299961603538964) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 720658408315027478) (lf 155659)) (node (lf 12013838499) (lf 15033171979) (lf 8781587036667273412678) (lf 12013838499)) (node (lf 5973352521) (lf 15301640232) (lf 5973352521) (lf 5973352521)) (node (lf 135805726941351) (lf 1144030862041071700) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 3391851) (lf 8191120065332397817882) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 1026922976333217816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395921) (lf 9150611975841031946284) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324327) (lf 891789700288266252) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 125351036649483) (lf 101166076166180) (lf 12013756563)) (node (lf 105564995944592) (lf 1116978477548240924) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769417) (lf 1144040757645852726) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 6493929530858903093260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875768844) (lf 123154631229494) (lf 936845484885573680) (lf 10478164982626875768844)) (node (lf 9371810785588751483038) (lf 94562832187432) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709958062240) (lf 8486511185782886891584) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162391) (lf 7010438369321756573716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7969741119849947774998) (lf 1204363)) (node (lf 125905692565667) (lf 17046790270) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 1144008871808253996) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 1026943867054456918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 3375481) (lf 828753601639006240) (lf 647199)) (node (lf 130304007577771) (lf 125351037042712) (lf 130304007577771) (lf 130304007577771)) (node (lf 1745107) (lf 105557948629046) (lf 1745107) (lf 1745107)) (node (lf 1144045712696787118) (lf 1044925281758674980) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 116558232961156) (lf 918820090991050763) (lf 8560262117887677497380) (lf 116558232961156)) (node (lf 11437260579116744491030) (lf 1026906483658768412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14899888330) (lf 1053944574500208698) (lf 14899888330) (lf 14899888330)) (node (lf 2089087) (lf 7969687071156861091852) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 105562176553024) (lf 108863999754308) (lf 6375596059)) (node (lf 106115221553312) (lf 5771804712) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 1117004865827602504) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 7969714097152671875092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 891795194289618966) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 105557411561496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886871693) (lf 11543314476) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261609034) (lf 125359358771296) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 3359103) (lf 7305766425083811184672) (lf 1695919)) (node (lf 4228259887) (lf 1144030862041055256) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 136347495497782) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007251) (lf 1044939575409836094) (lf 2007251) (lf 2007251))) (node (node (lf 10604437638) (lf 9328721960) (lf 1071957877524906022) (lf 10604437638)) (node (lf 11585104751532957843482) (lf 954848888547246108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 123157785346106) (lf 69825364418639) (lf 69825364418639)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749213) (lf 954875280517398604) (lf 1044953873154637912) (lf 35736342749213)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134550210374361710628) (lf 15301640264) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195179) (lf 828759098391920660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3342687) (lf 6125039693076896153626) (lf 1138699)) (node (lf 7046832169) (lf 1116987273641295896) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 1008900880974135340) (lf 7449731143) (lf 7449731143)) (node (lf 1071985919098699946) (lf 128658162139236) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 9060139032) (lf 8560289137286418513952) (lf 11879587985)) (node (lf 16040452263) (lf 1144040757645852696) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 125351037157430) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 954857684640038923) (lf 972878685991010346) (lf 102815008792731)) (node (lf 34638576148527) (lf 1144000075715493916) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 12885491776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 1044912086343778316) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454621) (lf 14228185172) (lf 972886377069330500) (lf 123708011454621)) (node (lf 113263053914246) (lf 116554004594728) (lf 113263053914246) (lf 113263053914246)) (node (lf 108203214782563847118798886) (lf 123158993305676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 999880487445495828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 6125057705276382412822) (lf 548883)) (node (lf 15235080355) (lf 15301959780) (lf 8191327260602071187536) (lf 15235080355)) (node (lf 1663051) (lf 15704342568) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 8486529211176512684116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 3244399) (lf 7674701303260138422298) (lf 112711552835717)) (node (lf 26941055131685) (lf 105557948629016) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 9150638997438796218412) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538181550126) (lf 936830094608564244) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1677893651) (lf 1105944) (lf 1044936279626416164) (lf 1677893651)) (node (lf 3959873587) (lf 7822194192156302082076) (lf 3959873587) (lf 3959873587)) (node (lf 103972048106303450790821912) (lf 17046683702) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521933496) (lf 7453160222693544607756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223348365) (lf 128652189450294) (lf 7969885249331675054128) (lf 88521223348365)) (node (lf 35738356162593) (lf 1008900880973791272) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 9371954901322555981888) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3457353) (lf 828755799991205910) (lf 1597587)) (node (lf 1026915284114751620) (lf 864776894657298456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 8633913990591875072044) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 1144037459110920278) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187975) (lf 3473785) (lf 7969741125347505913888) (lf 1187975)) (node (lf 97318390243469) (lf 954875276826345496) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1008911876090232886) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 1044926381270302758) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 1008892087766876188) (lf 7305703377987562766374) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 7084387479601361141788) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122059885199514) (lf 8265060181606887161914) (lf 122059885199514) (lf 122059885199514)) (node (lf 14093884496544902398014) (lf 7305631306099873546252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829787) (lf 116557561364552) (lf 127555697705028) (lf 10805829787)) (node (lf 5033746499) (lf 128649974431784) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1053958868151468104) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277089) (lf 828752501322055700) (lf 3277089) (lf 3277089)))) (node (node (node (lf 90169886736517) (lf 3424597) (lf 999881586957123606) (lf 90169886736517)) (node (lf 126455045701766) (lf 123151745089560) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062963875027697804) (lf 8633995055385167888428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407546245323) (lf 126458870415456) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731789) (lf 3506559) (lf 972865486348386336) (lf 2214731789)) (node (lf 7449468971) (lf 704536) (lf 7449468971) (lf 7449468971)) (node (lf 134154915848340) (lf 1035940071326974006) (lf 134154915848340) (lf 134154915848340)) (node (lf 2023603) (lf 1103496271203270726) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 123154362794024) (lf 999890383050145830) (lf 2214797335)) (node (lf 105015911211163) (lf 10469572636) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 125356808634426) (lf 15101321423) (lf 15101321423)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 1026932871938015243) (lf 891817184522174526) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 5771952168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681061) (lf 15704342600) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375405) (lf 855785094202769428) (lf 3375405) (lf 3375405)))) (node (node (node (lf 614411) (lf 3514795) (lf 738675005847797786) (lf 614411)) (node (lf 90067113590792198824411146) (lf 4832280600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 11543429164) (lf 14966989007) (lf 14966989007)) (node (lf 7315742765) (lf 139653278580836) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 105562176487448) (lf 7674593222366639472676) (lf 1204243)) (node (lf 35737416622121) (lf 17046683672) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 136347495612470) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 666609715228344332) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550643867) (lf 1026915282100977708) (lf 7674737340853250474026) (lf 12550643867)) (node (lf 96114251527134608588390430) (lf 123155772080156) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287299617) (lf 9371864829330008408128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 8191246158425383026700) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880453079196) (lf 123154362794070) (lf 972888576092618820) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 14227767336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 9150611993433217990732) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359031) (lf 8191246162823429537812) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3457347) (lf 738672806824542230) (lf 1138821)) (node (lf 1351717) (lf 15436177510) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 837764092583657516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 9371972926716181774420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 8560226083593100328986) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1035933474257109016) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 102259413696566) (lf 114912791199888) (lf 114912791199888)) (node (lf 131407411994799) (lf 1103490770423824406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704491029) (lf 139647305891864) (lf 972867685371641892) (lf 5704491029)) (node (lf 102266595197074) (lf 94568469331996) (lf 102266595197074) (lf 102266595197074)) (node (lf 136354476007636) (lf 8265006138411358617658) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007723) (lf 6125012663782550487052) (lf 1007723) (lf 1007723))) (node (node (lf 87971467526284) (lf 102263910105146) (lf 8781695110963702595632) (lf 87971467526284)) (node (lf 106115691389105) (lf 11543085096) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 9371981922920320254016) (lf 6913024067) (lf 6913024067)) (node (lf 3162395) (lf 7010456383720266088468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3293515) (lf 101165136642070) (lf 106501)) (node (lf 1368103) (lf 85767678558232) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 7822284272944942678060) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 1053968763756265558) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 3219847) (lf 792721499911225376) (lf 1302667)) (node (lf 792728653582860428) (lf 13690830872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 12885426230) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007699) (lf 108864000188486) (lf 1007699) (lf 1007699))) (node (node (lf 47832447049751) (lf 1053928084040663068) (lf 855785095410728998) (lf 47832447049751)) (node (lf 16644571321) (lf 864776895194464284) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 8412670162993851039802) (lf 6241820749) (lf 6241820749)) (node (lf 140204310257855) (lf 7969732107153134878732) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579287) (lf 125353386082376) (lf 999907981276201030) (lf 10671579287)) (node (lf 15235342531) (lf 102259413696552) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520133) (lf 128649974693960) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751668229) (lf 3359063) (lf 8191246163922941165590) (lf 2751668229)) (node (lf 2751782949) (lf 864785690750451736) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 954857684774584364) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 9150639026026098540640) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 401425) (lf 112159246352395) (lf 7674737335355692335136) (lf 401425)) (node (lf 11879702699) (lf 1035951066443415576) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 116554004594742) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019663920054450) (lf 972891876976427088) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972893717) (lf 1105960) (lf 7969930279830390702118) (lf 5972893717)) (node (lf 104466155389082) (lf 8412670146501176623132) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114587343) (lf 128655343566906) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))) (node (node (lf 87046200935750735069642768) (lf 13691347020) (lf 1044939574134472766) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 589864) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099005867797004452) (lf 8412670172889455689804) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3506477) (lf 972878684514615316) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1663115) (lf 3457381) (lf 6494019610548032061466) (lf 1663115)) (node (lf 129204361732267) (lf 123151745204248) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 8486511174787770613804) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 136355146301546) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 116557292929048) (lf 7969759141945038684196) (lf 5570224147)) (node (lf 11215908654132681310224) (lf 864776894657396764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106505241) (lf 1117015860944044086) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 11543863340) (lf 101166881472560) (lf 1286173)) (node (lf 140200686117051) (lf 126454307012636) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738332016672) (lf 8634031095177303195712) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211535) (lf 7969930265536739541004) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 1106006) (lf 999917870841004100) (lf 1335331)) (node (lf 57729796874311) (lf 126450683002920) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 9150639015030982262860) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 8560226080294565445652) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 6272586621870053474326) (lf 155653)) (node (lf 6644097059) (lf 1026943869671735392) (lf 7969930297422576746566) (lf 6644097059)) (node (lf 57730333745221) (lf 1117015860944044072) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 1053958868151484500) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 7453250302382673575962) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 864793387331960856) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 8486529189186280128556) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 134705744666728) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 123154362794008) (lf 8560081973902582349860) (lf 10403111059)) (node (lf 97318457409680) (lf 1026906483658653724) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 1117018059967332406) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307161176) (lf 6051207673089068548108) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 51129505521685) (lf 116553870131211) (lf 1071957878195994672) (lf 51129505521685)) (node (lf 864796144299262110) (lf 94561624227880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709622460577) (lf 1116998268757917760) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 6124994653782087483412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3162439) (lf 747680006079299606) (lf 1204359)) (node (lf 6778363941) (lf 16643981323) (lf 6778363941) (lf 6778363941)) (node (lf 13758980291) (lf 1026915279751790636) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 136353669906516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 3506547) (lf 7969732118148251156512) (lf 647185)) (node (lf 11068532859376786243596) (lf 116553870278680) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 1035930175722176566) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983758) (lf 101166076616740) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85771907383428) (lf 85771235541020) (lf 7969930278730879074340) (lf 85771907383428)) (node (lf 30239992635415) (lf 918820090991263772) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967005339) (lf 102260353335354) (lf 14967005339) (lf 14967005339)) (node (lf 208915397443676) (lf 7305604284502109274124) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6375612447) (lf 1026922976333217803) (lf 972881985465417790) (lf 6375612447)) (node (lf 106115624272048) (lf 4832280616) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 954875276826345544) (lf 15369789635) (lf 15369789635)) (node (lf 3326235) (lf 720657308803399700) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 999900282413105174) (lf 2483134469)) (node (lf 10846928735012546469922) (lf 1144000075715018776) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100344827939107644646129676) (lf 918828887084433452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 17046683734) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 3473789) (lf 936849888300892192) (lf 1695879)) (node (lf 1433647) (lf 1053958868151468056) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 126450682888246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13651140118577370775602) (lf 134705745166440) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 86871553228934) (lf 102263909990440) (lf 972878685722574886) (lf 86871553228934)) (node (lf 34638576050203) (lf 105563585773596) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 1026922976333447226) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203706269886) (lf 828755799320117260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966841503) (lf 1138760) (lf 999913478834339920) (lf 14966841503)) (node (lf 46734143692867) (lf 12482723880) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162274341) (lf 1053965465221333064) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326247) (lf 7969741118750436147220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989886728896516) (lf 3211615) (lf 8560226081394077073430) (lf 1188989886728896516)) (node (lf 3288670245) (lf 1026915279751708696) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 116559775957036) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 8634112179761805312100) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 9328459800) (lf 7969930276531855818784) (lf 10805715085)) (node (lf 12819226795) (lf 15301640216) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 1117009263874179126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079))) (node (node (lf 85231410240267290920763402) (lf 837764092583575563) (lf 855785095679164458) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 9371900838335818137628) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051153) (lf 1008911876090298432) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 891789696731480076) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1026937272601968724) (lf 8560226103384309628990) (lf 123708011454623)) (node (lf 12027736550504854519879) (lf 1053954470104891432) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61029942616103) (lf 13690912844) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 891794094777991188) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 7305631311597431685142) (lf 286731)) (node (lf 15235063971) (lf 15033524320) (lf 8191327255104513048646) (lf 15235063971)) (node (lf 7047094345) (lf 1117018059967332392) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 8412724220483030745172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3441003) (lf 8781415875692177211418) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 1053944574500093976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553310987325458780586000) (lf 9371972904725949218860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324303) (lf 720657312494387220) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161240211) (lf 126452897726488) (lf 891813892295540772) (lf 14161240211)) (node (lf 1466419) (lf 1144000075715117084) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 15704342582) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775325369) (lf 828744804203675660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397525) (lf 125353386082358) (lf 972874282441408560) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 918828887084204072) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709957996704) (lf 8634085138372831739968) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211543) (lf 675621312529612820) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3293511) (lf 8191102048734865047574) (lf 1335435)) (node (lf 125905692565637) (lf 85764591550488) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 7084387488397454164012) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738601) (lf 1053965465221333078) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 3408249) (lf 747685503637438496) (lf 647215)) (node (lf 95119232770189) (lf 128649974579224) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 918839882200645686) (lf 14295916739) (lf 14295916739)) (node (lf 1144045712428351662) (lf 134702523793446) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954848892909928580) (lf 954848888546885643) (lf 8781695104366632828964) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 1053928081825644572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899888282) (lf 12482838586) (lf 14899888282) (lf 14899888282)) (node (lf 69826438225983) (lf 8781343810401557757964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 12885426187) (lf 114361557975108) (lf 4228112407)) (node (lf 1597507) (lf 123151745204264) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 116554004594760) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 8560009907512451268628) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 909809593067536406) (lf 10000375941)) (node (lf 127005338427555) (lf 4832165912) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1116987273641525292) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261609002) (lf 9150612004428334268512) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 7674701306558673305632) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 123151745466392) (lf 7449485359) (lf 7449485359)) (node (lf 134154915848402) (lf 139646433034294) (lf 134154915848402) (lf 134154915848402)) (node (lf 2007219) (lf 134703462531140) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 116553870016523) (lf 891803990382641190) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 85767678918684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393488019486) (lf 9150593969139103825978) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195139) (lf 7969759128750899150860) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 112155958018059) (lf 1071975470918910040) (lf 35736342732825)) (node (lf 55530505183301) (lf 12885426216) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568224772871192612) (lf 1117018059967332424) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244331) (lf 7010555462912068419604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3408225) (lf 6272613645666841002010) (lf 106507)) (node (lf 10920940892388331929636) (lf 1144008871808172056) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 1026915279752052780) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 9150639028225121796196) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 3624075275) (lf 6494001601647080685604) (lf 14027071633)) (node (lf 16040583343) (lf 15704342552) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 126450683002934) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671595675) (lf 954857688331354156) (lf 1044936280029069354) (lf 10671595675)) (node (lf 34638576148511) (lf 8412724189696705167388) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332689952801) (lf 1116998268757803072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454609) (lf 14227767307) (lf 999907975236206660) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1008922871206674472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214755541699262988326) (lf 8486529206778466173004) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473717) (lf 1044916484390289428) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 6272631657866327261206) (lf 548899)) (node (lf 12013887651) (lf 1144039658134208523) (lf 8560262142076933308496) (lf 12013887651)) (node (lf 58829174317131) (lf 1117021358502264872) (lf 58829174317131) (lf 58829174317131)) (node (lf 8781695141208057757862) (lf 8634103163766457532500) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3285391) (lf 891797393312874522) (lf 112711552966797)) (node (lf 26941055131661) (lf 954868679756480536) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 9371999926323713490988) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361574202983892762670) (lf 747680009770287126) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946361877) (lf 196619) (lf 7969849213937586257956) (lf 1946361877)) (node (lf 3691405331) (lf 8264916049926136627228) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 1144050653250650166) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521802424) (lf 7674521151578461880332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87971467575444) (lf 1105974) (lf 8560181059691454447664) (lf 87971467575444)) (node (lf 175926223028272) (lf 1026915279751708712) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 125357211287616) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 8559964871516177481748) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3162443) (lf 828759098526138390) (lf 1597603)) (node (lf 125355399856260) (lf 85766739034136) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 102266124582956) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757367775272) (lf 1053967664244621398) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1302673) (lf 3506553) (lf 8191102054232423186464) (lf 1302673)) (node (lf 130304007577765) (lf 1026932871938015256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1026926274868150326) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 101166479269930) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 1026906483658555403) (lf 7674638259462424887334) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 8412553052910864777244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321749) (lf 8633995063081749282874) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 8560009903114404757516) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805829783) (lf 9060401224) (lf 909835988728627270) (lf 10805829783)) (node (lf 97322144410151951708749891) (lf 442408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 14227767368) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 738671707312914452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3473749) (lf 1044917583901917206) (lf 1237127)) (node (lf 126455515504774) (lf 128649974317080) (lf 126455515504774) (lf 126455515504774)) (node (lf 129756131049612) (lf 112161729380396) (lf 129756131049612) (lf 129756131049612)) (node (lf 131407546245291) (lf 9150621011627589025888) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473613) (lf 3539327) (lf 999887084515262496) (lf 3288473613)) (node (lf 4228243495) (lf 136347495612440) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 13690830902) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1103500669249847366) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 125351036780555) (lf 7674737338654227218470) (lf 48930482233367)) (node (lf 102816351084699) (lf 1116978477548503068) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114603743) (lf 9371972912422530613306) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 53328528744465) (lf 1026932874555457612) (lf 936853181466968126) (lf 53328528744465)) (node (lf 97926681079912863791333380) (lf 123151745351720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 1117021358502264904) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 101165002424340) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155211) (lf 3375461) (lf 7969732114849716273178) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 112155286749208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1116987273641639980) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 128658296356966) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 9060286488) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 35737416605737) (lf 774704900767809564) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 1026943867054456886) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550660251) (lf 1035922481624170540) (lf 7969885246033140170794) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 8634103132980131954716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517712) (lf 954868679890862144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 8560181039900245147660) (lf 3293453) (lf 3293453))) (node (node (lf 8265006124671624773776) (lf 123154631229526) (lf 972891874627551300) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1144030862041055272) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 9371972922318135263308) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 8560181044298291658772) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7969732112650693017622) (lf 1204357)) (node (lf 6778298403) (lf 15704342539) (lf 6778298403) (lf 6778298403)) (node (lf 12175328513094859710474) (lf 864785690750533676) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1908841) (lf 8634112170965712289876) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 6125057710773940551712) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 1053947873035026456) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322190992) (lf 918836583665713206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485263) (lf 1044917585177280534) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704425477) (lf 85771235426332) (lf 1044925280483311652) (lf 5704425477)) (node (lf 20669939748) (lf 9371720694350722990108) (lf 20669939748) (lf 20669939748)) (node (lf 16644776148) (lf 8412580091001303466042) (lf 16644776148) (lf 16644776148)) (node (lf 1007675) (lf 6272586616372495335436) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 918836583665713163) (lf 104465953226814) (lf 1302559)) (node (lf 106115691389089) (lf 1116987273641295912) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 128655746220096) (lf 6913024035) (lf 6913024035)) (node (lf 3195163) (lf 8781343814799604269076) (lf 3195163) (lf 3195163)))) (node (node (node (lf 172037) (lf 3342667) (lf 891813891356016662) (lf 172037)) (node (lf 30239321546787) (lf 1026906483658555416) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132727140421) (lf 8412580083304722071596) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638249700) (lf 15435874390) (lf 15638249700) (lf 15638249700))) (node (node (lf 1433739) (lf 3375485) (lf 7305703374689027883040) (lf 1433739)) (node (lf 1062946280693907620) (lf 116554004594712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1116998268757737526) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 114361558327376) (lf 1007667) (lf 1007667))) (node (node (lf 10256632915856673923090) (lf 10469212171) (lf 101166210383910) (lf 10256632915856673923090)) (node (lf 2031801) (lf 7822284264148849655836) (lf 2031801) (lf 2031801)) (node (lf 6241820701) (lf 8634031091878768312378) (lf 6241820701) (lf 6241820701)) (node (lf 140203773386943) (lf 8560027917512914272268) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 125351037042699) (lf 1044943977549987910) (lf 12819095707)) (node (lf 14161633475) (lf 102260353220648) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 704584) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211559) (lf 6494001592850987663380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899282961) (lf 3408215) (lf 8560181045397803286550) (lf 4899282961)) (node (lf 57727112241189) (lf 94562832187416) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 8265096202707324796972) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 9371999954911015813216) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 663569) (lf 9060401163) (lf 7969885240535582031904) (lf 663569)) (node (lf 11879702695) (lf 1053965465221333016) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1008922871206674486) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 1103509466550960216) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 327691) (lf 8560226090190170095654) (lf 5972959257)) (node (lf 102816283967642) (lf 8486457122796149047324) (lf 102816283967642) (lf 102816283967642)) (node (lf 17114587295) (lf 136351925076026) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 1117004865827602443) (lf 7674737351848366751806) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 136347495497768) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260004) (lf 8486457149184428113996) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522861) (lf 999900282278887444) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155085) (lf 3506533) (lf 828755800259641370) (lf 1155085)) (node (lf 102815948431523) (lf 125351036895256) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 8634085127377715462188) (lf 14966972615) (lf 14966972615)) (node (lf 15906726093) (lf 139653681234026) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 116553869885451) (lf 828759099465662500) (lf 10134659219)) (node (lf 106114751783085) (lf 918820090991149084) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 1144037459110920246) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 8191020978444014092300) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 1144008872681259052) (lf 891813893100847152) (lf 18143888236565)) (node (lf 140200686117039) (lf 128653330300956) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944727638820388896) (lf 116561118134336) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244303) (lf 8781650055176219508748) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 704523) (lf 1044953867785797700) (lf 2617548835)) (node (lf 5436416071) (lf 704552) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 136353133035596) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 8781587009179482718228) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 6051252714582900473878) (lf 286725)) (node (lf 11208532131) (lf 1053965467436007520) (lf 8191291226307494019142) (lf 11208532131)) (node (lf 5973286981) (lf 1035953265466703912) (lf 5973286981) (lf 5973286981)) (node (lf 127008828350631) (lf 14227783764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 7674611231267590848538) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 102260353220632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 8634103141776224976940) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 1103463281961631756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 123154631229464) (lf 8781442902787499622436) (lf 12013723795)) (node (lf 864788446912544912) (lf 1053928081825529884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 1144039658134208566) (lf 48933972287513) (lf 48933972287513)) (node (lf 206716307046488) (lf 6124994649384040972300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10478164982626875818004) (lf 116557561364534) (lf 7305766433879904206896) (lf 10478164982626875818004)) (node (lf 1144019871287689390) (lf 837764092583575592) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123709958062288) (lf 1144019866924793920) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195157) (lf 6272568606372032331796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3211591) (lf 7305658333195195957270) (lf 1335431)) (node (lf 6778298373) (lf 16644137080) (lf 6778298373) (lf 6778298373)) (node (lf 129206375243971) (lf 11543167020) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500754985) (lf 139652204838996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 3539315) (lf 8191093047033168429088) (lf 385035)) (node (lf 97318390292645) (lf 5771952152) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 12482723894) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712696983726) (lf 1103490771363348516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848892909928580) (lf 837755301926486044) (lf 8191291207615796346916) (lf 954848892909928580)) (node (lf 34638307581975) (lf 954848888547098652) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966939803) (lf 1026922976333332538) (lf 14966939803) (lf 14966939803)) (node (lf 2007277) (lf 7453178237092054122508) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 12482723851) (lf 1044939579503476798) (lf 2080595991)) (node (lf 106115624272032) (lf 112155286749224) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789603) (lf 1008918473160097864) (lf 15369789603) (lf 15369789603)) (node (lf 3391773) (lf 7305631310497920057364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 1044936278686892054) (lf 4630618117)) (node (lf 10847144907794660253730) (lf 94560953106456) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 130306155323595) (lf 94563771940908) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930565173291) (lf 8486529217773582450784) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433759) (lf 3506557) (lf 972878685319921696) (lf 1433759)) (node (lf 3288719403) (lf 14227767320) (lf 3288719403) (lf 3288719403)) (node (lf 12544200348022960848916) (lf 128649974579254) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023669) (lf 127555697860712) (lf 2023669) (lf 2023669))) (node (node (lf 86871553228934) (lf 105562176487464) (lf 999900283486847014) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 9371810766343270563868) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701903) (lf 12482953274) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148553160883421374) (lf 7305676342096147333132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 136348502523976) (lf 1044949475108126800) (lf 8191210140627843104918)) (node (lf 55530236715075) (lf 1116994970222805032) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134568226422340206660) (lf 15033172040) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3457321) (lf 8560036929110215540756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728962052) (lf 3277151) (lf 8191327228716233981974) (lf 1188989886728962052)) (node (lf 57727649128485) (lf 1053936877918584856) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 9150539918246993887276) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 126459138850916) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 94560952975371) (lf 8560226086891635212320) (lf 11879456909)) (node (lf 16040452267) (lf 1144039658134208536) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 1144030862041055286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404098780955983101962) (lf 918828887084204043) (lf 891813892698193962) (lf 10404098780955983101962)) (node (lf 35738356211743) (lf 1053928081825906716) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690051105) (lf 1026926274868215872) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 936825693676273676) (lf 3260681) (lf 3260681))) (node (node (lf 106113677893777) (lf 1053958868151468043) (lf 909835981346619460) (lf 106113677893777)) (node (lf 12027736550504854511682) (lf 13690830888) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273252903) (lf 8412724216084984234060) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 936830091722784788) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 7969714098252183502870) (lf 548875)) (node (lf 11476983971) (lf 1117015861950873696) (lf 8560262136579375169606) (lf 11476983971)) (node (lf 7047159881) (lf 1144039658134208552) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 123159530176596) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 3457387) (lf 972878684917268506) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 12482723864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396576851988690042896) (lf 126455380754476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438291535) (lf 134702523645972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 128649974185995) (lf 936849888569327652) (lf 7748434236364146507923)) (node (lf 450611) (lf 774704901438930972) (lf 450611) (lf 450611)) (node (lf 66526963769369) (lf 1117021358502264886) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 675616914483101708) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223397517) (lf 125351036895243) (lf 999895880608284720) (lf 88521223397517)) (node (lf 1144019321196232862) (lf 954857684640038952) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709555343520) (lf 123158187999296) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8560036930209727168534) (lf 1597579)) (node (lf 94569074278532) (lf 774704900767711256) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772246211) (lf 837764093523214380) (lf 15772246211) (lf 15772246211)) (node (lf 57731139051561) (lf 15033172054) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9961593105864873607178) (lf 3424633) (lf 7305658338692754096160) (lf 9961593105864873607178)) (node (lf 130303739125925) (lf 589848) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 954868679756480566) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 1103490771497566246) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558702747780) (lf 954848892238331932) (lf 828755801064947750) (lf 116558702747780)) (node (lf 11437512784544503578646) (lf 10469425180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14899822746) (lf 1144016568389795898) (lf 14899822746) (lf 14899822746)) (node (lf 14093884496544902529118) (lf 6272613637970259607564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596055) (lf 112155286896651) (lf 118759604551748) (lf 6375596055)) (node (lf 4765294659) (lf 125351036895272) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1008922871206674504) (lf 15772442819) (lf 15772442819)) (node (lf 3211553) (lf 8781370836397368541204) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 936831191234412566) (lf 11074117765)) (node (lf 95668720124038) (lf 116553870016536) (lf 95668720124038) (lf 95668720124038)) (node (lf 129756332400842) (lf 8265060173910305767468) (lf 129756332400842) (lf 129756332400842)) (node (lf 109412288176133265261412394) (lf 9371972933313251541088) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 3408255) (lf 891800691847757856) (lf 1187857)) (node (lf 3154468903) (lf 125351037157400) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 1008918473160097846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023651) (lf 134704670638148) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 9060401192) (lf 936839987327434790) (lf 1677910037)) (node (lf 105015911276715) (lf 1008892084880998428) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932668928030) (lf 9371954898024021098554) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777241) (lf 112159514869836) (lf 1044957171689521246) (lf 53328528777241)) (node (lf 55531042054213) (lf 112155286896680) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422339960868) (lf 1053968763756265544) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3309867) (lf 7969786154746709934100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3440993) (lf 7010483408616565243930) (lf 221195)) (node (lf 1400875) (lf 102258474139672) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1035922479141011500) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 9371999957110039068772) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027202705) (lf 9328574488) (lf 828753601907441700) (lf 14027202705)) (node (lf 1450033) (lf 1117021358502264856) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 128649974693942) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 828743704692031500) (lf 8523800663) (lf 8523800663))) (node (node (lf 102814874558611) (lf 94563771711499) (lf 891806189405896746) (lf 102814874558611)) (node (lf 69823216705591) (lf 8486511165991677591580) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800609) (lf 1144019866924679232) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 864779649745649808) (lf 14228217940) (lf 1044943972181000260) (lf 864779649745649808)) (node (lf 126457193447558) (lf 1026937269984591912) (lf 126457193447558) (lf 126457193447558)) (node (lf 108203214782563297027211302) (lf 8634103159368411021388) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506485) (lf 7674737328758622568468) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 9518817198302440800260) (lf 3522881) (lf 6493992586751244533782) (lf 9518817198302440800260)) (node (lf 15235113123) (lf 15436144742) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 16643981352) (lf 58829174300739) (lf 58829174300739)) (node (lf 9076843046387410583718) (lf 125358553464916) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 7674737332057157451802) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 105558888153112) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751244) (lf 136350985551916) (lf 123159329751244) (lf 123159329751244)) (node (lf 140203773485287) (lf 101165137092630) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46731190542357) (lf 136348502523928) (lf 891802890871013412) (lf 46731190542357)) (node (lf 12550824099) (lf 8412490002516081475612) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007636) (lf 864793387868880954) (lf 136354476007636) (lf 136354476007636)) (node (lf 1121530463204868280) (lf 8781325796003048243212) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 87971467575436) (lf 442379) (lf 7969930285327948841008) (lf 87971467575436)) (node (lf 175926223028256) (lf 1035922479140667432) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 9371972915721065496640) (lf 6778806339) (lf 6778806339)) (node (lf 3408153) (lf 6125012668180596998164) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7969786155846221561878) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 918820090991050776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 9371783753541599313964) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 15301640278) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 3539321) (lf 8560036935707285307424) (lf 1433745)) (node (lf 130304007577741) (lf 1035940071326973976) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995625029) (lf 1035933474257109046) (lf 51132995625029) (lf 51132995625029)) (node (lf 974899) (lf 134701986119728) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 1026906486276390940) (lf 7969786164642314584102) (lf 47832447000599)) (node (lf 1573049) (lf 102265050841116) (lf 1573049) (lf 1573049)) (node (lf 6510321741) (lf 112162668904506) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 6125057699778824273932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819112095) (lf 9328836680) (lf 936857586492899398) (lf 12819112095)) (node (lf 13624729795) (lf 136347495350312) (lf 13624729795) (lf 13624729795)) (node (lf 59930430972003) (lf 1117009263874179144) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227941) (lf 7305649324896429572116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3490133) (lf 7674737329858134196246) (lf 1368199)) (node (lf 1035923583015338118) (lf 327704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129756332400780) (lf 9150503889449974857772) (lf 129756332400780) (lf 129756332400780)) (node (lf 130307900334283) (lf 9371981940512506298464) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5435957261) (lf 9059893259) (lf 1044923081460056096) (lf 5435957261)) (node (lf 7449468967) (lf 139646433148952) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1117004865827602486) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 972886379418288198) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 126453166161960) (lf 7969885243834116915238) (lf 5972893719)) (node (lf 104466155454634) (lf 8412634117704157593628) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321375) (lf 126456320278586) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1053954472319729740) (lf 972881979022803006) (lf 53330676293657)) (node (lf 1630279) (lf 125351037042728) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611234) (lf 16643981384) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3440941) (lf 891813891221798932) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1269899) (lf 3391845) (lf 6272640667264605274138) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 116553870131224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1144008871808516140) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 136354877866086) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 4832034827) (lf 8560036937906308562980) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 85765531172892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348761) (lf 1053965465221333046) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1053936880133685292) (lf 8560181056392919564330) (lf 12550627475)) (node (lf 106115691405487) (lf 125354795368476) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738600517664) (lf 8265096213702441074752) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326221) (lf 8781541968785162420236) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453079184) (lf 125353654517846) (lf 999913472794427460) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 123151745466408) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726957799) (lf 126457528238156) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8560027923010472411158) (lf 1335429)) (node (lf 3020234789) (lf 15704612970) (lf 3020234789) (lf 3020234789)) (node (lf 12175328513094792527882) (lf 918828887084285996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500755045) (lf 126458065109076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 3391859) (lf 828752502127362080) (lf 139275)) (node (lf 11068262641749675245580) (lf 12885426200) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123159329751184) (lf 954865381221548086) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773485231) (lf 972862190162477082) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980732527781374738436) (lf 774704900767711243) (lf 7674737337554715590692) (lf 83418980732527781374738436)) (node (lf 20669939732) (lf 837755296490635292) (lf 20669939732) (lf 20669939732)) (node (lf 16644833497) (lf 8486367067296275890234) (lf 16644833497) (lf 16644833497)) (node (lf 1007725) (lf 6493947545257412608012) (lf 1007725) (lf 1007725))) (node (node (lf 2214846491) (lf 918836587893719098) (lf 891817192172601406) (lf 2214846491)) (node (lf 106115691323553) (lf 1144008871808172072) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459523) (lf 9150639008433912496192) (lf 7181459523) (lf 7181459523)) (node (lf 3244315) (lf 6272613642368306118676) (lf 3244315) (lf 3244315)))) (node (node (node (lf 303109) (lf 3391821) (lf 909828289865531414) (lf 303109)) (node (lf 56627600613411) (lf 1035913683047514136) (lf 56627600613411) (lf 56627600613411)) (node (lf 59928820162629) (lf 8633941012189639344172) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 15704342614) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 3391869) (lf 855785095008075808) (lf 1695883)) (node (lf 1062946280693907596) (lf 1008922871206674456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132995510293) (lf 1144019866924613686) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 134704671424600) (lf 811091) (lf 811091))) (node (node (lf 10256777031044749778962) (lf 10470121500) (lf 891813892429758502) (lf 10256777031044749778962)) (node (lf 16644571321) (lf 8412580074508629049372) (lf 16644571321) (lf 16644571321)) (node (lf 6241755165) (lf 116560715481146) (lf 6241755165) (lf 6241755165)) (node (lf 140204243271902) (lf 828753600296828940) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579355) (lf 126452897726536) (lf 1071965575314260038) (lf 14966579355)) (node (lf 15235375299) (lf 1008908577555300392) (lf 15235375299) (lf 15235375299)) (node (lf 59930430971973) (lf 136347495612488) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899282969) (lf 3490135) (lf 7674755344256643710998) (lf 4899282969)) (node (lf 3288670247) (lf 954857684640038936) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 8412670155297269645356) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 136354475212896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 85770966892568) (lf 8191246169420499304480) (lf 3288604689)) (node (lf 12819243183) (lf 15033171992) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 1026937269984591926) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 1044953869060997208) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421454868) (lf 1138728) (lf 8781695105466144456742) (lf 10330573015638421454868)) (node (lf 855786745484361882) (lf 8634031075386093895708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621381278) (lf 139650460008506) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 116557561380948) (lf 7969885257028256448574) (lf 87046201075363972919787536)) (node (lf 12027664488512367419458) (lf 954875276826345512) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1099008067021611172) (lf 8634031101774372962380) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178801) (lf 1044936278552674324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 24740957921293) (lf 3539301) (lf 7010528444612839030810) (lf 24740957921293)) (node (lf 129204227498147) (lf 126450682740760) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 123156845821996) (lf 16040714439) (lf 16040714439)) (node (lf 15906726061) (lf 9372063010803357253738) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 116557561364504) (lf 792723698934480932) (lf 10403094675)) (node (lf 106114751766673) (lf 954848888546983964) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1035953265466703926) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 102258474139659) (lf 936849889374634032) (lf 18143888236557)) (node (lf 140200686117023) (lf 9150638988642703196188) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179345) (lf 9150539929242110165056) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 5682272796012252938260) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 1138774) (lf 7674755370644922777670) (lf 2885984291)) (node (lf 5973286983) (lf 1026943867054456872) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 139651667968076) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 8560262109091584475156) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 828750302432985110) (lf 548869)) (node (lf 11476967587) (lf 15033491552) (lf 8560226107782356140102) (lf 11476967587)) (node (lf 7047028805) (lf 1053967664244621352) (lf 7047028805) (lf 7047028805)) (node (lf 135805726941383) (lf 1117009263874195540) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3359083) (lf 7969759136447480545306) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 1008908577555300376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 125355869110316) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1103490769752735756) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 125353386082328) (lf 855785095276511268) (lf 14161207443)) (node (lf 105564995960976) (lf 10469310492) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865689) (lf 15435874358) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456473) (lf 6272568601973985820684) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164980977407000588) (lf 9328836662) (lf 891809487940780080) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 864785690750451752) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976446263456) (lf 8412724209487914467392) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227925) (lf 828744804740546580) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7674593214670058078230) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 17046683659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 1116987273641377836) (lf 15772262603) (lf 15772262603)) (node (lf 57731273269289) (lf 9372062998708729348180) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385055) (lf 3252619) (lf 8560027928508030550048) (lf 385055)) (node (lf 97318390292621) (lf 123151745351704) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1116994970222805046) (lf 5839151171) (lf 5839151171)) (node (lf 1076488969238724782) (lf 972867687720615972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 116558702747794) (lf 85771235688476) (lf 8560226089090658467876) (lf 116558702747794)) (node (lf 65424633159703) (lf 1008892084880850972) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161633435) (lf 1035930175722291258) (lf 14161633435) (lf 14161633435)) (node (lf 1999084) (lf 7674539165976971395084) (lf 1999084) (lf 1999084))) (node (node (lf 4228112411) (lf 12483387450) (lf 1071961177267748926) (lf 4228112411)) (node (lf 106115624206496) (lf 116553870131240) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772475619) (lf 13690830920) (lf 15772475619) (lf 15772475619)) (node (lf 3440925) (lf 7674566191972782178324) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 7969849206241004863510) (lf 2483200005)) (node (lf 10847144912193109426215) (lf 102258474024984) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912724082829) (lf 1008900880974020652) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 8634103170363527299168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 3539325) (lf 1044936279357980704) (lf 1695903)) (node (lf 3288719399) (lf 1117009263874179096) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429617172) (lf 589878) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007267) (lf 972881981371777086) (lf 2007267) (lf 2007267))) (node (node (lf 10134634630) (lf 9060286504) (lf 1044936279760633894) (lf 10134634630)) (node (lf 11585104751532957909018) (lf 918820090991411228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 8412724206189379584058) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 954875276826345483) (lf 999917876880851032) (lf 1318945)) (node (lf 55531042021443) (lf 954868679756480552) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422340206628) (lf 1117015860944044104) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162411) (lf 828755799856988180) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989886728962064) (lf 3318163) (lf 8560289131788860375062) (lf 1188989886728962064)) (node (lf 7046766629) (lf 11543085080) (lf 7046766629) (lf 7046766629)) (node (lf 6375989319) (lf 9371900847131911159852) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 9371981942711529554020) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940557) (lf 94567328481304) (lf 8560262115688654241824) (lf 14026940557)) (node (lf 12819226791) (lf 15435874328) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 123151745466422) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404224882845061103626) (lf 954857688062918700) (lf 909828291207708714) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 10469687324) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 1053947873035092032) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 972854491232108556) (lf 3293449) (lf 3293449))) (node (node (lf 123705863938193) (lf 1053958870366240852) (lf 936857579513495620) (lf 123705863938193)) (node (lf 127007486173379) (lf 1117004865827602472) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 8634085144969901506636) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 972858889278619668) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8560009908611962896406) (lf 286739)) (node (lf 12013854883) (lf 15301640203) (lf 8191291228506517274698) (lf 12013854883)) (node (lf 99135754527527676485877828) (lf 15435874344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266394310) (lf 9150593983432754987092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 3539307) (lf 1044936278955327514) (lf 112710479093893)) (node (lf 1417261) (lf 1144016568389681176) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 128654404042796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503516619794991923246) (lf 1103490770289606676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 128652189450264) (lf 972878685588357156) (lf 1220629)) (node (lf 483379) (lf 6862963500321660567580) (lf 483379) (lf 483379)) (node (lf 66526426767385) (lf 16643981366) (lf 66526426767385) (lf 66526426767385)) (node (lf 1121531563521933528) (lf 7305586270103599759372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86322065875085) (lf 125353654517814) (lf 7674737344151785357360) (lf 86322065875085)) (node (lf 1581121) (lf 94563771711528) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 9150593972437638709312) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 7674521155976508391444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3408201) (lf 6494019608349008805910) (lf 1335443)) (node (lf 125355869642914) (lf 85765531074584) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634004080183119200394) (lf 8412553061706957799468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 1117015860944044118) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 3449251) (lf 7674593220167616217120) (lf 1187979)) (node (lf 130303739125901) (lf 136347495497752) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 105558888153142) (lf 1728707) (lf 1728707)) (node (lf 1007735) (lf 972868787232243750) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 85771235803164) (lf 828759099599880230) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1144000075715231772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14094516378) (lf 7822338323837052616762) (lf 14094516378) (lf 14094516378)) (node (lf 14093884496544902529086) (lf 7010483400919983849484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 116553870278667) (lf 122058139484228) (lf 6375858207)) (node (lf 5033730115) (lf 126450682740776) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1035944469373550664) (lf 15772442787) (lf 15772442787)) (node (lf 3244321) (lf 6493992585651732906004) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 972859988790247446) (lf 11074183301)) (node (lf 1035923583015338118) (lf 5771690008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260748) (lf 8412634126500250615852) (lf 114362968260748) (lf 114362968260748)) (node (lf 109412288167125515646877738) (lf 8634112177562782056544) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139277) (lf 3441023) (lf 936836688792551456) (lf 139277)) (node (lf 4228243499) (lf 128649974693912) (lf 4228243499) (lf 4228243499)) (node (lf 134154714497172) (lf 1026932871938015286) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023635) (lf 134705744511044) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 5771689995) (lf 972868784883269670) (lf 48929945346069)) (node (lf 105015911276699) (lf 1053928081825792028) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382309134366) (lf 8634103149472806371386) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3252619) (lf 792710504794947596) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732817) (lf 1008918473160097803) (lf 1071984267011932264) (lf 35736342732817)) (node (lf 55531042086981) (lf 116553870278696) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 15435874376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326251) (lf 8560081965106489327636) (lf 3326251) (lf 3326251)))) (node (node (node (lf 352267) (lf 3490145) (lf 7305631313796454940698) (lf 352267)) (node (lf 58827831877675) (lf 105557411676184) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1053936877918928940) (lf 14027448519) (lf 14027448519)) (node (lf 7315742797) (lf 136354743648356) (lf 7315742797) (lf 7315742797))) (node (node (lf 936845490254913676) (lf 102263909990424) (lf 7305658340891777351716) (lf 936845490254913676)) (node (lf 26941189365801) (lf 16643981336) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106603545) (lf 704566) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537361555) (lf 94567328825388) (lf 972870983906525226) (lf 10537361555)) (node (lf 96111964126363120197550110) (lf 8634085118581622439964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555735073) (lf 112163071557696) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 7969885229540465754124) (lf 3244301) (lf 3244301))) (node (node (lf 1008894837821505680) (lf 1144030862913814612) (lf 1071965570347876420) (lf 1008894837821505680)) (node (lf 126457663250566) (lf 1053958868151468072) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407277777123) (lf 125358016593996) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 7969885233938512265236) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 828752501456273430) (lf 1106053)) (node (lf 8338730055520019054755) (lf 15435874315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 17046683688) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870068535266164902) (lf 9150611997831264501844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7674755346455666966554) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 1026926274868150296) (lf 59926403964965) (lf 59926403964965)) (node (lf 1008921229322190992) (lf 139649520484396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407411994831) (lf 134700241289238) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704458261) (lf 139647037456408) (lf 936838887815807012) (lf 5704458261)) (node (lf 12550824083) (lf 8633850931400998748188) (lf 12550824083) (lf 12550824083)) (node (lf 15034163412) (lf 7527136375461634375738) (lf 15034163412) (lf 15034163412)) (node (lf 1040507) (lf 6051225687487578062860) (lf 1040507) (lf 1040507))) (node (node (lf 86321998758028) (lf 1138742) (lf 8560226095687728234544) (lf 86321998758028)) (node (lf 175926222913568) (lf 1053936877918584872) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 126456722931776) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 6272586620770541846548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3244363) (lf 855785094336987158) (lf 1089541)) (node (lf 125355869642884) (lf 954848888546885656) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458688581) (lf 7527136367765052981292) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080093924) (lf 1144039658134208598) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 3187075) (lf 7305676353091263610912) (lf 1695889)) (node (lf 130303739076749) (lf 1053954470104891416) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076869) (lf 1053947873035026486) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007715) (lf 16443179076) (lf 1007715) (lf 1007715))) (node (node (lf 47830836371475) (lf 1053928081825431563) (lf 8560081975002093977638) (lf 47830836371475)) (node (lf 16644571321) (lf 9371783744745506291740) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 9371864826031473524794) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 7453223273088327909388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966595743) (lf 123154362794056) (lf 972886383511928902) (lf 14966595743)) (node (lf 14161600707) (lf 864793387331960872) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 123151745466440) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309861) (lf 7969732111551181389844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3539285) (lf 7969885235038023893014) (lf 1630343)) (node (lf 26940786663461) (lf 94561624227864) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 9371864818334892130348) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 128657893703776) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 270353) (lf 9060024331) (lf 7453376406470775062560) (lf 270353)) (node (lf 7449600047) (lf 1026943867054456856) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1144026463994478646) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 972888578441543754) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 128652189450280) (lf 8560181054193896308774) (lf 2214797333)) (node (lf 104466155454618) (lf 8486421093999130017820) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862863) (lf 9371981919621785370682) (lf 140202833862863) (lf 140202833862863)) (node (lf 3449251) (lf 101164465553420) (lf 3449251) (lf 3449251))) (node (node (lf 87045020344130017658339344) (lf 13690830859) (lf 999903577189679166) (lf 87045020344130017658339344)) (node (lf 47834058006599) (lf 128649974579240) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 17046683720) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 936849887495585812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1400971) (lf 3424613) (lf 828753601236353050) (lf 1400971)) (node (lf 102816082665643) (lf 5771804696) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 8412724198492798189612) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 139653412798566) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 112155286503435) (lf 8781397866791225835556) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 837755296490520604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 15033172022) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114800375) (lf 7674512144379207122956) (lf 17114800375) (lf 17114800375))) (node (node (lf 6862900449933387776138) (lf 11543085067) (lf 855785096081817648) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 9371972895929856196636) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600452128) (lf 8412670166292385923136) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453062800) (lf 128652189450326) (lf 1044949469739221060) (lf 1008911880453062800)) (node (lf 4899528773) (lf 125351037157416) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 128656551526476) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 7969930269934786052116) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 6494001593950499291158) (lf 1597573)) (node (lf 55528357437477) (lf 1117021359509012586) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893214411) (lf 954857684640120876) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498697) (lf 128657088397396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 3424627) (lf 7305649331493499338784) (lf 253969)) (node (lf 11068532859376786292772) (lf 1144019866924613656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329734800) (lf 1008908577555300406) (lf 123159329734800) (lf 123159329734800)) (node (lf 140203773452495) (lf 101165808181280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 774704907143184412) (lf 7969885242734605287460) (lf 117108525670547)) (node (lf 169328146415636) (lf 864776894657511452) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354476007636) (lf 105565599039546) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007709) (lf 7010456379322219577356) (lf 1007709) (lf 1007709))) (node (node (lf 2214846487) (lf 954865381221548043) (lf 909831590682116158) (lf 2214846487)) (node (lf 106115288670369) (lf 102258474139688) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 136352327729216) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 828750302298767380) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3457357) (lf 936849887629803542) (lf 565253)) (node (lf 56628540153895) (lf 1053928081825431576) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 105564659515436) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644907238) (lf 1117021358502264918) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302663) (lf 3416479) (lf 101165807730720) (lf 1302663)) (node (lf 1062944631225090188) (lf 1026937269984591896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544200349672429731908) (lf 5771952182) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 811059) (lf 118759604838488) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291973655) (lf 9060139048) (lf 909828290939273254) (lf 10256777044239291973655)) (node (lf 16644571321) (lf 8486367050803601473564) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 9150539925943575281722) (lf 1826911) (lf 1826911)) (node (lf 140204243271870) (lf 8191102043237306908684) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095703) (lf 1105992) (lf 972888582535184458) (lf 12819095703)) (node (lf 1017928978064261315) (lf 1026922976333217832) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 59930430971941) (lf 1026943867054456904) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 7010510426915794632724) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188972293469110276) (lf 3178841) (lf 7969930271034297679894) (lf 1188972293469110276)) (node (lf 57727649128487) (lf 94563771711512) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 8486457131592242069548) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 139653010145376) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 85771235328024) (lf 8560181050895361425440) (lf 5436088337)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 1053958868151468086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 139647305891880) (lf 7305703380186586021930) (lf 1269787)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 918839882200711232) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1044936278015803404) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910173) (lf 1008922874092453972) (lf 8560181067388035842110) (lf 106113677910173)) (node (lf 12027736546106405347394) (lf 1008918473160097832) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1892455) (lf 116561923440716) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 1071957876316946452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42334217805837) (lf 3359079) (lf 765696603612069914) (lf 42334217805837)) (node (lf 129205167038635) (lf 442392) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 9150593961442522431532) (lf 16040845519) (lf 16040845519)) (node (lf 15906676941) (lf 139654620758136) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 9060401176) (lf 7305703376888051138596) (lf 12013707411)) (node (lf 864788446912544912) (lf 85767678656540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1053967664244621366) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264484952) (lf 8781316788803793485836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15944730714125) (lf 102263909990454) (lf 972878686393663536) (lf 15944730714125)) (node (lf 140200551866543) (lf 136349911810076) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179297) (lf 1008911876090413120) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 5903633724897170210836) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 136348502523990) (lf 7969903275824812474438) (lf 2886000675)) (node (lf 7047028807) (lf 1053965465221333032) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 1008922871206690900) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8560289130689348747284) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p38614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc3a7536982a24da29d2c77701594e8e96b8244a7430314354489d917e2274361539f8b0612729cec259007a017a9cdc7630fc14e660a880d704ba0b1c3e05397807e101c030539587220be2987c56b091d4b960cd80b3018a1cac1b8838f060d1f0698788670f82090c007800525c94c3e3b38791261d4c069808246900f224c4035393851e0bfa9c8c8670f994e3e07d938d80a607040a2538b87360cfa9c2c05301f64e1240fc8a7103d4e2610382bc828f014c0a3538780a64e160d98144905b202c416538387320c1a938c19124e11d563aa80aca7030134155820704594dfe9ae8396a6fb4ce40eb537b86760e929a0c04f26814de637e833aa6ef03ec0a153758ec61dba9b9c0f7027509c61a18270a59301549645367818a4d9a9b8c06f04e14dbe1798396a6db0d8c1c9536b919a1fee45f87faa6d3035c0cf81d702761e343d7536781660c1a9b2c0e9060d4d8e425880b0ee94d863e688670ee54d7e16d8306a64301cc07282b126414d76456881096bb4d74089811716b94d765618119147d4d6e16d824ca6b31c049abc723115622fc45e426b84d61fac3e2c8990f894d5602980fb028d1d663ac8854a5930b6c9645353893e15d29a8c6e30e0122b645788aca69f1dfc056485d90ba21c4468484f917e213a9a6c14b06392036187831c8ff30e4c40687f8a69707a41d347318dda150c3985349861e0c6a9a3c31106da0d1a966c0e32599232646588c925811e163c288b90ec14d1623980caa68706ec1c65341840a08b20a1c053037e050a998c30f26614cfe3be87bf015a1a3412452ef815a4bbc3e447c7916e1f1a99ec1ff0bce09223dec8a70f794cee0df8148a6731ebc3b1c8a70ec505260298148a64b09749925337871e0be299ac15103ad4cce056930302814cc618d92ab068d4cbe46587f8a65b03ac2c181f4a657031c1c6532986364c9e95f8700a6171f2498582f6a64b00ec02f476d91721db2968d2d105ed48fe3618723247e226a3aec75d0e614c8e3ae92c0a643013404a531f80de07fc98a82730f764c7645c87c8a6034c043de52fd83d20ea23dcc0ad01061d563bb88b70ed51d4e41680ad0eaa1e023a4c7b90f821d243a9875f10564bf2413c77b01591d3e05687770ef61d243a7875f104e4bf697e8062a6370eb405683df0ef64c664538826a62f1f04433882aa62b07fc12253138762136c1f25311982209bc5e1530f80be000c09d530d81020bd43b6930b91721f7a984c079260f11b40655305a60602b297fd2ff01591e36453878ca6071e34980c8a70ef54bfe3be926702751f8e3a987e2a5fb001c1ef52cd80e606449664789916e1e2297dc03d01ae054497cc05f259f02b4967875ea5ef0b9c97ac05504991e7e449879ea5c34b843dc52f3834a04ea978c8b70f711e6e45c879a904722dc41152ef91721de2976c77901594bae3d581d8a5d30e3416e83a8a5cf03ec0a1478f8f1e224c3df52e58276017c971c78925c322dc3af52df91721e1211bc077046d4b763a987c0a5b72334444c8bf11114b6616e80e506054b5e3e080ad0ea61dfa11bc2e3051108be117801d046d4b560ff8242a5a70bd4968c0ad0fba4b3e45b8776a59b012c04a52cb80aa0b9c964c205049948b6371872f24561bfa45dc01f006608b23aec8c90eba1fde45d8722870f1b8c9164385870e03141c2475b8eb61fda955d2ab0ff14b1e10782110db11d663ac88b2a58b1b7c39352c381121152960c6e3255d4a7694e87f8a57f22ac3f3c8bf0fcd1d5e456875710220e4a95ec2ed07254aee3a4884309194ae6064855c901b1d7440652b7809a08c295ac6ef0e614ace0ea8394a56320343f8c8cb0fe14abe38b87308fd31fa41ca875710214ab646492ab91961f92954c31d24b71c8c92d87e8a54f04d419652a5861a08fc195489f913e1b0a951c7a710a322bc42852a18dee1cfa94fc13502b91e5e3ac8796a53b232c454529b83d2163294cc7570fea0cb294bc84d10b3232c42c529586ae0d6418a8286a5271e9c948c8af0fd116c601780310b614a3e04481e703294a3610a82e5050d4a2e0f2808903294a2637a84f5026a1382943c2e305094a161708286a50719ec940c427089921b62b9849f915a22bc4364495892a02dc24f527f8dba132a93ec6ef06ce0caa93dc4eb24f3128c25f52778412081c1ad527586ae0d6c03b820705c60a1a939c37906ad49c607d8122a4df048c0178232a4db0bdc3dc88b70fb949ae05b80c703dd0fa602b83e8a4d320a4933c8930f1d49961f592638be217ec36c5261817a030c01a525f8b9a4976391887724b722bc460420b8412082c36c525980ae11d41f452578e1a147a430c47f019507de45b886083e307dc05981f08e2b1b6c38a52558db61bdc38952538b024946238849ca49f03a4926c39f060d492e37b86fb0c6d492616f86aaa48f11bc24e524588de0fa2921c6e90a1a1c0a920c6c90e4d48fe46588baa47b194c91dc2e5051148e61068284a46f1c042e39235915621d645f8874a4671b24918c6830e4d48be3058254a45b1c04397922b915248a646588c8a44f1b9c27d8702a44b1b4c36786150c1e0ba41265221a4423834911c4ed1c59488627984ff1c09487e3748702a43b12ac2568034a4371c0c90cc6b50635485e38d831106c20d1212ac20d05c2095290ac23f04d5) (ReplayFast.packedGroup 6 0x51961bb80caa8c70b740e193f290c3070c43047b583fa09cc3da8226a8c30eb41ee545f8cfa0afaa2ec03107d1516e0ec808328b31db43d6544d88fe513240cc47b07e10ece1d9881890c30bac430545788f60fbaa2ac5a10ccd514e9d4848aa8a34ce40ec544f88f60fa2a26c73b2865512e3cc8164a8930c3c1a25447a6924aac1a25445887e020aa21c0b501660e0aa20c5f707e150fe1058232a87b038c99842b7856e1c9aa1dd32f0fed50e62ef863ea86f20cc3c0875f105a018c00383dca4db49b4122543589b60502975c83325d550ce17586aaa86315f424e542f89760472985c0dd2615507ea0f8382a85b0094116542b83fe1f1c13a942986820e0a3e4c0d9058a01bc14980390f91509e3f182f8a84b177c1f85423841608d29ddc0d9058a0a449dd54218ea21f92a0fc2eb0e79507633e82baa83711f406553f58e7615729f1c67b0e4d4f3e39d82eb07154f2633d8c10a6170b1498553c586820e3c1c153bb83fa00f413993bf00bd4ec633e82bca7570e6c19a53a78e4620541ca53a58fe21f929ccc2c5052207f4985d30b04e51ed63da87caa61b0b1c12b80d300860a64986539581d6125a9a3c15125e54cfe386863ea663504424c5323809606449f15317a62e0f7a986c06b26191d5603587548ebb1c5c3ae531f85aa4cfa932c05724c94c4e03893a68ea711843a952fb833e4bea138c06f04e14c3e06d93cea56b1174987526f85924e52916c0712755232e16993c8918f118c98948c58e2e4c8a1c3c717070d230e027926e9183015c9fa48bf833e4ec245cc19f273122de22d93ba915f01ac9e248a7859a4c7a452c71b2661227e38d93469133013c11648978e2e48b244ac7172569193638c864c8c9f1c64327464b8e32192a324c7190c91058e0368162810b01ac042427380de09ca0b2c06d02c9059e0368166810301ac040441980e2106220bc071082d106e038841a810701ac041427580de09d220ec07108391cb638b872c868b1c6c1a2434b8e360d2a1a4c71b06910d1e38d83468e5f1c5c39747338e2e1cca449c8af113d1fd645787f490ef22bc43b4871917e229241ec8bf10791f4e45f87d28f4b22fc3d2474d914e1d323dac8a70f691e1e4538786906722dc9d24747916e1d1a40bc8b71065205640b88149007205c40147ef902e1fba3edc8170fb51ea640b87a890df21c4437485590e22152420c87110810ece44c83b2911b226444648839132220a41fc899107d20c644c883090f3226443c475191961d42443c8cb110d21fe465887e9017202c44b4869901621a2425c80b10952086405882090cf219c44a488590ce22123dbc8670f6d219644988648f63224c3d8474b91721d2a40ec8b910391ece45c87b28e47231c39148bd918a1c8a452c8bd0e45228e46187229143230439146c3914a1b0a44dc8a30d85206645086c28ea3226c36143b390320eca00ac75100291d363a680148e971d2c00a47478e8e00529bec0d726f950661a181a7059e0dba979c0f725e54f8623793e0a6b701549ad47318e2e1cc2946c07725194a1603b9284a50f01dc943524580ae4912929c0eb24a5026603980988baf1b742eb522f80aa48ba217c079085d094602a8250849f0154127425380aa094a146c07705190a1603b8284850f01dc143428980ee0a2291cc07724710a2e03b828a8e1f1b6c387523d80ee48f204bc073012d02560398094813701cc04d414580a605122eac6dd0ba9177636e85dc8bb31b742ec45db8dba176a268c6df09a1133636f84cc89971b7c26544cf8dbe133a388c6db0e211c4e36d871282ef01d40bb43ed80ae0fb21f7c05707dd49661da925884ab015412a54178cfe1c9a9bed37d00bd4b9e02992e6a82b16b401a54138fd61f5e44c87d6a64b0364992541188961c9aa07c1b302914f8e0718073012e48c404a47df8d060aea3e6c2c901ba0e4417a47c984e61f243e688b910ce1f7c3b982f501020e3c9f1540d84ae0bdaa05c68308994dce0d3832526e50fae011803107d550260db857f03dd501e2bf81f087e3015c1f8540581d61272a01c70d0a3950062bf81b70ab920264338808a07b44fc192903c9077202c41d53ff8ed61e6645b8798a7fb01ac0698299008602029fdc075037a4fca9fcc221246d4fde0d980caa5df4bbc13a523b80ee48ea9d0c47b0c311df606393a0815b1df405653f581da11bc06553f381da4fc623880ca8eab1d540424b31963a0d9c59853ef85be0c1a9f6c2dd07194fae14782f6a7d30e440eb52bb81ce06623bbc0ad25761dda9f3c8230ebd1d4e038875327794f963cd8824a7c705e40f653e180aa17fc1f753df886212623bcc0ad106a1de29d5c3b127554c0698080aca5ab0b3496a53dd81da4f629edc825106b22e441a53d980ee0b6406553d7815a1ddc45b875f00c600149d153d581d207ba981c0ad260604f29e9c0e527a3015416d80caa79f100424553c9834e01b49e453cd816e032418153cb864a1f029e4c0f7278f0c9499953c5807202123bfc0ad0efe4f0e43388950d214f0605b8306a77f1d8c3e553a781b211849d353bd88b20ec49ddc3fb07bd1dee3bd80aca7731d5404053b785ca1aa23bdc77b276b1d8c03147818f0202b29d9c72b06e54ec60a8813ca75f02cc9d6c0c506054eae323841c849b031405f824ca7531d8c42353a784d2)) (q (ReplayFast.packedGroup 6 0x4bd4aea80b900f201d4296852f0a7e1284af08553071a3e24471891906da3efc78f825d073e3f2a7c4c311252e280418e836d0fda3e2442a8155098157861888905063a1fb442a9549098224062808900920b241494b89f2abbf128c27784c0a52f14ec37a813509de045427092970981577629a88a0abb71304aecc31d2baf1fbc42b500180e601d40ca4f95895214ba780cf95064a3df480081811e01575605c8029028941a601c805e8bdf17bc36c4f9580e601d48348f9503023c62a1dc71b28760d2aae9c073003201dc01587272ba3532c15f55cf8ce209bc1a5864b2b9b22343ff55cb914621e42e24f9780e601dc03a8f1b20d606047cb54d388c2534aae3c019005608ca4eac32d0eb61c024e9c9d528aa274aaddc71b10e156ce50e867112f14a6638d95b29e5f28443368a1c9e3f01cc03a8f2f1e3d3e8637495c69e5f56ec7d0817f1e5d41b694c88ce9e3f3c7c83655c985660c0aae3c32d13231c0c3adc75b1169263e03c80770ce219d44c78990ab8b127422855c3861e4aa2ae0c53f06da23124c7d455131d56fe9d2832c8eb31d6426055bd817602bc1815515aa2a22827ccd533097d3c7e7cc81811e3d56ee0bd817d1ddd56e616d95aaab6f2fb45ee83cb179d56d63f3887105360c82ad9c67104de1fdc9978344ab63084c10a86d8ab5f1b6410a835aab5b01bc162934eab57081412755a98aba02cc24d55a788c20ec41f293db083956960fd8746ab4703dc98155a180e2118c419559f84d2451aacec2d3035e209aacdc04b01ca0a9c04c559983760d440bb559781d256560da80caab2703a4ac8c1b70195563e7eb84011fa5563623e83eeab170b64181558988de1262ac3c2d9054a56161038284ab0706d416e839d0705486e1ca880f10221f9c456921aab03188c30e8dc891932324454557fa46a1c02abec5930b9555eeab480cb00ea0d6aabcd357243d52fea5f83dcaaef3be40aa8edeaaeb0cd438954cf81d6038c77b433188b60feca6783e286530ca435a8330a6c30a4c9b05573881210048274f0f8bce3c3aab8c04f02514d86040936126e155be0d280f702c555b616e8382aad721bc45e542f809250baab4c07705c6032aab3c67b0cc51e1620284bb0f0a0182ab2c0f301ee3b823c2c78502394efe9df9370aac70a4cab0c1ff26e1557e05b80b50e761aa2aaec2fd0d06022c15e555b858a07f41488272aab311a42f083deaa7306e40818144a60b11d4a9c413f833e4c1409f555783760d441718382aaab0d449435553856a0c26072809886030c2405a8300aaa34a44408554f81260662aa6c3a928c61632aa5c5910b8d552625184e90981551e251954691a315d443788d0aa8f13a439884c110a2233a096c0fd02ed049e096801b024d5516171838aaa87154421755418952132aa9fc51309a154f623f86aaaa77039c24d5539876a0fc2a9bc31f0d7e172aa9ac0e7013154ce42a88bcaa6319b4a75552f909e21d42e286bd097d54b629c83cf088554ae25484ceaa530d8c1a45527812654960b88196aa470c341b3832c910f228c446864e8fa3221c3e855218ffa4a44406551f84fe0d6aa8ec5a10cc1546e0f483a4aa33109c294551782e214aaa8ac8510981544e3718702aa230b8c1c4550f91561c0aa86c6dd282d542e45684c10d661c0aa84c121099d541e2d285a30069541627f84c1021e066422a81c7090615eaa81c4a90a5154063678528a6bb4d741ca54ff83ce078406554fd8232061a3edc7db054153ee27694e8a9f3223445154f784fe198aa7ac7230d5e1c0aa79d3570dfd53c613f8354a9df0c3c1a554ed840e0a1aa75c07100de538aa74d3570e05539e39c8356a9cb22b438154e38b26193a9a1c2e306a24d0aa70c82b26324b74a6fc82700160912a6ec07108ca20caa6dc07301c6032aa6cc01b0459535e94580cb00e60652a2cc1d728b20202a6ac04f046551be075946ea9a70ec41ff94d187be533e9f38062a7e306dc07593f0a4d3136c463926902815336164839106dd532e36e8232a99300fc06c8269080e018aa63c5a70cc153161648391269e20241b754c381a610e40228754a98300fc1fb83df297f4f9c03054bda31646442029186a3170fdc1fe918aa9770b7ca5cc4730d4d52de0819386a96b1a0c22954b385ba0c0aa58c08128b20762a57c1ab064a04ea9ddc25d27760b340ff93250ebe4bc43e392d504ea0c9445254ad81fa06c40c58176a9570354022843f0109515633c9454a95305dc0858528a94f0c0ca52c0c90931528e0598302a82b03b4181520f8b5e5052900c4710ab9181e303845d08ce47f2303d20f08b64802300c6010c0e1b62a50d2cd0322012c15a92c50259527e16e8304a6e70ee41db86d8a5df01bc167834325dd4b869708244a33f0c949b9878f048540f681e919ea93b0b741cc9494a93711bc1f854998abe1272a4bc1fb273a4b84121549581da0c1aa36c0e928d9524e22e8832a923014c0df80caa91f16040fa548d805e048aa45c039080210fca44c06126eb4dd404154879096123aa42c67b0ccd520e2d085d4a9030b7c17f547f85be0c0a9fbc05327ed51f606281eca8f703b424c5479873a51de16e9364a8eb06d40f6547385a2209aa38c0e9093151be2c081f2a8db0e74183546b83860e0a92bc58324ad51a61a181a702c5519e1cc82dd060d) (q (ReplayFast.packedGroup 6 0x154127802b019525ce37d873c90a70f3442984c30d7a1b042e595e70639214e429885710f21fbca9b496f8d7e0c7a4b5c5930b8924e635986b52bb524d60da9568925f1b8c37f492d8a66551a492c1950326012c04c491f884e114a43fc68301260af2151c675043e0bcc151487386ce0e52135c91f134e01f4476826b12490cce89d83f7227909ae38d899712ba2864188823f04d60ccc4ec863b0e210cce5088a1912ba3cbc19988730442552a199ca19143a165c05e80bb0d4e1bcc4ae823f0fe221fc3a885e90bd61a2451492a106be0ccc26c89fc84d701cc03b8681057a0afc176821904d64d22492c0bb00564bd447680bd00f201dc492863928aa1a9c4cb895d1432287411f8927a25a44fc3239148924b247c05d802b25ea23b44cb895d143208fc8a3491f923e257450c86271385247e4d388ed2baa02ec05c891f0df21bec1c680bb00564bd405e807900ee28944cb895d145240f4315836d1422458ca2a8a1d0d52191c8d3491f8c3623b43888a251233257431789c2921f1be4388490191424a4418d48e7a5c2018a46fd033225e0c948bb407d934e23b44cb8901131201f446f896f11ce1c4c4ec890f12e9239e48f807900ea144c4b588e7094625fc94b490f8c8602f405d80b90df21bdc4b986ad071a25ec344836d234d237e47689892baa243c4978919127209bc03b88df026a40c248cc92f00f201dca2a89d9126a1c4c289892d11be249c09a83cd2071243e4768925131224644e6826f121e2764389851313a5276605e80bb00f201dc36686f90dee0daa4e9c02900320494aea80bb017201e403a8f970a5a0e342bf8f00921f01e403a89f711de14b429789e70a7e128494b890e92330db4477807900ea3e5c296852f140227bc29f84a1252e24624e6c0bb017201dc8b18f970719272629d81152bbd01f603e8a24936b1bcc2cb923e92f30d7c39f49318a660c441b69298920301f44808a24920b087c2e64901920a25e449888ef0db61c6c4f989dd13622404299807300ea0a6c0e38194936319ac393493191de2414497890511da01cc4b789dd136a24c44e6807f07923d5a4bfc53f0a5925e629f893d80f201d42964435886a3c4c2198f0c886b10d421c904c920b266448249258176248e01592f4920b265c03c807511de14b4297853f094225e449880bd015e01e40398077092e241449689df139226c403f84871e923d9413783cb12fd241649889230e3624142998924926302f4057807900e624f2482c905126124f624e844e924b54cc4929548853755ac2ba407d932e23bc4bc807d11da0a6c49e89d313da09bc338831100e600a400c80770a7650ec7a1817f024a3f1a4e9c97900fa0a6c49e871b00f201dc4e989df140a14eca2a8a030cea114639187ef08a1274e4bc807d053624f403c807700ea274c4f39455131e278c4e486750a7a3e5c29695c113dd274e03e829b127a1c6c29d89d30dd256cc43888ab0e06141c48749d392f201f414d893d131e274c33589d90a761c6c39187a911da02ec05c807f1f2e0e341d281c72bc606224e9c07900ee01d433386d30a5d263e03c80730cf6114a4c2c89b11fb215425f45778a7253a214dc989141501f64bc807d11de0a6a228c22326910a6e2bb807900ea0a6c228853311fa490c296852f1152277429f84a110b24a22228c55f0e3640044c284ff08a1261603c80771efa19c433a897f93ce51544f14451838e1c6c03c8073131e21bc2bd8483243e22ac438866b0cee11444e9429b91da15dc374871b00e601dc496853309fe1c0c45587e710e24d2414d82971e85248e33b89d28aef157c4bf892280fb56d44c295b50a6e25e438d88ed2baa01f433a8871115623bc90f84f313b90dae355866880fb1ba429b871b00f201cc034807700ea57b445e887110de22ac921870309e601f44fb945513e901f6188853704de4a6483d90311e86459c1b5836900fa05f4ad1845908c615daaf6c07900e619ac33b845313a556d64bc88ed2b6957ae343872eab6b14dc27f898f10aa12cc0bc871b00e600a400c81190256130435987031dda56d4455498f8e3622cc45e921f131d3e1618e8f2d8fde22d43814f1f821e3e12780cf2d1e3e0d0c78055c780e601dc15e82b90d02571aaf4c5c72bcf21e43f555e5861a044c18e4f89861a0c724c4c07300ea3e224bfc71b131e26244bf8f85130b23bc4c255e391de2492af0c36d070d3c0603980751e023c7aa85d25b26913f2e45587e726913e762c985c69f2f01e403a85530a593cb603b8f971e5a05f40bf8f9c9e5b3e5c03980771dd205ec7964f8983d206527c2c53309fe22f445088552a153df647e898513be4d5c92149d380f201dc338867513a523b64cc88ec934301cc014801900ea261a4ccc0730052006403a88ef130f04a40cb464d84de19324bfc07300ea250e087819691db23b4477c07900ea3e52476c92511de25fc4768923130a0c3c18e87ed10aa14ecaef8986924b2494089811911f9249646f8117125923be03c8075128623bc29d892511be0c4418e852f0a5a1f94250892f0a7e216437a813509de13824a1c0290032048caea807700ea23f44d08311063a1f943f889dd0dea04d47be832c91df23bc48d88df00ba249a477cf8911de250c02e89989efb3e141a18f7c9f7f1bd49534f898052006409180bb0056) (ReplayFast.packedGroup 6 0x26cc0298fe92c123f5c7fb870d0afe3e9c06b89451d2201547e08fd700a63e3c47f88d5122a0f6426c84dd07ae1bfc454820104060b541698ffb1fc2225cafe56098afa3f9a101c19f015a4d3c3d892dd033e092409a833d071e0772100c20304021d42b03c8292632499c4138009027926ce2af89b2ac0b164c33685c6abf3190431f859f0bb54c3606080b10c821a0418149ff817e02c402a90cf229a57e40f7839f03220e3c0bc9189261a3d924d9c9b313fd580e41a87baac0316442e255ff85a64f2a4ffc9ff07fa0fdcad180c3016212748f949ff91d227fcad180c30162015c24e9202abfb1cec48b46178fce0c82309c6170d9a184aafdd3b31fc957e605f80b103e957de9d995f2abeb40e40a890beabe746d4af8c3f7235541beaf8906f02fe3cc2af8c18102f63c8aad1c40108120fec47480570a3a47a226fc6c10d6a137aaa3c91511fe1b9c38288ab11521f9c42c831d0d82137aa68c15121993e9602b8053201605347d254cd869e0c62a60c6e30e5950862138660827f0c94169813e93ff142427889fea1d31a0c0498454a0cb23a428a502d8762105a80ec1a52b4540464558faf8fce0c6a4dec221269126e611186750b9926ce474851c9353004c00294d093271bdc38849058cea24124c0c401209123a647489109217015c1fd84011fc523ce02990b291d323cc485870d11d226fc1fd840100ae46a24acc3fb080246a24a8c5330535242e474890b07f6015c029840b00ba551c82d490b9302014c4d486db018202c402a8017004a251c485902d04d2099c80f9011060608cc49fc6810e4d242e0298017004a251c11f89bd0df253344dc82330442098480e48f380a6240c49f89510e1e23cc4c0890b136604d4832495192b224fc481805500a623cc4c08951132626a4814495192b243a44818055002e0094af882331f5e2544879839f04c644d27d7c25904ba3ebc1cf9100a387045c26350e992060cd48e1493f920623a4a1090e92982015c02a805307f6484482b9155073624448ee805d064a24faa60c0bf016207d4908d2111221508602b83fb2415484602b805307f6415c0a890da84834e743af82411065264e31a8992a1df135c80850b1875a5302830d0ef04c644c250ad4210635264e4c9823f1429410eaf3831a91d323a419a90429f5f014c4f8d01b02a2428a4dbc25d02b23eba4a8c05500a623c68148151216123a6478805511d2240c9d9915891d323a4481c90312a227c428589b292a313d427c89b69207240c47984f111fd242e06180bf12a123a6821890b11e24ecc029905f018602fc00b80250aba551c37b825d04b21c3c8ca9123073e08cc871863502a223a2485c8f120c123a6470890b11d1410e47890e9208541860298057018602c424e921120c257cc9025043a38e015c8dc8053208657ce26b89f8a1d3030c05f90e8abe3030c05f8053238605548749042a387030c05f91c721d31c4c4a8c6f70ab923c606180bf11e215744a850b3a16605440ab8f86a1673e7c0a69006a0cf09243c78140a07f008c00b8128a057053481f4951922202fc058805323861c34385902b03ea4ecc83089512a8d40ae48891c30e1a015402990b320ce40aa859c05702a242cc87490dd07fe251a833c05700a6419c82c83ff04c2251aaf7d0f10e4d57061c795eca32f0d9c44a915b872644ce40a88d2a1e3005c012867f0d0608d2857c1710325409e3f3831c928b05440ab8f8e91e35704386805700a623c44a393b32a8e41541ff906291e3570438688f10dee030c0588945093a25424d4c1351365254600b802521e208cca66805500a601744c089bd047e456c813826902a244cc1cf90ae928b1bdc02a8017004a23cc47493b321e208ccaf794cd22b6242e11f890a91e31b6c06180b1128a254447889a9093a23cc06080b100aa43c4af7915b04ba465cad982feabdf015c02a83ff04c2454a4d4c1d500ba26da478c9a900ba23c24a8c0bf016207d4061849d215d251605f80b103ea015c4708951128e25140ea93b321b20ffc87255ed818202c418350b380aa42cc13090e8abc70a9417f55d586f20e9a7e7cfcf04c23eea857c055215e098487250f180aa5754133826121e1575602a915b04b2449aae0c6db01860304058805500a6127481f91412a8e097412c917d221a56d618195b385661c9aaa3c8e1129a04d449f553784ba096487d553384ba2382a66c05700aa50ee2cf8614a76b09748bd51c3a3864ece06180b109394d863b2882907f60f740038060a5c30684a665299858e4e8a8b3c7490489458e36986d7042d41ee1d683f507b940f60fd903385aa09127dac4cb02513df62458f49a76a211a7a1c81f106d3cbe93083f09e2711f41f84f018b4e19a2514c0c7016e07d250ec6970b4e183a50cc2e105520c0a508c0b7016a1cec3564a0b8596034c4134a05a58e4bd2500c343052628140b18003001e2802502c7a10f3e4e443b88271000a0202501c1af05ae4eca500c2c526c127f60d6934e93ef0e6c1aa49f5877a1b624f9c2cd049127be083814493db063c09649e7835605023e7c2730f9e202c34749e3809e176a4efc1d526ba1c124eec1eb0926162a4ecc4790cb20ef421749d38dce1ba467749cda9fe162a4d3c8a3111a19224cbc9971476045c5ac49978226046455f497b9f6a3edc26b8f8092eb)))) (q (q (ReplayFast.packedGroup 6 0x448415682870cf208d23e4c0571fda3fcc3aac70d1f4d0806418803f0802245c09f820101860304058805700a60094af9903b1fe23b440d684992366430421886830cf6112c23180d7050e3d648b282cd0eaa0a4c181917a8c0f20c42038401122e04fc02b80530c0e416c9038ed121be054406080b100ae238412e8259232657248904607827e20c42008917040214fc061805700a6009c386930d1f4e41548c78fa3035a036412e87c911ae19042ef92990cfe19e4231842f0c0d3e9e06180b11f4d3e8e29f858b0a393e2e14c80849da3160c9d947c98186030405f80b100ae009c00b80250c6e19fc33c8681093210bc3538287013247f490491710f923db2418c917027e080402b805323523f8c7659049035a20c48f380db08ba102c8f6870d1da243343938fa300ae01548a5930d230e09741638f8b287209127d1c05700aa452c01281ff03f645b488a8f8f855a22627c5c05700aa452c16387bd25ba209cad6806b22da3d8c15792cc8f93191c3e44ed180ae014c8248151122120c606180b1093a015c48b813f00aa452c02990490b0643340a8883104c2238248ac59f0ba920c648b805700a6412409f8583219a054424191a909ce47b4207870d106224544ffc8b10e09245e09f805700a60fdc1fd9019122e27fcaf991ff207127fe80c805d07f60fdc100805313fe47d482649ff922e40641fb813f00a6160c4ff8f8b02a23e8a4ffc13f240a0ffc1fb82011da2014c829870d1f1e3fda48bd019240a0ffc1fd83f7027e014c87895fb122e0544a019052922f245c9d989ff2bde445a878c0572bed406690283fb07ee080409f8ed12031408e26d88fea033030c058805500a6008c00b8e97209a3e2c811849d0abe160c80480d70346048c0bc81d90f5e1d8c393939d21e24062902c3fb07ee080406180b100a6481447f84db262948161fb83fb018602c40299205262b1264826520580ba47d410051ff82a2160c85f51d7a61a1c9a8c8c7ef064140961fe8405235125363738702827f080409f902500ae014c8f784dd23ae102482a918f09aa2532812c053204a0fdc1fe904f04023b44812c20100ae0154029919122aa4814812519180ae014c8c89057080a41228c8c201027e015c8ff9205232147fe10081ad018603040588057004a0b1c488815502a23b4c86d872723d250f47f88499296a3dbc8ff867b08c60a1ca619173852645ca908c701257e0c7246dc467035a136c46d8f8d81b20974163883326061d7c001805e929b09744a6413f827e3e341fb83fd1fcd3e36100805700a63e349028feea41b135447f520b873e52528fac4db129904fe100813f00ae014c8fa91b72076481626a815511fd47d61fb83fd23593d9e7b383fd07f647027b3d1b7081246d209fc13f04013b4626d89f8928b25148f4840d23d925162028407241904fe48b813e92073b4c2028eca89bf0fdc1ff83fd23f50c1676884011d9504fe29f83050b1257b49d9839909be119c02a805307f60ff4871915920be478406b815109b6236c09f44dfa766015c481921124050c1639380c3018202fc058839f03ea1614a38868306090806060894509be08041fd83fd1ece47d48e0924f0b1947d61fb83fd1d9b3b3406180c1016247c68f284989ecf08044a284df1ecd45be0ff93a29ff7579c2e64f6787ee0ff476691ef07fa0fdc06180c10162015402980250e4e47e4827914f231616047f880d9058e434424c91f1033e10c4341867b089611841438f671ff645ba8f7c3fd07ee0fec8f9420189be015c10091d723bb101420491e6a3af015c8c6d203080247a24d9c2cd2629080626f805300ae475c82b8945040246342c090db02a2035c769805522aa26cc01291dd273a447c44c893f29a94776029805720ae160486d819f02a2035c06080bf0eca1ec40ee838f292a46441c891dd0aa60e2a8f5c259292d475e202894509be46342c089b30186030405880570932433476591d7297a47969188302a3af015c0299049033e054406b8ecb00aa452c05880c3093222e412e832523a2475c1c781dd0e4e1ebc225876320d23d8a8ebc05700aa452c1638ecb0162030c24c8431018202fc01293cf23de1c9c7f886830cf6112c8f282871ec611948b68ffb80723fea8c6c057241610148f550dd91924d42867c7bd0489416637b870ea07f4c9c7c44fff8d2a1cfa7fdc2930ea9245e0118017122d3fde0118017258a04a2748c0c101620c0a48bc6df0251137e27389450402015c02a80531d22100420383f7207e144c7fb920522a641542bf90d901ae05440cf891511fe1b9c37f88ab11521f9c914885909be154c48b92af05a64f2c12c831e9fef139c02b80530afa160c82c90dd02a2551a7f8c0c30162111424c4e91928a3a444884f2d9e5a20327f4d0cd07f6433a7f0d1f50b06434a7e0d1d7293a46327d3c4991f1f19fc3204e9180ae014c74883fb23d641242bf94d09d233a448fa904d0afe05448674e918afa160c828815121a5281e8d5857d235d25164d98a0692171ad418e48f991561f9c7c44897864a476a26ec05700aa4554101c40922a5080610080570406242c7f6420380ae08047f880531f1a4ecc2be8fef02aa23fc27b84eb122a54fc47c4201818602c41fd83ff07fa08047fe8ff928623ffa100c20127660fdc1fd8fe484030fdc1fe83ff07f6) (q (ReplayFast.packedGroup 6 0x2fc09f814d1061005e1008ed1027e053405f8201106204fc0a688d5017e0ffc1fb820101e6016c06080550abe15f41eb80d711b6454418280170781236e09f814d204602fa1ebc05521a642ac86a81ad08ce136c1eb8f8d21712366a95851a912f063404b48318a3a408c474414b829604fa3b9c72d24561c0a303d2dd048915eeab5857a8a83067c06e9302882b0344a2c43d78e1a4c3432083c38dba1c9a1e0c19f01e60f043c687af03b207740c0838f292a3d3a00bc55f033e035c06080b1002e0f043c692670f5e1d940ec81dd273a05e41c78095060e3ad415b90fc87830ecca578fc0860b067c06b80f3264a0974163875f0ec61e2497888bf07b20f5ca6f4201860a02fc1fd83fd078204fc02d858d078608048ca43c380aa45640a69532878304fc0a688ff027e053405f83c111aa0fdc1fe805507ae453c76690d12316035c0cf88dc87830c142c0813f029a02fc1fb83fd00aa453c8fc8ecd11b6462a182c0c3016212748f780be80b704fc02d814d060a02fc02983fd20810c1609f810f00b623cc05f805307f63b44815405b860a016c4704305827e0c1405f83f7018202c402a8eb722764e7499291092b6a45e21d9c1ad064f136c09e43058ebe1e2405f83fb07ee0ff409f8053235a46ac81c80f3060a160c50390bf09b622fa182c0bf07ee0fec9d991aa817f030c0588057017e0c141938959273e46d2193c13f00a6015c182903b029a02fc7b391b72766160490691b886471c349c54305817e015c18289451da20bfa182c0bf027e0c14191814d12210c8e02b805307650c161008057021e030c06080b1004a3b44a5e84d1060a20c424c867f0d0619ec14389f9064625c44b383cd09d647a2191c05713d213ac8b98f6e860b015c39386df24ae240a17fc2ff0802101c90342ffa3ce102c8f64201873e57b205fc13f00ae08048608305217602fc74882b500ae3a8439340bf80ae014c80580f300aa42b40878fa500763cc403580cf017e0bfc3b7808101060a3c769909f273a07ec3b083230e950bfe02b8053201603cc02a90ad021e3e943c694af21925274866840121b102fe02b8f31019e014c80580f300aa42b40878fa50076030405f80b1004605e4837817706820f0486481ab05a60c94a5793cb0f220964404909f06de0e3c17f828f054a0c9c85b43c1804602fc0bb8341018202c402b83992b3242dc9c9832780aa015c85681ff059a033c03593710f964e443a68773115e0c8e1e090cc860b04fc02b80530402402c0798055215a043c7d280bf00464c94163875f0f8e1e24a5790c9060a05e41918f3120de56640bb90b70682558a191c13f0402015c1828179021e3e9402a90ad264a1d9c3f182c704ba0364058801727d60252182c05700a6402c079810f1f4a015485693250ebe1d8496f876d01b200ec08e830521b243341e483c301063e8c79890b72702427cad2807111b2111c86b430580ae120c2008fe88403015c0298201060a0c9c191819f0767260482a4323827e055c06b803b00ae015402983b322a641548c780f3264a0974163875f0c0e1e242af88bf141a480c46b8322876704fc0ab80d700ae0154200841503b21ebc3b183b3264a452a1d9c057230d0c9e02b832712b20ecc26ec399066910562af8fa6876704fc18283270802102c10084150812150407995c10765105602b805509ba3ab420a91568a83015c0298e9920ae416c20ac70d23ad0ece02b9369064a4742193c305040204fc02b805500a646d48a9905501e657b41c78399112e4da2191c19f01e6055c06b803b0ebe1d843b2878910664b7c3d888bf023a0764259855f0a824192182c201027e055c06b80bf0162015c02a80530046005c0bc818102f60c148a990551eda42540cf809502ee0a3c1a0832326420a9c88e9171273a07ec16693be8647008c05f81770682014c02b905500aa454c8c78fe3264a09749e5875f23b61f1cacc956122e10c1602b805308024124200805700aa452c0cf813f01e605e4011840108163a94204817b0302055c06b803b00ae0c147448f591ee63a1c7b7870d23ae3d447f1932504ba22e49e5875f0ec20c9c1918f610f12566445f8f4500de4eec7d18833094e10542ce83b2860b08040588017012e025434183049fc7015c01182c705a60b348c2959922bd3a960bd80572125237699282c7259d0806752819f00a6015c74c813f02ae043c9d98727040220c40cc88dc9d4b030c0588ea509393b2e12c90fe9d4b04fc76587af1fc61d8c02b80551d4a3ab448b4ea582ae035c9ce891700ae005c01294cb1d493f8e09f8157021e066410088dc9da7005ca164ecb8abe04fc0ab80d703b2080602b813f1d9606047ac8ed31ec610142038f6f1ee615f438682009da7015c74387269d9705e402b8ed31d96245a769c0b1002e025c2238057080a245c3648ed30afa14a27d3c56b2b453e8e03781ff0e953e3e0c0945a8297052c4884e8f8da6133a506c4d509e213dc4748a0c922f1c9c418c0c301621f26225849884033e9c2c5413f827e015c02a8917106210042038201227a454c75691570e1a3e9c3934201922e080402b8ff71d1e1c9a182c057060a1c9a3aac3251171181e0a8945100bd080641884070802245c09f8057004a08043e4860703fe07ec7d1875522e23e3c88e4fa38182015c00b802522ea) (ReplayFast.packedGroup 6 0x27d625184c087770eec4fa5191a3221c8aaf7c4ed09fe38a2ae0c66d2b8157462cb86890c913fb67f68ff10fb205c44c355c9a48214aa6f6c479019531466f686750ce631426f6cc850cee37b2ae0c6710cde313aad4c6cf0a553fb601780311fd9569627f95a382324c92acbc04d012d55f60e893a6aac30d9c9d3487d90f621f43f788552ac20c7aab5c4ff2649558e2368584a64b24e499252ef86ce4bbaab0c6c109894afe07380969f5b4afc37f4f9b9f363eb40be8efeaa9312c40ba852aaa8f11b421755338c3a1c02a8ec7ed0fde215439186b9098943f687e84c4aa0b0ed423a842e9edb3db43a0525da4ba171a808c30d2021269e38c85930cda269aa7cc06b00da3cac79192df00da01ac50b82550bce3c62a75c6f90c315396406831d061a3282a71c1d103962b5aa6fd26f0e05534603c921d099546168c28b3ca997532c6df850f15ad532e284850d155152c6063838a947f074451f545ba8b6370c2868aaa893f15d424f86fea92f1b8ca72548b89ce132aa38c0fd024551bea568588a8b7142427b8e2a938b005c4e251e786ce479a2eed5f90bb9434e37390d2a8b300c400f8128a8a3043c18e54458946224aa1cc30d063d50b608b831ca8070bb41cb537fa6fe1c0a9fcc4f31c014fae33694e2a7bf1bbc1b3872ea79f22ac459884f10de54129dfd2ab28914eee42a887aa767203495f9350a7171bec30c51dba3b6233a9c0c4ed0a0636ea9b4c4ff24454d867c4933da55a1cba992c703262b22ac3f3884f21fd4c3627395daa5df1fa47c4516d86f245b28c7c717231d242e43888a111564a444858700a5bf18d42cf92b6922b18d448a52b78df2183a95ad29106414a5e3f2831aa5271a246e7528d8d123942942c6891c39290e08c81171485454e2809152a4ef13cc2848daaa4df185c4554a318232045c51852698442304a92bc0e10eed48e631593f8a45b007c119522b8d8a1c9a906c2fd0581482636d8726a40b03140fa51ffa9de4aac9a451fd91921c0a8fcc3cd24f547d61f4861889fb13f42748db891f323e490f51e990ae1fbc7c451e7a6ba487a8edc8ad26a1475e5bf81191c4546ce948831ca33f06c4065518f90e222ac9a8518b85b20c1a8c3c8ab0dfd46160e68a96a2eb04642639173abae0c826d8cdb109e2380a09fc4a3027d45c610682e1051945b63a187410df63a428b3c0b501660a340178176a2cb1bdc3a0515f89fa13fc2748dbca2a713f42748aa4a2a345445bd41f3836207ca8a8c66d16e9221e38c866d110d43fe26090fd8d820c72443c593110d43c638b86e329d143669ab8704a1af1b9ca7450d389e653a27bec0db1ef928061648a0093bf14344ef50c981a252c285dc1a725dd42e639295d0a16f036c9b04a0b80d6282a856c4712b510cc606d8330a15706b49344f8b85a6467a3a9c0db0ea53a1e3368e8693f3120c4fc43d78cfa0f5a4a2c0431f15137e26f8944a13f06a40b3509581aa5112849c0ed2b1141be16e9596a0cb128c94b506181aa522a138c2cf04e1415606f92b4a0a30374937504f88c248b2826c2d126794126107825091e71164479503385b620c2815c2df249d408e336957ca0330d9c44a500b83864f3a804c5332a913e8e0db946e915f033c4574f6f8cf2547232dc65b251924de1709238911f195c22482af0fb11f6e035806f126e24743ed89328fb33e8c7f8809888873dbc33c8a0f111e01ac038866b00de19f44bb822305421f644208443079627027fbd277256d0a2e21780330776545c1454ff1803a007c7f6c287019210ba7f4c73d0e861b3c1a8852a9fc7179c7444fe182e214b27e0c1711f4f14ac36b835a9f4b01b403794ee9f4702d405b8287006610ba7b7cf6f14353e3e23f82e501953dbe7b787190cd625dc451806b00de1f5c150821d12b53dce949831c9edf1c643358681141e53e4a754f6d8da20d527b3c22305413d460f4858a9e9f05c44884f31840a4bd24ddc51313760f3c4d7488f911e19fc4eb488f941e19ac035806f1e62275c33d8a1b12ee1f6ea7582230fb6223a798c68313ad276e08b95de939f271c4e7953f13b53c361bc873e9da70b6c1294ecd805e006c1194ecb840a094275bc6d50c293ad62d086790bad3ab60a895fe9d4b03647444ea1a5c6018274cc3ad07c13a5e073809a8f9b0a443e64e9188f20b9432e86a69d1326a48b349f383fe27ca743c3cf2af928365068e690ce637da506c66f0cda37ba503cae315720f3c56249f987f60bfa4f4c35b054a49d24c0c3cf079a2f324b3c1fb05a6090a48bc20704612446254852a920706f409648ff8b5600d2479c3af0866105a470c35b071923762fb8f1291b7083494248d5a0c2097476548318bf2094a0a1c10302851ece33d85ad084a1982352c6a5043a088458a46a595e6088c58146a38d46032435243d784fe0aea1e0c7b30f750c1627784f509f6383a100c6730b8904fe186923e817f164430e8701115621d444e871d0b89016e2f39032802f016c00b80bf00a60ff41fb904e80b704fc00b80bf018602c424e805a82971d7c40b8416827f005c05f813f02960fdc100803b0afa160c2af8053018602c448b900920a23c3406b815703464f7c7c7420180a63a5a0a5c0bf002e016e02983f707f6413200bc0bf00ae08041fb83fb002e016c0a58fe90afe236c7f0405b8402))) (q (ReplayFast.packedGroup 6 0x14ba396c0b70ab91baea86969102e23154b5696170a7e3c7c72e8e7d2c5605c4b5a8e230a6621c44668e791cfe343c44a86eb0dde0d7c73a872d06b20d5c34388db0dae1b4430c95050a5d3c7eb488c552c2e14fca86922302e258acb4896cd0a6613fcb7387190536071c78f8192adcf13fc29981712d5a58ac8788e7aad9b377c29a92212dc95ab61bc96aca4475434b1596cd2dce395c67b8719244655e2b73d6cd2a1a5b7a62ad6912a1a5b9c62a96ed2de2388a3ecc87110d605c42bd8573038e14fc0ca8fa70fb214b2b78c5331cf237ec720871909d2128c7cc83c91ba95bbe1c592949cfb1c5c38c8e7caddb5b9c72e56e988ee10bab73d50d2d2258acb738d790a6613fc7f896e8add7043c0c956e989fe14ccb1596c69af34884b1596d91af15b9ea86962b2d225a6cb668de90a724884a748ff10e32362ab63cd9b2d8e32e26bccff11af25b1c6564ff182e246cca7a810f102a5b040c9801d038e59741ca86d706be14bc7f88358adcb387cb638ce0adc714ccb6c56e19c1a5b7e29c8de8ac2f05c4b0b852cadbb1c6443856db8a7e3f82b6cc5351bbd5b5e18d821d18015b5618692a898eb07f43a687cb26e1206e2838c748e8f1d1c40d83d2ada7167c2ec54fb8dce53eab68c53f0e815b3e186832cad9b5a4470656cb83461052b63c7192af121b64368702ad83064c0cb80e30131368e6d185351b59379ea7a87ef06361aec35a94e8989b379c33786711899379e6f3867718f55af618686e906555ad636a85a52cb9383e1ab83591c1e0c54b5a56bb82525af2b41c2f30725457e05c96829c1f01d401096ba9c0f00bc0944ac7ad3e0d52140c025042e0a0406543059c1e457cb548ac7060a381a707ce0f24465b1ab5ad6c12d69383e6ff8e0f09ee36b2b64c07500565972b63cdc709d638bab62c47708f257e2b61c4770ab95b060608286ad7f59740c98197003a079404c56bdad4e0d5c0da8192ad770d5c1ac80772d3d29a653484f518e55ae603a807706b15ade05780b903ea4002b5ad69f006a5ac60b6965cad435a8427d850f1b6d5a8655384f7159526fe00b89bead3f0c5418b8034ad235a44b4f84a911de3d3c0b885590ab6132c267853f0a5e139c08784112a1a10bc019965d06161b44b5096b106be58acb5b831d0fda1fbc4378d6f0a6a1c8cb5a8572ad6f0c743f587ef0fce20fc4078395038e07540ca807b157214d422087232d6b1c64b4756b38a6a4aa2657c7030dd21b9c65756b1a52a0d6405a87d92d5f07d40ca56ad86b20d5c03b86d12d415aae1bc937aad5313cc2868ad0ad4f064c0cb80e303e953d645a94f4ad4b114cb51c0e709395a7eb4884a911de3d3c0b88559099e14bc087950d085e00ccb2e830b0da20c743f287f119ee5a7c1af8e2d1f7e2b72b50c3792d3f4a541ac969d85ca1cfab4dc6e70dd2339ab4cc3550cb61b62b4bc3790e815a5628e84caad2714742685691895223bc7a781710a5e11dcb41855cac5758ac337867118a55a3e2438dd098ab5a3c337867118a95a3e64886771bf158ce1369632ad1b07941d3568189421b04b40515ba2b61cbab45c21d06355a2625084caad0f1854308968588fa0fa2b41c0c503864a52b40d451099d4ad6105822c8fab4ad43ea567f832e064c3ec841f29b559f603c84752a0a261c06549439142228c94887d7063e0a8403d8942acf7043c0e38192acf30874af9439790e2203c1cb56179f823fb433f9616ac5737dc33b8c8e90b71f9c42d516da2da58aab3bce690cea323a8d9d1b30d5e1aec7c25675a6a23ebe91b88ab0d7e3ebab39c6b5208559c60258094acdf043c273966da4de1c12b35cc930cea39b2b34c7a70f524a4439186bb063d599e29a94e8aa97579caa5566589e614246dc4b1796e619d458b5663844608845c852ef8226072c9775661a52225ba2d5c5ab0db1597e1118221173558eeb2e86d10c3258ec46d82e706b159761ad835705c60a1ab2dd5791a0959661868f84acaf04d41119016acab121c2b9565384ba45027b9c6d506a9061e18681131ee6061a91ad2350dfd594691c8b82ac9f043c7c451b3a9d2228435a91b2ac9b08745fe5619ac32408ab25c66d0ce22c5261dc66d1875479e08784ce8adb139cb248f888ac30d9c8f3856d0ac20e548998894a3cf0d9c90f91e7115215949148894ac8b591429a853716a9592608784d0ac8f14f458056459bca14f45b556438952590602784ce8eaf1d5c380557f8cda55fc4b555d1aba24b6c375563f8cea21c247ec96b10f723f443d563d844608845c3563ba5ea1862b1cc117098148fe2db923ea4331fbc90c56378ce658d61e78f988dd71a24375872caa1f0c3444e950e98eb045c9924a6b985231d409a8a6aac67057c1ac563189fe33cab17c0e3012930ee3388c3aac5b136c77d4fe9843a2fb2145cfc1051611e47f4562b86f23db2263d5d9098d58a618686a50635589e2518750ac4b08845ce562382e60e0429596218d9e1d02b0fc533164d587618686f30ea14af61af92bcac3708845c65619abce0c82b0bc1710a561b4c36b92750bb5585640a936eac2747a480456118a4e1b62b07c11714655836111960ba022487ab04c703115621d43f39023097a0c82afec1712b91261e0448986abf757644ed418582be0612afcc6f70e7954ce3729532abef088caf9c30d0635) (q (ReplayFast.packedGroup 6 0x31a461084ed0946543a25cd609096e12e4b0c4455914253ec9488c692bee339a140c7d91cb907d609f967712a211540fa84ff0a6605c47f8932529ea0a0408788150dae064c0cb852f038e023c2118e0f0729261e0af96ea83eb1f6473c87d908aa14cc38c81f5114213a49488cf12bee31ca0fac7d908aa14cc38c859311424a4443b81f5044631cca228c2683eb1c643ec84551d0e57cc0fa8cd492a304fc4a88675187630f24a8c455130e2542657c8ab195d261e27f85332d8d254622a85330fb2360c6ce84a30e3219b42c988a12e2e32ea22ac7d91c46261c38f8d7924ee07d60b882810dae545c2ad831703ea5afc04480eb12a211524c3c13f2cee1f6471192772dc90a060b895fb2d9226d493a835b06ae597446d8381003a08544c382809aeb575c2624cdfad1a032a641c3cf079a369a62ac17109525bec29795092e09224eb56970a8fb3224c09f87d91c91216e18e885b09c11f6644987d91cad219605688650a9528561868a14936b00bcb58488b811e06620fac1f52d7d1f660b885930cda1c6444986db027e1f64b5687272e161a1425086d30dae4a2cb64835706b659741af837706ea09b446d80250196107c7f0853f08fe11eca758c550e665c4467d8e312e2e222a3ecc1710cda224c36d87d9095223bcb8596a70dee043cad7830b063a1fac43c96e70c36598c7ce47d9936a1f6262ad28d1cbd26d62c98719112605c494f96b706160c5c64196a72d7e0d6408781c706be0c743f287e7101e0e546ba8cb11afe1bd4b1348e9861a50b2468c2232c49224e449970d11d21b6c09f81712e161c9c25086d30dae12a4b3b86852d920d5c93a835b2cba4a2c1af837711b60a0420f8fe10a7e11fc23d94eb136a2344b8a8533255e384c66e8e11119e0c3462a49b59cda341470c8e670e320c3429989b4912759fc38b970d11d21b6c09f81712e161c9c25086d30dae12a4b64835724ea0d6cb2e835f06ee236c96d85330d0a5c749458e0319be0a043768731061a107c46788931fc2164423f847b29d6386ab8ec17106b6236c136835706ee0d7cb2e92752d921b6c393866b0d0a4a2c140841f1fc214fc23f847b0e6653ac94252db82e223a4b8586d706b609b41ab835f0db61c9c335967f0e2e21c4466873125b631bc676971b84460c344a152db82e20d5c1af87170db61c9c3358871119a0d6c136888708223f8429f92daae2f0c3437a8892a88b0c3437a9444acff5c34474813f2e161b3c36b84a9096205c4b2e802506b60d5c1bb86db0e4e1a149459569083e3f8429f8e7b2cfe14cc712567f8e321b6c393866b2e2e5afc38981c709ce0a6a468c13f2e1a5c54474970b0d9e1b5c25484b102e25974012801d06ae0dd41bb835f06b65afcb8b8129038e1c4cb3f84e71fc214fc46892aeae3354e40a3802f062e5972b8bc3572cba0e6c01796bea5b71cc444a8cee8e675c4496d87329373186c4dc5035829a40d2b3bd6770ce219b464357158dda1bbc67457138446250a956d019255a57cab53c1932d4e03140da9294ae23164c32547d584461f54150570f84425bfaad7d5af2cb95c3647487d98fb25c2a7f6c1711fda14b2b85c1712a2e14bc8af96c2ae1314cc70a57078a66318a707c35f1c1d5c16211969e8fb312a43ec570388920652474d5d111d15c061108b98adff57ccaf38f9cade70c34b60c2231b63410c7ce4d779b622f62641c315069a5b0261cc597190523a6b7986f70db605c461c84a91e9e23bc29795090a7e108c474969f2df530e637b85172ae92546b5b866b027e05c43ec929f0a5e545c1858317089214fc2ad96bf032e071c0fa810f016a4a541af895118722b146b9d2b3195b554418e4c399aee30e46b98223195a0c843cac7e70f295bf6950847f22c95beeafd96c92cba0d6c1ab801d004a00bc17195b10702032c2548986abf7156420f852ca53f57ecb2e4cad995a4a7c549541b80ae506ab7cc22312015bde10e8c069f2b05c47ca48538446214ab7ac6f72ae95bce09f96f18db65b8e342872698a3570462856e1a776173247ec3cf11f95b0695082e5050d1bae00e802f0dd5576608b95d8ad7f064c0ca96bb809604a2b48c2e914092b2e5658db709de2a9ab47c56b0881585e0838146ac2b03ac0fa8f1f818e126a6d8c1d52c2a1c8a565c4eb0a0a2b2a09fd691027e54340b896171b625974b5f8e07803a381a6d8c1710dae0c5c2978477085e007c375c1292d8104fe37596912d7604fc626c51720b11f660b88f1e89fb121c6b4413fad223134a8696e3092a58ac09f84fd0e321c8c3f796e11b625a3c8a987d8adaf13a46dd568f890e2f646639679189136c6b158db10fb23aee70284f11b6536c62438db289fb5b5c6fb968f1db213f46d8413fad223134375950d2dc618d4b1584e70e1a3aec38c87d90e461fbcb708487198e373c6dd813f1b653aeeb7184952dae37dcb478ebaaddb14fc1af9164adcf0cd44c956e198a6334cb3c8be4adaf58ac39187ef191e3044b3c8d0a827f165c379813ead9b1304b3d829aad775a440b8961722be551436b96b5ad8614baaa2c35b2a8a0d5aafdc01d005e5aeaae8c1712d59488e08b95fa9e3f1b5c258965d003a5aea626d50d189a5a4472b87191e3e488a62ac7170b2e5744449841118a9488e39187ef18fa33dc18696d69e3f5434b704c558942) (ReplayFast.packedGroup 6 0x53fa1dfc6d50dae04841df969e827f009c4da813e93ff32446868e3f2cae2bb24bfc5930c91241e36b84ce8fb318a43158bd88973009c25c87d90d961c9c36b81e918ca1a123ecc6eb09711cce09481988dd705c448386ea897312e436587332dc61b5c013898b0dfa311a25cd6770e6605c409f835706b61f641af826d00f631ec4ff84b92a2622ac4bf87d31ece323a25ccc971cf6390c11186e7097127fe87889ff192d31ee6bd8e2518c6088c3718e2a98d30d9c1c94c3b98d2065247ec9d30e051cce39988fd0d9630ecb714c6f879e37ea634c7270896162a61dc6cb0dae009c61d81e90e4e31960b897030a5d31560b896be98771b5c61d8c47862e1b5c0138179068205c4a8b852f0aaa01e421181452dde0304b4f83392d7e00dc047857f0b023d748e09041211a46b484a93ff2add30f673e8c651c42338c6be8e270b2630f261dc98b004d23f647e96f0943f088cb0d48fd862e23f40b88a1e936b1b5c4c5c5532a2d23f601392090da21b5c0b895170a5e11240ca857f2ae91f664da965d032e007409446eb8dd65972399c13f13163144b788e231cfa1ccc71f8df9094614e43ec473382e20d6c46d826d2cba0854019835706be388c0138fed0a7e1544217852f09421b3c73f87330d0e1a2473a8dfb0c2214e430d88fc931704fc4c54a2182d2457a50fc02703d25afa4c5c905120f05c41ab837506ee5b2401381712cba4a3c01280cb083e15447f04905936a009c0b8954503c25afa462c38102d20d5a449c3cd0c5a241242ed0390e1a414a3ecce212c6a37e2249c1e92d550a2e1bf969d06a907d62498491019504fe01396c902e2154c1ab965d2c463f841bf802505164a3cafd80ca804f009c63480270fb204fc0fa8e6b10ba13cc719485d827e1f6401381f51cd6321467f96f72c1507d648381f50dae224a0facd13004e04fcb84813f004e21744c581f50e3205c41ab835f2cee596c46295790a8633a2483c90719aa344c4838e10931757bc9fc4971861a31bcabc490783ea1b7c42e8719004e04fc2548d1311de0c2c36884cf021e0c743f788b512e24aa429a890718aa2acc9218cce920f241c921898a92e307d447786df004e04fc33895c112e2315242ec13f1876009e42e86d718f6522c01346b594c2143c62340278d6a31ec013885d06161b5cb4d84cf021e3e12013c7d9004e287cb328aed0a16374a50fcc7b004e217450f830b0dae133c0878f850dce1ba46764a1f943e335442e4a1f804e1f646488223143e32ec5108c7b10ba0c5436886cb0dae04fc0b88c552d5a133c6fc81210a6a0ce411a8ea31af131ee673885c98df139c63784cc804f217436b88930d6a164c336885d062a1b54365830b0dae05c4673970b2a2e14bc2ac8411099e043c0908c7b0a6a0c743f587ef111a22d432495330d0e1c9c649842f2a0a009cb1d94d119a2139c90f4c9399ce1b5c0b895170a5e156c47786d10d96315422480b12d5d31ee42e8ce70dae133c087866d0e320c2c954489382e2224a35ac85d0dae1ad43ec969498df043c9544943ace6171a42ecd1310b923fe2d488fe90bb250c42e8c7b044619d435a81f51cb61b8cb3a862b17fd217663785930cda1ad44a1969b10b931be0fa970b09421ad44a1969b0b2619b438c923905022eaa42ed23917d6141c52844e18dda04d480c885d09c1316628684f314bd1dde06f8776942b1b8c8fe445588aa171a4a1cd131afe324c4a186e30e2e07d44da81712e160d5cb2e835b094200740128c6f09e613fc62c8cd91c06088c2c98a1498df07d4b85835f0942386c7188c6f1cbf1cc4a4b88ce9c6304fcb3b86e30e2e164c14096509c37236c136837706ea0d7c0fa970b0da61b3c25086e30e2e386c2998e1f027e59dc2c9828124722e9a4bfc8ab1152222491493eb258210444bf4c5989e613fc62c4e2ba43659eca6f4e1b844619d40b886e30e2e5c4c45088710eba1afc43b88cd0a7e150c2e3872f0a5a1874343967d0c3238ea6cec223142a12846ce4d7f9a2635fc3948e1182e25c2c1ab835b2a8a1b248af81b50a5a3fb40ca8e0f88921c9a6cec2230dd20c3418d87ef116a522c3814d83a086408a6bfcd13128535e611188a12522479c1904c9382e2324c35a4d1382e2324e1ab86df09523d3cb8587392b5d31ce3158c1692871ad40fa813f1c4a14cc27f8943192659ac4ff49438d6a07d471284ff0a6605c41ad826d0e3219b4450888710a210442978fe1094214fcb6646b58fb204fc73787d91cba1f6464a8c7303ea1ad418585330fb232ec73e96f88d6b31cc3ec81f50a6632ec73e817106ae0d6c1af826d1a261ad4686822312851ad60b8835b04da0d5c1af8533197621c4b898887119a1ad420896db255d344eb8d8d1299cf07d466ac6d72e1532ee33a866d192131ce3ec8e22928705c4377830d12861d74136853f1f4d30f611195f7061a1bbc95687e50ea214fc250951683eb07d461e8c69827e392261ecc3d03ea04fc70a853318d2321438c8c7318d531a661e813f03ea385427f853318d131ceb3b94fa98d339a438c86712af2435c6744c3d83ea04fc61dc7d91cdd309e070848c93ff088c6f34951902e1daa22ac87913fd07d6ae881f485031ba4a8741f583ea38341408c270e3219b44a88454984f31ec7158cf5044613b4b0549518e3e5a6c2c984b90446))))) (q (q (q (ReplayFast.packedGroup 6 0x43c26648638da614ac29783bd2dd1152e2a581650f36218ab7cc67b24115bde2168528aca314f48c7553b888e54ea6e9c4ed2ca2544a66accd51ba55bce2f385e323753a961638ea4addf3044b75c66f17c941b6377906d11295b9e1ab86cb06b201dc393867b0d064a52983c1b100ea03ac98356e5836205dab6dd2c704a14dae01d80f502f6035c0b2936b00c141ee233907aada3116c26b907aad9b01dc17080caad9311841d883dcad8f03d40ce8164a913101421c9488842b0a2414282150cc11e1601d8784a86b06b4a1a53b78cba4eda2f6c5a10cc513662f684d9065d59f6b3e880e905f213c41756b782a2406a8d1d143064a468ab58c80d2d5f575c80456ad86be5b42b54c0d900c51ed68b283388c8b043ca9544d989b21d4214bc2cd0c8a0a5c2dd87b4ad4f169ca7b56a18dda41b4398569d82e21b5c1ab54e78da21b3c0b894e72a2d5a6e29a8870acff1974217567d8ff659d2b3dc1191f1145b6367916d0a5159d61878346ace70c44195533981ae075c99c8060acd7057c44f566587ee47dab2dc71b061e1d423acc7590dfd595e188836106555946455884f24f158ee3408e8f0bb5589ea7b827f1ee553de33e94f6ac4b1c94991561b812652d24bfc66d12fd5866336971092d719b44b556098cfe176a4a2c0d31289247e33d891ea5cb0b5c97254c583425312a15c2cd285526de12c89b6a62f179c98b805aabdf100401f8060a97f1efc3b290b780be001412248bf82a242dc1fd9267117e004400194beabb30bf417d80caaba3276c18795d88b5316a41f455c18dee1cf41759164ab5f1bec350873eaaeb52ec3a1554382322032a9bc0eb2689548e0f594c0a6bb4d74380550f82263e12a6cc41f0a51534616f9592a9830df41bd80caa92f0dec39f82df2695522e2a9858a995b32b475d546583a214dc2ba54458c5e3042497cfd9029a4102464c8c9125d4836043920ca85b01cc03c8452a82301d403c852ea7ff4c14a4d844ca7f31b3c368810c9403034c500536b8f361d8299ec1e9033129b61b18a6c8713070c1c44da39b4614cc29c8da4a5b714d48695205816a4812957c199032a03f4ab8529f86ce1d5a947c363267a4d2263fc26f053d29a65348c7ea3b70c3c8ed528d916a1bfa743c21d1d0d49de1488392a4eb12ac267516180ea01dc1ad4f5583860d5a7a5cf4b22c23d5414a9100a4370d841a34f4ba4360a4414c8f4aa4373ce414990f8a3fb0d9c1b18c18a3b70d8c1a3515fa40214b261ec16f1879454e2ae852ca12b09bc1a24f1f81663c7a806c04521293ea601794d89f2340347d481511f214236079813ca01b05340ab900ca0870b8c14650398c8e09ca80ec4a92d291fa63f4831a9fe345fc12e91429fdb0b9c1274f9d8dde548a7aec4db20393aee1b183949d0f5a0caa893489cfb0d0c5234e6ba346471c39591ca9cb712c40b78e5b2dd214ba72dc5290a5610bc0b792609ca705ac2954e338d9e5a1a718c363193135e66bc953721d938aeb5496a09c3708749a44e11820e1b626bcc2631af1380e2388496928f005c4a34df985d2093a3b9c6e30ee50d261b192af26d60d2265bccb70d1232d26e9d18104ba451a6ced1a322fe0e448624a8f86c22a3a6bfd1531d7535e6a9b912e9a271fd44674ce781fe040436c4cd9866a1c4266ac26904c244ba668cfcb26a132ee11f927c992703f40ca4c03980608fc7294c65810e065261ec4b10a5515de276857694ef476ca6045878932161a52fc67d0785296e1ba9464944319f43934905aa2e3f84375c4af085d04fe11a813f004e139c0f4858d2a8205c437581950d96504225cc2df0e7d12de91c8bf0827f08d409f9677077e12dc25c8c450a1e297a25cc4f709f6296a25bc4b7097236e42878ace897312e4314850f2de629da25cc5930e3232fc3748d9c896f13dc27d8aac877f4e0470284fb158904feb3b8235027e12e464a84e7077e12dc48286d70d9627fc282c4450e4d12de27380270b0a288473c8e7d02e2551436b830b0d9627fc3938449187a088c0cb8d83021e12dc95444b9846a139c25c85050d9e132a282c4e72ae912e625c82350a0a318a25cc23509ce550409f9677046a324c25c84e718c9324e2738e1f18cb241418586d10e1e186cb6049c59c3e12e625c8acf09d62aaa282c50514be13ac52d45058a0a13bc62244b98a0a13bc6dc423589721b7c39382350d09241e7fd831a846b009c25c823503d21b7c39384a918c923f66b08ca9026a2a4211ac2350972271447e88ab0fce0c2ca28890699231b8c3748d10991f088cb3a49c58972271418a4c858c52312263dc223191d27164e284b895db09b464249ff82e214ba18ac027095205c4b2e80330629271601381711e9e0d5cb2e835b251e28842a880252ad108d625c813f046a0efe1df81711e9e2884aa243bf8dae132a18acf4f2a8614ba11ac2350972241c63d4235804e12e4289812118f60c5411a9719067227fc2c98aed197605c40138513138a0c5436a86d10616043c1ac826d00ee236c14380c905ca190418e86110fd60fbc44683bf190b10443274c7b95da30ee0b8835695db12e457686d7099e12e436f8c3b2dc5311e05a80b3071530ee57684b90242009c28989c5069e1b5c47797050a5d2bb625c86df0e4e1a1409f8171004e55148af81e1187526d62c2858d0aae) (q (ReplayFast.packedGroup 6 0x97c16385df05ca3ba403781ff2746494c77b84592f97496477a57c9828a27bc0828600a7973b7cabb93caaf8f051476f57c58a4a3b840d297c3a18a3b7a99ac3ad1de147f6a9c8ee0a18b066c0a445f5aa4259d22f7c5f50bdd365604381989aaf19d43398c569a37141c2868e0a996b32d46ab83611a1132ce6828d9506c2354a620cc4119660db468d4c4186ce0d8c6504c35996a0d9c1b18ca2985730d460d8c2b06da310261ad1fd18520d8461a4a8f94a22a3c54f4a5194a22a02803d0c502aa401a68cd21f1a0932c6658836d1a313dfe0aa815902b63dfa784c0d726693c0e781829505223c22781cf0305264052564ca43159128b65168113022e2c42516ca5d023228b27fad7c31fea10e477b57c3887e10cc77a4f4981b63d24b824ebd8a323af2be0c4332e0a191c422883508315c162199704af7f0b5413093d6af7b293408c8a2aa90f036c2049486a6c74d8c24657bb88d64beabc3c6db066e3b0aadfd3032c0e55f600883dca53b4a748888259228d4a76130826721d9426e1ad81bb06a929bebd986d894db28f408b8b5a94a329b45374a4994a229227e7c26704c2426a7e2c36306ce327a5e4c5330a6e2bf2528ca5103aa073457c4a519792072c5804a4994a229240e88a2a9d6f3adc0654a259f9e289412e8fc4a1eb04240bb50eba1d643d2718c3671c61454e33b82a09bb714ec29e8dda8aef1b9c2bb5133894613b42604fe582325e1a7ddc67f28593e6e90f929d242d246608991b2804324640104f01a266406275bc0bd017201e403a9152995b102c2038fe4944b09841348fba804302f401683e90041257e03c80771e01257636886d50c1d246e29b957c91c705347e8436b8dea04d4adf42ff861e32b205dc61b07fe0bfa010ca2500420dac19a4021804202e405e80af0176248c1b5861b017602bc1838cd512b90dae30d836b11da243c135436b804202e405e80af0176186c49180730052006403b802b00ea5ae41bc88e10da21b5475b871106d60e641cd86ad2002048cae3822d21d6255c4af895511c6246c34481131f3543ae130826904ce43aabdcc7e72be55ede05d80b900fa0e0a75bc6d11d6d170677285c11de10dae05e80bb00f201dc1b557b582fa07629f2c0bd01721572463c8c727ca427abc0c6fb0b4e5e02937c62b044249bc9a857b3806600c418c57b18cfe1752bc2c59f2f093a3e7479608af5f19b4b8745ab8df616aabd6c2a705ba0d6c0dd80caaf571c84bbec62b2ef95ea620f85510a515e9e13f831702ea0d6abd2c07700f25152bd1c27f07ae0afc0728096af431a041e1496b879e25aabcfc41112fd28be53a8119145d42e623c852896ef1b2c0158077003201cc8b090b900f92c2e5bb82211615598e37493272be5521e03094870ed15936b31964d18ed5e7635f831a90bf208c42f4cdfabb2337ab99c44701ce5cca9abd3572a6554be33a952eaf3707a42c457998ebe017a24dc55f09355e5e06d95eeaf2b1ba49ae57939c2a187470e57918c5638d2bc7c50715992aee08b8aee947328e408c8abaaf1b0c3c1a5c26f06955e2e33e85a70cc533461108cd0ad33451c822832523490d4e1a985232d315e262d386950cc55e1e29d92a8af0b5c6430c57838a5e240c29449798d0e25e2a97c2231285461ea979186af031a54307511d87fa4472bbfc2e714095df61108942aef71a042eb54d188fe5342bbcc6952bf15dde2138fe0ace70db4374862522061d6c9a84f55837a3d5289bc6fb0d2a1842881c23f2ce543d687a825d04b2440a87ad0f504c644da0edc56b03b55dd6b9882632735323e3718675191d5dceafc946325413d0e1d784191e860f4abb8c04d2a6930be617822117095dbe1b6831106895846b08835aaedb19f413f835906aa1b542928666aed703f4080852aaed301dc17295369b3346742f291389a3b0b4c1234cb59b3234741b68cb49fc711a47f15767873e4fbabb2c0cf00c55d8e0d080df0f015d8635186a708fe1d02bafc2e505195d7623783ee8ff3485c1b087f884cb0994888918104ae451a132d75d04ca096c897575da1f6097c876575ba9821d02899d13310e55d662c280eb0b115d5e29d8870aea7144c387531788d20eb41fa9316ae9f5d44ba78c14aea35d44ba98c08aeab088410e8c22aea7187460757518c4a18ac732574f9cde188473a574d8c5a39ba491c92301955cc601e9730ae9700f40305749856608baba3c15b02a24102b5bc15b2d6d5d1612e94beae8700e40405741816a1262b9fc0f702795cf66738122a9ab082ca6a4285ab620a12b9dc1bb06a252a2b9cc02f028d4ce60cf815126713ff61fe83ff1ff95cdead89286a7374e6c17a57358dfa1902b99c46d09315cc6131805ea8f71624238947aae5f00e4030572d8dd21b9c65f572b8166031c24c572989ae2a92b93c311068d5c964068c32ae4707040a44f1b80de01b478d572180de0b1414892d2ae3f0b1417c571d90421dd25b6c67d24112cfe5b68a3d03aa2cfab8dc59f0c6a175ab8cc20d05c24bd2b8bc1b303255c56a7083df2e27003400993a2ae230b7c9e092488ae711ac22f85728bdb19e42f6570d8f1a1d34253908cae17109c29757098aa614aaab1c2e904a5409e08b90269f5f1544ab1852892873ebc35889429f5f3ebc380570588b21232b81c5370535397e2798e5eadf7) (ReplayFast.packedGroup 6 0x5efe77985df07dd4b96beb80c525ca3b9c92697391dbd4b962f1826105aa066c9728edf03663b8c06b81532f7d4b9616a819b02a23b8c0d881b7036a3b8477d8eef00da0c9412393010f7e036440392e51dd549360a88ee31dda02cc062981501b24932c0fc4db07c560560da8eef05ae06dc77d872b08d606c4770806d033603143c0880b303e1a42926d24d1dd516ae06292f52e3208147748ee500de0b442d597191dd20b4403780c525ea08147728253025e4bec77e84690bfe3bcaa2fc12f1dfa035c06282530bbe17fc2fc8ef31dfe11a4858d0b11de1182606380b3018a17e4a3f86a704aa517a097c0c5304a60540978eff01ae3bbc0cd80c51d0a4b24772803d2ac64bd4b8c805f0bbe18243058ee90ec64b1c779980129a6119c77a85211df54d1e9a38ee0b02b04bc77f80c51dd658b61348eef07220b2406b8f311dca00f4bba828f05223ba4106922f04aa0a1c77985df0cba534c77a412f81ae3bbc062812f1dd609a482887e11e621d8cb988ee4825f035c0978ee1037a58b40629815304b099cbf558159df611ac9648ee525f65ff6b8c806f1dd15eee1528302825f58b40cd806d025e3bcc2f0846907fe1d3c0e2c24d04ce0814772412f838e04bc0af81c500da58b40638e85049a00cc1028ee507e2099c30692fb258e11942908ef4ac5b03141688ee9041a4bd22a3c2d504c2115c23d846f08ea1a4477d8ef71dea102c06d97cf0a8e123a2d5c1b503863b8cbdd8efa826f0834774806f040a3b9476f982505ce136c77d81c303f2177c74283311dfe11a4b1685ab1dea04dc77b94cf01da3b8c775826325f516ae106820f05ce070c29085ab0a4a2382b16cee51dbe136c77d81f900560094065847108ee3bdc77a8137876200f49de8753104a04dc3a54331841a3ba41028ee500560094bfe860b066258b477957fd841a3ba41028ee5006600ac0128f131de6136c26b8efb1df211fc430873b03866054a0097fd01dd60961068ee9040a3b94019802b004a0b4477f982310c23bec26d8ef30c163c4ac11c2d11dfe0b14775833130296086b8c8ee8b03f177c1295739ae724bd2c0ed7f104ce60669648ee4b02f11641d78418afbf002409d4153880e3bc2070c5df01c23bdc1708ee900de0b6c77582e91dfe0b0cad6883310ce1eac34880c9018a1ca43958efb0aba157c2c0857d1dc63be41c8815303b903861708ee900de0b6c77582e91dfe0b0c070845f0f024bb4405879b0d1e1a44323872b1dea3bec2928ee12aca419e1a18166801f06ac1928b89104e4ccc3de800f04912e26004800b20cd18c615c829104c62e22301d81103b90cc63058ef30bf23bf4066803d07fe099c031875f0ece0cc43f18eeb0b830b1414882f6866303b477b833108b6117c779860b1dfd0cc60748ee301da3bdc06680b7016600f42ef806f1d0a170477983fb06625fc43b287b10c62029c16782d11dde3bfc30186091c223b7c0a884db1df61cec805855d071e157c0ee4e11828a04147084631a5f65f7c41945c181da3bdc01e85ff1dfa102cbf885df04321d7c3b392f1110a605c77385ff1dfa099c20585c10c61605e0fe82cd04b20912c0ac0ed1dee605c06680ed1dee03a477198151dce02d4c0e8ef33032093ac0ec0e91dc605440cf806f01da3bdc06683fb117e136cba58efb0ebe1d8c419980105a23bbcc0dd44d1dfd606601980b707e1605e22c845b1dea4c14779581580de05440cf82cd04b24becaff845d08be3bb47778efb1dfe604e1cc900ab0230544be353c5858a0a44bba93c526e1603e26d97c6b01b208c91782551de6177c2fc83e307fe3bf2c05c65d0a5d60269658ee4b00f177c355580587f60ff477b857d1df1600e0d082c91065600603782cf104d5ffe05180a908b6116422e845f1de63bd477d8eff00f24c14a6897cd1dd54f7616382cd1dd64f7477457fd88e61cec2be855caff74dcc92257f9a71a3b7abfac8f31de147f60d681a923f95846775826301c20b2c12a82f728db0a44774424ba99e5fbc131803d2fe10846125820f041a081415c835528da083410282bf0cfa1a0c15c8ee90496177c019802f005601541088ef701da4fccaa389231df63bd423981451dfe3b7c32384db2b4d0846106802f1dc60a3c774834103f2116c06f82111dfe0b44bfa4211841a081415c8e851dca177c10782112066182477e96111dea099c01e94d2afef0e6477657f580de4dc498e92ed033e5f1ab16c8612c595fce1cf8eecafe3036c03157ef87e63bc2a06c29128195fb60d081ab034e3b8c76f94b71dc12246bee8ee7040a224498c88b70bbe094245bd335116d5fae7988ee487f30fe4bf447cf85a21f3abf4d2591de55f9e3c092ed10761e6c20e801102cd578e05b82e32bc545be037916eafcb3ba4bf1d5571dc15f860cf97df833a47f68fe8edeafbb038416a825d2fb70fec7f157d984ae0a4445357d788d2117c2328ef31dee3bd4beac3b524895f4e16393a3269e4b440fc81ff10ce0a3c774868f2aaa4a1c321834d2cb95efe2f188e72f7d5f460a48edeaf933bdc2ef82c711ce00841768e8527ae116c22f845d1de63bfc77d80572f9a3b8c07788611dde1d5476f81c12f91239e000800b11cd5f362ef80570c1617dc7738efd058e097c01097cd27e23bdc20597cb2f9f01c422c93d6af9b17dc77e860b1dce))) (q (ReplayFast.packedGroup 6 0x414616f9344a073035c0ad8060a05740ac0d781a31dde3b8cbfb9476a05711a4168806f207240ac2f38790a05701bc168846901b61e0441683fb025e40aa81cc0db0f0220b41fd812f0bbe40aec0f97d09f170fcc98d4ead88ee1dfc77a93bd104a20d4b8c904f1dd13a8677481f911970b4481c477f8bbe1dfc3c8ced31dcd1dfe2ef845b01b604bc2f38eff08fe0b7c3539249289a190c3948eef06624f640658ee900ea07fc85d8ee086630b4c0298edf03560c94776902b2bda3b8c1c7815106e22014403878d2fbe02b2148c06f05224b420e2d60707b904be09781c51dee06fe2008ef0825f071477b812f08b23bd40df97e8825f232c77181c51dee036c0978ee7066201b400080091dc206e40dd8edf1dde054475094ae8663232c77181c51dee036c3c8812f1dce066c7568efd04c20cc49eb8efb05a63bbc3bf80670ed2212c82a4ead91963b8c0e28ef701b606fc779812f1dce3ab477f85f71de23e2c16982cd1dde3ba40e1877f1d223becaf78ff50ad6514a7c5c1bf1de63ab477f85f71de2071477b80db0336209c3b195ef1dda4cfc9724ead838a3bdc06d812f1dce066c90582d51cfb209c3b18967abde3bc2465c1c51dee036c3c8812f1dce066c0d981b1036a3b7c77095651dde01b4169832527ae4bfc12e8eed24163bac8158efe8f23177c0df8ef3018e0fba0dfc12f1dce1e4476f81bf1dde0b4c0cd81b91dc201b40e28ef703663b8c06f83fb08b6209c98c89670bce232c77f4967a66a0f7a465c7911dbe04bc77381bf0382031c06285df0bca1aac77e91650c7d1f361f994608f23071477b845b025e3b9c0cd87911dc6037c3e684db1df6070c0de8eef1dc25594169832500da054497f47cd838a3bdc3c88ee308b6037c45f4791838a3bdc22d812f1dce06c40db81b51dc23bec77780db09b6232a193c0b3018a0c0c918972a841f119c3c88ef2838b04bc773819b038a3bf41078eef036a06ec0e1877f1dc63b8477d80d700da0c9c77987911dda52747758ef1058e097401f92f88f2311ac2318eff1cfa3bd2193c20f1dde06ec770806d036a3b8c06b81c31df606fc76f95650efe04bc773819b018a119c26d83b31f1a3d749338eeb059a1d94774939d049a3b92107c1c51dfa04bc773819b018e02cc06282d3041e3b7c0dc81c103663b8477d8ee300da035c3c883271dd6259c75687ab0f993ab60cd95a110663bd423584671dfe3bcc73ec3b511b9259e1c79494864f1e441078edf03663b8c06b812f1dce066c06380b304ba0e4419387cda9320772193c791041e3b7c0d98ee301ae06e4770806d03823bec0978ee705a6066c3d587b1106652fc23385df064e3bca3c8c20f1dbe06cc77180d703723b8403681c11df604bc77382d3038a3bf40cd80c71d0a482c9728eff1dda1c34c0a8ef308ce20cc3ee87911dd609748284791ae5602cc918947e841f031c059820f25ca05442d5d39f1dc5083e0978ee7064a0b4c0628e850b56083c77180d70eaa47ac7758ee52b6650522d5c12f1dce0c94169819b018e03143c8926710124b742d5825904ba3b947758eed282a525492782a5071e3b8c774837101ae01bc0ff89f30e524c7c2ef92491dfd16ae0978ee7064a066c06295ff12ce4b5406c8ee51dd23bac126c2a5282907160978ee704c2071406b8ee3036606c40da8edf1dc23bbc192824d041e3e2c93380050eca0192126c1c501ae3b8c06380b3273e4b920e2c5ab025e3b9c130819b038a3bcc2f283ff2e2a0b4c777877f049a4b8c03341c5825e3b9c13085ab0336496477a8071038a482c77f877f1dde1f3476f96850062051a3e6c2d3064a4c042ef958c8eff06d40df8ee302a23b7a0e2d2591dea04bc773826106623bec2d581c5272e3bc20e2c071025e3b9c0cd80c701661d7c3b287630f121e64ad087b12b3a0b341638eef036a06fc0dd81c51dc63b7c770849d2aca157c0b387f903b91826ad8828c8b5704bc773826101460cc477d84670b563bca198c12f1dce066c0e081c3036e3b7c1988eee8b57118cbe543319d5a3b8a193c463260a3bd2126c19b037e06ec0e18edf2aca0c9c77d406582a60192107c1b303623b7c9798ee0838b06d40df81bb1dc64d1c76f412f825e0314b9c413d8bfe093a097c1c51dfe3b7c905812f0279071606292f5038a04bc76f41c5840a0834774820f038a02cc77181b1036a3b841ae8eef1dda0d0cbb38ee91dca3bac15c8291170904f606292f51dc606d477781b11dc20714107820d1cfa3ba2097c1c501ae05442d58eff049a08141068ee51dd200f402f875f0ece1e243f1813d1dde04bc3e68608827b066c0dd83312aca04f22d5d20b0b56071606292f5040a071490598271dfd07160628253038a3bf40cd85df0bf217fc77f8ef308d2517c76f81bf037207040d98eef1dc23bec77182d70e5601b406b877ea8bf02cc06292f5040a3b941318eeb060e3bb41318eeb073e0e64a2f8ee29d333a647784e7d86ba39f2c13cee504ce098c304cefd0c123baac12d2f51dcd482e90592e59df255dc0ad81b31dc5482e972920b1dc54b969728efd02a23b7c776870d03720704488851ab02b0fa428d924d876e133a905d7d7018a06cc0d881b7036a3b7c7708efb1dde49347768ee7302a036406d8eeb24163bdac0ac2d70e5601b40cd80c70f02232c40584db0d22) (q (ReplayFast.packedGroup 6 0xa34321865d1dea0ec420e47a182123bcc3e18edf004600a4097845708b6032ca6787551dc5059e3458eff02163b9c3e18edf034a028407882eb05ca3bbc77483430f42059a345c10b1dce1f0c76f81a502123bcc05085e708d2231c5018eeb01b21a2c19288051ddd280e46381091de6042c77387c31dbe069407882d905ba3ba47778343064a41343dd879b02cd231e0848ef302163b9c2f387c31dbe03c40118029025e280c06680db01b212b40658ef71dd60c94238846d1dde3bb477d8ef5073250a44634a0382123bcc234810b1dce179c3e18edf034a01b4050934f0f024b74416868b14063bac12e805b002600141f2813525f1280e3e18edf02163b9c3458eed064a3bbc0848ef308d20694050806d25da1e6c078812f07320e0c403c34102cd1a2e0848ef308d21f0c76f81a5014201b43c0882d269e4b740858ee70bce03c497f860fa6020924009805d07bd12b60848ef30f863b7c0788023005204bc06680db01963bdc238846d1df642ac77a410b821604360178250821700bc97b8eef02163bf42fc810c82c7042477987c31dbe01b40d280f101424ccc26b8ef909b63bec9a7880925da1e6ca62836f02c63b8c1c78179280d0be60848ef30f863b7c03681a501e2028499984d71df2136c77d934f10124bb43cd9469068650640bc94c5071e501c771410d82123bcc77f84690f863b7c0d2806d014203c41f58eeb01b25c649768ee90f36419a085c7c30212057c30d810b05d21e8a085d3f912ba183c369810c82131f0c76f8031021206b4a278efa82131f0c76f84ad02123b9c77683251dde4e7434585df014200c400d8023005204bc742880505f23bac46083991dee0e2c1c180db0e521becb4f880704c2096477e8ee50be217dc36c8eff02163b84036934f10ce1a4c32189e8900f00c401487c31dbe12b41928eef01421a2c2ef939d100a04bc77682f91dd60e644608ef701b645bc77495571dc201b49d181fb1dca578c1f442f980625a1405080d9273a1a2c2ef825d22de3ba43e18edf095a0c947778eff2fa60be4036838f2fc50be606c97d305f2002c86787e0900b0b741718eeb1dd2036412e916e82134e7434584ad0f863b7c01785ff26b65c6497a8efd1dd63ba417380d904d23bbc0d581092b5a0d843f1971e8f833bbcab48ee88f3f1f0c76f8023005204bca3180ed1dde4f441928ee68f1f00fc7a486ad8a4a3bd2345c03107d912b601883ed28ba11ec77d87c31dbe115c0d6846f1dee036c07880a108ea3bd4038933309aa3be43c0884b269e219c23e8eff0bbe3bb43458efd0e1a146c25684ce8d17102c24785430d211816031800504850dce3c789f28213042477583731dce0fae16d87a286e71f0c76f81ab00de0284192837308ae11ec23e80ad1df63bfc4038a0286e71f0c76f832503fe042477581ab00de02840188023005204bc9eb87cb100a209c13a83730c861ca43458eff05be032c35680e90bee3b8c77e815104c21f02084c7c31dbe06ac03780a100621e7c77093971dea0424773832507d64f5c402882706de4b8422c8463071e3b8c77b8efb02de3e8a1f5c45708f611f4ad68efb27ba3bfa084c79f1dc2042c084802f1d0a18141f594258192093a9eec80914050fae742879f1dc20424085860507d54e5e3cf8ee1021604240188e8508ea4f749cb8ee6a7bb11d43cf8ee10f863b7c0d5806f014203c401881ff064a4f5c3e58805104e4dc41b7837305e6149496a8efb0f7e152493389e6a7af1ef4a1289f28f3f1f0c76f81ab01e2059c3e18edf035601bc050879f015a4e7622b945c8f431e8440493910f3a1ef40ff832504e2090c1799418a72f18141f853459dea177c9824f7da93a3bb2306c023005204bc06680db019611cc77b46058c0a183436c47c3825e0522050c2c3005e4bd405047a3805e4bd2050c2c30062006c0118029025e3b9c16a82d3058e0b3477f8eef1dd63ba43e18ef70f4641bc0658ee3268a5a7c1a8939713d23b94aaf86a90d4e00f412c8efb0e6e15ac25885df0156028474286d90c0217bc7798efd07f6534c7be8ef5086227629cbcee7059a3ba41698eef268a0d4416a8eff268f12c4c0553459dce0b1c775812f00520b0c3d182d31dde008c06582cd1dd200bc94382fd07051e8e77382d31dde0b0c0979345071a0b5477f84791dea11fc77d80230f863bdc1668ee905a63bbc078834106a23b8484f87a310765fd29a2c2d51dfe11e477a847d1de60ec423f8efb059a3ba41638eeb05a63bbc05282c301e200bc34d8287051a0a941a083511dca3b840fd909f0f3a00f43a647c385aa3bfc097847327b9151e01983ec891b178c16a8261048a1f0c425880b0a8d0fe6017812f2f8e117c06d85df00664d149a38ee7041a17fc7748efd00de0b449a7883310ce210c34786430c8e3bd423a842f08620fe42465347a68a036c0fc802b004a04bc16a934700de01c47748ef505b2081c23a8ee5019603a412c8ee3048a0544978875f27394d1e16a845f01b607e40978827269e1ef49c88249064a3bb477782dd07320e0c1a08301051e09ec9b88ee8a68b00ac01281ad033e06ac77d8ee31dde11ec837531f88be11a42328ef71de63bd403c88c0a637036c4b352f388be0b5c41352e59dd201bc3af883325c75fb4777520b88d2179c1ef424d85b2093285dc25d2d51) (ReplayFast.packedGroup 6 0x180ca2687b10bbe5d12011c73b08ae1572009c2e905d63b9c3aa8eee801f0424779810b1dc2003c23384610d5a3bea007c10b1dc21f0c76f80a101e2008c014812f02ce3bec009800f00b23bfc191847f0196038477b94cf27f63b8c77581510a810386070810d1dc503860848ef301c23b9cbf780290046016477f81671df6534477581411d4a177c3e18edf0142004c0078373064650dc0d5944d1ddd050602c8eff01c23b9c0b38efb004600a40868ee329a20974775410d801e059c77d83730026042477987c3117e3b7a02cc1671df6003c1b9801302163b840848ef30f863b7c01180591dd64fec77b810d117e3b8a086c00f02ce3bec02c8eeb00261f0c76f80e11dce0dcc05081091de6179c345405982123bcc0708ee70bce059c77d800f06e6004c3e18edf0142008c014825d02c6067c77193f12fba3bda007c01301c23b9c0b38efb02163b843e18edf014203c42928ef500e201640078eff05d63bbc0d593c6801f01640858ee102ce3bec2928ef50026038477381091de61f0c76f80a10bce003cad38eef0c8e0b8c77440598192004c0b38efb0f863b7c078809f01b6036477b8eeb0f3e0b7c16c81411dfe3ba43c588350959004e0708ee702ce3bec0848ef30026036c06c83731dee3bac064879f05be0b6477f8ee90bce27ccb0184ac8027042477987c31dbe135c77c80e11dce059c77d810b1dc2008c0148013033e06ac7718eef0afe0fac77f805927e23bdcbee8eeb2b260e7451440598afe02d4064940106f605bc0f9401381c23b9c0848ef300b23bbc00982dd05c60bac7758ee91dfe01bc0ff85e704ba4a62009c24701c23b9c0098eed00b23bbc0848ef302ce3bec0858ee1014204bc976931d021a08f411d825d1dd60e64aab83831dd20d049b8828f060108f60708ee702163b84050802f22de4e8c77481fb06a25554aab8ee52b0e0a3c1c792d31dd504362ef85e73035004e02c8eef02ce3bec08680131dfe0c8c23f873b300e092202cc1091de61f0c76f80e11dce02840788325021a004c77f8323104e4bb497f87630f7a09241ec83db0c0a038477380f1047a01643a542498f863b7c05080f125fe209c3de931901c23b9c084860f1de5004e08680e11dce059c77d810b1dc2042477980a10046179c123882726024c643de825d04923bac00993fb07be0fec77b424782ce3bec08582471dc104360b38efb02163b84086824780e21ab2086c10d1dd6038477380a1104e1ef41238eff05ca3ba412e92d4848f042477980a10bce0974123410d81c23b9c0848ef301420b7c16c8eff1dd2179c03792d713e503863d1810d05b63bac06c87c31dbe0b9c77781ab01c112b60858ee102123bcc292904f1de90fae23f873b28010dce0118029025e033406d80cb08e23bda0b3c02f02ce3b9c97b8eef02ce3b9c1f58eeb01b21f0c76f81ad005e094407092f482cf1f0c76f8167064a2014777416782ce3bac0848ef30c1a3bfc2f383730f863b7c0d684db014203c42568b89266520160b38eeb02123bcc3068eff0bce0dcc29f812f1dda0e641c595f906790dce0848ef30f863b7c07882d905ba3ba4777832506e650d23d0cf7d1ddd1a2e0078eef1dda0e649b2460d82ce3bac3e18edf035a042477984db02163b8405080f1025e0b7c306832326661a2c1928ee31dde0e74074838302da07b2191c10b1dc200bc03780711dd20c8c77a468b82ce3bac16f860d0f863b7c0d681091de6136c05080f102a24c0a20ec5e704ba058a0b3c0d90f863b7c0d681091de6136c0858ee1014200bc12e81630bce179477f8efd02ce01bc0388ee91dea0b94191c65d02ea0a320b3c7c31dbe02840d68eed02123bcc26d80f126064ccc0a89577064a3b8c1918eee82c75384b8983e48217042477987c31dbe028403681a510d23bac20e80d90bbe042c77d84db08ce1e04416933507c9042e0858eef005221a47758167004604bc06c88050d163bfc0af81091de600c400d873b02c6118477a93b70f41058e3458eff02163bbc39d88691dd6059c09780d90f863b7c0d2806d014203c4976879b100e0e32085c8691dd6042c77387c31dbe0c940b148698d163bfc0858ee70f863b7c0d2806d02123bcc05080f1004600a409782df0c1a201406580e901da3b8c77b815108b63bb47ae92ff1df60c94c098eee900b1a2c77f87c31dbe069403681091de6028422b847908fe11cc3c08ef51df63bdc4168868883b1a2c77f87c31dbe069403681091de6028477580d9100a1e04416841d08f211fc2398ef51df63bdc434c3b109b65fbc1ee454f8ca21c9a20ec1091de61f0c76f812f02be1a2c77f8eeb02ce10740858ee7064a3bbc45c8efb09b603640d280a100da20143c0886925da1e6c07888c70e52153a463c12f071a0d0484f48b98052008c065803100361cec508838d2d3e4d1c1ad48058f863b7c0858ee7083a0c947778eeb02ce1a2c77f815f02123bcc018801b004600a4097845708ce11840658efb1dea1cec508865d0f430e34b4f88e0883b3bac0b3810b1dce042477987c31dbe008c014812f083a115c22d80cb299e22e4771441d9dd6058c77780d90d163bfc3e18edf034a01b40848ef3014203c499984db05f3513477d416382ce03643458eff02163b9c3e18edf034a01b40848ef3014200bc3d092ed05f2058c41a8ee90682)))) (q (q (ReplayFast.packedGroup 6 0xfec3a489a91d0a3bfc02d8ee7044e3bd423b8efb20563ba450c8726844f115c77980a301863bdc1fd80db13521d2477f805b1dce104475684808187019405184570192030c05e8efd025e005c9f9846d1dfe0c0c77d8ef50c060a3c1f38ee7044e3b941268ee90c8e229a113d03d0782089a1f3c3b107ce0f94412931d26b65c6475043e7801e04bcc074227851e40f40fd87bb044e4c742d98641119648241548ee886e30fecbf840c1895a3bba051c0a31dce177c06093ef1dfe179c779930506e23bdc84994b506010dc6060918b06e10f8ec088ee286e3019477e80c127de3bfc0518ee70bce3bcc2ef93051dea3ba477881538c8e120c232803f08023fd47a185b30c7503060518ee70bbe019477e80c128fe0c0c77f80c905b2179c7748ef31de218ec1f8930507563bd40a98ef7212619fc229415388ca036c20097c0818301940518ee705f6054c77b828f0bbe3bf431f863b0b66030477985e707f61dfc77f83711dca0a94bfb916524921a8c23c945486e309640fd803d2fe2089c3db87668183019477e85df0c7e028c77381531dee04bc98280c108f60dc423e8efe86e33bec77a845900e2036c1c7868705aa57e4bfb8eef0e5606bc9a7880906e208fc60b40c180ae030406541538bbe04bc00b8eff0bce3bcc23788c1018300b41f840a38bbe3b4a032c0650bbe1e440328021025e178c2f28eff1de60b7ca0d40659dda019405180c12705028e02a8ee704c2015c779805301463b7c007812f1dde0b4c08481ab0c0a57fc22d98111dda3bdc771839f26590196032826104ce606477340658a8e3bfc010812f02a60194773415382a6151c77f8021001e04bc9e883e71de64b2477283e3028a028a1f3c45705b60084007812f118211ec1f38ef71df6123401b83f924c1123616d8021025e230477b840b01b65fc43b38769110a212c319848f0dfa157c2b3851d1df1054e0a9879087c70ffc01e8457001e04bca6980631dea1d7c23b88231df6603c1f141538a8e3bfc010812f00cb12349ec80cb1dd201944d992f10ebe054c0318603807e3bc2246c2d5004204bc06484570c06181477988c108f611d477b8efb1dea102cbe7848d035206bc0ff8ee11dde3ba41a8958703f63b92302c3ff1d11180e3e180a28a8f0084097802305be3bdc06580db0816115c23e847908fe3bcc77a8efb277a01c44159319105a4b743b486030c0a534c01e8ee52b723b9cace89b30a8e3bbc774869b2b0e0d441a689e88c0b09841338ee72b723b92301c12f0042008c77b84791dea11f477993bd105a1da498c807108fe3bec22b840b01b60b7c34f85471dce607401e98188a8f003c09782612b3a019c7779811071612b61ce8ee287b74fd477743739dd63b94191c2d92f750a46165882684930c0c14788ca848f4e3477d423d82ee3b82107cef31dce0b1c06d8457001e04bcbee8eff08f211fc77a8efb00e20ec4bf791fd104e4c64c0783dc82cf3bfc23f8efb01b6115c102820d1dca3ba416291fd0521058e2a3813c8283003c09784d72f8d042e241825d058e03642ef88e710665f2422f8efd0bee3bfa084cedf03564f2a014c5a10bb5005e01481091dd63bf4776801702163b9c12e82c701b205042ef85f71de6058c74483f71de1058e007820f1df60064bfc4141805204247758efd1dda005c0858ee704ba3b8c0a0933f1df2056c5254141828218fc3868ef8821702d4418402988e63bf4097802902150436acc8ee08053042477582c71dfa043477680171dc60364239800f025e00a477c870d093a18fc2be85df0bee3bec779820f0346603c0b140299dfa3bb40848eeb021a005c77180d902b6050403387650f620364239812f093a25244a3855f01960bac77781a100510436239812f0219005e239812f01d6005c086c25d02173b9c17485f912e9005e0f98ef901d60364239801702ce3ba43af87c7021a3b9c174810a83e703ac239939e82cf003c09784e70282019c0a2957682831014778410d801e04bc97889b325aa177c9c38edf064a3bbc175839b0d4e190ca15401781d611cc097807705ca5da49fb8057002e3b7c7798ed11df255dc26b806727ce5b2477a8e910bbe3a62085c12f00aa17e4b6695ab0d4e3ba477286432ab504262398e8501da0b7c8f840e181da4792051c0a31dbe008406c8eeb01b63bdc097806511823bcc1ff80d71dc60334070948f1df6136c55240e181b23bac06b97f31dc5028e06b8ee301b23bac06d8ef7025e55dcbf9932c8143160c24b40658f86035c77180d91dd6036c77b812f1dbe3bb41cf8065265a55da032c0d91dd60b6c77382dd1dde0c9413082df1dfe178c16c8ee913664bc43af87bf24ce027c09d800300c9016633e82c080570ffcaac402987220772011c0ed20a1006677181510032008c77587a1014602ac02a8ee7018202c4742832523d656d47724019803204bc01482df27e50066007802b003200b403c80211dea3bf42308ef30bee3cba011c151014602a4007812f00aa3b9c3aa825d002e3bbc033900b0eca0e3c3d886030abe008a014cee31dd600a477380591dde0e440098151014602acb168f311dfa3b942fc977504aa51b202ccee300523b9c22b812f0e76157477181510afa3be4a26860b0bf23bcc7fe97288053054405180a90156003c09787551dde402c1c780230abe) (q (ReplayFast.packedGroup 6 0x14c77b8003001e04bcbf08ee3028a3b7c0d692531df5000e007812f028a014c77b800700b63b9c163825d01b204bc76f80630bbe028c77f801708e60ffc302931308ce3bd477d80190b02030c1ed825d064a34743df92f124ce1d7c4f380032175030e26b85251df2065ca0440a3800e016c7738edf00a63bdc163825d01b23f8c234841d07fa136c77c8efb00cb15f492840639dbe001c02d8ee7058e097406c80631dfe179c234841d142e4e8c9808833000a04d4bcc406380a63bdc003805b1dce0b1c12e80170bca4c4c77a8e911dd226cc978875f0145014e1ea800700b63b9c163825d01b204bcbee820f07f6116c77f8e890bbe018c774807705ca032c0298edf00ca235c41988270ef650dc3af87bd000a019c09a824280cb06ac0618eee80c7016c773800704ba0b1c22d80d907f63a242ef97dd1dfe0f54107800f00c63bbc175806501863b7ca4880751dc206a412340c3835a0be2032c05b1dce07fc037845b07f6001c163825d01b2003c0978833104e50dc3af87bd00ce090c09a97c680c7016c77381ff00de116c00382c704ba0364007812f2fda209c3de823d0485016e00380d900b60b0c17482e105ce3bfc7748eef00de019477b845f01863bcc1fd80631dca224407085df0d221a3c39586471df63bd4be28f8b1de1038600380d900b60b8477480651dee030c77983fb00c63b2c77240c380ca3bdc02d82e11dd20ba477f80c30bfe3bc498281531de9030e00380651dee3bf4134840b17b1018e01e826300c61d9c3f185c081831d8c0514065800e019477e82691de2101c5ec40a3a9923bc2032c06527c23bca032cef107ee019402d82e11dd2001c1768ecb0c623b92032c05b05d23bfc1708ee900de0b9c77782c3000e3bc41d685df08d20364007812f1de20fdc1ef9319028a209c0d58ede80b70154003812f00b63bdc9848ef501463bcc06180648147016c77b8055025e11bc065802d00423bf42ff949a80cb016c77b8055025e019477d8471019611c424e98051291019602d8ef7000e003c097806507fe0ff400b8ef91dfe028c16583b108c201c406c800f025e209c98c80c1301e0f92060c2cb01b253743ee875f001e04bc2ef95ab1dca5cc41f182cb266e4cb2032c46100e2016c77b8055000e036403280171dfe0b2c8fe874f0ef6177c01e95ab1dc9028e0d697c680cb001c0978021019611cc77f85e1059647f4989405b80b63bf4205800704d22f6202dc00700b63bcc03285df01460304061c2632fd50306301837081471d7c41188b680cb016c779800705da04bcad58ee5007a098c1b887670fc65844127816712e9016e2ff8162800f3bac0328efd000e016c77385ff1da5016e02d8ef71dd6001c02b812f01c2028c22f84591dfe3bd416f80790195028e0708eed1dd6001c02b812f01463bfc16f93ef019623b41cc96b881473bac05180c11dd20b3402d8ef701b6084403788270f7a27cc070800700ae003c09780c31dea01e406582dd047a3bba061ceeb0146030477482cd00b63bdc06d821100de209c3de89f3269e4e443c0880b03fe030c32382dd0d2609d41b68eee84233bb4775946725c503860608ee903fe0b3402d8ef701b63bac00380c908ae11ec23a847d1df63bd477f91fd018701bc9a7939104910306060825906e5030602d8ef701b63bac0038057014604bc06193d90182115c23d847508fa3b9477d8ef51dfe07ec038903d05aa4b7410893a28187016c77b80db1dd6001c02b80a300ca3bf40978ee900de0b344d987bd25ba038406180cb08ae11ec9a78efb042343144fe8ede81873ba403c895501863bd2070cee900de036c16f82dd1dfe3bbc97192f2818717c42fb86691dfe191c4ab40c186463baa02dceeb025e019477e800708de030402d8ee681830b6c2ff897480b70194003846f1d0a009400b8eff025e015c9ec8ee905a2424c21880a303fe0c0c16e80c31dde111477a8ef108ca191c1d78419106e20e43de939110ce27cc13a836d0d25001e05180651d0a3bcc02d8007002e3bfc24c933501c210c423482d91dd2030c2228ef51de2191c1fb841927b60f7a012d2310931001e02d8ef3014604bc77b80071dea0844774807727b24f44773802500a63b7c060875305a6089a060c19f03560302108cef301463bdc0038ef5049a09c477382cd04225f0c3a9427180b604bc02a82db124509360038ef51de63bdc126935f1dcd093605193bd104a4c740ff82cd0ea64fbc77f92e311960b749c940079de63bdc22d80db00b6003c097807927a23b9c00380251dd20c1c9f782dd1dfe3bbc97198010f7a413411ec3252f8d009609795ed27b1001e02d812f00f24f447738ef308b6036c05180071dfe0b7c065802500a63b7c1088ee90cba4edc146872906f20cc4777421188b6036c77683991dde4b8c19298010f7a27ca003c45b07f6036c051800f025e0b5410882591dca3bb41cf83991dc63bbc0d083231dd24b94c00931907be001cc088060844f5fdc777421181b65f6a02dcef30192016c18184570192003c097828f01860c1c15482b31dd23b9403781fd04b23b9c776924f07323b8c0cc8eef01ae0684167934f1da64d6c9c8821104e208f2061ce850e4d016e0518ef31d0a030c77b805b28fe11e477a93bd105a1da41b8803d2b663b9202dc4571de6028c0618ef701b6) (ReplayFast.packedGroup 6 0x37b2106c07908ee56420fcc11316fd06fe497815502b23e1a0b3c6830931058e076925082a75d1c8034141861a543a09dc29d026f504c18d41318d02176a097d25b2cf1043619684d51129042e1b39682821313b4070c4a3079e14e425f40c1aa2e03044ff40c3861a409c455922681833d54b6140b18c521732051c1c30ab9018e33e827f0ccd017e213948480b719ec341802680af11740d7883280a70bacaca4019824e42ca00bc0dd0521004e5288a8f06ce0db4541400f81be524a004c6a30d5611e4333400781ca0a9cac540058cf6531a001c00f1dce1f0c76f80050006001c9648ee530466082003c00f1dce1f0c76f80091dc6054400280ab0006033477582c5000e3ba477982550bbe42c2007ceed000a0b4c77782c709ba3baa004c005000603a477582c91dde0b1477482cb1dfe0b1c77380ab0f863b7c0038ef300121d7cc06814109b63be41f58efa8013000c0748eeb000e3bcc00282c91dde0b1c773824b3011001e00282c51dd20b2c77f82c7245e3b9a002c0030162001400397ff299d001e002800f000603bc0038ef500125fa2003c7c31dbe11942318006801f00140048ef301521f0c76f8003019a02dc05a812f01da03a498f8ef71dc63bfc22e8459001e054477d8ef51dce0ed477698131dde57fc13094411df9003e0048ef308ba117c77d8eff0c16515a004c7c31dbe000c22d846908ce3bdca6780079dfe006477d4005800e001477380090f863b7c00180cd016a4bd412992cb1dca098c1338eeb1dfa03b407485ff1dee3b8c7798137117d002600387c31dbe00240a88eed27563b8a004c7c31dbe005c0518003002e00243af87c70f863b7c0d28ee1000e0014773801300b63bac06680b5001e04bc02b8ee900a6602202bd59903ca555a029c1fd2789005e00380051dce004c00180cd00ae4be2009ce8500de01b47748ee1041a0d44aaa8a2122e1001600387c31dbe000c06680b5001e04bc00b80051dca07ec02f875f0eca1f1c3d88eed00a6018c77593c51dd2004c1c7839b1dc6067c78492fb02f201b40864013825e001477281fb0006033405a8007002e017c3af92f10486014c3e380631dd64f1477482450f863b7c00995570482069477040538f863b7c0028ee503f6005c02f875f25e2090c7768007000603340a880531dc620cc1cd801280bf0014772803d002e1f0c76f8003019a017c0a88ee30182533a002c0170f863b7c001800502a23b8ca6780c30ebe0302061c0070f863b7c0028eed02a23b8c1cd80170006033474292f1002620cc02981a504864b5477081f91dd255541568726800b005c00180cd00c63bac061838f000a509c3b34005802e000c066805f0012000400240c3800e004c00280030f863b7c0cf8ee3299e06b477d81a51dc2005c061878f1de1030e00187c31dbe067c77181bf299d002600187c31dbe067c7718009299d00160318eeb002e1f0c76f8003019a02dc419882725f23e343af87bd000a019c12283d92f7d018e00b80071dda0e64009805b8f863b7c00180e91dc6067c066860325f1005e00387c31dbe000c066825d1dd63bb407680e907323bdc7718151033e39f4009c06f00da5f92004c0cd12cd001e3e18edf0006033477781ab00123bac07680e91dee3b8c0a880131dce0c94003401380123bac77780030f863b7c0748ee302a203b477b81ab019a5c6477498010ec64c6a004c00904c6097400b8ee5040a3b9a004c003019a1f0c76f8eef03560024419875f00263bc202bc03d1dca081400180b525e9004e01f801280133bbc3e18edf000602d4037800100163ba40048ee5040e3bc400b80130ebe4bc402b8f311dcd015e1928242802f000c05a825d3049004e00180cd001e04bc031805f299e0f8a004c7c31dbe3bbc13197fd1dce0c944a040079cfa000c0768ef70f863b7c06680090276499c77887652bdd000e0018ef30026001c23d91fd1df5001e0018ef3000e016c773825d00261f0c76f81ab1dde04bc02b95691dd20b1c06c80170ebe1d9c97887e313660bdca0685df051e3b9445d83f0802f005c77b800700b63b9c12e80c180c63bc2009c0171dee004c0018ef3000e016c77382c704ba0364778803f08021dec47380712689018e01f84012fe1005e00980031de6015c003805b1dce0b1c06c812f08de018c00b802101960b94774806f0186030441340c380c6000c779805708de04bc00b802101960bac971406380063bcc07080628147067c771406380c63bd477f80031de611bc09780570186028cab48ee90c8e016c7738013000e09744d987bb106a1264218841a8187018c77a807100063bcc237801300ae001c02d8ee7058e097406c812f021245bc06187c08213000c77980e18bbe5d72061c013000e016c77382c704ba0364007812f047a4c02051ceef035e068477d92531dc5018e00197e88027000c77980131dfe1194be540138026018c77d4013800e016c77382c701b209743e1801302123bbc0018ef300ae04bc22e846b08c63bdc77f8ef505d64c22009c7c31dbe115c0018ef300ae001c09797d71dfe028c77d845d08c63bdc77a9309002616aa051d7d71dfe018e3e18edf0152000c779800701b23bc40318ef700325f34ac64063807e02a40018ef3000e016c773825d08b21004bf88ef50ebe042c9824053801e04bc09897c68007))) (q (ReplayFast.packedGroup 6 0x1d48cf50cb9d8642ee85d90c58fb23724861c62f181142ee6ea974d1829071639e838c801b56fc00681c4a163067c0d590ca9e4b01ac0388f24a15713b47124e898c8e3a221f1c3e321c132561798c94a13f01bc03580711e8d424e36c905d896212bc01a45479a1e367c1b08d5a886b10d42a38f11087e4172847c4ed09fe2fd283dd49501923fd2834c7410b12241c2c2506780c611e4a7b50518a6a591a827c50f09ee2b42826c0b3016a154c1c18742a097550c70a50479c9238d42a18e70859b35a45a881d11b8907fe0ff82cd04e540f633e85af04fa198a817c27f276140b629d8119232140ae23c967e9f1f01dc7c74b3783760d3c87a4b318166031c24e4b1f96622c7c59b4fcb9f961bfa813c53d1561404e8e796f3228d2d1610781191481195636986550a5d18f631e8b44a01f117c92b500b8aa214b2803c73f29a21d027fec30122f93fd6076849c9b8f38ac6e384f5155d3f8ea8e831c9f572eac5da84ff174d3d16037806b1e890626b3481889f4738ac5698dbd0a1638ba7c6c6d10daa18427c5c6750ce6314a417c221137a1884aa5440f89d649ec417840e9efb172430c4b6382be2d8a7b3c63f1d693d763f38f089eab18fc68e4f498dd248427a1cfad101934b67188d2c9e6714fca324f2f8d2a531a78dc6e50c4a1c02784c86b101e075495996ad0ae92d8eb3e8394959306d420e4a4394862b240898b62825700c400f812a9deb34d43398d5096632c7c5984b45ae9e472258fcef5168a0db458f4f03819e41a277fc1a7034a411a77ed75903da16220e7c46b0596068c0e792d09df714dcadd41f983f22bba77cc0d101093bde1b097269deb0d8c1b08b2e9de73eac0a6900e9de334f408c8b349b17364c3368d9a95b70a3415c42cf85a60b3c8964a039406362c5b781cb15b53bbe56e8a9d03a22902776cfaf11c13bae23587ce9dd327642944ee782f63aea659cb751c2a568c7374c41988232ca772c6d10d961b5c3044ee386da4d82770c36d0e613b7e1b688949da35ae494a4a8f833a2a3a448c5a71121241e075890693674f8c4d94633833a18ca63fc67118fd33463158cd09d5b067c7844c2788be309a59dc02f167504fe2d9813e846b16cc11a4ea58a7653f2500c1a714013a8612e959e9d3311848164e898866605a198c6c706611f3622d87cc9d0b11eca004e7d81da520272dc07327a537fe2d391369bf3033cb974ded80725d926d8c46d2a7536b623c93b69aff134c83d4d6d82f65b1a1eac19107a9347633c9482990701ac78d4b898e2e55825bfc66d1b612d0637c91f4817f1b9405f4b3b8036396a56ac6712d812b2e33696fe957b19d47b347d58cea1f52552c55b2c452a6e29d95a4912f038c44b4a8f81a25ed2541d541024d29b60d2973e8f570a4cba1454d85ca1974a7641f78a9a07dc3d54a51a3de47748c64a3f92b246d250cc5130b090cc636686d50661284617382529407280c0e681d51681280e51f8a9a93fb479c8d949f38a6a0f3c27f918693d314fc7a749e786c2251a4d9d231004d26a63fa832a9293150c4a44981ad8a1a9a4bac35f1f7d1d1e36b86cf2d2e148c939459b8b22166c3a3496f91561fecb93496783ca0ea24a6d3531299255e103975e92ab439438690c292930744780494786223efa266c513099924deaa6951a925f1a0c962490788e6014a473d64328452386bac84990b09235e43a884f0b8e1c84aef48cb88e61272463c1a30342232245fc55b0a5a14a40dd86cf0e8922e6296852929521b3c36996970e8a555c33448b7914e032c2ad975a914f156434d873c91231a54a6386690cfa24da442ce090a0e2b52434c6670cc20b9435548679afe2b2c6d68abd09f237fa301c6031e063c1a418d7b326e520ae11f8825826a0cba1b9c13506e5201e1bc88058d2a4a823e1c30f063d1f06854815120410e2e17381bb0715181630287408f7f4b1c6fc47b78dd24d623d1c3790c0a5a5a014c67900511e8611087908f3f1c6c188889c8f2b01141e8971d01051e46451872310f21fbc3c5478f8cea088c43a87e70f175e742e347858b1e1ac4af586628eff017c369970a8ef7045c62e475582be5e323a9c4e901c11d3e6418db30796377a3a4c5352ca91ab60ca873b03860bac349c17107191a460cf81d88d1705440cf937c8c67055c9b546318226045c59d461f861e241a307c4a9084e1836bc184ce8c17109cbc145f98bf2558a2abc6fb0aae1a7c39e4605874a0e8ca68873e8a8f10d482544dd89ba151c5f0460380f63c0c8098299205d17269b983e88b830b9ca3545ab816a51f22a3d5b709ba0f245ea44dd930256da256ca6d0232044c560448f81c6026a246c53b22e9120637d8740883b507c3a0441b86c20db46b643f981ea1e121f5c463082d0f9e0ca804b03250f9645086b70b890f8e799843921a90f6e02592be87ab038c1e0c04b012d0dce089815d0f2a3e22198d37307d90be630f862718110bde2aa8e5285c319eca1040b1816218a491a424184420904190429189fe53ca118c02f003608c213ad5070bb109c633e827f057d093643a87e712de171a125c24b22ba0964895424b84c2099c87b424986f25bf2123c6b7246d090e35986af0a765452120d5e70b9108f68d2916b0686423a113c68305810846018801f0245083e08b811316bd015603c805505d2) (q (ReplayFast.packedGroup 6 0x36ac2c884912eb6530401286cf0e863124b8495190d0e057cae78dd0817f36cc59c8dc9017e14fc2a98dbb09461b9c85d8dc50a664da400686ff29e6127c3358675059a312404993ce817f5cb485d8db31a56372459c8db71b8a14cc9b4800d29e619ac3368dd1084e546479784a1017e373a6dcc39304da0bb443f4db79ac235a466389d3243e22ac3fd8ef7242e057c13697090efe12846e885930f3d36d600690d89b57154c28d85849b4b1a1cbcf48e18aa6238259ccb391b6523864f788e10d9e3eba359cf990d6653a259ccdc9001a369c6ea8b390a72228442881091b7527ce4df86fb0aae5d6a43dc9bf0dee154cae0916513ba0df4bad81f52d8a402c7a894a8840314e41e789f30d621acc43d82009ae726fc36286c90aa65ea44ee975a9acf08842c8830d2c3a4a5a146c28d2ebe0b8c39f4d658cf63cba6b1c6db246135862768dba9abf1a0c04982be817f1b9418793290b8602fa4b3c9bf0c0a0df487a95d912cd331631d899298df169c34a8668969b039c24c4b398ce637224fec71f0e3a27f2553c27f1ee6018a4f1c9e3099d2a4632b83588cb35a744ff400d8e2e00346eb43518cb20d44b8546598cf6109c02f86650b4e513228ad5192eee1b4c5194175a30e1342006ce93001a139c32c81751b8a5b5c6d9400d801a1b6c93081751b6614540ba8a911b652a86950865306b12a4691f800d0db64f8c0b8910301c336ec6248dc91b4e331cafb95d701c128ce213805f2e7614b228ac71f0d761ae45a881192bb50036749800d0a2a1bec34a8f6f0bda4964bc245159eaa00321a9cdb518de372a006c35302ea0c140ba83530a2a28cc37d8695001a1cfa519d74f0c6e3b7242dc9bf20ba5bdc01a46598aa627bc36795191dd90d762a986d30d9a14a432c880686a70d4c2a99235066e5d3c31b8ec4862f3f84afe86571f8105d62548175099d06265a586d882eb36ac6de86f7021e0d4c91f871f0e3a55042738cc502ea013c0258d670052247c1388c49062e0d7459c8d631aca357c03f81cd03110d7638f86bb0e3a0c743f38f09169a36fc6d2807f039606261118188862f1c7c38e8a3282eb0d4c6d58dbd198a5504273923f0dee043c25486df0e3e1c7418b86d9024605d4aa4852f0a7e359ca8f85a10cbe5c2c1ae8c4906be216c519ca9114662aa45508aa700fe088c0e8818890b71ae43578d731952216c6b04d738d761ae43578d731b6e216c6604d6786a61c7c38c86bb1ace2aac7ae8dc2862f0c5c0914cc5937e36acaa084e71b7a1bdc08788ef09521b7c91f87190d721abc0b88f4f1f2a047c09089b30a7e373436c969f085a2aac6dc885b198937364778b4b10c536f637b851313dd36ae08784a906a648fc38f871d1b56496480e855313165c2455295391dfa139c19c8eb91d823a5426d91b31b7936ae254923f2a0627fc2a9851d15052d2e4df920e93df26fc2a98f9720d2201a006c353066e373491f838106be1c7c38e89ef09ce3754a7a88150fde0e4c1ca81c71d363abc760800d0a2a522caa481451d2a2d2c26d8eb924b249142578528969732fc5a5967b1b55003676081a301ba48fc1c083530d7655244889503028a555c92c8e951d663ae474e82c508ce4d340064eaf9b9a0d7c38f871d29ea20541ca83530aa60b3274ecec12a06136c92c8eb89d3748fc35d9451215d3a06257902b100d27be75f89ef0aa6371a4f7cebf247e0e047608dbb09aa134c74a8eb92a7227bc92c85309b9b0d4c6b4486589b621925d1c6952d4d201e2a9873c86a7496c2a989bf24b648fc1bc96b90e8e15642ad8dcd1d263a0436d88070dee4a849f196db0d3a052424a80cb019a0d4c1ac852516da515431d822f1d923a6c7548eb1064a5d545d14353a8ae1c6438d8e9104fe194c1a992c50a2e219c76c8eaf1daa3b5c74e8ec705a6116c0388eff2fcd3a0691f83791d26373428e8dc71dba3a0433c863724963ffa740ce810e4d371e6e38fa29d271c646e84dcda47e0de46e687190df61cfc34a8dd09b9b496c91f87470e3249dc36d86f72db65c8c93d8db91b9a2f5c6628aab047e04d4749527b937e186c82c83792d72145c96292a10ab21a745b686790ca208bc7ca8bd921d6564c7e78dc516a2073455652778e325d3c6e892738dba498633c8726a4b748fc8b6d16d2d2d495e33d924fa4825462924c5530b113d767ae831ca47f1c6c695427b937e3f04a8b827b20b948d634a8972a45f18ec82c4f0f81da4f42782cf0f1e0947f61d683d0a3eb043c90847598d5e1ae43ac51f18432582a8f5d1b72286179c8e550b58a7e5e6a1d0c33b074140d633e866290b704d4186885aa03f40d47e64f4b84b2407a301cf4b02aa180a853cfcf214e096485a51e58d024b128eec30d2445468e1b09277242d2536279894c9e930c347a442278126089a8cfc6812411463604f806093e719cc4f9518ba47e3e628c3c57f215d45d68d19040a2df146c8d6515d8df21c4a89bc5a70d2a4e2a2cdc2e10da654622ccc5990b3531960f28c6485070a0c1ad51038cfa547c36587268f470de4b5c87a2a1ef156448850f5a98218124fcc9f92cca481a872c6e50dd22eba4aec6d50da21b5c30a969112b94386330866705ca0a12772c2e31dc902c61e580b08baf5c8c99d91648b4b4e9419742058b4a08142eb475b86c2440c3ad8f1aa19f) (ReplayFast.packedGroup 6 0x29bc61690010242047c37b86df0e4e13245e6819501de0ea41d2837b07c6149439d855912ce1a141428b4b0cd10f8eafc89d92a060bf4328868481df02fc0d783970dee30b45e681952a72144c24a8a6f0992400436f870d29aa2f4c292855901de4a841d382df140a369c21a8bd907c6054455643e39f9e0f8a077c39901de370a5e9d16513b20e640774bcd817e29bc26483970a2630b4090810f035e1bdc36f87270cd60034aa983a707520dec3868a0529aa43ac5dc8bcd17a60c3cb594c2d817e550461681af072e1bdc05f8a6f03be079436f8727099223bc62585591d6d312e1ea86f707360e7ca6a92a12dfa26fc06582b90d3a1a12616c1af072e02fc53783d503ca048436f87272bf245941cd839d24aa132461686850d3623f2616c0bf2b821bdc36f8b6d0c1250fc15c4a6faa5602fa4ecc6f71d0e5b14a814397817e12a41cb48fdaf6e370a1cbc0bf035e0e5c47e9694938351fc1d348fd8dbe1c9c470c1e90aa6522c22295028af71a9c3a144898676546a1cbc0bf09520e5a242c33b07510e5eb4a80bf0dbe1c9c335839709121b3c37086fb099e043c47084e72e9e12147678c4b1e5a30b2244c6df0e4e1a142a988070ca2540a242cd251b965cb47964397817e06bc36f872711c2139c24286e10df634ac6ea974f072e043c7a14397872e4cf2242c6df0e4e19f40f4952b0992154ca4588072a0611cc4ec8a6f085d0e5e15a829b86764bf20d7cd690536371405f86df11fa06bc4d98dc91dba2ab214dc0bf1aca06be47e80bf035e37246b48aad1892311476c80271b8a35dc29a8da7084e3e520d7cd69051e23f405f8dc91baa2ab476c8dc50a1a07540d78cc72c161ba410c8ed726fd06be4e0800d0f3e369cbbe8535072e4e9c2bd829b0592122424281af25a10a06b4082809db312a44c548fd9ad23b646e488fd017e1b7c6958aad1b8a075476e92311892088c9a487e7101e4dbc5ec4edd8dee00343cf8da71b7614d427a88711e112606afc95c11302540a76cc8fd017e359628996f49933109c6b24c2d993258346164ed785da089a76ad23b046e1d12767c9431ba923f647e83391b8e147432090bb2391185630a96871a475ecc2e448fd8aa623f265fc6d30dae3df2625c223189523f676784810e865d3c31b958d067246948e691bb11fa41140a493552a7207840c948fd91fa136c6918361197d3b3e05f833f0c821b7c39380b907060b9c16e8cd517b13b264e689052576032a05cc0b9018a031c0dd81b50b6a273422581949d8f0464b0747a1af561e82760c55322d9246eb8196ed12353afe0e58372937f26fc7c74eb9937e433a75bc9bf21e93ace4df90929d6326fc82e47a3937e1e8a757c9bf200d241e4df8906926f26fc49b48b7937e22da302c9bf0c0909d64df8274841b26fc10649cd937e273247fc9bf11fd3a764df9308804726fc0114053937e014a74dc9bf2f59337e4df8cde9d2b26fca834e93937e3ada743c9bf2eb53a064df9772958f26fc5634923937e248a6e6c9bf2bb1370e4df94c09b7f26fca914db7937e54da6d5c9bf260d368e4df94d094b726fc52d41f5937e07d25a7c9bf2d3d24d64df8934964326fcab449b9937e55ea4dac9bf20dd26164df94da920b26fca7f48bd937e535a430c9bf27e11d3e4df88608b7326fc9f940cb937e032a01ac9bf006904264df921c81c326fc91240bf9b6602fc08486db1b922d4429d811901c248c46248dbb04462ab48b989da81c302fc6e4874f1b762d4408c853b0946131442b87ef1f12331a05fc1090db602fc00680e11366368c6e4879f130a369a070c0bf02121b6c6e4813f0e9e16e45b68c4901c2331cafb84e70fd6416443c89b88b731b6c09f85531fc25b144824109821216e46ea8b51153637122dccdbb017e04242dc805b1b920c142518b21136a31146ea88bd1b892c862998dc4936b042418289b51ba922f604993cf243e331a2dccdc9060a1e7c2dc8dba8f3f19cc6d345b99b461e7a084cdc9117a04246dd8c431b52003425185b90a762d4c5a784ed0b260a045904da98cda3742622c6751891310e33d87270d922d1e2a995188b73375437384ed001a53a2084c8bd021236ec5068dd509da16e44dac00d21ad04262a99235117a16e408448bd937e372405f88bd027e1b2c3629161118a0a2c0fa851b137e26d209fd23127c604fa45ec0bf0aa6539c0b8898b1fc23a047d3479f894600343cf90d71b511e7e006963482133724006974f0c6e1d3c76787270cd619f445e925f10aa088c08446eb8aa65c24375852c8c33496430c45b98a7614e45a34451aa02201a084cc4b1886042462240bf9b6602fc3cf845110f634ac6e285330b7121ee7cb887a88a336ac3cf8d2b017e1b6c9188dc91b8a312433a8533001a11426bbc00d1aed36ae05f86f70aa61d041af879f0db634ac6b4923118923a1c5ec4d73826a36ea59cd4a90a59270e4df8f5100464bf23cfcd2b0f3e36ca4c2cdc5114221443a98dba8f3f369c29c85b99b76574455645b5937e031cb9589cc817f37546e48d2b001a36cc05f85531b8a4da46dd8533198e1b9c25183110b72462c2da85bd130916e637384a329e61bfc455884f0f3e16e493c40bf817e36cc59c8dc91a56003466389c31b8a4da429995790cd619b49278dd0938726fc6638311138627746b989f31b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d524c8c9912d790e361c6934a8eab3dcc85581e913a6342c6128ca51e5a1c0c08788ab03261fec3aa50aba11e58ac6b08f730c5e41742cf8be5160e14f48788c170df6155c2a986eb17a2427659b8740a1271ba429e81411571423e314862f0c3630247e7c59f2f613dce317861b20ba167cbd88bb318223f3c7b98be50dd25bac28496669f4f18bc5d98fa717963e6c5e1506f9ab258ac69a85352af1417631490c29f1f102c1ff91b49ac343142cf8d611f1e36cc862859f1ac2186c7c7859f2ef6086466393812c153e3e30d977b043218bc7c7960b176535866b08db31ac218bc5f8503182d6154c20e4d61a06241746b05031a18a41746638c49206241a610e960aa0bb140c31790c52063186c5d99017a062582a803c0271cae363467b8c7d200e35226acc71b0e323562359d0170d65000e0938002a0630864b69502b9ba219c462450178d7212fa580c53b0a662c02805c53b2c3d401e1378f9a9f0b1ba418681170a0e3e12802c50f0a062afa789c71b0e3230c2774c6d30aa63ba440348199e26206439e4fff809a013c0cc4fcf8e3251140064f739ee637127d7cfaf2db238327d7c5332dbd3e9e7d3862f1ba234ac1378c489f4f4c445cc4fa397ba14f457e4f998a722bea5e7cbcf1f1f140c5f84f7d980214cc5f846238c462f643128dce8c4718bc3118c0e949f423c5274ed79dae2fc27b9c62f18013dbe2aa858a9ebb2cfc0e581d115b13c2e29e90f09cdb39b4bc78e0096af14e45ab4ad795ae13fc55f4f098ce65a6a6ecc53d1bb134b638d8d2c9dff244423b8edc9ddb14e4705492583be05ac4924215842a199276ec4a92f053b5e299853917bd1cb6059872c97d307940c94bd18dbe12a436c4a4f97d213cc5f5461189ee143c527455d8aba06f429745a98c26184423d85a8979f2f442768bce9dab14e440d4885a1562212473c4a911cd3b3e0e180ca9d5f30f4b5f4e6d89f613b455f4e31a69255449b64dcb8aa214a4bd48f51085210acaa34db588fe337a6d2c6a10d3e032a473c6df11cd35de29a85331bb106160c283569a9f1c5c38c8e6c9a5b1c646a74aa1a1762a82692c67b09312a8666380bf154222ac3f38dc9061a0c6c1108bd89a2b0cec8e4417582ea3d3a654d399242d312e2168660988b024c0ca4bd7826a0c441b68bd71f7d2f4e1b69229265e2f4c44a4c2d826a5a825ebc7f317ae41b25e9c53f17a52f5e29f87fb17a75c9c0af8910926f07a44c489372f352ee685a90dc95431c049a886e919951a666228dc88d2f1a5c34c80ca88372a846548aa10836345250ec697143a11d4a634aa19a5a0d847188cca8c331864a634a4b949604d45e849718ab645940dd8910923300342548970900b14dc9ac460b8d0e03be1379618817f331c0778b51155a02fc6e283739b760b360e684f506e502fe6e4860b017e0b3448c8aad198e1bdc2899753245e186c5ec970f154220146e84919859a03bc05f86df1b9224646ea8b510a6e14f46e28da71d8248c45558c4909ce58346634aa19b760d7c1bc8d2b128e1fcc3fd972702be2a8248cc60b01de37545a88aad1232246e27d8dba8f3f5d8439f460b97aa02fa166c91b2dea182c48d80ef0f3e07c46e48b511baa0b346e28aad0a1a2f4c6228da917465d3c31b90e68f3f03bc305891b154a154c77e460b923603bc05f800d177234ac6e48dc5155a2d4429b830f02264aa425484d11b52182c3cf4bb9923602fc555c4a909a25c242a9946e923735a405f8bb917aa144c07784e7001a2aac166891b1b892f5633592c497732ee428e4bd39b8a14dc6ea90bb1b692ee65558dc909ce02fc36f800d1baa36ec4e98aad244e072c45588b5111220541ca835f136253a429e8da70aa612a45a395030e8636946e84aab81de2d424dec9bd17b12a8625497088f671a543d94a6f816a52923d9c7b307d25e02142c2850e85276605b80c703d90a160da838281df02fc0779540835f26fc39f40ef835e03bc1bc80bf0dbe1c9c14282492542459428989b3072e058c34281711541058eaea83792d72058c0ca83e382d237321cbc1e503be26fc14ac17106b10a1607781af2d5606bc0f4851c82c70de415a82af2baa06341ac40ef835e02fc1cb80ef2df2358c0b1922f24aa416403e861b045e13449aa8c49052a0a1410e96b707c626060f281df07365bf4ad780ca914b5adc1f1d0a302aa401214acbd517ae2ee20b1c397035e02fc0778d630dee1b7c2898a6f02421324a118c4915560f8c0ca815f052a14942278163074e0ea41af870d2efe43ac4524295817e06bc1cb8aab07c60654a9c815f14de40040778d630dbe048437b84c92846312408f96f90e4e45944ec95031daa0d7c05b84450846260401a88ff258e18545e9861b114a0a143e0829502a2096484e42959e16405c14a9030914b2f545dc822311490f8e0d78397155603bc6b1808907c627061d494b307490f8e05f81af072e03bc0448aab14de358c36f81210dee1324a1183e313824a821f1c6f7017e1b7cbbf870d07320f8a5ebcbd7179b0c3c56a4aab94de0e5c0d780bf01de358c36f81210dee1324a11872703ca52b4b12891124a623bc22784352d8a083475b8dc32b5e1c34b6d83e2955311cc2274a718a46540a21ac39d1d5d0f8e8758bd881df02fc0779540850b2aa453897af155503be05f81af072e) (ReplayFast.packedGroup 6 0x7ec53f828103f632e412d8bb3184a1c1445a881526de08740ab966c85035e8412d81fb176634042c9866d044211520fdc28103f6138c12d86e90dfe22ac3f390072bca59e458c506f83960752803d5e5160d07ee0fd82818502096c37486ff11561f9c52a97a12cf2299a4efc6e92be61d5c12b96bc83f707ec12d86e90dfe22ac3f384e313bd2a4e1798c7093bf23a45f8967918c5138ebd0828083f707ec4ef8a930502096c37486ff11521fc445587e72be63e24b3c8219021e58ec63889e702ea30ca0fdc25b0dd21bfc4ad8bd917f604d40fd83d909c5277e549828104b61ba437f88ab0fce57cc7c48219021e3a3cb1d8027200e277c8374a9397960a0412d86e90dfe22ac3f39679187e12d67c495f3021e0864b1d4281850212d412d8ae30dd21bfc45587e72bca2dd2140c28104b612d437486ff11561f9c43a90932c090a0612d828094632cec62a44b5896a2b8c12d84b50dfa0cf471a81350c822dc482244b5896a19b4bbe44b584b60a0425a8bf08c6328c43188a92a157048408f8e94a13b09748bb5093844212d452695e515f93b5629b90d898c329fc76a8ce0968b29944748c60841f2d141078ac4896b19b490f88a90e321ba418684b529d11ace33b853907921aca7d1ce1311d22b822d5c5ab1309165610c85949b0f14d43db4a358a7628d25b8c1492a724d54b8b49df86c2277a2dac0c50b6907ee45587e7115257cc0fd8f8889c722a442c88ab0fce5a0427141d5968607545b84a3b9476538c8c28d869497033c52548fd9f2e3e8a43dc37911f909ee49e827a840313fc100475b9d8221ea372c6e50eb51eae06787aa848f1abc12341db81be076a7d3c6d11f4d2cee0188b3a9e4b01b47924ee5869a3b92086c6ed021903e607c970c852314cc148500f8596403a74dc0731d35292e02294888a9706a42a547db94961f6a123c71d048d0506374814087f305641fc4c3181ba600a007c1a3001d2dae33e97a283b7068c0ed4aed8e36542a563d4f919051716b5c8ac683f7011c186871903f516566af8aed2c350f161e285950b892cf61b08c3094772cf451d81d516d50a0638288ab0fce1c642c98280a11f46c48dd83f323892a562878a94997f1b3c65f4effa3be0fdc8ec4edd9dba10bc063812d1dfd417618291c89f4f1b5c7d39708a0a35d7c309502b879a0f2c55850178d3e3ada54ac4f71529402e0478050896b164cabf84b50ea1393667b853319c1391e70c85331c99324e044819885a70b4c7234b7399ba14cc67949b9961a14dc610438187020dfc4dc4ac995921d023ddc3790f3d1d2e0f48c93267918766aa861d1aa116760b890af2d7e00bc07f965c83f704440fd42d38a6e2dca122cb330a6e351a0fdc7f1026a3efc19781fb05a609143dd874b0b3a129c3a84fe3957e14ec51d4925816624927e7c1712a893e8e2a9855712e61a844e64fa1943654c4507430985620c2276aced519a53e66bc88bfa9f1b052499d81b307493dce3748ba8946b14e451a40c381863402796c6fb13dd030e70a8ae3018638d26edcb7b2bca2baa5abcd010c3a341a591cb231bb62d5a776c11922653ba6679853716513b66581853d17c138ce667853d16513796aba83a69bb314f45ba4d779a0218ac5d94d6199de13ec53f4d4189e62fea69bc47108e6071268dcd1b16be14dc7064d1b8a6614ec5b84ceb861a1842666c6e70dd233a265aca3b0a7a2aca640c30d1949315e36b86d1140a3e3261ac6e90dca33f2298c42f0a612f2661a8cb492bb1b2c4ae4b5b8e361c645e04b5589fe34e2550caa116a91856372861496b335dc7768de496ab37645ac4b239bb62d6a56bcd1b15ad2c5e62b853519012c066b883611a6d246648c85370a7a333257dd00b19b614dc5924aaba0a22f7c29b8afa954314ec29c8b54950f078c7b74a4bac962c5a4f4cd4109f62a1a4c8c01f012924665918535164d236e7d1853b1f311d565808bc917d5188e1868119079e3f8a30ac6e70dd233aa12dc25b0c45184629d8119098d106e1868fe4871b1b34774425b9ac2096c8f2861107171bf4550425b9ac22464815825b1db2358425486110dfa2a842cf902b04b6155c37d861b1ac21b7c30a86d9258e0c6467384ce84b70e3430886fd1542167c6b0861b04b6106c36786d709565a1c46d835507160d6a20dce331ac21d548f388f884b71d54308838d083638cc18686e92c1626447d0825b14950e3648c8d610c221bf43aa902b071a1bec7b986df0df6155c37e8aa10c36167c30a823909120d7c4f484e7155527a63748990871b358481586110dfa2a8448c861b03d21d541c689e91e590e3637e8aa11f9e405c273979b253611c424c972b01da02d41c6502b8c22358437e87550dd2371c28e96492cb13dce19d87a29e17369c29e8b509c67184448dc91b155924663088d610dfa2a8448c87551c6627a627389e89c67186c37e8aa11f9e424c5a849198c2240ac6b089190ea927a62cf861b2da6134493f9341117638ca3aaccc70c2318bc30887550c5e186c82e859f2ef647c45d947558c5e184478587551ee618bc6b090ab1db22ecc5e58c1706ce27a450a4fa78aa64272785c62f0c223e9c3aac62f0c2218bc5d98f730eaa3c2c0f48f2d91f2043c8574f0ba11e3dcc3aa962b0c5e3b045f28b071e16305a3aacd61211e1b7cb71861b202e)) (q (ReplayFast.packedGroup 6 0x18fa971c1bd01954b8610e9662a5ab2c6461295e514cd3076339867518393e2e7c592d4a5bb1b8c38b935126b222ac96a963f0ce62e2a96bc61b1d6a096a96acb930cee2f82300c5ef0c02325605d80be94d35c1c63e4217992a3052084c6d9042e042235ac6b514d1367e91a852118dd123e2478e970b192f9e23984710e852c265848be700fe2e6a30cc5a70c31325664a8d9ea5a7186c6ff9750a597168433c86fb0d2a1862963c69d0d36032a95fc13519c10d2e188834aa5773b4c1d34309809a0c2262ccc5918114acead8828ca5470decad749d58dd20c444ea5299984a19dc6694b3d89520e3459e49e9950a27a27b9c6e71ee549ee3398cd2950b14342798a8498b319cc5f242058cf209448ed820493df2e6433b8be49207492493d89ee8d6b316435a457b825a240c2bd529786fa05da94ac61b1a3a096a949ca670cee2ae22bdc0c5018e0df42bd52859a022b8c09a8e34a4ff39e43368e6ea4f34a8c4e451b1a3760fdc8d8523ba93e1d0a04ac01d0129486eae086a68c6f18dc05f4f8187922aca3accd491b1a486c67b40a3814636721a9c75906a5394e23c873c9be7199c330869d2b0908de91d82370e7d194e329927896d7156c72948bf96d6012c13848b9917e22e26f4ce490ce637a21b8d025155900f601e837082a305447c04d579aae37ca625d16d00ee2d2c62580348bd316442f4486988fe21a293dc6cf295a5c2292fcd510cea30ca77bcef724be485a93cd7370e7d3f1666e8539199d2d1e69a85391a7928ce2a9835d168e28ccb104cfb8a66351a3b9cd490a6634f22b9c53f2a0515162b985450ee532c667d8fc5196149de07b854aa4bf09b40af877e9be737cc33b8c8aa43b19cc33a8c36a3c714fc343859aa3b314e4b1b5051a2e2414217bc2f7019547468ec840123c50cc6198921ca1c71c9c2be84450a51434601c803d1e713bfe868840121c5345e77f840707fe474264dcc9b06da0d9c68b4c9b99360d8c65551d3880e102c8e9525b82e212bc216852e9be30324a584d919c4a4a1470f4d4d8f6e424a67dcd4d1b220d8467d49a98dde1cbc4d488ce8eb31d646f88e16a49f5e4c7114df187920f346f8475987960f346f042438eb2090a925cab90ce62b8a54ccf5d153148fe6f484ff1bbd1096212948486b7195c1ad52138b5a19a28fdd6b50a5547868638151208947567c58c870cee37ba8aaca670cea2b8a304c2b9058219f4304505d8c8242ec28f48e391c640da460c8c1147d25669e68ff48c6f18dc4ac451f8a3e41728a7d1fb229d27c6a3d858c91e327c412c88f09f27478420091d49de73bcc0ab81511f251036909840d22a9484e8aa8405081247da829d0d502a2414a05cc1c30171417eab9905ea2ab45542008407242548be23e873c9bcb370c6f25225a0c610048295025a04a2b7290ed2592439476eb8c85f90bd9371e28580be89f313e46e351bd9ac619028d1d1db1ba140962438ab889f338ac27c45e5a286055481045e3a04a468a2f0c5e10bc617948de45e1a27a17848a4521fa38a46c421f8f5ea43b563433451fb881210148a651f3a27a0fec8a040098012198a8b6c6630cca01e45a55155a3f6102c8f95135a6b64bdc1d35029a052096412e9100a05344d413190f2a03f448c1fd911e9f873f0c12e901e9f873f0c0a69028a29f453c200915884070ff41015115a2aa0fec8ac50b78c2a53ca847d14f07ee45523f0c0b5018a07ba3dec0d9058e0bd43f087630f7a42da7c7c46f1fe927e69d681ee83bb035c0ee40bb817627e2717c4e7080a0ff4a5e826322292b7e238858895a703b4a534a3fa2da102c20091b092b33e3c847450b947e2564af844f989f2142c2788ad289f32b7c27c8e2ea41f19fc96251f9a8ae5634afc51a3a34646b28efc635121d476e9498dd69bf7121c6fd51b581924caa8d9c2df0d4d468e1fb91b6a3170f34b7091f8a30f443412c9140a30b49aca02516da38a101c8d5516187520e949f682dd2945103e1e4840ea2670f241ec840ea1eb0484a9544f78a1e13dc56650e7806205da121c24329e53b9e8ed8ee71019435e339918ea19f339429d8b2ea18714ec59450b5aa5e2c327d5d77d1f55424eb188cdc9f4732443804eeb8cda19bc6674b05960a04645f74e138e0222ac456887507c9376e1408b049ac31c6c3db46bd8d7a13124b5c71b26b116562c985952c0921de43b896a98eb14d49ac4365aa6225fc9f582d118e904e61b2813906592d161b08ef702f65e5259ec6fb14a73e9c36c49919322113a4efc55312e50efeb44875083f707ec1df8d6089c71ba438c9358877f07ec1df86e904b612d638088ab0fce15b20fdc1fb1a1607ec12d86e90dfe22ac3f384b514a6138cb3c8a6489c707ec25a8a5304b61ba437f88ab0fce138c12d86e90dfe22ac3f382812f423e8a271d5f31f120a0410c810f2c762b8225ac4b503f6096c37486ff11561f9c6ed44b5896a138c12d86e90dfe22d440a88a90fe222ac3fd87e703f623a44ef8e13168a59e45f749dfabe6096c77589df2cf22cf2775cb9723462f02709c25b0dd21bfc45587e71f12043c25a8175004d08ee11d8eea896b096c37486ff11561f9c0fd88e91c3e096c37486ff11561f9c25a825b0dd21bfc45587e703f623a470990078c8a3e22709ce1305022fba271c1fb1b350a0611095f283f7) (q (ReplayFast.packedGroup 6 0x19cc6fe436f83a60c5473841d383a60c541b78c85087a2ee46398be4887b074c1b785cd07c735246688c0086df0c546f783e30a6a0dbc0e9935111520c5458b918e87c7173418a8e4886df074c2e686e30e2e0c541b78c8507c62f741488bde87c70c5464286e30e2e31d438b9351115621c486b97ab17d50dbe2e6831516b239246f786e31c2a13fc8c790471c6a21b421e8dd283a7173440d8749062a05b450683e303a61b8c38b836f0b2648e42ee436fa6a222ac6088221049b191412641d3871e37bc1a09351116621bc45488590fe21b8c7248a0f15c6411c29a850d21ba29dc28485450aea21b416b88c703a65d8c9a7882d10120dbc1868e35250a4a2419784e5094e482a1f1c3150e92206c0b68a0d0b9a4d44455887507c62adc9a888ab0dc61c5c4388b9d0b2612da1f1c16d062a4d44459886f15ae2d6472490470aea071c518416d8cfa0f5c138920d00e602341f18a5b20ce1b545a5816d2a3d173640d935111561fec3f388750e920c545ff86df144228344608c4f1aa22f0c1108c2310ea58142e683cb1a51313e0f4880d021e4cf40c9815f2cea0d7c9a582b5258923064c486fd0c820e2c14d833b05f6546c1bb88c123612ffe9a888ab10ea1c5c5ff8d31196a34cc4388c4e9a672fc466882212c0a34ea698c315196a28346f7918f0a72385265ac81b0e9219f4510920d0d9232d4697c2fb05ef26246e582f6996b1bf414d4ab797ca0884b02824d156e045c6ee4bff8e92206c980898914421b2c3638bfe97bf34c46688bde90e314e44384c858ce631cc62c48bf917e54aa63bcb7515363852627cbe51847334411096051a65206e3a4831510361b7c5108a0d1846313cbbe8be4989f5df48c7853d160d308e6f786df14423764627481b862a206c611820f24dd21c6339887090370c5455086e30e2e4d64925881b1c2931ce6688d3498d73bd48258b74984731646114c4f8dc61c5c506935897bb34bc6688bdc98475df446d918e983b4d0c0ca4bff8cfa48341eb827120ce3a6c1f14bef8dbe28825f0cbff17c608045f74b9d9cae37dc1008e1e87c709fc55383592c4e11e41f140098cfa09fca7b909b0d2e002258bcef517a634023a4c315218a1d2250acc731ce125d673690f08f433214643474992ea0c543a487a11f162e74647871717222e2c6c38b828f430c544ba87490f42355c110952f048e2c5c3c847a1862a25d43a4935111561f9c60e87170f411d263a48be117391d2650a935111561f9c6118749189d308e9a888ab0fce1b8c38b8c230cee31d4b2695f319e5308e63b8535200d26c6235927692eb25d418a8b9d0dfa0cec4d88cb492eb0c5437e897504420cec320911092eb25d418a8a159a0a4b8464549759f8a1bf44ba833b136324dca8d92fd09ce28524bac975062a1bf44d8821f06765cd48884b1587ee442a4d8c6df136128561af8a150a7e2b4c7a84975a6a222ac3f3831521ea4d4445487f10dfa308c627830d23aa2c540f4833b14c631ac4ba83a4962b594458a4fc5862a42ac647935111561f9c3a48677231e59e47e250aba6a222ac3f390ab21eb3074bbe50ab98ba313c29c9007a3aa463a5cecb9d2a5e30325f0cbfd17c214d496e4749acf2333a284c5090e9132d67c5935111561f9c65a878f148a2bccaf28b82936326c465a4f1394224a7265ad35111561f9c8c78e33196a5794b144edd86760e8a60ec28118390eeebd983ba992f087487d4c7d8e7a52e42c54adf95be1632630c4a32cb5314e36990ab099d30ce76e952a968f5cac0bb44b5975614d45d24315af420c545a3849389521bf4b4a4315968e4b5c97284b500521bf40fd831525fe3444652864527650c56972802903f62d1c37e92d70926324418a8175061647d25dcc535231d2d1e63084b5af4212d22eeca6b2dde4d6225ad2e50052177425a92d70dd258ac0138b5b26b229ae600853517c9273637e91da8bbb1774972802909ce07ec9bc89368bbb5e842ee92e5005207ec96b86e90dfe22ac3f384b50dfa3044b2781e90ff6064c0af8b992f1a124c5e14885867642ca2eec5dd25ae1ba437f88ab0fce401a2eed2d70dd21bfc01492e503f607a498388ab2c561fec3f38f89021e064c0af85dd113e53bc73d826f192d17766ae8b47231d12d62ee86e925ae12d42ee88ef25ca43d40148b3b1d2a221496b81310dd21bfc4568fad004e3c4cb158c7d2bba314a442d2e5005207ec2ee830d0dd24b5c37e81e913120cec1d292fd126e0d7c16e84e70dfe3eb48f288a9279a2b4c3f889cd065a14fc86e92ff14d517762ee92d7110a2ee49108fac9773221498480292c561ba496b8f1318c60a4463e4885a5ca00a40fd92d70dfa4bfc5dc96791f5a1fbc45a935111092ee637e92e5005207ec97f930925ae30cc9888c9709ce0db45dc5311a61200a4789962b18a6318c29c9578a6134b9401481fb260f009c980c1e914614bfe0f4948b15a60a6a49cc11912724c5437f52fb8232242a6bac1191aea59ea979c20f209d177634086fd0bb93eb63748fad2cf1246638088ab0fce59e4b4589190d764d62972d7a125ae274c972932725aa0874b3c8321165a4bc60898a7ea5cb2c1c972811314a94b964e9903f17654b2e887826322fd143e5ec8bb3160e143c0a0504fa42240fc1878ca49dbb084476e491ba09e246a8edd1db2596) (ReplayFast.packedGroup 6 0x139608c83210b8643f225bc6df09520e34529436f896e18ac1b7927b2ef912de5f28315096e138e314838a896f19cc00481fb062a12dc4a184e311b614f457a86a5117e2bdc1b08a2b15fe04d44ea44e38ce6463c27183cb09ca00343db44e5862a139225bc00903f62e840048af90a7a19cca9787b7096e2e1c38d8bc7117e2eda272c0bf1995138e70986b10d5e572a25bc53d0ce6188a121c119048512d6339923e895728d48138a36828313ec0a0441b999a2b8c20d8e350fde13ec946448f8fce1e3c96a443da31e109463381191635109648586af0d76484220dcae316ea579468043518dbe4f8a132c5ad0849080625584ca83ef0e3c7ae41db927a216a0e9c3510a2905b60728e9a8087439caa3400980120c5410081d3083605b41bc82652b061bf4021839905fa1cec39b837d02f21ca41c7893d091e008c80b84570c72473486391c5034615ac0fb81da84cb05b400480430e6e106c18a820103a61bf4ae382650d3e0cec4b34265862a002410081d308361bf40b680430c721cec1bd843d0d4e11e423995031ea212141cd851e808700240b6837906f60df420d83150402074c37e843d1676051413282fd2b06010c4b98559091f40046e14043ab060e6414781790c72284413590c71d8644448a391cf208a373439382d5033e115c15482b522d63d7c037804301a24ee2132c315001208040e9816d06f20dec20d95c704ca1bec4b985591b86483463280870e4a148c3044265862a002410081d308361bf4ae3816d06f20d7c31c8a110c2a123c25b8dc321ee057c132870111561fecb3a8bc2891f00240b68a110dfa0c5410081d308360dec1bc84b5087a2834271848f1dae293c86c44e38c72099619d8264896f079424244b5887a07a4403948b0aa61b3c29482f71b9610bcb9982fd00662b6a21ec67d241a1c9cae986c5116d05b620d8315001208040e986fd1dba0bec0b6843d094e120434f855b1332337a253c6a72ec211e423f9500887b0c5420d86fd001208040e98edd05f61cfc36787430ab61564a088cde82db106c37e8009062a08040e98edd05fa05b421e869504d64b1c0ef937a887b19f4915873e8837106c18a80090402074c37e8925094e1a14962872716ee12d439d84b7087912d6342872716ee1b1437e833b0c09129e18a80090402074c20d86fd0d361a5425a835f06f221ec271833b094d138e87283e30e024844455810f0ff62fa45cc815f0f1e0d1c5df44b78676270a25ac6fd0d3a3b7418181e526f5106e18a80090dfa106c34292c50e4e1b14403843d86760c1475e441b80120c5410081d30dfa106c1bd83792f6e0cec99d843d0e7222dc0f283a901ca06542918525096a18e425391e114a912d67978c6f0e4a194a253c6391e2510f620d800926761bf419d8315040248d439e863914221b3c8a391cf208a4734294930523765bcc26d8e3a88371bf400483150402074c97f91d51dba1cfc3a186fb0c723b4c19d97231d8a4444b4c964d2eaa2ea425a90d2868b353486c4247ab521cf2100c6fd04b65d3c96986fb0d2a169cb8c873f1b3e198c392977e83a70804004831503a6091c5558c59068a106c21e848f8e362f0a20dcc5915560de411d841b17621c6421ecf7326b1106e62c86e90e0222ac20d86e90c8a40fa20dcaab2dba2f821a2caab062a2ff45818bad15361edc5f6871b0e322efc45f8c06848f002410081d3068a088412397ab083649ec3c8441b801208040e9834506df0884b314345862a59141b78345141a34b420d4345862a2fbc1a2441b999a4d621b7c37904762834b228d0109c639a21a2cc771c91074e1008009062a074c62c83451d820dbc5ad8c3311b61edc4508d0b174a21dc5d3436f98b219f45f788db1ee61bf41b78553246a18e21a2cc591db22eb476086e912d62efa0e9c31503a60d144e98701115608843f393491dea5df21b7d3591d061c9a0e9c315001208047608ccd0e0222ac0e98bef1865074e3f38aa118d656ec0e9423b84fe5db47b6420184760c541b791d52efa54bc5c88b8317161ba481f8201021e54ac5c6436f8476002418a834523aa10f420d836f11b654bc5c28d61170510f618a91d5068a08ec20d952f170a2e545c58af30e3614f49ab441b862a4754bbe823a87c70c341878b9e84770c5411d8ccd1812475448c8c8686df1b7c59e423b862a47541a2823b177e3b6438d93590dce2fda11dc315001208ec36f8b3d062a1bf431c8315190e37bc6808b75043a01fc7d68f3b09ce123a1a2cec1001108ee6808c871cda3eb20e9cb331a72350c276893880130c543a481d304b6002450a8717068a18ac11d816d190a0f8c535836e8477074c1a2862b062a1d2450a87170012096c37e823b155632141f1836fa1a62fea1a2c31503a6285437e83150e92074c12d823b001239246a88d7706da397c7cc423b80420f5c13f82fd2e9e169cb5390670d2e296c0b983588013074c12d8749062a1bf45f7823b142a1c5c004862b1aee2fc45838c59083508ee33e8a21241a0a6c3648d2e80131d240e9825b17de0c54550800912ea3164371825b17de190c14786251aa231ac6bb8e1516ea0c3c3f2836d023248a43f8932f25820d14b5e823b1dc500263a481d304b6008430d83150dfa0f5c17d82fd2e9e169c031800924b225720e9c36f03a610f4bbe8c16887b)))) (q (q (ReplayFast.packedGroup 6 0x491423d8f50851b1bf421281d301221b7c126813f078e0a32212c6fd203a074a1e3c1d3049a024496288e1078d10862278191099d106e28e863c87af083472943c7849a02440e983510dbe04fc1e386fd13d2516c5e686b4878f074c36f8091049a1c1409f864511561f9c3c7972485170de4462828b2d2e36d439f438190fe05b4113435b8ab21a7c4b9429b8dfa0a6a158c1c303763aba0e9c6fd03a60a6e2d9833b20b90a4621389fe84cb109c0b5852c83a709340e98091188608d62a9898903d23d444ee89f3092237920e9c24d0dfa16cc0e98641046a48c20e9c5b303a60e2c281952f18c508d619d8ec283a702440f486fd03a608d413241d38122093437e867b27c6490414681d30d9630ea146c1e904cb0cec8b0424d80120864132828d258a19ac7158705049a22aa146c00904320994146870511561f9c004821910ea138c3c542658b66058400480910dfa099496282b30535099604885b302c2002437e8264851b12d44a14271806648b2132c1e906764abc15892fc844b07a492441ff901a261cb3a41cf856e4aba0bac17502e2496c7ca8121169e0d6a0c1c1bd0b6905b6103828c82c308bc00440f981ce247a055d7892e3237fa048c7d9083602ac0fd80f902da0584b31821901221ba4380848f115505b60b086e90e0222cc43788ab0ff6598c7a4816d01f2106c05581fb1466060c0e78b451de235246a284a9100a13cc4fe41cf9a3e3bec6c64183883607ec51987fb04420c34374871d0b76227425095192e1614fc0af875917962d14542946482db058437480ab03f6190c380952f2cc622ac110821b0ff61ba45a18b35242e0d84bca930b0ead058607c816d165a05840c140918cf609fc1388091011609940398b4f0b8a426c1c092c7084219920c1d52f015607ec20d8a33030616b44dc4183aa5e109408781192a5616b460f41618156106c0fd872102c232e20b6c9d3165a0dbc978921082c32cb4519842719ee274c6778a9b03a213cc6708573093d03e605581fb083603e40b081832cc608640b685cc830703e40b086e901561c04454952f116a205491488ab0fce07ec20d9663050208640b68183187e25dc80c8c6927be073c439416d84fe0f5c138826500e602445a785c51be205b20c1d52f1631058668880ab01f254bc5968cb903f64d4445588b50fce205461292f1063a0c84185821909d903e605581fb0836060c14782910dd20c34b318f490e02088445588a9116a1fec91487f1102a0f1c07c8b451aba31a49ef8873203249f406e82c708d607244d292d081f31ba438088ab11521fc47a496630436089468f8da10ff63e9438d87e72bca0c34374864306da1424bb7889f2d7a0cb42c781ff02c2227407c87ca878f02ac3748701116a205445587fb2cc608840fd8643163e2d0c1ca839301ba32a459a42919f460a445968ca50a2a3442148c0ab1971060e05581fb08360a4438088ab116a1f9c3fd88152a5e30ac1e38c3f072a3d24a9785b31dee497c58781830c1e10f21e3cc29161a306c7738c1886cb4f7c8f1901885231b8c37485c281571f64148849301550a4620d80ab0dbe48c42ee8ec1015615b420d807d0bba190c25485532a565c244ee89f30af502ae2b68667097a0a4405585930cda1c641b286e924721d543db43658cda1c6437e8cdb0d5e2c92055c28f0682164c3368719083610c422a86e9061a1c0491b957f1156089410d83c711122274a9884a50e9a0d943e58837082e02ac23293710c9511562c9866d0e322bec97d8b2709fe188c22a4291897a15b43368719052112f63338ec1097a15b42868ce52f5e2fca25ec6671d8215b428684bd165e164c374866d0b662c2c91b44bd8a1a12f428346af9f563b52333c56d0cce1abc25e97af17e11abe33687190d5e5df45d346af8a764bea283d0cf0a0d199e2b6866716be12f6374866d0e321edc81f84bd2afd199e58e830f16fe188e1108af485230a44a9786230dd20c344028fe518b5188e6108a9b183d0a463368719216a1ba41868ad516260a44588456d8c4615b436f9231083515b6311856d0ccd1a5e6ed8b2a8ccf342c3749663207e0884582456d8ada08ec4e992f28adb106c3338683131e1c9c36586c70ad9199e2868e2519222e0408c904e84770de411d46538d06109c9f1891f2ba61b14363808b0cce09e445b4623aa5e3094b8096628bbb14342e6c5c311a2598a283cce51272141c54045c3aa5e30a2286c5c308361a0c96285c308361a0c28687268b87323c9a888ab0fce4b522d6c42700c62a9c36981d28adb09fca7890672aba296a286c6fd0676049c1078e8c8a134d4445587fb2bc25dbc343826d2acd106e2d9841a89c7598c93d441b89c618ac20d8be489c7050410c96630282086493d89428837050410c867309c6250a1b7c30f1901050618a836f1bde16b418a800906de333420d964502821bf4284833903e228ec74f4509914253ec96d94e92522382c2b68cf28837002418a8509083628540fd86fd0aa648d4ba7441b862a0dbc20d45098a1214f418a836f0a1a050438b90f10fee38d42e1830d06ce15122e1c31506de34022d6c36f062a38d22a2d2290fe204320a0c31506de14246808e350282492a28ac8ab116a1f9c3fd88151dcd1436004831506de364a284c36f062a2dd2262c3cf098913b6a7892bd07ad) (q (ReplayFast.packedGroup 6 0x75477741cd839a2a624f4c52f22c63ac24eac9d5021e20343f287e7265e203c6dc944893ab024caa78197038e2d8a43ec31f10fa1fb42e586bd90aa1af24e1c1cf045d26f65c69223148926e68ac825d232920264049028893f28cc2a986830d921b1429588070e8206ec175849f03ea022c8b3948b01d20af24dbc641219525461d7843907d62544041498f88e23b3a4bac135131e1c344db8975281e4d5486d81571fdd26de1f6975d0062051c82f498f931e0fb4bae8031028e48924c7c975281e4d5486f81571fe525d682d870d20ad240600e948c8d3301bca394203840644522d2cd0f03a6340221bc1e501950e2ea2c819886d7597c1b5437394a200321b5cc0b043a3222006c00d1baa0dac1c5825b0c363ad410c8cc70dd20dcc808870286e7003448d8dd486d700346ea8cc706d6375c05f86dd282e0c5410c966286d700346ea838b001a37549a888ab0fce0dac10c95f3198d0dae0068dd50623543418a4295ac120c5208ac72324324d6203fd3bf10190036006843706e6375c2d28dc90db60c445a8813f1a560dac3f28bd3198d003655683731bae0a546e2807f1b6600345a88115125a36ea006cdb3052a37142998437155a16946e486db001a5be409f8da9022e570c6954437852a37146d385a51b920dcc6eb807f001a3c24466897486d716944de8dc8852b0a545a88311998e0c3403f8aad2bca1f943f88fbf1b750a5636d85a51b920a5409f8d2b1b76331c188807f0b4a37245ec8aad06d60a0214ac295077f144caa042959b7616946e48da7001a36cc25191d909de2ab203fc5a51b920dcc6eb86db198e0db4695829500fe0efc09f96f0877f01fc6e885a51b920dcc6eb8cc7052a3124111830d0dde00345a884371b8a1a646d98513077e044c55643bf8b26088c18f83bf0fc91a662c9800d02320c7c3f28751094636ea21bc5a51b92331c14a8c4904461a64186800d0a6e240203fc4372df22d4414a8c4906e6375c663836d1a560d7c2d28dc91b4e3c2c03f8aad0226061cb1987d4886f0dcc6eb8cc706da34ac1af92090cb205c45484295852a2d446638bd90b4a372414087ef044200345b68da9205a1c8c6d9892f1e150a561b98dd7198e0d7c2d28dc906da34ac36d813f1b4e0a542d28dc90ce60dcc6eb8cc717b20a043f5888d10f21fbc110836d1a560034136827f1ba2408c9f584370e4525d63988dba86571bbc1958d13112916966dd89751b9e0dcc6eb8cc70dde2ab409a919f18922f64186823f0b4a59e24bac6352da625ae48a8681117624fe2cf86350df25a1c79880c905d20fa496f47c5a346092a1b9c0bf198e0c345ec8aad233e3124b3c87e50fe20dcc4c78dce86e71f146b4896b1a561bdc66380bf233e2ab41bc873f25461a547688ec102e237141b98b508f8b2f6449f87c5189124fe36d893f017d25763f3884f12b925ae66380bf136e18d46e78bd9155a1bcc11f830f017e25ac3f287f112e926de5ec830f06821bdc05f86db198e2ab44b587e50fe236ec37a8fbf026a0d7c19796fd047208fc460943b1b9d263e11f86f312eb35cc197496b91d225ac6d947c5871e331c37b80bf2cf208741798cd90fd6186c31a87c5242a373a4b5ce1b23ca3122272c84f0fce5d5c29d84e492cf0864004495d863a1b04b1c494385e6250a30cc67d2f165c6430c4943843a31fca098e1a8c7b18f46c94925a03e102488e457b8af62b8a373c33b17b62c243734919a27209848d2490b921609a412e91569217464c130913091c3173c76641f781ba0a649fe81cb05e9073659f81f7039a36220eac1d5039a41bc6c648db8c6a5dea46acfe918b90a260138288918f074c0fd43ff880e0ffa462cce30a6633e2460cd2307d122fe2fb958c9143049c7cf489d88b210cc9874877902e23ca42dc7891046136c233957d0765206e40d885b14b1202640488d504c609748774871836a06dc8b2486d82b226dc0aa8f8290d33dfc7c8485b85e6299a40dc2f3153920669b988189013235426b8f4b202920168e991d08fef15fcb72852a8c471724bfd86228fb32fec3d9ca931b011e2e6379259226d0ffe1ff90cc8eab0c04a4a80ed0ea91d6606493c08eaf28940ac8fc28eab03240b342f98eaa0be43168e648eab0be46074749975604d45fa47399422558c95047059eb20fdc7ab46e79eb20fec7ad46b59faa0fdc7e946b1a8ae563439e46af81da4b0a336cb15221111fe23f93a08ccf44f423391448c7b30241798c868c4711ec2c5460fa43657e22dac5b50749182695587c28bbb14ec77645cd91a61cc22e2cb7d023238822e1ce5d0b7714cc71145b5a7aa0e8a212c675084916c60e786088adf36342998d7a8acb088cb8045638ade15942b190a08adf42942b791248af7088c1108a448ae70844926456d9c2216c40a245518aa2107c59c45159cc214cc713450d8e361c6454545099afa14cc6c74453a4b2114a283ce5d1bf63752276d51905c2017cb85872d037a26fa271c4a923f512f62ac80ca884b1c5c1118424896b09f40ed44a5943a1eca250c6cb2461127ea0897a9019507fe3f387fb03fd123e0e981fb0cf61bf42d986410fb25e1c393445590d21982148c67b24820a420edcc3d03b5074e3ec81d2887b1b3c6e544259142598492e428d8ab25362126d2e90749074e12681d30dbe48c414643c787d2) (ReplayFast.packedGroup 6 0x58bc7de801b029a051481042999d56003c06d838f03ae44f422d82b70e4e43b415782b505310b9617a90a9010a06ac0f781b32042003c755814d26463ef20d5c00f05ea42a40c881ab1f790a668978d792e4244b20ebc00f09060bd485481d71f7a4964103404b809649c2103d2cd28160f520ebc2f5215206ae0a68132801f003c89d4133a81e4082092c05d0019041e205800c81fb450c2f28159270a3ef202bc0d526c6020a007c4011e7a10fc24182f52152003c02b947901f9015e17a90a928f2015c17a90a9051e52ac3b59139076a3aac08382cf05521c9a083d13901aa01ac083405785ea42a4a3c9139076a0354035808500ae05e4806876b06060b0c083c8330356069c299405785ea42a4a3c9139076a10fc06a806b010a041c4228843106a0c0c16182d905be20cc02b912d2292069c8a28e8903ad041e987855f13f103f689c807500ee01e4b5c9077225a113c1a1899c801f3cf489780fd103e44bc79e800f01fb10fc3b78837108e22bc4a28c27051e0a4c8769149225a081c2a682e5050e44fc3219816801f44bc21f804500d60bd485493190ec637b400794c91af2098c0838fbd009e03f4092913d270a4084099900f117e4522099c1331b7504967de82f521520eb422d83df23fa1f341e986f109661644092938511ae062c810888120ee069480785e881fb3ef401880f101f603f48109077034a403c8a488dd227a0eb422d83df23fa1f341e986f10b3217a446b8880820f0bd48548eab029a40842e1913d05324e1c018810724c60fb22e1c3ad07a616cc76693868b774e1c81043b588be11748a48da322890d9621f8794869b44ec01c8333080249648a09245227e08440bc895085eb071c0ab8fbd26aa1f0214cc105270d07de3b4884b113a07220ebc29920ed0216042800c807b35e401e90ec801f3a846f64001908e210c3b1800f000201820e4d259227d02160429141080244ea042c08522920034199913b117e101c8a3415b8a4a41da042c0e71e7a00e407590a9019a07248a2815b0666021403087c102ae4e3c7de408582b644f423481c9228a03b489782cb01ce3cf403580eb215203343af80851066067483b415b82b6450c0e491450afa44ec076912f0596039c79e80b728ae0fa492c872d0bbe0eac89f872908ca10e420b93c31071072607590a90346039c79e846b019a03b489782cb2276282c3b180b303920ccc0fb924524b244fca61828f1175072685483651bf1056e89d80ed225e0b2c0738f3d007201ac07590a9019a101481c875f02b6451423581a31065056e06680ed01ce3cf407590a9227600e4202903903921d943d887610eda1d8c0ad912f016e02d4755808520ee05f40ce8a4b0f5602040eb83f9141644fc896828f07223ef423485212b0a53b489c804f227a0d3432f8657122e0ed493285d4810b1d843b6875f227603b489782cb01ce3cf401c806b01d642a406682f5186220cc89c819f2042040c042856f88720a62042c08501060a4c0bc959922590bd623282998a4a44fa0e4c7670fc61d843b68763225e0b2c6bc90ed128a4ff414c843902fa0bd489f90770392282c292846b228907de03588330fba4bb43b68039225e35e487681f725f114ce83b8515aa7240821b2c7c102ae4b9c7de405f86ca017c28a43659a360d94147805f004e1dca02fc365051e3ebc68d8a4d0a66017c3b945339f5e0d941478d1b149a393429987730ade28ec77b87fd252257da14fc6db1365017e7be85a11f5e14cc1b28721043a386c3f587d700be09b414f82f30add14567be85150a660d944a1856e8a673ebc09bcf7d2a1a04dcbd58a3a826f04dc36e94171f5d04de09b8a3a870357ec45e4137826e48242e141378b863ebc1b28223051e346c526867b0ee60c3c28a826f026e0d7ca23413786ca09bc68d828f149a088c390813705da0e9c1c081df23fe1fac0af87d7111a0a849f5961900f61044343844f0a5a4a849004137861e0d94111813718fd0e061b28223269257dc1c045159c3e14cc72b4381993a14cc64f43659f5e29a468d83650126247a1b2cfaf14d21a0c1b28d1b0a2a48c4ae986c90d961b141468b6b051637341c0451586ca29a4bd08a450b76391c0e985148b7729141b285bb03a6170a2ddcd1b1f5e29a4bd08a450c3a2dcc12d86e315ae1bfc45588a90ff648a42dd88c902e2311468d8a6902e20d940f288c50a7e22541af83590cb209dc10648c999f634e2462cfaf14d21a0cae445bb8d060db4464853f113e057cae445618d46473a1b2c3651f5d14260b8910286cb291428485bb06c9142653489d50e425df47be4365948a29a44ea848f1a3614244628561118a14244ea83651a360a440b895271cb231140878acb038e3e2410c87e7044e203ca0149d5af4228ea30ece170a66392a1b2c3650b8515862b0836113a9158669f85331a950d962b7825b06ca158452f8b588ac30d943158ed686cb096cbd0861d091e346c1488b731c8e15841b28d47119a1fec77b461d84b6346c14897a11932187424789d506c22dca52dc0c70ab6183a522ca4514d129663868a5390ce40a2527c16f09625c2a526c291004d29166b18fae896b19f4160941d011a12d251dce150a6639224abc22712ae21fa51bc21925ad28d637c851a94571be43874a1d9d8e2a8c0898b4893fb2bf40898a4c83ab))) (q (ReplayFast.packedGroup 6 0x4514041907700f63cf48a18411010a029c0ad80d9228244bc236844724b20c2489e83fd007a05e424d81aa807b134c0158fbd001e050489d84bb007a35fa025c09700f63cf4224804a812f00ac7de808320ee03d403d8f3d2286003c042913b012e026c0bc942f07f21e0c04f944a812f00ac7de913b0092020c83b80f500da01ec79e9143010a0a3c04b801f009a5ba48768643080a18cc854820d058609e489681fd04e61f2c3a683ad00ad025e89d802b1f7a020c83b80f500f63cf48a1800f010a025c0bc942f0f061e640e490a905262cec0b281a50b7507260158fbd2286020c83b80f5001e50bc3c381c885273aac510408381060b92081c1032719020e20880832282056e06d80a6810701ec79e80851d5611b4223808302f2025c74b801f01fb2884217408380561344042807b1e7a111c23691431f7a020c04b8e972b2e007c89d8141085e12ec5b68b60810701ec79e8525228a10440c690a901ae029a03dc083215201ec8a2815b010642a40158fbd030207243c382928107450c03c800f24b244f41fe8df901fa020c83b40fd882203f4172c52522890a66929914480f700ac7de9143001e03440d181810ad200440ec87af22764c6403d40fd819e029e8a1913f00563ef401d800f01fa029c8a041b9880a003208ed6170a5503f68a1802b1f7a00ec007913b080a01843af882300f735fc0dc4057a4b244f2020c487001900468a0807b001e44ec00883f3227a496422780fd204900468a0913b001e00ac7de80410532450c00884b300ae44f406ac0fd0a2d0046806876f0f0e035402083650022047214cd00d0ede1e1c06a84bb285e00441b2405788b610fc1f98056810700ac7de817f01ea1d7c3b087990eda020c0b241a980563ef483b817f019e003c042913b20c20fe48a0914308da0282041c02b1f7a05fc04281a9034e451489c8477126a26d404141d788da075a149c02b1f7a05ec07a800f228650bc89d41c980563ef407a819d03910a2600782df05d644bc0d9913883ef0fe489d41c98f3a05920dcd7d5227906ce06e93e8835700ac7de80f508ce134c2a5417d89b6145207ed13b0abe450400780fc808b5e5c9d4889c805700ac0228a8281ef00fc81c403988de4992015d13b010a00ac0d58f3d0072033c03580f7001e3aac0ac91410b0615f423790a9228a068c0d9913f08c60ebc21c817d20ee01d40e4883710761d8c3ba81b90f01072620b913e83733c0c77c82c305de032c193912e82fb05f44a841b3a4b203da0d5c085008a3aacb389231078103de89e81ab2282116c07b913a835744ec0158583215215f48a280d7227a003c1fb803f00c21d7c42d9355204103de022802b0abe003c0d5979727524c3a022c02b0abe003c0bc80451e7a06440c790a920ee067489d80f72282037c0ec80fb8f5e1d8cbcb40f7a276011479e81912152063c83b819d005605e42af800f010a3aac01f80d703b21ebc3b18061066611bc9984045808a44ea041d12d0f5644ba022c0cf005603dc8a180fb204201140bc855f001e021483091410b0642a434887af0f5a1d8c3b68df901060ccc218958881f703dc8a1802b02f2157c00780fb271a451483091410b0642a40d181d90f5e1d8c1a68df881ef03dc81081b320ee00ac2af800f080a37e43b287b1151e4e1485441b381ee40840dc92e681ef01140bc802b0abe003c0d984d709aa44f48a280f7031642a434887ad0eda15bc04140f7a0ee03dc0d2804502f20724041944b0ed5072621f843922825f5489f41b38056139c49b804502f20724414877103664034041913d22820776218846f03af021424c41c982f200ac2af800f24ce1ec4536869120ee062c85441b3875a0fd4022855f001e5b446bf83e107ba5b248a091450bbe02a4234913f0b02452485490c9051e39f489782931d2244b2033cdf9019e4dd2000d0550346037c0078847109200043b187b11bf2019cba581dd1e7a0bc48769321225d06ae0428431087e0f0479e415988020032015c1590056219c8a141598056145a07ec1f72f2d029e22e8567290d00ae0158431014d00ae015914122761004259800f007e5e5c3b0881d23fa0f4489e83af0391029e0159141001e0dc201ec85f0a2100ae24a84310966003c89d803f005600f489e833323fa20843b48df900c23cf406c94a1225d00f62379404805744ec04290a90056491c199402b81ae00fc00780610ec220748fe83d1227a0eac922400f85ea42a407e82f52152021400791410b0600ac59881ee80570bd4854800f2282160c01e8f3d0072033c0428179093a1254064845708de11b42398431227a44fc8a4808307621dbc3b59319102e00ac20c91470c86249c14497a1237900f60079141007a112c025ceab0e4d00f601e800f092a450201ec2f5215200f40c88fbd001e45042c18159228500f6007914105ea42a4042803d03de160c8a185e502b2012c7de403d801e450489d82f52152066c0d881b7036a06cc83b914522724084036814d1f7a52841ea912f0862111c06c82c9227e0ebc231877907d5003e0d5800f05ea42a41728343010a06ac17a90a905ca07b414c809f014e0e3c755800f03ae44f41478727056e0ad48978d79273600f2172c1d7227a0bd485481b3204206dc8a284db090647cc6dd429985ca06ac00782f52152078c14c8343a59a) (q (ReplayFast.packedGroup 6 0x36942398739089e458c0478eb2810707940448199021e025a033c725136619ec341950d0106019c0878da503ca324a03cc03d0d9e4a2c34195fb10f61d042ad867b0a4214fc39f8725046a26cc254950d045e04dc11b84b11342032c6d282e905be15b4b5f89e9038e023c028844f021e120c03c84e7013e02861f1831c813f1fb43cb886f14aa05742bc874880f30f8c52a8603137a2e3a039c9ed0a4e113a01ed50d0d0619ec11a872500f200f4945815f03ca02240cc810f282202d403d822f00e6020c5b5866b013e14a4afc916508221114343835f01422e5c5c98b8512fe5734b3a40a181422ef45e08bbf0446158c4d340a1acea1ff43ff9291111a1f0c111864d180d027e0cc810f02be149422785b9074e0d7c04bc3e3063a1f943f8932f068e2e7c5238fbf1775020e0418b9b18262f141b58bb50c120d2a041c25b118e3d245d6407b84a61bec5024073807a4a2c044828d2a1a01cc076844f0846149403d95f922ca0e644c988dd1b8d01ee33d950d00f60e64320929c80f7120403d4073807a079433d82352a1a0ea487586410e1a132c529403d8e4a50445b5828d0cf608d46e180cb2b5e01cc04192a10dee1a1c17491b31d6e018401e80970e1a132c4334097807a1c3481440959c022b342808e28810b38f457584f51cad020ea088061051a2daca088dc3019656bc039950d0c725d3c76e93d10d060cec0a496992eaa444203dc74323663b72039c28d16d650440658dc32b5e01cc0334079931626ca033d50d00ce123c6044073851a50446e1950d25421d6c14f868718121a0c1f18b9904460c6c3f5888d178603bc9e440678cf61a0c392950d2e9e2e6c6098c0b027e2f345e240659abe089c341961b21d2483491982d916d63a72030d50d045e024c341961b0ca648cc250922b083e2dac1458dcd02da0af2025cfb104c63f2201ed0eb0f7e00ae015826904c644aa015d19904ce4412008c05f26b1003e6cc91a480030014854802b2282003c0008298801f00ac8a0803d227600148548085080a4e7c8a140018056450401e80052152003c75580011bf250f479e4001800244fc231801122760ebc0a54011805645040ee80108057000489f913b001e00aa01ed13b0022000489f800f08de4504015d79710ee1d7a008c0052152503c0158fbd0076004481080f3000244fc89e83b108c20014854800f22760ccc0258061228a135c0db91430afe00f48a092011d3220dc40f83d30b6602fa01ec001227e003cbcb80db007900460158fbd204203cc000913f227a118400290a9001e02142188011228244ec199804b008a4512030c04928c220a441692670ed2463484640458b02380a008c001227e10cc89d4005a276001400891410ad6000489f800f0089015e22581672a69001606b800500563ef489d8049000244fc0088463034614fc038800f104e1d8c0308529066612bc9224005a27600040428eab001a101c199914708de0fbc2fb84990bf6452400285c905ae0b4489c8ee52259004689d91450022000489f805708c244f422c914108ca4524032914300563ef401d90390eca1ec43b0881d0ebe1f1c0548457010a12ec1d783d1086210e42098f3d0c6601cc83b81bd137e032c011912d051244bc0bc955b2b2e43b2032d1432276100c0334057a27601948a480112286015c1fa8403227a019e45f914680af01948a48057227206840089143228a000489f807100563ef4042803b01ae019c16789bf037a41dc0bd81f680cb019489d4067a59e40e2032c05722720b5c0d080112286000489f8071080a035c96780f680af00448a19145000244fc0158fbd010a070c02b8471164244b489d804909760ebc20280d701ee1d843b1881d07a210e479e80730e9e452434c819d033e41dc081902080af00448a1802b1f7a003c8a085710076521a008d1450022015c8f99145010a019202bd145010a015c23880670939015e000913f002244f423083b12276019c02b88452282037cb824067a276000489f800f0abe15f4022914080af20d4000913f010a015c8a08471092e10c420b4057906a23ca01ec76910965c12008c47b07d20214015801124ea0352008c47b2861000692c80011e7a00f4854802b1f7a0604008913b0092003c0eb84310666019a000c057007a42a40008447228210c489d809720ee01b40ce809f014201ec0418079010a0b0c06581c322720b5c16782c9229244bc32e82a7012a0a1a050c02b007a025c0c9409f87e6116c3bb40978a4a01ee0008447228244ec1f9845b007a42a406f843100563ef4007914500f6068c2b581d9091605ec4239077263205f43e64083883e00060eb91412276000401e90a900563ef400797970ebe1e642928d6d20ed000601e90a903ae450406f913b001e45140d1856b00f607640bc8401000101ee00780fb227500f601e808500f63cf4041846d088e0282041d14100ae04cc22d8083001e44ecbcb875f0f121d8c06d808507664514292820d20ee0b0c03681a5104d020e0158fbd01e203cc2dd407b80f64964199407b80563ef403d907702fe44ec024800f00ce10c40d4407b80d600ac7de800f296e40840798525228a06b403d8dab0586496489e866709b6033c981407ba96e4084292914500563ef4079913b001e450402b83f308b6012e1d984db0f2620b4a30403d8096) (ReplayFast.packedGroup 6 0x3f440386cf0d9a14a4b8493052aae027ca7b81fb2a56000a04fc04300cd000e00191d700d63f5c7e38fc91f0e3f6c7ea8fdf08be027a07ec0430d4e40bc033409f858a06b4432409b836a010c7cb85530136014c175847907063f840f6409b836a003c04b80430aa6201c36786cd0a525c24aab809b019207b407e809f206a21fc15c8271085d027e2a980432bf2019a04dc553100e1b3cb8480431f2e026c065409780863e5c04b87591369025e07485530e821d0c36782df0a5211e404b400f8086154c00780e92f42520491d400f8086154c007852d0a5206c43678741083a0184403955702e251544ec86a6801f010c2a9800f0e86201c36797092bf20ce4aab85ed03f654e404f8583037e2bba07ec18d0b55027e2a9800f2bf223642c2409b819227640b88284801f1b7423c800f0205025e7cb85531d72014cb109708801f5e8403086cf2e1254e42a995c10d3a4c1417482eb1d223db402181fb1cea1b743938339001e085c6bc88df1769003e0fd85d30a8e003a021cf970aa63b0404d80431b7e45943a086cf2e1252b404b8585099e146a04bc09b0aa6010c0f48ec103c62ce47cb8dbf0e8607ac065869d0e821b3cb8496e5006210bc36285048087154c7609249012e010cafc82470e860df409688d88087025ca45809b1d82154c04f80b313ba03f491a80430dd5040e2a786a681fb154c04b8ec1013e02cc59c80b501361a9c3289249258a482428d409f8aa603f404d887b22ca0e84a4580fd05be505204bd48b0aa6027c9a587410e860b7c0768096813f522c04d80fd0aa621ec07692fd013e57e419d409f813e026c2a980fd10f627741c68ec10e6e040c0b292c517a219440eb4103a91603f404d887b01ce065404f85270aa627741c68c3d0db636f439986d9003a533204fd48b01fa026c43d92491f2e0dec2a9837d1d92277407692fd26ee0e3461e8179071e540c294816d28b2146c0949571100e5a14386801d006e44d407090eb0bb2137405f82f910ba1a2c86a409b8aa63b0406480b7018e026ca45846d17ce11cc04f8b3881370d6c06380b7019203f42a98ec103d2154459c809b08da11e423a96c507ae16143a186cf0fee0e6c1ce802f1fda3ea40a0810281fb154c7608f972f4203f40d281a9037a14a40d580c708da10ac23c817729161d0c017801b112e0e748218ecd057106ae2a98ec101fa06940d485291f2e06f40d58a210d8a1d040308807116e36fc32e82fd2916039c9d841a581fa154c7608f971ea205ac0d2837b038a373497e81c90dee0cea0e7d0df07ee43520e4c55303923e5c7a880fd02d606941bd8ec1038a3b246e692fd13da07a40e7833a83af5ecc21741cf8db636f42d841c9844a3e5c2a98f5101fa05ac0d2837b1d8207147648dcd25fa27b40f48c3d0d921b3c2548a211182073c28d812918fa0ae4386801d20a1071621e8d36837b3b0424f92308357154c76080fd035214a4217803102ee5b940598a8713e637920d4c6cf09624a5c3a040fd8aa65c2429682470d9212bc919847901f906969a58be71b99067e2ac84792a05067623d922e830312a4295952b2c8651c20bec635145505eea07933b074d05b637b851a82cb146c9244043808652a20aeca1d095a0f6451c415b8a72577c8e183c91b75052e79d82591e8104de09b88bb293504dea4d83b90bb504ce2d185da823b0ddc1d341039af21b9a07dc5e1202503debaa8b8304462eb207ac8d1181a087464540f186d6444206fc53b1271036e0f581e32546155c06540d98ea216dc25f40d5890e334a067d7b11f76314a001d1d7000502a60ca83e700af039c02b40a783861a4a04fc1c5012f1b3c17b40638b42018c114822b2f4e10b401a409584ee0dd41ac4089847e0002042c08d057901e612e918280e754e4b91811c80cf08bc0338c87067e01ca033c07900ce1594042966318490216033952f00f3019c11787a1066e35dc039862b2c1a295427d8f9880e70c0431e8c971811019e1808217045e0dac19f90fa80cb2414030c553100e0bac3a0403daa1a00f490492c50e4e4904a16828d16d601840f281e901964a8c31c974f0a320c1476d4061807a50b4030806524820a349048485285a48ac35783031b8612e201ed50d0e4a1a0c33d8235007a26cc36786d30dae08dc117807900ce4ebc9e695bd086a02148b18eb307ce222c19d807301da3ada042c6cf086a0b6c7878e5b012a0e02033c079090a01e403386832a1a19ec01e8235045e1b3c25481e503be268428c83052052021439f8da52ac502166e1835b142101e601e84b10952268403c92a306b6021497a801d012e027c1d387330112370a04fc1e503be248a04bc08500f20d6c951803d09521a0c33d8725046a26cc4d086cf275e10d47878e5b117a02560398198810b01e41ad92a3007a12a4341867b0e4a08d44d989a100ce543411786cf046e12bc36b86d322c62d04759900b01064ebc21a802300e622f2041d0eb14b235e203cc03d09521a0c33d8725046a26cc4d080672a1a08bc367823709621b5c36987391032296c8b181451d66023c03c928b2bf60f9c75b843521d6186c38690291012025404297af19dd01e636785230a4e1cf4554860e80cf1a0ca86867b007a1c9411a89b3045e1b3c11b86d70da601e403a815f02d6148c29387410e7a0d7c03380831d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x73a050cbb301420694583407380e602860d480a118b227bcb758a5f182106a65d981c9021e3e243f28859008630040d48bc3014229acb6a86b90e32304418b8bfb0a7e4a2452a41dd976630540ecc0430392043c6008d4111f106a65d98a5500860724087871b014229ac0d48bd52da902860e4810f008630040ec8bc31766295405087eb0fca1fbc44687f1116a490c60a96f9182207741af836d182e358ca8692a11732182c60441dd94aa251c5fd41d98392043c0218c0100b626cc96286db17e2017cab58c14834b010c0d28c0080e72f2c52a8073160d075e7478066839354ac52a81a99766010c02f81a917e106960d28a54838b1b2465f41bf8dd25b3a031d7a500c506ce0d081b2837b14e42624181818e06020d8c105028d011607580448357167c46d41a78a061aca0c2c53b1ae906060648d3682e709743de41398dea04e2039c1130309010e0018c1700862f2c5d9807314a9010e0c0833b02e6060460a804317e21b7c97e951b05ba1c9c0e98c0924e65e8490783150ba6096ca0a8be50612487a0c0c1810a26010c5f84181808655045f8417394aa06040b983bf024d010e5fd8043182a069c0d58be5001a13ac52a81171ac654345cc88531811010e5fd8043160e177442b87ef2cf62eca021c4b3179e274c5fd81a7008606c4608825b0dfe22ac43a88890aee2f94a868c090f1e16545cc41b1836230540e99273181106c60d596f917c906ae29c81ab14a906b61e4800c83572ecc0d4c30d24462fea0d3c1a9034e30220d4c66b0785069e33581d324123052021c7170086305a0c2c181160e0e3c0d3818517e2359460b92ef176506160d38b07039606145e182ff0006305a0c2c1a9101e06120d4cb07109e27245fd4185960e072c1ca835f17f614ec4e4922310ae0c2c3d48184834f30045838bb3034b0b345fd41818a1e30520b9cbb3160e2fecaf287ed10aa2724a9f8bf080e72fec0398bf10302406446787f5026a3e72039cbfb00e6128c27784e080e7060429f817303962c1c0e38367071e1ca45fd813500e630f419a903718aa0e120c0c53f02e6072c5838bfb1e9e2f5c5e1417397f60d9c0b98c0109ea150c61686c109c105ce1b3838f0e522fec09a8173034a2f0c0c0853f0aaa41b41858fce834b3aec95889e6830305cc1c787292a2e05c47a786d72a8a0d5c0f082b082e72fec1b3838f160e21cc780880f102214fc42788ad0fea2724913894717e230545e18513122205cc77e417f8c6a5b4a0b6cc0319f1059650880008247264c2b040f9ad1a0e9c0db8da481a719ec07c92808093088c2c98671061e09bc9a491ff1b061fac3f280490fae22349978abd18fe192c327944901a605fc21c82d708ca069c3dc4103841a224423f40ef81de25e484a406380c600a2066d5412cde54aa04dcff908023faa032c81b14a901861e586730c5a08847fd82808007000ca9580648007154c001950300c9000e001809b11fa01840818f2c8137000c04d859f0df63e9c5e881268137000c4ef80cd02463e9c09386df0952026c3004123819a01840018f2d11fa040e04d84a90a3503362a980030df6010ca81852d0206049a04dc00313be1a842a9923509021bec0218f972e1206ec20e81f513160332032c0610006146c79640618006010c2a989df1f2e155c03086fb00ca12044838fa70db6172419a91df1b8d018600189df1e5a36f4030870d0bee18d405f809b024e083c35a409b8006277c04d8f970df61a84a4581f50aae154c91a86eb0086040e0b8903080c301844c9409b800621c47b78553090206ec296972b0db61412001c00300c3010c19a400380c2000c2a9948b0136183c07eccc50cf24822030c00300c22364924409b8aa611b4239845080c3154c001948b2ed6026c0308a3301fa049c5a3891081fb026c07e84a9024d03f6030835d01363e9c07e86db0dee1b6207ec0fd00c2154c29486510136000ca458a3307b63e5c5528023205e010c1ae976b02ca048c4f1806681fb154c021806106ba57e440387430d9e5c24aab85ed206a019a030c0032916492407e849100c21b3c36290e281fb026c001948b01fa201c239806081fb522c2a986cf0a520336108954680c3018435388068137000c924948b0086154c04d86cf0d8a1bdca73852908da438c91580cd01fa413424c40fd8006522c2a986cf0a5211b439b9741094d03360218679013f2884033409b8aa61d04021809b037605c420e409b800601842a98741008631f418b944300c2000ca4585530a5a3a744038003291611cc030855318fa099424c40039f2e154c001809b03ce062cb84852d0d9e01841eb80648137154c001976b0086026c56489030d9e1fda04dc553013e1b3c2949709013616146d5837f0e863a447b6409b8aa6027c3678529260a1b34001809b0086139c2c18339024e06042858637052a36ec6648aaf16a63afc6b5409f8006010c030880713b2049c25b83510d4d026e6de8126812f45cc261405581760032007c50b0019000e00780431f2e154c00191650e821d0c36785292e1254e40d88097258e01543da974f013618e4b4c409b83f6343a04bc0030aa61d043678529260a4594007804301d60ce431b4003801e025c0218553036a026c05a80b7019a079c07580e3288655240a2800323f202fc31d80ba8007010c2a9855f0672) (q (ReplayFast.packedGroup 6 0x334c06a9132840302840258869073e3f0a0d4c039009206a20f5c00d015229420d4c00d092a1032054c12f0df217fc38740a789e20032024d541007201240f4929b15be029c5a6933c814f012c006804903d22b7c94d979b00721b6ca2c83c709be1c9c4f884990e1202a41d380b501ce1ab440380a6809300e40248149281e5c8c05980c70b0d012616880a1007201240be86f90e1e186c098814b801a01740504131824e003492581310352052c53a41a989d63f9c8158f8082972ac40308abe826312ac4cb81130442462c0308ab080930124a2b975d0b09012601c80a105a20124591813100ba36bc8ee8cc282632c8c256800d156a29f4560830d079213ac263404986e604c4025812701421b6c434839f0e4e052c1618ecb0091052e025812706e621a40f5803901420ae4a5282528263120c01c80a105a2003425583d90c4e036411f813114de094a06cca73081e29d201fc14b04ce098479a402b84963b4c01540399ac60804a868039007e012c05080d90b120e7c0c8800d1c5e0ba206cc039040206a4a86803f05a20364050853f2a82049c101820f12f5080e11086a50af65d5483288d4840306a401c9259040216142c6944f03d62642100c04b05a206a4a868039007e036405086db09225d74922825d0df208449b9870f0616186c9f093e3057200342bd831b0fda21541008997157e3f8c142420186361fac43c800d14ce2dfc4498ac2835300e436d929b03520f1c10094590e4e112c99e41a98072036401f950d2df207a4bcd929b0db606a437c870f0c3602840c888a5001a2b8c174813f14ce55044e28bcd151906a605082d1051618eca2b880920b2137ca5d87c481b3503cb918588807f543411740399ac600fc01c954101420b4443380d90352080c1668fb7022612b450e83d9047e447c09790f2859b087451682631f99080e0be82030d4a15ecbaa82cd2c99080e1078fb68353550401c803f1ac60364025886700be0e7c0d4861b040618d49d7814910d245542bd8fb71d4e1e444cb42039ac603640508ed3001a4f344ac83ef124a096410141a9801a256420640d98db6505c1174049921628943ab815c807f358caa0950d05a21b6c4d996f90072017c050803f05d60bbc2868a8d061e4d243f287ed265e21547d28049094606a45308a5714c6299427486f501b22dfa0d4ca8d03522b8a024cabf14ba012456142ef81425504a8682d100721b6c4d98b71007e0bac11781171c1a13d495f901a85d70874110877b0af50ba688f83f72231040636d86f7103100fe117803f10ce3eda07fcaed151900fe10e82212c9a30bcb588c5c80735504093950d0db60baca2c80a110ce358c0c89119007e00e41fb96bb05d2447a01cc0ff02021b6c88c803f080e0fdc2009129223e00e489142ebaae248c47d442e9a4b249142274191843a0884643403fa232012c9aa901b02f202841c7803f2672428c1cd839f0322062c889902922023ce48399719140243e2172c05f059a477470642d9928e07fc3f942d1814236ec02e8ad0857321a41cf82b8859f19cc68042c584aa41245088354822728bc089811716490b0e2e9863a857b14e41108673079e21f215cc86d20510ac61178869092a0034812857b222e101489142a58006029a145ca1125750a2611f8a7e84e7307415c40f5ad7223b2025c0f504e61c4c36886cf24aa02840258289047e33bc53f8fd9099633840938937056257440608ca485134574144404b814203d413987130d9e457414589370996049c025808919de29fc2778ce080973b2c769804a851702841458cef14fe13d467b42999d9a55c2149c3a3054a0d52142c4eb13e904c6847840507fa452a097c3ed07de00cca1240f5a2ba0a4c728925522ba39dc07a8e3b0a8613c48e394570bc503d692a915d04e603d473b87130d9a1b443678cc31b7604c41af836d025e349a098c92d099636ba097c35507460e9416c80e906060c8c09840f58e261b3c14982b104e6457438a925505320a3c117812f1a12399c07a830d0cea3a8c954412fa4aa1c5c147861b0d9a1b3c2128cfd180a04bc14286711bd613b473142b18996017a14cc0a122ba341c14982730e2a186c38986e10d9a1b448ae92550532088430b9439119a1fac3f28879265e58141588e5518f2393c15e8d4906da512413695eb20690af683394f7286653c2158c2990e2a186c110827328721fac43c960522ba495415882bd09ea2ba414c82210e2a186c1398617119a50e43f688550fd621e4b0282bd201245743988ee106be0b0caa08c5e85871c5430d82212c0a1c4c8ae8e730da253c46aa42bda2ba31b45b68e388563443c76682731fb2013c38986cf1f690a668ae8e6485271c4c36784cb22ba387449b915d1c76341c5bc853b23ba2b9a142c677191909ce139828522ba2b9c08b8e1c850b0a148ae80a1051708fc144c001050f284476983a2850b09cc137c26f19c109ce38986cf2df509be08b8a7e84bb15cc1f4424196d214ec70442358bee513cafc422b817a23fc23f4229a1d60282113c30d255a0d9c8cb8257065507be1bc87bb2baa1cfc05a839703dd08967b284051ef1085eb62842e83ef1ba494888ad2be628dc38041ed8b220a0411086212bd1078e110832104821af43f641ab92d606aa0e7c11713f907266bc80a0835319d457641a587fe) (ReplayFast.packedGroup 6 0x3c840ad83f323ca02fa0c3c29f00be01a4a9281711e4a110ca2c96e902e20654a928c3d0a5655c436b82c1136a0d5a0aac6db0402024c0aa818702b7065448881b709c5055625486db0dee25c451092b31906427c292841c81271b6c036807100de024c0aa815b0e4e0abc221908300be36c4842952b20fe043c21d82031335056e03486db02aa056c043808d154a1c9c13d82af0ab20d641bf80ca82b705540498a091356275c513800d090e056c1b3899482b7024c0c68087011a01b4038806f212e421484882ab054e0b8c0ad827b08ee070c749415b82b60e2425a418d9b623c7c8af4187941201b403781711356289c4d2952906c627ec40185cc82b714d4036807100d601bc4d58a27143626943379529088221044004155831e1b6c09fc7272a56017c22140438db6016c036807100de010c918920902b60abc0aa9083030e04fa0aacb6d0db648c4a829209055e467c036806f167606342928555028a400c840806f00da41fc036806f2e6642141f988f5135a05544dd9086831b48240c696252a7e0ae20c6d7330b15056e36d8b6d246201ac037815b1906427ca828f450a4a3d34a9c8f0709b627ea0c3c5130571056e035807102b648241568f3705523d4c13180a082b72db490482ad05521b6c918800b00da01aca82815b1e3a065478b8f2303c2079c0c691711e32095c0c3857f137e3ca479593171e41061e5b686db2462061caa384af0a5506360f381e104ee083474e818682b705c40ad418794320ae20adcb6d0db648c48cf9171000605ac29385251b5a5444a9c8187295a16242c5851308da056a0c3c4cd0571056ea82806b085e0ef4a758a1702b627ec0c38f051e29061e03584db1ec63dd47b08d9123461cac1e68a1282b73cfc7bd85e71ee104fe0c6858d15be2d32021c15b2412110c36d80432a82061c112813f13ad0896036806b0a7225a44f089af04460f2c0b890711fee3c820c3d50d0531010e90484431226061c11980430449061e29c8186844b258c101810f2a7d010e4d2806d00de47fc10e804282b7144c36d92090886056c1198539030e239447b950d27c608920c3c1170406258c4cd950d030d08ce036806f12d2267c8ff821d12950896119818780d601bc08b87d50406268a0add2090886144c36d815b0afe061c29c89d72a1a04fe09f8a0e830f48244b48225000605c418b8fe11f821a14a828dad111e2b1a0adc15b12d208940b882b12d7e278433c8b3a82b70d04221806b00de14e40ad896511ee0a1408b86790faa27420add3e30b39016e02d8a230db6006c289815b030e0ae44b488e5022e4824101844312c614e44b2813f05150ae636d92092462110c14cc9eb0a72275a0c3c05b1446061c0ad82b91ac60a6416142b980da01ac48e88e5057225b2161c06d00d624a447b89cb057349e4752418780b6288c00d8513024e056c2af806d00d623ec4b4892b1306061c29e8d63139d056e00d851302b627aa158c06d00d601bc11187d523fe043c857899e844b19eca8689e5044a27820adc15b2412110c29c88f70cf65434119c90d044a24220adc01b09ce08cc147806b00de045c10187d502b6215c3f788e912420a2c14cc539088648220adc01b09ce045c101815b051624cca8689288517006c28981e924120a2c4d189d10cf61672145c1e924e65434142c59d133508ce29d82330f4e4a44428811921fd08ce036806b1d490896035806f2a621f4455e4203aa423e9202dca231412080c36d820100b64b12100c05f08861c9a02dc4430a6e14d44eb8d6300b60802101c203134a3e9418787fd25222db44bb968b12b5080e36d87271412269422185351f4a275c3ff867f111a3e82100c67f0cf61f6a0f5c4930535076e37e8066836312d413c80870ab612f20d4d03d02fb12d47ff81da818312a492d80c1026354245a740d983a61bf414785b300cd0356728823f19ed02a69c482c081071c8c9ac87ef2be62d5a02ecdcd0751012eb208232809345ec8ce8391218100e62bd8997145a087c0e7401b80ba1be4387801b0bfe00e4024849506e5006e02e817d0db6006c11782b70096017437c870f0c3600e4024849505a25504433817d014202a41b8813113720e7c04140a980ba05f400d8ecd028e02a4024954110ce0802041c0a90331006e024954100ba1be4387803901421b6c041801b2c2e54e40d8814702925c8c2f78031018e4ebc30c85308037012caa080a100920b4402e808307320e7c433801b02fa00e486880a90df21c3c30d8495071e0ae4158800d06e204c4147905f1dfe08940bc90b10829006e054805d0df21c3c30d803900921254aa082d10096219c02f80a101060e6400d81470572036200dd5410142012404180390db6006caa987268153012caa0805d02fa0a6416893550df21c3c30d803900921254433805f0142035404180a90732036600683711f26417c8f7914f064a036206ac049007212540f540a98096550402e817d05324d5402488670142020c1cf88f080bb5504024803901420b44433849501aa383402e800d06e229e40548ad880bb017c4ed884d0fe201746608dc10dea0c3441540d580960b440508039009255040d4861b10ce125406a800d040647bc4ba4203801a12541b88ae7015308fc1ec91590152480a06ac1a90c36341c01c80492a82017c168800d19c2))) (q (ReplayFast.packedGroup 6 0x4a7405040059f1a243c1438005003602741ce9699014a144c0f4812702263f72052c90f050e02740528b6d017d001648783a91da6431c0028f8d014a478414480a0817f264c351812301f6468c7c78a3e814b029417e890f050e1c443688f8d208a2b9c0a691e11fba0e74b4c8baf253a0c8c14994ad047a328a052c90f050e0004147838f19aa46045d78bf902e604d40bd9044813b33540504093801a501405d407385f60bf435380cb0ab61d0a038c55921721d0a037cd011c9238d464384f320d101b637b833b00da000c37d8287074a0e8c07486f70d9a1b1436797a10e4e0c0c9e6867f0cf20b7c037800904b6174cb4a851e80df39d403788bb0ba60fc407d406f8c7e1762036c06d0df60a1c1d286f70c725d3ca07969880db000c37d828700021bdc37086c50da201b461d87270cd618e403881d3299601bc6748bad19fa3284312871b1f96147c96d80f7125e333a038ce751a062ed44178ca680db000c37d828700020e8c1d286f700e239d40b68d03176a33c4310822100da4b1431c9749222101c600180e9038e1bec0e9806f19d22eb467e8b291dd22534279862501be14fc66e87431222067c16f8eb880df39145fe823f19e501b66718abb00d75abc190406988e24b8a031c0c506ee05a408e8193032a5b9cacd835880b7016c6ad8f4f00c5016e031805b00d23d440f483a701da26244f98be7258a34946f240699cfe5e6c7a881e90a3601a40cc8195021e057c2fa836d1a1d01a6b99950280c7388c55d81e900c6356c4068d0f0fca4cbc0018eaf2cd639fa031c1e902e23aba02dc35f1c8207a468782d915dd010e02f8aec8053000c182400b8016250402181d90017016c513804300e600a44558995017e3c6c50b85a70016233440793df02161a1ca7b897680b702fc0398043005222ac78d8a1700162e8c4bb80931329002e4d2806f00e6265490b87fd2522010c3fc802911561ba438087f32cae097c04e800b014a016ca9995f724d9016e037804300e6265490b87fd03ee00a445586e90e021fe43f9965704be254a014c7fb1f4a269402d87e700c600a4021805b028202fc034952b02e2496c090811f169e0a0c01a402980b61f9c014806384321914190402980c60c3405f80290086123c4c6406380c601cc021805b0fce0e3c37e831d021e075a031c0bf17de016e3fd80bf00e2038c02d89c71f4a16b44cf405b80e2038c02d8063017e16b43fd8043091e0302031c06d0ff61e9405f806b1f4a3a944cd85091251016e07187fb00b616cc05f8fa500c5016e05f85a10b5a016a071c13b01c6086409f813104321f4c03980430dfa01ac037829d05e6077209fc7d300e601ac0378969053a0bcc4a5413b8fa601cc0358a0f027625a4151894a8277283c3e9806b00de2af4098c96500da1fec3d280bf00d63e94752896305222472071c029017d01c6021843100e204c40718315141d038e3f387d30432038caf98960826310c43fd813b043204c209dc0bf00860c540a08509018104c63f380bf2be6297c4c640e380d601bc8a94071907a1fec3e98073008601ac037867300e202444c19217133e038c4b482a1043e252a071c509017f010c039838f03f501ce02180730142274c380862f001901ce4d58073017d01c6038806b0ce654b2060cfa5134502fe02181d3141d01ce45587e700862654bd089772cf2076202dc7fb1f4a1f9c021897d2be6086414a4053824e1b7cb9e404380b626ac021805312ed010e021805b00e5010e10e82f3008601ac037829d017e072c04988ea817f1f5c409936e81270c34035806f05e6087409d40639336018c4e84043808624ea029c0530cfa4824511405380a6286c4eb804300e201bc49d853d110e5e8450740539ac6288a021ca2300b6010c02981710126009c92d86db00d202fc37b87270caa110c02f84a902622f4205fc0530126009c14889ab00d2030402f8a0912ee02fc51389d70e2e19dc45140bf80e201ac41f8a27132a275c1b386ef0cee1d74b478b8880a7014c036806f017e289c4d589a506921bb44fd40bf80a62824513854313f5014e049806900da01bc37b80bf2d8a04fc07191652bf2050c844944300a641ac641806d00de36c4842856b1411050e32e823681c704fc05f809300da01bc0a18c8302aa056c83580e3240a08320adc06f00da41f4036806f060241e41c889aa82ab04fc04980bf0286320c0aa873b2d8a1bdc36d815b1c1e218a0adc5210db61b64037806d21165ecc2e090751682285c98285e72101055605f8093027e050c39d852100de01b48458c832e160554331844300be5424a21809882ab01b403785a70b5e285c98290810bce3fb483a41438dee1b6c11b865d25421484b9b413f817e14948b295c103760e0a05fc0930db602fc0a1818f027d050e0a180930dee1b6c036807100de420c11b973705c6055410a84430952017a0aac07100da01bc84180930db605520a1c0930db601b4038806f2542050c8418155a47a1c9a0a1d165012602fc36d818f0a461c9c22184cf00bd02fe37b86db00e201ac0378f471e4a08dc05f91652542148c91e865b21c102fe37b806b00e201bc7a382371e4a1b6c94397370426148c7bb97791032050c7b583011e22136c7a987b3129d024e049806d00d605540b885091e4a065414f95051e4628a4b0a8f27030e) (q (ReplayFast.packedGroup 6 0x1ec2138c991be63d9a03dc0032f420c5410c86fd060a000c02f807a8153000c14d8ad68127318c06c8e1480b350740d88058811700440ed407d8dfa32ca03dd60b2532379a036c01103f500a6001806d00520a6c03e8e14805301ec036829b0052022c2518093062a47c46774093894638d2045c05f005201b414d807b011601f4014806d0dc21c0c45487f111561f9c02f932502361bdc14d86fb1c6a32cc7328d0129ce57cc6a886e51f3605ccadd82972cad022e0088caf0022213c26081191b2600443708315252a2d0c10c8fcb29ce347a03dc06d002201ec0fd407d8dee01b400881fb0df63d5203dc6cd0d9e0b8439a951880df343471f85c52c2501b637b8e2300de1bdc37d8e750052017c3708d0f1c820c34251807b00da39e438c85971136215426094e723ad01b637b8d0f01421bec73a820501120cdc1bc806c80f71bdc72080df1ab501be03786f71cdd01be03786f7182a1bdc37d8e7500f61ae431082210b221b3403e84a303da5ebc0ad86731c421a1c1708de080fb1bdc720407b9ace1c740f6406f8dee343a014c6f70609001637b80052d2e006c3d1857f073e0de4950824910e21b6c014804500de0e5c3a387e104ba01ec37b801b2d2e1e8c38681ef28763252037c01b0dee1e8c3868c4c800b01f40378045000a515c007407d803601bc2bf800507365bf43869457012501ce08580ba80df57e4002826b0dee45941cd801b00de3a1c23e81f3001d01beafc95c1000a00a405b86a6800b21c495180052bf2459434f95830736022c4c991df01d602a2010d65322f9001600d857f0dee00a403992a12dfa4e54002843501f201ba002c02111da01f400291df015317dc6e34073a54621c4ac1807306b6022e06595c710f501ce00d802903ca01be2bf8c330a2d00a601486fb2546169c91a86950e7e0de403980b700de1b6c04588c129d5022e448852100f501ce37d86950e7e0e6c1bc895f246a169c95181031d6d01be01486fb0d2a1cfc1cd895f01b6004428e84950a0e13e48e04029a4e600a403780732e9e00447618a21045e03c2039c02924e618e2037c33b005349cc00d86f700520de4b5c87a30e7210d4386823b007b08bc114402980521a7443886f7003649cc1359563086a36dc07e870d04521a74438869b130a08bc766867d01520c640808c9480534a84939839b19890046014803d0006074c008891b02820864b228072802300a400181d302f60044666806f0ab61564341892f2ba648ac56b8dcd0e0622ac3f3816104321f7c160808b1b8606ba037c0290006074c0374161a692582c650403d933200442ad85590dfa00f46e6848503ca370c76e403d805200f40b0415fa0023732096c5250326043ca7240118022495c0148011025a057c0bb816103ca02cc49e867d1b9a021c054817c82ef057c49e8dc31d0e1d0c3678b6b258d057e2159501114d04b60e98029002248d461a817b000604b492b81412c8a08640af91d511ce020a0afc17b0022495c0a082190052000c0e99645246a30d437e867d258a020c6f4807109fe424c92796628107379c041871b16aa3522096c06d00221b3ca8c81410d9a05ec014837d0e6e04b4ad4903502ed04b60088737117200a436795190282086400181d32c8a195c9628ad700e7379c038d60b059e333a008c17b002206340e98029000601c40af891100e624f4096407380be096c0a082192cc633fc594909319ba3bac121407182f600440c6802903a634b412d8003031e1b3c36286e10df6246c37f88ab00e20504b228219036653ca038c7fb000624f409687270cd63544b3a95bb06be017c03880732a5652b41d3418f82f600440c681d30052000c3a0873d06be063c0cf893d036d067e696825b00060d6c0cf805f1236283485b41b786be074c0bd80291b8607946ca810f0bea35420c7c25b028259140c782190367598c7758cfe831b48c449e86c90d8a0a3429587410e7a370c17e955d12ae459a008c17b0052074c001807d002204b40af818d18a21a14962922b00be1d041af818f9a5a1c8c401825b0f6e59d4650418d807a0042096c52b048e14b436784af08f21d04217928b1b8500460bd81d3005234b412d80032cee04b4295815f0a5210440c6868700224a8c30a891b0dfe53cc4558ee905a609143fd8889069630e4324418d83a600a4001817b1a5a096c3a18973199a246c1af90b70dfe3ba44b782448023000c01481d304b605ec6969677025a00440c64177846205da096c4a900be0d12008c17b06fa14ac09680292cee074c001817b1a5a096c37e8ccd2d2600420c6c4810e821a9c367807082f70de4b5c86fd067605ea037c06f181105ee036860480530c4436e8727252a05ec37e80290ba6000c28c81878dfa34520bdd5410dfa000c28e41738de2318208ec05f023905b6b3c955126dd0476111811c82d34aa43609514815b068416481b30f6202b20adc23f0de20c34af987eb0fca220c3f884d882ab0ff4006400b80164baa00bc00b002d053600592f88287002c2a0413f80161e02056c00b015904ee00592ec802b002c00a4131879e088433982bd0d7e1b042e593bb0379048ea86863a823b19d43c8410b8e1a142a076c0231d0103a6289801a81c724bc24a40dfaba22bba060c11712b902fe1fa800c813b243c143809d0db656cc4878287014b) (ReplayFast.packedGroup 6 0x1dc1dd40d980ee20c2069c0771385033603b8622818701dc28240c180ee2302058c077021102ae03b9262815301dc871409f80ee315a049c0771365009603b8024812301dca6a408f80ee5dfa045c07719cd020e03b8a0480fb01dc105406d80ee1c9a033c0770db101868c896d501ed016637a8824802f287c46a40119236004400b821913a6582c13794de808f114c23796a2802301dc0089261002e096c10c80cc802f0c44008c0770dfa004404f81fa802b005c0f5800d0c52024400881fb0006019c036848f00fa2a5402c86ff197a35c454f8d21115622a46c2830d0ce60f2c7a180610c3e21d43f88fbf026a0f14b0080470222086c1b4832f0c0e005202cc077001a005c31481eb26a222ac3f38011000607ec2478067152a288490e80592c7a02c203ec8ef02ea4b12036c00d002e00446bd83cd0a061bf419e916e80cf1b8c3748cbc80b332acafb8c36802f00446c98d0100da004437e81fb0dd201f400b94cb0e063e6c454826d0fe2595c11c878b067a106a00bc067002201b400b8d5100b2321a033c01100cd01f6001806d8022076c008806d002e3402036cd01002207ec284806d002201f4738406d992200440fd8701115622a445a9229102a01b49ae81c70a120e4c176808303fe354a041c895070e14fc34381a880db030c00881fb06be3104a7886d723ce3d22008c00d011e02ac0e9801100da34145728f851c3101b603b81d3200a004406988ab0fce213c04587170dc601b453d8abf14c623e40d3810f15664554a74805f03d24f8c857825b15c2020c544406d83a640140e9801101a622ac3f3808b02f222a43f892290ff6024c2af81e90152337418688f900da043c8578d388153045c054408b932e022c7c490c32649024e00881d301a622ac02f80c10125034ea898d188157074c00684f70c8a02a637e88f90b49023e04781d30dfa532c85d86410a3a061a047c077011e00d4510825b0dfa02a49a888ab0fce034c08780ab0b49034e03b803503d2066415b80088157259ca1c40a983a60044738408f80ee023491881d30022353c12d81410432598c67f8e331dd60452046c0771441022e7c48cdc810b1db409d4083a6a222ac3fd93b3130e5e32036c6ef06da3b7c036889f0e5e26c4196407f879a003201ac0772461005e00b80911b25005e00b85df0dfa18e40488e3500fe00d437e80172b023d2408792750bbe00341f683d9066e46ea00bc017010a2854041408583f6020cba880350df6021433d867d11ce0502042c0830c3607ec05597508107024473281fb2cc608640a0867b0dfa01fc37d8641094901fe0488e71002f431400b836703f61ba4380838721ba22d440a8393059611ac321887303460374347880b027d005e041809106ce177c0fd86e90dfa5d3c0ec863d16ea1c041c390dd2ce608fc33e88b111521a346a8935d110648a43f8827f0346072c00b8cbb06521e143c6807e8107177c37486fd2e9e4a7a03fc313076617aa03ec729188207ec6a8836f00ce321c33e807c80cf1bf4033407d9a02364c0fd95810dc6190c73285a700fa020ca24807f1f361ff440187fb0fea234c40796bd037e1cbc960810d072a0b1c0a780f308d6050a041c64304da198c343928f2fb226a203ec6e322b638c43fc919708d607f43e7407780ee1b7436d89b680f70fec0064067851e019a03bc6db067501c673486891ce101b6376836d254d002e1b3830d09460c743f287ed0fce151442a880f09820e5429d83670fe6203c466927d1f7e04e41c9901927be0b5406e8549001501ae01a806d1cb2387c01a85c51c7e49a4035406d9c3e01b400d84e716ba01c403b8b6f2c262d9203bc05f2cf61fb442a84c100ee128c567407785ca38f2038ccf5176233b4110806a80df145c00d406d9c3e01b401a8e7880db01b430d905903e2139c02f8b7b0232280c0938e8b02d216fc2de848c80db01b42d9803524fe01b438e85b322a2362c72b84e503a2203c435839506be38f48b284e91e6501b601a806d00de3962036c6db00be01b43f587ef252221e439183e50d6e0f3c2e3822118f648c45f1406d80da046434b406d9f120c841108bb0806b01b401a85a10cf227342ea4035800600d402f809115ae01f201ac03500b201b400886fd00ce347400886fd00ce476c03640598a1201b201ac08b00060a6c03d8ccd015201b433e8077187a24f40478003002201ec01480d3085a0364bc4808500e2086415f8059010e02346d892c7006a2dac982916320663252038c29b00be01c404140858cfa30f43a2866322da1b4c0428b6b2ad9036633e8c3d0cba09e413e874518960e0c0dd81b507cd034e008852d02d6107203bc003053601ec0478ccd15ae1c0c45587e7116621bc02f853f01b615d40e3807729ca043c6ca808a80ef01ec001829b15ae333438188b310de017c29f808f1156036c2ba81c70ab2156c036807701b24004963407780ee034c06540db9a9237a4add40d980060a6c03d8ccd15ae1c0c459886f11561f9c29f806d00be15d40e3808b0cfa04b4332408b80f6022a069c29b199a2b5c38188ab00be09e48ea95bb1aa1023e001806d005219ec2138a4f01b2156406980db0cc2199436986d50d8e01dc0c4808f2b89036e2ac855b0d3a032c4df80750efd036649e859b04ca034c963407b8dfa01b42d086792f42)))) (q (q (ReplayFast.packedGroup 6 0x2f682991f700f647b403e809306e102c603b80dd020e0284130826704d2453488b92c923110136a819457009a157203ed25901b2513ca814077806e4b140748495006e017407480b080bb00dc0029001003602cc38580ab01d2017403b80ed092a0e9c01a952b06f608bc26480fc80ef00dc02e92c5003602cc38580ab01d2037c64a819d0182058c068802680bb00dc9629001003602cc38580ab01d21a04a86867918a61764013807d1ffe01dc2648a710325001601b801b01661c2c05580e90736079407a805d13021d0400291f924a2033c64a405d806e03a402e952a816700dc05580e913261c4448786cf016602f404980cd049a1084982800e819b00dc05580b3121e031c1f7800e817b00dc05587110d9e133c090922b017a077c1d283a90376554c0ca40bd806e02cc05587110d9e133c090922b121e264c07480bd074a0ea41269553032a4d0c04e800f0662009a05ec03701561c4436784cf132603a402e40b3806e02ac388922b132603a424a8b31016311149009502815700dc0748015015602be0918494815700dc00d870d002a003c054d25928ae540a04fc1f103aa228204dd1df006d0266bae919b02b24682047d10704c645da02ec4a903160794488852f00a3009410640378142049404d4025818a4ae2011c4270cf603cc29786d308a900560748015003612546b189590e1a1be41d48495230a494c0f9940501261cf4012401580a2008c00d870d000a00dc00a800e80a3006c386800f24b217fc45f802301d2358c2278207099e49d40e2823524d6024c01240238046006c38686f9001e270449783a9074a0b7402884c916da0404055805d04222cdc015405da00206541a781bb019606748da405180361c3402881010331014600d870d0df2008c00785ff0be227041d484cf04ba482408086d7017a0acc15480510161008e31a801b0e1a03a405780b5016602dc00788bf24b20fa412e8033258a008c047805d0202113c0ca86852aaa484a047c0b7016602d405785b500460e92023d259089a011c24a408d82b201ec8d4408780223f4a015c02b0a5d01c68cd800d233901360648083045500aeb74852a805322ec043402383be10da00ed04102aa40ea008c00d1fa9001e003808d041d001e0878007001207a499e858b01ce5e6c036810108960264bb8801d00221c345699135045100460088007821e07a40c9933d000e02d407282a52d19001e08781e90326001c0119539110a026a011c1e9267a040408181e913121d3c004933d07321c34385806d004608a4508808f05ce027c36980cd256d008e117804d0cfe0262003c10f020607a40c9800913120234a8d83a72a720c0c16d82df00da00a4244870d0e1616a40b894570a4605bc29280a1000e00ac054802301de2b9a015c5d1045d008e386857d004615ec0758e948047449c03d9120800f01b4335810f267a001c004898903d20234033866906320074104955304ea00ac05480231b2201c42bd8a8d00fe187a014c029292d040e49b801b067504061d4806d01ca0ad44e0408d8202043c046933d25fa546c00492d8820303a419d408d81d2023207ec083045103be07780a081f3146c51a871081e7109c296400d87ee0032077c62700190386316800c81bb101c00640db8812003206bc3d9001901d637992a480c7077c031406980ea01a2069c003053d034634a86fb1e1902ee1e5800c8173430438690da815b069400640a9a14e3bcc0ab826702a101f637b80db042d012e03e804a80b7088c9a487eb0fca2234997830f01dd0046008805a81370044577408d802207e2043c67f026501c60388e64810b03740564081991a0bcc6cb407385e632e2022cc9b160100fe06b814c806f003474280450a1500b600d800d03d22624a8d92fd017200b416e81f4804b4f348da83a28047186c00d800d0cfe03a40f4802d089606643a594590252491400e80a901c20be200ad2592a050026bd08009002a008c15a920880474d2c00a801b03d2003401a80e9005a00240018087011a009451891b4802b002419d92fd056a01b2004c035131207a41c7874b032a060c0048145002a03a485d864106764784577400983d24cf43a58129003a44d401a807309ba4cf4a2c83c703d2003406980090cda09640004009806a01cc26e933d28b2002400d83c7131207a40ca81830e9600340168129006e034c14781790e1a0694875803f02be008c1cc80d108ae092c68b808105ae06840424073931200d40f4819503061d2c004801b028a4cf4a2c83c7001a00b42be8003025200dc00e80d3051e05e41c780730e1a44d404d82732695026e0d2838f00460e6468b861303420be47b49053082901ce85f8705235e57d4b654009806a07a40698009131206540c1874b15de42ec3208353028a414a01cc5f30bfa019a016c58b0a26000c0398a3f01761c2ca2b9259289e11ec1db9459006600b400f809b019a03044ff8a43022603cc40283670c620e9c0368039226a19f46e6877d0b5103ce59b852e80e71c3428980f300e6515ca2786350256563c0508271132e08848848401221903ce383807324b2513c1db80cd13fe5eca01cc039045a05fa01cc22f024e026c4cb80f1007218b48938401223503c60e797bc813732b404d40eb801a007ca27807281bf003431d86b1017501de03b92b481b7) (q (ReplayFast.packedGroup 6 0x160028072806f02e401b4081800a0202022c005008903fe00281cc81fb0014a3a40f7800a1f62032c00500c9034e069803681eb0014a2140f3800a1d52076c0050eb103ae002936681d31ce401b40e5800a41ea071c0051be103860028cb081bf001464d40d1800a18c2067c5d7006d03360028bc88027001400940cb800a30aa061c005149102f600297108177495401b40b3800a311a057c005196d02b600284fc815753ac01b40a9800a4d92053c993006d029638a8036813f1c1c01b409d8df200da04bc6f7006d02560028d6e812300141c24075800a0c1a037c00503e101ae0028a9680c7001454f4061800a366a02fc0051b2d0176002830080b71c4401b40598e2600da02ac0051b19010e0028da08057144c01b4027800a0752004c009164900860028d808037006c8e081b92355006e010814b00350086a958021238a03748d54021800a003c8d580a10056381c01383ef019202dc09e83070041009e01b814b0c6a009c01a8a06805700dc050800f0e0e132405486350bfe02448c3401b8036009e00280651ff9006ebd0803500a9005e01b84e7015a1c3405c800d217d005600283348023035c72140099c0a002400880051af638344a48ce08023001401b8e05001238340538e250dee35ec0e88ce1014205b463180171c2a00441af836122ca1cfcb7e8d3d0a7e5db4a32801510d60864bdc4017800a00dc6bd816d18c60c3411080e10fd25ebc1af836100d64594bb68d3c8013000c7128005001235ea00ac0370d025c6c8d9976104ee0aea008c005006e35ec0b68c630d020c341ca87e9102208643fa971b00ea3872004cac525de3382003c005041e027a002c0a5000e5e8401b80110036139c00a8005061a18440d6807f1bdd00160028009041e01bc0504015806e358c0034011814200240928a40800f00dc00480a10036139c002820f000e02940088b19043a025c2518b66802300dc050801b09ce1844246830d043a3092003c0050142027401b800500120044003820f024e028400d870d035a04940ac800d01ba2ae47f98ff90cfe245409b40078142064400a80dd006e004411780050012049c00d870d1d523ee40038997023a28b200ac22f002a00140048127041e3eca00ac0370012006c27380f7002e33ac35240098142049401b8015000e029402c80090036004438680030142139c53f8a6715e22b441868f89043a1bbc25187ef012e1b0c0d6807f0b1e2ae4bd88ae2802b00dc002805f002a543404996f9006a59dc013801715da34f2013c037002a00d400d80112df2024ca86870b004e00ac53f8ae3151a2bac533805b12622bc2015c037002a024cb7c8d59006a5434b3b800500be045c0304027802a024c1b7800500be017200ac063014200140158ac514fe2b740138ae3044204c40878ad10ea6215c3f796792692299c00a8a8c804f00ac002805f01425e845339293004e087407f402b80c60014050804310ae1fbc0158ce1022e04c44068d01194a5e84013402b8142010c42b87ef2cf2001401588e92f42318a015c0a100860c340318095022e0af40158e34812b028402188570fde00141408e148087018c002805f0086025470a8e0d006e028400d80110e1a125405d80e1008247da04ac095061a028408b95df057a38d204ac00519c2045caef8cee80875e84002805f004e02540218c63022e577c6384027a4e6009a04ac0051a7a045caef8d448087028410e80630cee00140214063800a017c6ef8ab9022e018caef8de280c7334c55c80051bbe045c8f44017800a005a02cc0370e3e1aec35c930d00350056036801102e200540c981970dae0abc4fb402b90ae1fbc18f884d0fe2096402c4015a82201b433e803502e2018c04a8c650a5e00ac21480ca80230054002820f0142049405782d1094600540028127015602c47ea801101ae28f40c28a7c81635d747e981591fad02be002809c815700dc05091df0156049457140ab814a001400a820f024e01fc7e940a5800a028404ec1251589020e03f81e280fb00dc37b81812df901de662803680df334c0988d0080bb2b749118e2c805b150c7284015806e00b40f48014805b00dc002801b005a002428b402d800a00b41d48ad3279a0e9496c800f07160fa202aca07235500b601b800500de00dc0169208807b00f401b867f2e3600a449f403d835600da00ac06f000b54ac01b801b007a0054002821107da1c3407480af001d00f601b801b000a00f436786f90e160274267890111320944052404dad4a125201ec005007a015492c805d04b900f601b800501d2461401b800501d24824026803d04ba01f4b7c867f006a12747fa822f016a57543548077045101f601b80e9092900f601b80e9019211bc2398077092a19fc01a93cd0079013601b80e9000a0134935807d03020e9c071895880fb013402a925900bb11eca81404d80ba013203bc03704a6020c36992b680bb00dc00280e9092a030c254860c800b00dc00d80e9015602cc3858005018e018c598804d81820152002c037003602cc38580ab16e203a40028077016202f40268159001a481a026c037016201dc002801b01661c2c0558b7102f20e3c03e8341009a25548318ead0f5a1e6cab781712131013601b80e9003602ac059870b000a01f4049925916e202c402e83711de6047c09084c90099) (ReplayFast.packedGroup 5 0xc0158013024e007404d801f0012028453f80211f6208840358acd157e002c572402184e2021c7e98019a48a056400d4009802200ac0098127003a007c7c380f90c36026c0018019004200247e9807f1a01008609a802106ce028471b8e090482020a00fc0110056004c107401d803a000c00f83ef01c6026200fc0110056004c00f8113095a007400c815d233a008c0b24019802200ac00981270006006447180b301f9008e11f80f0803f00440158013024e00747e8800301c60fbc043401d802200ac0098127000600740588003002200ac009801d024e021a00eca4302260d9c068401380260284008801f0036003c00e9259215e15fc7f0401f80da028400881790056000c2be858301e6007c011807101c6009405981671c0e226497b8d78804b000c07180110b0601b40cc80e70f91007e922846f003e516402b819880470d7c0088003002e0494011917b2372012404280210a92018a011c00d22f246bc23380848027028400180230026000c04880112336003406e919d234a491404f80d88047028400d80110056023401180f907de515c09780c90b1602a466a40238022006c04680030122027c06c80c107da513c06485ff0b1602a4000909d00270494009401d802200aca2c808d07da0fa404e80f90bfe032405b80750be201cc6bc401180220094016975d00a2017402c972301420074011806100aa135c02f4061804a01642c0972302a6014402e802d2eba01948bd405980a20174016805900aa017c06b80810141017e02880f680ab01548bf405980a2009402e802d2eba016407b917a80b30094016975d237246dc02c86cf09aa40eca9c852a8087010c07f4051805a01440524055817e45e2028d7a10c75010e00080790bce4ed2008c02d004a0044bae807a80230044016c09d00b1009605c801a80473fc476592ca802302ec00891c70e5a009406d80752396028402a91690046010c02891bf005a191c73d4023817600448e3872d004a01d406d91cb014201548b4802300a246fc02f82270c8e342a02fc02d00ab09547f8405181761cb423b8051014500b633486cd00b1008e05d8011238e036c8e580230036017c02a868900c24a0c0568094804702ec396802500ea4f9490090ad131e01a443081c1004636741299175015e3442008c0bb002238ec0168e76802303bc8e48011014202ec2fc80bd1fe1004629f8089236e47ac0088a111cd5004605d8010811314fc05d812f07de038c73580a10112344206dc0252a7902e606d8159235901ee0aa81b9235101160208044806f009c01b4045808a037c66b403781b601ec01b408b8cfe18ea039c08b2ae1))) (q (ReplayFast.packedGroup 4 0xd5c00080fb019a469c7e8919d217a246423482d50076055c01f40038142000c0028125001100160088003000a028428b803d125e0174092800a800b000c00284950036004c00080e914223b4c76582c50142023c02280e0800b005c05080070006024c001800504a6094405a80c9006612741f8800e800b00d4000809100ba427466a8d79019a032c04588bb047e4ffc002917b001a45e200bc0070006029c03b8035011600a400b93ff001d005e069809700fa127402680b501ea109c3cf4013802602846fa823f19a5004e02080d50141001e0098011000601bc00c80b5016e094c1f78007003e003c00b80e5018635e466a804f0b9e027c0294007aa56001a00cc0130006001ca95801100de084400e83ed001e005c072849d08e6010c06140138022001c001806f0026026c010802321660844461801f2bea03b46bc80c30032005a011c09b013a0024011822f00961a0c36980470156232c0074023814235e401a805c804302dc00f80b7002249d41f4806f004e005a00fc01100de084446183e9001e005c0728d790185004e00180070026007648092f5016a032412e849d001d004e001806f2166002401e80130bfe007401b801a803b039401a800a8027027402d400b845e15ec03290fa801312541b8801a800f001c001c0110abe) (q (ReplayFast.packedGroup 1 0x5240a380010022000cb0b8105013e019c07588e1039100060018147020a00c401781490336031c062940f26764d54067953900b6027412786ab07e2) (ReplayFast.packedGroup 0 0x150006585c0a48147018a00bc0828001000a00e412740058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38614 : (runProg 6 (evenMask 217) (s38614,get4 s38614 0) p38614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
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
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h107 h109 h110 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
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
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38614 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7173,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z4620 u107 107),Z7820,(R u1 Z825 1)⟩,⟨(R u4 Z1831 4),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2651,(R Z5755 u107 107),Z2651,Z2651⟩⟩,⟨⟨Z268,Z3786,Z7336,Z268⟩,⟨Z1060,(R (R Z4812 u76 76) u91 91),Z1060,Z1060⟩,⟨Z2024,Z5297,Z2024,Z2024⟩,⟨(R u126 Z2816 126),Z5939,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4016 u76 76) u107 107),Z7518,(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4914 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2255,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2255,Z2255⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6901,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4322 u91 91) u100 100),(R Z7695 u28 28),Z663⟩,⟨Z1595,(R (R Z5055 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2489,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2489,Z2489⟩,⟨Z3390,Z7039,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7217 u28 28),(R u65 Z24 65)⟩,⟨(R u26 Z879 26),Z4716,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1900,(R Z5215 u91 91),Z1900,Z1900⟩,⟨Z2670,Z5784,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),Z3839,Z7406,(R u7 Z305 7)⟩,⟨(R Z1101 u30 30),(R (R Z4838 u76 76) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z5425 u91 91),Z2083,Z2083⟩,⟨Z2869,Z6322,Z2869,Z2869⟩⟩,⟨⟨Z484,(R Z4063 u91 91),Z7550,Z484⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z4954 u91 91) u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2332 109),Z5520,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u62 Z3191 62),(R Z6924 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4384,(R Z7736 u28 28),(R u7 Z713 7)⟩,⟨(R Z1653 u94 94),(R (R Z5089 u84 84) u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2538 121),(R (R Z5651 u56 56) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3447,Z7073,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7253 u28 28),(R u1 Z40 1)⟩,⟨Z935,(R (R (R Z4748 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨Z1948,Z5246,Z1948,Z1948⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z3876,(R Z7446 u28 28),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R Z4863 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u58 58),(R (R Z5447 u91 91) u100 100),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z2947 57),(R Z6559 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4131 u84 84) u91 91),(R Z7592 u28 28),(R Z519 u3 3)⟩,⟨Z1447,Z4987,Z1447,Z1447⟩,⟨Z2406,(R Z5552 u107 107),Z2406,Z2406⟩,⟨(R (R Z3260 u125 125) u128 128),Z6969,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z7759 u28 28),(R u71 Z749 71)⟩,⟨Z1713,(R Z5111 u84 84),Z1713,Z1713⟩,⟨Z2576,(R Z5688 u100 100),Z2576,Z2576⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3750,Z7284,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u4 Z980 4),(R Z4777 u76 76),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u7 Z1990 7),Z5273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),Z5852,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3978 u76 76) u84 84),Z7477,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z4890 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R (R (R Z5470 u56 56) u91 91) u120 120),Z2212,Z2212⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨Z602,(R Z4195 u91 91),Z7639,Z602⟩,⟨Z1554,Z5019,Z1554,Z1554⟩,⟨Z2455,(R (R Z5589 u100 100) u107 107),Z2455,Z2455⟩,⟨Z3352,Z7002,Z3352,Z3352⟩⟩,⟨⟨Z788,Z4567,Z7787,Z788⟩,⟨(R Z1789 u3 3),(R Z5142 u84 84),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2619,Z5715,Z2619,Z2619⟩,⟨Z3547,Z7140,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R Z7194 u98 98),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4663 u56 56) u120 120),Z7826,(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2657,(R Z5760 u107 107),Z2657,Z2657⟩⟩,⟨⟨Z288,Z3803,Z7340,Z288⟩,⟨Z1073,(R Z4820 u76 76),Z1073,Z1073⟩,⟨Z2045,Z5301,Z2045,Z2045⟩,⟨Z2836,Z6075,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R Z4027 u76 76),(R (R Z7523 u28 28) u98 98),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4919 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2259,(R Z5502 u91 91),Z2259,Z2259⟩,⟨Z3106,Z6906,Z3106,Z3106⟩⟩,⟨⟨(R Z678 u30 30),(R Z4344 u91 91),(R Z7707 u98 98),(R Z678 u30 30)⟩,⟨Z1603,(R (R Z5061 u84 84) u100 100),Z1603,Z1603⟩,⟨(R (R Z2503 u110 110) u128 128),Z5633,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3422,Z7044,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7223,(R u65 Z28 65)⟩,⟨Z897,(R (R Z4728 u56 56) u120 120),Z897,Z897⟩,⟨(R u109 Z1908 109),(R Z5221 u91 91),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2680,(R Z5796 u107 107),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R Z7413 u28 28),(R u7 Z315 7)⟩,⟨Z1106,(R (R Z4843 u76 76) u100 100),Z1106,Z1106⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5431 u91 91) u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2875 u120 120),Z6395,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4079,Z7562,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1362 u28 28),(R Z4960 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5528 u100 100),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3211,Z6928,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),(R Z4422 u100 100),(R (R Z7741 u28 28) u98 98),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z5661 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,Z7078,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R Z7265 u98 98),(R u1 Z44 1)⟩,⟨(R Z943 u3 3),(R (R Z4755 u76 76) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1960,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1960,Z1960⟩,⟨Z2740,(R (R Z5840 u56 56) u120 120),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),Z3880,Z7454,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4867 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R (R Z5452 u91 91) u100 100),Z2166,Z2166⟩,⟨(R u121 Z2952 121),Z6595,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4144 u84 84) u100 100),(R Z7596 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R Z4992 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,(R (R Z5569 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩,⟨⟨Z761,Z4516,(R Z7764 u28 28),Z761⟩,⟨Z1723,(R Z5120 u84 84),Z1723,Z1723⟩,⟨(R Z2584 u58 58),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3519,(R Z7118 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z7294,Z194⟩,⟨(R u4 Z989 4),(R Z4782 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u7 Z1996 7),(R Z5278 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2771 u125 125),(R (R Z5857 u56 56) u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3990 u76 76) u91 91),Z7486,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z4897 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R (R Z5475 u91 91) u107 107),Z2243,Z2243⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,Z4215,(R Z7648 u28 28),Z628⟩,⟨Z1564,(R Z5028 u107 107),Z1564,Z1564⟩,⟨Z2461,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2461,Z2461⟩,⟨Z3359,(R Z7014 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z800,(R (R Z4578 u56 56) u120 120),(R Z7799 u98 98),Z800⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5148 u84 84) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2635,(R (R Z5735 u56 56) u120 120),Z2635,Z2635⟩,⟨Z3566,(R Z7149 u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7202,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4684 u56 56) u120 120),Z7843,(R u65 Z853 65)⟩,⟨Z1871,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1871,Z1871⟩,⟨Z2661,Z5774,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3821,Z7365,Z292⟩,⟨Z1077,(R (R Z4826 u76 76) u100 100),Z1077,Z1077⟩,⟨Z2058,Z5308,Z2058,Z2058⟩,⟨(R Z2850 u56 56),Z6151,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7529 u28 28),(R u26 Z443 26)⟩,⟨(R u57 Z1248 57),Z4927,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2266,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2266,Z2266⟩,⟨(R Z3119 u128 128),Z6911,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z689,(R Z4356 u91 91),Z7714,Z689⟩,⟨Z1614,(R Z5066 u84 84),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z5637,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7228 u28 28),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z4738 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z5231,Z1924,Z1924⟩,⟨(R Z2689 u56 56),(R Z5801 u107 107),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7419,(R u71 Z319 71)⟩,⟨Z1114,(R Z4849 u76 76),Z1114,Z1114⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5436 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2939 57),Z6443,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4096,Z7581,Z499⟩,⟨(R Z1366 u28 28),Z4966,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5535,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3234 u64 64),Z6939,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4476 u100 100),(R (R Z7746 u28 28) u98 98),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z5098 u84 84) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z5668 u100 100),Z2556,Z2556⟩,⟨Z3472,(R Z7085 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3710,(R Z7269 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4761 u76 76) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1974 u110 110),Z5264,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2748,(R (R Z5844 u56 56) u120 120),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z336 7),Z3885,(R Z7464 u98 98),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z5459 u91 91),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u121 Z2957 121),Z6634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4162 u84 84),(R Z7609 u98 98),(R u4 Z551 4)⟩,⟨Z1487,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1487,Z1487⟩,⟨(R u109 Z2429 109),(R (R Z5574 u56 56) u120 120),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨Z774,Z4531,(R Z7769 u98 98),Z774⟩,⟨Z1734,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1734,Z1734⟩,⟨Z2593,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2593,Z2593⟩,⟨Z3527,(R Z7128 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R Z7312 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R (R Z4801 u76 76) u91 91) u100 100),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2781 62),(R (R Z5861 u56 56) u120 120),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,(R Z3998 u76 76),Z7496,Z387⟩,⟨Z1187,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1187,Z1187⟩,⟨Z2247,(R (R Z5479 u91 91) u107 107),Z2247,Z2247⟩,⟨(R u57 Z3032 57),(R Z6893 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u109 Z635 109),Z4230,Z7668,(R u109 Z635 109)⟩,⟨Z1578,(R (R Z5039 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2472,Z5607,Z2472,Z2472⟩,⟨Z3376,Z7019,Z3376,Z3376⟩⟩,⟨⟨(R Z807 u76 76),(R Z4594 u107 107),(R Z7804 u98 98),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2642,Z5741,Z2642,Z2642⟩,⟨Z3572,Z7155,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3627,(R Z7207 u98 98),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4700 u56 56) u120 120),Z864,Z864⟩,⟨Z1894,(R Z5208 u91 91),Z1894,Z1894⟩,⟨Z2665,Z5778,Z2665,Z2665⟩⟩,⟨⟨Z296,Z3830,Z7390,Z296⟩,⟨Z1088,(R Z4833 u76 76),Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5419 u91 91) u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2864,Z6206,Z2864,Z2864⟩⟩,⟨⟨(R u26 Z459 26),(R Z4048 u76 76),(R Z7542 u98 98),(R u26 Z459 26)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4934 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5514,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6919,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4376 u100 100),Z7732,(R (R Z704 u94 94) u110 110)⟩,⟨Z1637,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z5646,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3441,Z7059,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3668,(R (R Z7249 u28 28) u98 98),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R Z4742 u76 76) u107 107),Z917,Z917⟩,⟨Z1931,Z5237,Z1931,Z1931⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5807 u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R Z7436 u98 98),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2149,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2943 57),(R Z6543 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z512,Z4108,(R Z7588 u28 28),Z512⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z4979 u100 100),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z5545,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3256,Z6955,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z742 71),(R Z4490 u100 100),(R Z7751 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5103 u84 84) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2566,(R (R Z5676 u100 100) u107 107),Z2566,Z2566⟩,⟨Z3498,Z7093,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3716,Z7275,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),(R Z4771 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1981 7),(R Z5268 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z5848,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3931,Z7469,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1158 71),(R Z4884 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R (R Z5464 u91 91) u107 107),Z2204,Z2204⟩,⟨(R (R u121 Z2964 121) u125 125),Z6675,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7623,(R u4 Z561 4)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5015,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2441 109),(R (R Z5581 u56 56) u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z780,(R (R Z4544 u56 56) u120 120),(R Z7774 u98 98),Z780⟩,⟨Z1773,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1773,Z1773⟩,⟨(R Z2610 u98 98),Z5711,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3533,(R Z7133 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,Z7332,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R (R Z4806 u76 76) u91 91),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z5293,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),(R (R Z5869 u56 56) u120 120),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4010 u76 76),Z7508,(R u1 Z402 1)⟩,⟨(R Z1207 u56 56),(R Z4908 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2251,(R Z5492 u91 91),Z2251,Z2251⟩,⟨(R u121 Z3046 121),Z6897,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R (R Z4244 u56 56) u120 120),(R (R Z7689 u28 28) u98 98),Z652⟩,⟨Z1583,(R (R Z5048 u56 56) u120 120),Z1583,Z1583⟩,⟨(R Z2479 u64 64),Z5613,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3384,Z7027,Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7812 u98 98),Z811⟩,⟨Z1824,(R (R Z5160 u84 84) u107 107),Z1824,Z1824⟩,⟨Z2646,Z5748,Z2646,Z2646⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7176,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4652,Z7823,(R u1 Z827 1)⟩,⟨Z1832,(R Z5176 u84 84),Z1832,Z1832⟩,⟨Z2652,(R Z5757 u107 107),Z2652,Z2652⟩⟩,⟨⟨Z269,Z3789,Z7337,Z269⟩,⟨Z1067,(R Z4813 u76 76),Z1067,Z1067⟩,⟨Z2030,Z5298,Z2030,Z2030⟩,⟨(R u126 Z2818 126),Z5947,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4022 u76 76),Z7520,(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4915 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2256,(R Z5497 u91 91),Z2256,Z2256⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6903,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z665,(R Z4331 u91 91),(R Z7696 u28 28),Z665⟩,⟨(R Z1600 u91 91),(R (R Z5058 u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2498,(R Z5623 u107 107),Z2498,Z2498⟩,⟨Z3412,Z7040,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7219 u98 98),(R u65 Z25 65)⟩,⟨(R u26 Z882 26),(R (R Z4723 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u109 Z1902 109),(R Z5216 u91 91),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2674,(R (R Z5786 u56 56) u120 120),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),Z3840,Z7407,(R u7 Z306 7)⟩,⟨(R Z1102 u30 30),(R (R Z4839 u76 76) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5426 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2872 u120 120),(R Z6363 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4064 u91 91),Z7557,(R (R Z487 u76 76) u90 90)⟩,⟨Z1355,(R Z4955 u91 91),Z1355,Z1355⟩,⟨(R u109 Z2334 109),(R (R Z5523 u100 100) u107 107),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6925,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4399,(R Z7737 u28 28),(R u7 Z714 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5653 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3449,(R Z7074 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7254 u28 28),(R u1 Z41 1)⟩,⟨(R Z938 u3 3),(R Z4750 u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1949,(R Z5247 u100 100),Z1949,Z1949⟩,⟨Z2719,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3877,(R Z7448 u28 28),(R u71 Z329 71)⟩,⟨Z1129,(R Z4864 u76 76),Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R (R Z5449 u91 91) u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6562 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4136 u84 84),(R Z7593 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1461,(R (R Z4988 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2407,(R Z5553 u107 107),Z2407,Z2407⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6972 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7760 u28 28),(R u71 Z751 71)⟩,⟨Z1714,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1714,Z1714⟩,⟨Z2579,(R Z5689 u100 100),Z2579,Z2579⟩,⟨Z3506,Z7103,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3752,Z7285,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z982 4),(R Z4778 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1992 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),Z5853,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3980 u76 76) u84 84),Z7479,(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R Z5471 u91 91),Z2213,Z2213⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z620,Z4199,(R Z7643 u28 28),Z620⟩,⟨Z1557,Z5020,Z1557,Z1557⟩,⟨Z2456,(R Z5591 u100 100),Z2456,Z2456⟩,⟨Z3353,(R Z7009 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z794,Z4568,Z7789,Z794⟩,⟨(R Z1790 u3 3),(R Z5144 u84 84),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2620,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2620,Z2620⟩,⟨Z3550,(R Z7145 u98 98),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7195,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4664 u56 56) u120 120),Z7827,(R u65 Z847 65)⟩,⟨(R u4 Z1837 4),(R Z5181 u84 84),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z5768,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3805,Z7342,Z289⟩,⟨Z1074,(R Z4822 u76 76),Z1074,Z1074⟩,⟨Z2052,Z5302,Z2052,Z2052⟩,⟨Z2839,Z6111,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z431 65),(R Z4030 u76 76),(R Z7524 u28 28),(R u65 Z431 65)⟩,⟨Z1235,(R Z4920 u84 84),Z1235,Z1235⟩,⟨Z2260,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2260,Z2260⟩,⟨Z3107,(R Z6907 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z679,(R Z4346 u91 91),(R Z7708 u98 98),Z679⟩,⟨(R Z1604 u91 91),(R Z5062 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5634,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3424,(R Z7045 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7224,(R u65 Z29 65)⟩,⟨Z909,(R (R Z4733 u76 76) u84 84),Z909,Z909⟩,⟨(R u109 Z1911 109),Z5222,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2681,(R Z5798 u107 107),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R Z7415 u98 98),(R u7 Z316 7)⟩,⟨Z1108,(R (R Z4845 u76 76) u100 100),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5432 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2876 u120 120),(R Z6410 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),Z4083,Z7566,(R Z491 u90 90)⟩,⟨(R Z1363 u28 28),(R Z4962 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R Z5529 u56 56) u100 100) u120 120),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3231,Z6931,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4459 u56 56) u120 120),(R (R Z7743 u28 28) u98 98),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5095 u84 84) u91 91),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R (R Z5663 u100 100) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z7080,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R Z7266 u98 98),(R u65 Z66 65)⟩,⟨Z956,(R (R (R Z4756 u76 76) u84 84) u100 100),Z956,Z956⟩,⟨Z1966,(R Z5256 u100 100),Z1966,Z1966⟩,⟨Z2741,Z5841,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z333 71),Z3881,Z7456,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z5453 u91 91) u100 100),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u121 Z2953 121),(R Z6602 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,(R Z4151 u84 84),(R Z7605 u98 98),Z547⟩,⟨(R Z1472 u30 30),(R (R Z4993 u100 100) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u45 45),Z5570,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨Z770,(R Z4519 u107 107),(R Z7765 u28 28),Z770⟩,⟨Z1724,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1724,Z1724⟩,⟨(R Z2585 u58 58),(R Z5696 u100 100),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7295,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),(R Z4783 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),(R Z5279 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z5858,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3991 u76 76) u91 91),Z7490,(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,(R (R Z5476 u91 91) u107 107),Z2244,Z2244⟩,⟨(R u57 Z3029 57),Z6890,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4216,(R Z7650 u28 28),(R u109 Z629 109)⟩,⟨Z1565,Z5036,Z1565,Z1565⟩,⟨Z2463,(R Z5596 u100 100),Z2463,Z2463⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨Z804,(R (R Z4579 u56 56) u120 120),(R Z7800 u98 98),Z804⟩,⟨(R Z1814 u100 100),(R Z5150 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2637,Z5738,Z2637,Z2637⟩,⟨Z3568,(R Z7150 u98 98),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,Z7203,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4691,Z7844,(R u65 Z854 65)⟩,⟨Z1874,(R Z5188 u84 84),Z1874,Z1874⟩,⟨Z2662,Z5775,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3823,(R Z7370 u98 98),Z293⟩,⟨Z1079,(R Z4828 u76 76),Z1079,Z1079⟩,⟨Z2071,Z5309,Z2071,Z2071⟩,⟨Z2851,Z6183,Z2851,Z2851⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7535,(R u26 Z452 26)⟩,⟨(R u57 Z1251 57),Z4930,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,(R Z5508 u91 91),Z2280,Z2280⟩,⟨(R Z3120 u128 128),Z6912,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7716,(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5067 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z5640 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7051,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7238 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4739 u76 76) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5232 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2691 u56 56),(R Z5803 u107 107),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3863,Z7420,(R u71 Z320 71)⟩,⟨Z1115,(R Z4853 u76 76),Z1115,Z1115⟩,⟨Z2136,(R Z5437 u91 91),Z2136,Z2136⟩,⟨(R u57 Z2940 57),(R Z6455 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z500,Z4099,Z7583,Z500⟩,⟨Z1367,Z4973,Z1367,Z1367⟩,⟨(R u62 Z2360 62),Z5538,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3235 u64 64),Z6944,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4478 u100 100) u107 107),(R Z7748 u28 28),(R u71 Z736 71)⟩,⟨Z1680,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1680,Z1680⟩,⟨Z2560,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2560,Z2560⟩,⟨Z3489,(R Z7087 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R Z7270 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4764 u76 76) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5265 u56 56) u120 120),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2749,Z5845,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z337 7),Z3886,(R Z7465 u98 98),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z4874 u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R (R (R Z5461 u56 56) u91 91) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6638,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4167 u84 84),Z7613,Z553⟩,⟨Z1490,(R Z5000 u100 100),Z1490,Z1490⟩,⟨(R u109 Z2430 109),Z5576,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨Z776,Z4532,(R Z7771 u98 98),Z776⟩,⟨Z1735,(R (R Z5131 u84 84) u100 100),Z1735,Z1735⟩,⟨Z2599,(R Z5703 u100 100),Z2599,Z2599⟩,⟨Z3528,(R (R Z7129 u28 28) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,Z7316,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z4802 u76 76) u91 91),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z5283 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),(R (R Z5863 u56 56) u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4002 u76 76) u100 100),Z7497,(R u1 Z389 1)⟩,⟨Z1193,(R Z4904 u84 84),Z1193,Z1193⟩,⟨Z2248,(R Z5488 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u109 Z641 109),Z4236,Z7669,(R u109 Z641 109)⟩,⟨Z1579,Z5043,Z1579,Z1579⟩,⟨(R Z2475 u64 64),(R Z5608 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨Z808,(R Z4596 u107 107),(R Z7808 u98 98),Z808⟩,⟨Z1819,(R Z5156 u84 84),Z1819,Z1819⟩,⟨Z2643,Z5742,Z2643,Z2643⟩,⟨Z3574,Z7156,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7211,(R u65 Z21 65)⟩,⟨(R u26 Z873 26),(R (R Z4711 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1895 u45 45),(R Z5209 u91 91),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2666,Z5779,Z2666,Z2666⟩⟩,⟨⟨Z297,Z3833,Z7398,Z297⟩,⟨Z1095,(R Z4834 u76 76),Z1095,Z1095⟩,⟨(R Z2080 u120 120),(R Z5420 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2865,Z6227,Z2865,Z2865⟩⟩,⟨⟨(R u26 Z460 26),(R Z4052 u84 84),(R Z7544 u98 98),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4936,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5515,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6920,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,Z4379,(R (R Z7733 u28 28) u98 98),Z705⟩,⟨Z1638,(R Z5071 u84 84),Z1638,Z1638⟩,⟨(R u57 Z2522 57),(R (R Z5647 u56 56) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3443,Z7067,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3670,(R Z7250 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z919,(R Z4745 u76 76),Z919,Z919⟩,⟨Z1935,Z5241,Z1935,Z1935⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z3873,Z7437,(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),(R (R Z4859 u76 76) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z5441 u91 91),Z2151,Z2151⟩,⟨(R u57 Z2944 57),(R Z6551 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4111 u56 56) u120 120),(R (R Z7589 u28 28) u98 98),(R Z514 u3 3)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z4981,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2367 62),Z5547,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3257,Z6957,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),(R Z4491 u100 100),(R Z7752 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5106 u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2567,Z2567⟩,⟨Z3500,Z7096,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3718,Z7276,(R u4 Z160 4)⟩,⟨Z974,(R (R Z4772 u76 76) u100 100),Z974,Z974⟩,⟨(R u7 Z1984 7),Z5270,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z5849,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z3939 u107 107),Z7470,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1161 71),(R Z4885 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5466 u91 91),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6694,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7625,(R u4 Z564 4)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5016,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2443 109),(R (R Z5584 u56 56) u120 120),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3339,(R Z6996 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z782,Z4547,Z7777,Z782⟩,⟨Z1779,(R (R Z5136 u84 84) u100 100),Z1779,Z1779⟩,⟨(R Z2611 u98 98),Z5712,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3534,(R Z7134 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z247,Z3782,(R Z7333 u28 28),Z247⟩,⟨Z1054,(R (R Z4807 u76 76) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z5294,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2806 126),(R (R Z5870 u56 56) u120 120),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4011 u76 76),(R Z7512 u28 28),(R u65 Z415 65)⟩,⟨Z1210,(R Z4910 u84 84),Z1210,Z1210⟩,⟨Z2252,(R Z5493 u91 91),Z2252,Z2252⟩,⟨(R u121 Z3055 121),Z6898,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z653,Z4252,(R Z7690 u28 28),Z653⟩,⟨Z1588,(R (R Z5051 u56 56) u120 120),Z1588,Z1588⟩,⟨(R Z2480 u64 64),(R (R Z5614 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3385,Z7035,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7813 u98 98),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,(R (R Z5750 u56 56) u120 120),Z2647,Z2647⟩,⟨Z3591,Z7166,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7188,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4660,Z7824,(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5178 u84 84),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2655,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2655,Z2655⟩⟩,⟨⟨Z270,Z3799,Z7338,Z270⟩,⟨Z1070,(R (R Z4817 u76 76) u107 107),Z1070,Z1070⟩,⟨Z2032,Z5299,Z2032,Z2032⟩,⟨(R Z2821 u120 120),Z6030,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4024 u76 76),Z7521,(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z4917 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2257,(R Z5498 u91 91),Z2257,Z2257⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6904,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4332 u91 91),Z7698,(R Z675 u30 30)⟩,⟨(R Z1601 u91 91),(R Z5059 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5624 u107 107),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3413,Z7041,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7220,(R u65 Z26 65)⟩,⟨(R u26 Z884 26),(R (R Z4724 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1903,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1903,Z1903⟩,⟨Z2675,(R (R Z5787 u56 56) u120 120),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),Z3841,Z7408,(R u7 Z309 7)⟩,⟨Z1103,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2873 u120 120),Z6374,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R Z488 u76 76),Z4068,Z7558,(R Z488 u76 76)⟩,⟨Z1358,(R Z4956 u91 91),Z1358,Z1358⟩,⟨(R u109 Z2336 109),(R Z5526 u100 100),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3204 126),Z6926,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4411 u56 56) u120 120),(R Z7739 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5091 u84 84) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5656 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3452,Z7075,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7255 u28 28),(R u1 Z42 1)⟩,⟨(R Z940 u3 3),(R (R Z4751 u76 76) u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1953,(R (R Z5249 u100 100) u107 107),Z1953,Z1953⟩,⟨Z2726,Z5838,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R Z7449 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u58 58),(R (R Z5450 u91 91) u100 100),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2949 121),(R Z6563 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4138 u84 84),(R Z7594 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),Z4990,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2409,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2409,Z2409⟩,⟨(R Z3263 u125 125),Z6975,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z754,(R Z4506 u100 100),(R Z7761 u28 28),Z754⟩,⟨Z1715,(R Z5113 u84 84),Z1715,Z1715⟩,⟨(R Z2581 u58 58),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3512,Z7105,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3754,Z7287,(R u4 (R Z165 u3 3) 4)⟩,⟨Z983,(R Z4780 u76 76),Z983,Z983⟩,⟨(R u7 Z1993 7),Z5275,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),(R (R Z5854 u56 56) u120 120),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3983 u76 76),Z7481,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z4893 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2214,(R Z5472 u91 91),Z2214,Z2214⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4211,(R Z7645 u28 28),(R Z621 u45 45)⟩,⟨Z1559,(R Z5025 u107 107),Z1559,Z1559⟩,⟨Z2458,(R Z5592 u100 100),Z2458,Z2458⟩,⟨Z3355,(R Z7011 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z798,Z4575,(R Z7797 u98 98),Z798⟩,⟨(R Z1791 u3 3),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2623,Z5732,Z2623,Z2623⟩,⟨Z3563,(R Z7147 u98 98),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,Z7198,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4666,Z7828,(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R Z5182 u84 84),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R (R Z5771 u56 56) u120 120),Z2659,Z2659⟩⟩,⟨⟨Z290,Z3806,(R Z7358 u28 28),Z290⟩,⟨Z1075,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1075,Z1075⟩,⟨(R Z2053 u56 56),(R (R Z5304 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2842,(R Z6130 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z4035 u76 76),(R Z7526 u28 28),Z436⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4922 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2261,(R Z5504 u91 91),Z2261,Z2261⟩,⟨Z3117,(R Z6909 u98 98),Z3117,Z3117⟩⟩,⟨⟨Z680,(R Z4347 u91 91),(R Z7709 u98 98),Z680⟩,⟨(R Z1605 u91 91),(R Z5063 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5635 u56 56) u120 120),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7225,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4734 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u109 Z1914 109),(R Z5223 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2682,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3860,Z7416,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1109,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5433 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2877,Z6422,Z2877,Z2877⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4084,(R Z7568 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5531 u100 100),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R Z3232 u64 64),Z6934,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4471 u100 100),(R (R Z7744 u28 28) u98 98),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R (R Z5096 u84 84) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z5665 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3470,Z7081,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R Z7267 u98 98),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4758 u76 76) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5261,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2743,Z5842,Z2743,Z2743⟩⟩,⟨⟨Z334,Z3882,(R Z7461 u98 98),Z334⟩,⟨(R u7 Z1141 7),(R (R Z4870 u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u98 98),(R Z5457 u91 91),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2955 121),(R Z6614 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4154 u84 84) u107 107),(R Z7607 u98 98),(R u4 Z548 4)⟩,⟨Z1484,(R Z4995 u100 100),Z1484,Z1484⟩,⟨(R Z2425 u45 45),Z5571,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨Z771,(R Z4520 u107 107),(R Z7766 u28 28),Z771⟩,⟨Z1726,(R (R Z5127 u84 84) u100 100),Z1726,Z1726⟩,⟨(R Z2586 u58 58),(R Z5698 u100 100),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z7298,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z4799 u76 76) u91 91),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5280 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),Z5859,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3992 u76 76) u91 91),(R Z7491 u28 28),(R u71 Z370 71)⟩,⟨Z1182,(R Z4899 u76 76),Z1182,Z1182⟩,⟨Z2245,(R (R Z5477 u91 91) u107 107),Z2245,Z2245⟩,⟨(R u57 Z3030 57),(R Z6891 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z631,(R Z4219 u107 107),(R Z7660 u98 98),Z631⟩,⟨Z1566,Z5037,Z1566,Z1566⟩,⟨Z2467,(R Z5597 u100 100),Z2467,Z2467⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4580 u56 56) u120 120),(R Z7801 u98 98),(R Z805 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5151 u84 84),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2639,Z5739,Z2639,Z2639⟩,⟨Z3569,Z7153,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3619,Z7204,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z856 65),(R (R Z4698 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1883,Z1883⟩,⟨Z2663,(R (R Z5776 u56 56) u120 120),Z2663,Z2663⟩⟩,⟨⟨Z294,Z3824,Z7378,Z294⟩,⟨Z1082,(R (R Z4829 u76 76) u107 107),Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5310 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2862,(R Z6195 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z453,(R Z4042 u76 76),(R Z7539 u98 98),Z453⟩,⟨(R u121 Z1279 121),Z4931,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5509 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3123 u128 128),Z6916,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7723,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5068 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z5642,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3433,Z7055,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7244,(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4740 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z5234,Z1928,Z1928⟩,⟨Z2694,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z3864,Z7421,(R u71 Z321 71)⟩,⟨Z1118,(R Z4854 u76 76),Z1118,Z1118⟩,⟨Z2141,(R Z5438 u91 91),Z2141,Z2141⟩,⟨(R u57 Z2941 57),(R Z6502 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4100,Z7584,Z503⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4976 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),(R (R Z5539 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3254,Z6946,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4480 u100 100) u107 107),(R Z7749 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R Z5100 u84 84) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2561,(R Z5670 u100 100),Z2561,Z2561⟩,⟨Z3491,Z7088,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,Z7273,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5266,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2751,Z5846,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z338 7),(R Z3895 u76 76),(R Z7466 u98 98),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z4875 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5462 u91 91),Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z6639,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4172 u84 84),Z7614,(R u4 Z555 4)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5006,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),(R (R Z5578 u56 56) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩,⟨⟨Z777,Z4540,(R Z7772 u98 98),Z777⟩,⟨Z1765,(R (R Z5132 u84 84) u100 100),Z1765,Z1765⟩,⟨(R Z2607 u98 98),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3530,(R Z7130 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,Z7320,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R (R Z4803 u76 76) u91 91),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5284 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4003 u76 76) u100 100),Z7499,(R u1 Z392 1)⟩,⟨Z1203,(R (R Z4906 u84 84) u91 91),Z1203,Z1203⟩,⟨Z2249,(R Z5490 u91 91),Z2249,Z2249⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4240,Z7671,(R u109 Z644 109)⟩,⟨Z1581,(R (R Z5044 u56 56) u120 120),Z1581,Z1581⟩,⟨(R Z2477 u64 64),Z5610,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3380,Z7021,Z3380,Z3380⟩⟩,⟨⟨(R Z809 u76 76),(R Z4600 u107 107),(R Z7809 u98 98),(R Z809 u76 76)⟩,⟨Z1820,(R (R Z5158 u84 84) u107 107),Z1820,Z1820⟩,⟨Z2644,(R (R Z5744 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7213,(R u65 Z22 65)⟩,⟨(R u26 Z875 26),(R (R Z4712 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1897 u45 45),(R Z5211 u91 91),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2668,(R (R Z5780 u56 56) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z3835,(R Z7401 u28 28),(R u7 Z302 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5421 u91 91),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2866,Z6279,Z2866,Z2866⟩⟩,⟨⟨Z462,Z4055,Z7547,Z462⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4952 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5516,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3181 62),Z6921,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4380,(R Z7734 u28 28),(R u7 Z707 7)⟩,⟨Z1640,(R Z5072 u84 84),Z1640,Z1640⟩,⟨(R u57 Z2524 57),Z5648,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3445,Z7070,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3672,(R Z7251 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z921,(R Z4746 u76 76),Z921,Z921⟩,⟨Z1936,Z5243,Z1936,Z1936⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R (R Z5811 u56 56) u107 107) u120 120),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,(R Z7444 u28 28),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R Z4861 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2154,(R Z5442 u91 91),Z2154,Z2154⟩,⟨(R u57 Z2945 57),(R Z6554 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4112 u56 56) u120 120),(R Z7590 u28 28),(R Z515 u3 3)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z4985,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2368 62),(R (R Z5548 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6961 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4494 u100 100),(R Z7753 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5108 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2572,(R (R Z5678 u100 100) u107 107),Z2572,Z2572⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3722,Z7278,(R u4 Z161 4)⟩,⟨(R u4 Z976 4),(R Z4774 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1986 7),Z5271,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R (R Z5850 u56 56) u120 120),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),(R Z3974 u76 76),Z7471,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z5467 u91 91),Z2209,Z2209⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6695,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7632,(R Z569 u28 28)⟩,⟨(R Z1499 u125 125),Z5017,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2452 u107 107),(R (R Z5585 u56 56) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z783,(R Z4556 u107 107),Z7778,Z783⟩,⟨(R Z1787 u3 3),(R Z5138 u84 84),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2612 u98 98),Z5713,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3545,(R Z7135 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z261,Z3783,Z7334,Z261⟩,⟨Z1056,(R (R Z4808 u76 76) u91 91),Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R (R Z5295 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2807 126),Z5871,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4012 u76 76),(R Z7514 u98 98),(R u65 Z418 65)⟩,⟨Z1222,(R Z4911 u84 84),Z1222,Z1222⟩,⟨Z2253,(R Z5494 u91 91),Z2253,Z2253⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨Z654,(R Z4315 u91 91),(R Z7692 u28 28),Z654⟩,⟨Z1589,Z5052,Z1589,Z1589⟩,⟨Z2485,Z5615,Z2485,Z2485⟩,⟨Z3386,Z7037,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4612 u56 56) u107 107) u120 120),Z7818,(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),(R Z5172 u84 84),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,(R (R Z5751 u56 56) u120 120),Z2648,Z2648⟩,⟨Z3593,Z7168,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7192 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4662 u56 56) u120 120),Z7825,(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R Z5179 u84 84),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2656,(R Z5759 u107 107),Z2656,Z2656⟩⟩,⟨⟨Z287,Z3801,Z7339,Z287⟩,⟨Z1072,(R Z4819 u76 76),Z1072,Z1072⟩,⟨Z2041,(R (R Z5300 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2825,Z6074,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4026 u76 76),(R Z7522 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2258,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2258,Z2258⟩,⟨Z3105,Z6905,Z3105,Z3105⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4336 u91 91) u107 107),(R Z7705 u98 98),(R Z677 u30 30)⟩,⟨(R Z1602 u91 91),(R Z5060 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2502 u110 110),Z5632,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3415,(R Z7043 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7222,(R u65 Z27 65)⟩,⟨Z887,(R (R Z4727 u56 56) u120 120),Z887,Z887⟩,⟨(R u109 Z1905 109),(R Z5220 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2676,Z5788,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z314 7),Z3854,Z7409,(R u7 Z314 7)⟩,⟨Z1105,(R (R Z4842 u76 76) u100 100),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R Z5429 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2874 u120 120),Z6387,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4076 u100 100),Z7559,(R (R Z489 u76 76) u90 90)⟩,⟨Z1361,(R Z4959 u91 91),Z1361,Z1361⟩,⟨(R u109 Z2339 109),(R Z5527 u100 100),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6927,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4412 u56 56) u120 120),(R Z7740 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5092 u84 84) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3454,Z7077,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7261,(R u1 Z43 1)⟩,⟨(R Z942 u3 3),(R (R Z4754 u76 76) u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1954,(R Z5251 u100 100),Z1954,Z1954⟩,⟨Z2735,Z5839,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z3879,(R Z7451 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z4866 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u58 58),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2951 121),Z6587,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4142 u84 84) u100 100),(R Z7595 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z4991 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z5566,Z2411,Z2411⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z758,Z4515,(R Z7763 u28 28),Z758⟩,⟨Z1720,(R Z5117 u84 84),Z1720,Z1720⟩,⟨(R Z2582 u58 58),(R Z5691 u100 100),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3517,(R Z7108 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3756,Z7290,(R u4 (R Z166 u3 3) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u7 Z1995 7),Z5276,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),Z5856,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3984 u76 76),Z7484,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R (R Z5474 u91 91) u107 107),Z2242,Z2242⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4214,(R Z7646 u28 28),(R Z625 u45 45)⟩,⟨Z1560,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1560,Z1560⟩,⟨Z2459,(R Z5594 u100 100),Z2459,Z2459⟩,⟨Z3357,(R Z7012 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z799,Z4576,(R Z7798 u98 98),Z799⟩,⟨Z1803,(R Z5146 u84 84),Z1803,Z1803⟩,⟨Z2632,Z5734,Z2632,Z2632⟩,⟨Z3564,(R Z7148 u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7200,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4683 u56 56) u120 120),Z7834,(R u65 Z851 65)⟩,⟨Z1839,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1839,Z1839⟩,⟨Z2660,Z5772,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3809,(R Z7360 u28 28),Z291⟩,⟨Z1076,(R Z4825 u76 76),Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R (R Z5307 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2848 u56 56),Z6142,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,(R Z4036 u76 76),(R Z7527 u28 28),Z440⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4923,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2262,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2262,Z2262⟩,⟨(R Z3118 u128 128),Z6910,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z683,(R Z4348 u91 91),Z7713,Z683⟩,⟨Z1606,(R (R Z5064 u84 84) u107 107),Z1606,Z1606⟩,⟨Z2507,Z5636,Z2507,Z2507⟩,⟨Z3427,Z7048,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,Z7227,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4736 u76 76) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1920,Z5229,Z1920,Z1920⟩,⟨Z2686,(R Z5800 u107 107),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7418,(R u71 Z318 71)⟩,⟨Z1112,(R (R Z4847 u76 76) u100 100),Z1112,Z1112⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5434 u91 91) u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2938 57),Z6435,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z493,(R Z4088 u107 107),(R Z7578 u28 28),Z493⟩,⟨(R Z1365 u28 28),(R Z4965 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5532,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z6937,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4475 u100 100),(R (R Z7745 u28 28) u98 98),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5097 u84 84) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z5667 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3471,Z7084,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7268 u98 98),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5262,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2744,Z5843,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3883,(R Z7463 u98 98),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4872 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z5458 u91 91),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6622 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,(R (R Z4155 u84 84) u107 107),(R Z7608 u98 98),Z550⟩,⟨Z1485,(R Z4998 u100 100),Z1485,Z1485⟩,⟨(R Z2427 u45 45),Z5573,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3322,(R Z6984 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z772,Z4527,(R Z7768 u28 28),Z772⟩,⟨Z1729,(R (R Z5128 u84 84) u100 100),Z1729,Z1729⟩,⟨Z2590,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2590,Z2590⟩,⟨Z3525,Z7126,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z7300,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z4800 u76 76) u91 91),Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z5281 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2780 62),(R (R Z5860 u56 56) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z3996 u76 76),Z7494,(R Z386 u68 68)⟩,⟨Z1183,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1183,Z1183⟩,⟨Z2246,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z2246,Z2246⟩,⟨(R u57 Z3031 57),Z6892,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4220 u107 107),(R Z7663 u98 98),(R u109 Z632 109)⟩,⟨Z1574,Z5038,Z1574,Z1574⟩,⟨Z2469,(R (R Z5605 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩,⟨⟨(R Z806 u76 76),Z4588,(R Z7802 u98 98),(R Z806 u76 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5153 u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2640,(R (R Z5740 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3570,Z7154,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7205 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R (R Z4699 u56 56) u120 120),Z859,Z859⟩,⟨(R Z1893 u45 45),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2664,Z5777,Z2664,Z2664⟩⟩,⟨⟨Z295,Z3825,Z7383,Z295⟩,⟨Z1083,(R Z4832 u76 76),Z1083,Z1083⟩,⟨(R Z2078 u100 100),(R (R Z5311 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2863,(R Z6202 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u26 Z456 26),(R Z4046 u76 76),(R Z7541 u98 98),(R u26 Z456 26)⟩,⟨(R u121 Z1280 121),Z4933,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5510,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6918,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7725,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5069 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z5644 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3437,Z7056,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R Z7248 u28 28),Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4741 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1929,Z5236,Z1929,Z1929⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5806 u107 107),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3866,Z7427,(R u71 Z322 71)⟩,⟨Z1121,(R Z4855 u76 76),Z1121,Z1121⟩,⟨Z2147,(R Z5439 u91 91),Z2147,Z2147⟩,⟨(R u57 Z2942 57),(R (R Z6538 u28 28) u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z506,Z4107,Z7586,Z506⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z4978,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),Z5541,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3255,Z6953,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z740 71),(R Z4486 u100 100),(R Z7750 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5102 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,(R (R Z5673 u100 100) u107 107),Z2563,Z2563⟩,⟨Z3495,Z7091,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,Z7274,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z4769 u76 76) u91 91),Z971,Z971⟩,⟨Z1977,Z5267,Z1977,Z1977⟩,⟨Z2755,(R (R Z5847 u56 56) u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z3903 u84 84),Z7468,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1149 7),(R Z4883 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z5463 u91 91),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z6659,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4176 u84 84),Z7616,(R u4 Z557 4)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5007,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2435,Z5580,Z2435,Z2435⟩,⟨Z3333,(R (R Z6993 u28 28) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z779,(R (R Z4543 u56 56) u120 120),(R Z7773 u98 98),Z779⟩,⟨Z1770,(R (R Z5134 u84 84) u100 100),Z1770,Z1770⟩,⟨Z2608,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2608,Z2608⟩,⟨Z3531,(R Z7132 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R (R Z4804 u76 76) u91 91) u107 107),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R (R Z5867 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4007 u76 76),Z7500,(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z4907 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2250,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2250,Z2250⟩,⟨(R u121 Z3045 121),Z6896,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z646,(R (R Z4243 u56 56) u120 120),(R Z7688 u28 28),Z646⟩,⟨Z1582,Z5046,Z1582,Z1582⟩,⟨(R Z2478 u64 64),Z5611,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R Z810 u76 76),(R Z4608 u107 107),(R Z7810 u98 98),(R Z810 u76 76)⟩,⟨(R u4 Z1822 4),(R (R Z5159 u84 84) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z5747 u56 56) u120 120),Z2645,Z2645⟩,⟨Z3579,Z7163,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7216,(R u65 Z23 65)⟩,⟨Z877,Z4714,Z877,Z877⟩,⟨(R u109 Z1899 109),(R Z5212 u91 91),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2669,(R (R Z5783 u56 56) u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z3837,Z7404,(R u7 Z304 7)⟩,⟨(R Z1098 u30 30),(R Z4837 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5424 u91 91),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2868,(R Z6311 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z473,Z4056,Z7548,Z473⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4953 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5518 u56 56) u120 120),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u62 Z3182 62),Z6923,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4383,(R Z7735 u28 28),(R u7 Z710 7)⟩,⟨Z1649,(R (R Z5088 u84 84) u91 91),Z1649,Z1649⟩,⟨(R u121 Z2535 121),(R (R Z5650 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3446,(R Z7072 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R Z7252 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R Z4747 u76 76),Z926,Z926⟩,⟨Z1937,(R (R Z5244 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5812 u107 107),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R (R Z7445 u28 28) u98 98),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z4862 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u58 58),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z2946 57),(R Z6555 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4130 u84 84) u91 91),(R Z7591 u28 28),(R Z518 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4986,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z5549,Z2401,Z2401⟩,⟨(R (R Z3259 u125 125) u128 128),Z6968,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7755 u28 28),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),(R Z5109 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2573,(R Z5687 u100 100),Z2573,Z2573⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3725,Z7283,(R u4 (R Z162 u3 3) 4)⟩,⟨Z977,(R (R Z4775 u76 76) u107 107),Z977,Z977⟩,⟨(R u7 Z1987 7),Z5272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,(R (R Z5851 u56 56) u120 120),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),(R Z3976 u76 76),Z7472,(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z5469 u91 91),Z2210,Z2210⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,(R Z4188 u84 84),Z7636,Z599⟩,⟨Z1553,(R (R Z5018 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2454,(R Z5587 u100 100),Z2454,Z2454⟩,⟨Z3351,(R Z6999 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z787,Z4564,Z7780,Z787⟩,⟨(R Z1788 u3 3),(R Z5141 u84 84),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2613,(R (R Z5714 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3546,(R Z7136 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z267,Z3784,(R Z7335 u98 98),Z267⟩,⟨Z1058,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z5296,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2815 126),(R (R Z5872 u56 56) u120 120),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4014 u76 76) u107 107),Z7515,(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z4912 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5495 u91 91),Z2254,Z2254⟩,⟨(R (R Z3092 u58 58) u64 64),Z6900,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4316 u91 91),(R Z7693 u28 28),Z657⟩,⟨Z1594,(R (R Z5054 u56 56) u120 120),Z1594,Z1594⟩,⟨Z2487,(R Z5618 u107 107),Z2487,Z2487⟩,⟨Z3388,Z7038,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4614 u107 107),Z7819,(R u1 Z823 1)⟩,⟨(R u4 Z1828 4),(R Z5174 u84 84),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z5754 u107 107),Z2649,Z2649⟩,⟨Z3594,Z7170,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38614 ok38614)
