import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s29408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85765531074571) (lf 90117) (lf 90117)) (node (lf 6778363941) (lf 1035913683047907356) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 126456320278586) (lf 14966972615) (lf 14966972615)) (node (lf 13651140118577370775602) (lf 891806193835098154) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 95118293049477) (lf 589831) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 125351037075496) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 15704342600) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304358887615) (lf 855785093665898508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5704458261) (lf 5771690008) (lf 5704458261) (lf 5704458261)) (node (lf 16644571321) (lf 8412670155297269645356) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 139653010145376) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 972878685588357156) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 139646433148952) (lf 2214846487) (lf 2214846487)) (node (lf 1630403) (lf 1117009263874179126) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 765688911594078220) (lf 66527500738601) (lf 66527500738601)) (lf 3506533))) (node (node (node (lf 1204363) (lf 9060401192) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 136349911810076) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 1035933474257207360) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 130854232850542) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 14227767307) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1053965465221333032) (lf 4228243495) (lf 4228243495)) (node (lf 14094516378) (lf 15301640268) (lf 14094516378) (lf 14094516378)) (node (lf 17248821441) (lf 7674539170375017906196) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 102258474139672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 9150611975841031946284) (lf 104466155389082) (lf 104466155389082)) (node (lf 1603340847750594596) (lf 81372988268564) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424567) (lf 7674755355251759988778) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 85765531172892) (lf 14966579351) (lf 14966579351)) (node (lf 15302557828) (lf 15301640246) (lf 15302557828) (lf 15302557828)) (node (lf 131407546245291) (lf 909808497716707348) (lf 131407546245291) (lf 131407546245291)) (lf 3408249))) (node (node (node (lf 1155205) (lf 11543085067) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 105557411676200) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 9371972915721065496640) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161192) (lf 1044953869933412440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 94563771793452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101321375) (lf 8486511196778003169364) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687))) (node (node (lf 10404098780955983101962) (lf 954868679756480536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117023) (lf 12482723894) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808365607) (lf 1044917585177280534) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506497) (lf 972891881070067792) (lf 3506497) (lf 3506497))) (node (node (lf 106113677893777) (lf 837755296490635292) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745223) (lf 8412580091001303466042) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 1044917586049695766) (lf 7315693613) (lf 7315693613)) (lf 3383707))) (node (node (node (lf 9664798852) (lf 102263641669690) (lf 9664798852) (lf 9664798852)) (node (lf 8633913991695749628042) (lf 1053944574500093992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882133) (lf 14227767368) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 828750301761896460) (lf 1007675) (lf 1007675))) (node (node (lf 5570224147) (lf 774704900767711256) (lf 5570224147) (lf 5570224147)) (node (lf 102266595197074) (lf 105564659515436) (lf 102266595197074) (lf 102266595197074)) (node (lf 123710025179297) (lf 1053967664244621398) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 8191120065332397817882) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069845) (lf 125351037075480) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744825) (lf 128649974579254) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726941383) (lf 118759604838488) (lf 135805726941383) (lf 135805726941383)) (lf 3424597)) (node (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 12482871354) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 765702105733611556) (lf 140203773452463) (lf 140203773452463)) (lf 102263909990424)))) (node (node (node (node (lf 548883) (lf 85767007469579) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 8412670146501176623132) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750412365) (lf 136351925076026) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 891809492369981488) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523466) (lf 139647037456456) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 792728653582860428) (lf 139646433067048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15034163412) (lf 1008922871206674508) (lf 15034163412) (lf 15034163412)) (node (lf 140204310257855) (lf 7453340366678639755276) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525670533) (lf 136347495235608) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1008900880974135340) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 9371999957110039068772) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 15033171992) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 126450683002934) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 909804099670196236) (lf 136355080093924) (lf 136355080093924)) (lf 3441003))) (node (node (node (lf 1597587) (lf 1105960) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 864785690750451752) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916739) (lf 116561118134336) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1044939576282251326) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 15301640232) (lf 11879702695) (lf 11879702695)) (node (lf 6241820749) (lf 1117021358502264908) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 6272631656766815633428) (lf 3293443) (lf 3293443))) (node (node (lf 10604437638) (lf 123151745204248) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956091) (lf 9150638997438796218412) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676963) (lf 134704134160464) (lf 15906676963) (lf 15906676963)) (node (lf 3440955) (lf 1044936280431722544) (lf 3440955) (lf 3440955))) (node (node (lf 35736342732825) (lf 85767007567900) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 1117019159478976566) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 1044916486538067988) (lf 131407411962027) (lf 131407411962027)) (lf 3506553))) (node (node (node (lf 1105927) (lf 9060286518) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 5771804712) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232775721031) (lf 9150639008433912496192) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456473) (lf 5534689831825006821388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940557) (lf 15301640199) (lf 14026940557) (lf 14026940557)) (node (lf 105564995961004) (lf 1116987273641377836) (lf 105564995961004) (lf 105564995961004)) (node (lf 1144037465621381278) (lf 8634103163766457532500) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227927) (lf 7969849206241004863510) (lf 3227927) (lf 3227927))) (node (node (lf 10671595675) (lf 12885426200) (lf 10671595675) (lf 10671595675)) (node (lf 1144019871287689390) (lf 954868679756480566) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 108203214782563847118798918) (lf 972865488697360416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 1071975470918910040) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 85767678771228) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 954865381221662778) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 972862191034892314) (lf 15906676909) (lf 15906676909)) (lf 3539327))) (node (node (node (lf 352267) (lf 102263910219834) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1116998268757737512) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 136347495612488) (lf 53332287348761) (lf 53332287348761)) (node (lf 208915397443676) (lf 7453223273088327909388) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14161191059) (lf 85767007469592) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 1008900880974020652) (lf 169328146415636) (lf 169328146415636)) (node (lf 141302345441489) (lf 1117019159478976598) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 7453250305681208459296) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 1008922871206674456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288670369) (lf 5771984950) (lf 106115288670369) (lf 106115288670369)) (node (lf 8781695141208057757862) (lf 972881981371777086) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135)) (node (node (lf 11476983971) (lf 9371810766343270563868) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 8634031091878768312378) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696787118) (lf 936838891574001700) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 116557561364504)))) (node (node (node (node (lf 1138821) (lf 1008892084880637963) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 10469687324) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395921) (lf 1008911876090298432) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859795) (lf 1071953477465129008) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 123151745384459) (lf 385035) (lf 385035)) (node (lf 1062946280693858444) (lf 1053958868151468072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136354476007636) (lf 1117009263874179148) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153061708849987774) (lf 8191264172823892541452) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 116558702747780) (lf 94563100622872) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 1116987273641639980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772442819) (lf 136354877866086) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413))) (node (node (lf 10805829787) (lf 1144039658134208536) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1026943867054456886) (lf 15235375299) (lf 15235375299)) (node (lf 16644907238) (lf 693635715602530324) (lf 16644907238) (lf 16644907238)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 139647037456424) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1008900880973791272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 1116998268757917760) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 999907978054975558) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 139647037456470) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 15704342568) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701911) (lf 1008922871206690900) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233365) (lf 139646432886808) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216705591) (lf 9372062976718496792620) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132901) (lf 792710508485935116) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162431) (lf 972881985465417790) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293657) (lf 1026906483658653724) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 1144042956669141046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 747680010642702358) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375485))) (node (node (node (lf 1122439) (lf 9060401206) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 128649974431784) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 116553870311496) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 6125012663782550487052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879587985) (lf 15435874315) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 837764093791649836) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332689952801) (lf 136353669906516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490073) (lf 8560262110191096102934) (lf 3490073) (lf 3490073))) (node (node (lf 10671579283) (lf 5771952152) (lf 10671579283) (lf 10671579283)) (node (lf 1144019321196232862) (lf 12885426230) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608643239) (lf 909817292937314340) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 8560262138778398425162) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453079184) (lf 1116978477548355612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772278987) (lf 12482838586) (lf 15772278987) (lf 15772278987)) (node (lf 69826438291535) (lf 101165808287776) (lf 69826438291535) (lf 69826438291535)) (lf 105562176487435))) (node (node (node (lf 1400971) (lf 105562176667712) (lf 1400971) (lf 1400971)) (node (lf 11068532857727317475340) (lf 5771952168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 15033172040) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 828755799320117260) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 1035913683047514136) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1008900880974053420) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564909264) (lf 1144050653250650198) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 14227767320) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194036617376) (lf 128649974612022) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908841) (lf 972891876976427088) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 15235113123) (lf 1008892084880998428) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 1026922976333447226) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 101166210940966) (lf 974931) (lf 974931)) (lf 123151744958475)))) (node (node (node (node (lf 1138823) (lf 1144000075715018763) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 8634103132980131954716) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027440272) (lf 1116998268757803072) (lf 14027440272) (lf 14027440272)) (node (lf 2040053) (lf 114361558433872) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 139646433067019) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 125351037157416) (lf 7449485359) (lf 7449485359)) (node (lf 14161633435) (lf 1026943867054456908) (lf 14161633435) (lf 14161633435)) (node (lf 17249067233) (lf 5682272796012252938260) (lf 17249067233) (lf 17249067233))) (node (node (lf 47832447049751) (lf 1026915279751708696) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 123156845821996) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139264549) (lf 9372063010803357253738) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506485) (lf 828759099868315690) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 1144042956669141016) (lf 10671579287) (lf 10671579287)) (node (lf 14228668548) (lf 1117015860944044086) (lf 14228668548) (lf 14228668548)) (node (lf 109412288176133265261609034) (lf 792714907404861460) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 94563100622859) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 11543085096) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522515988) (lf 123158187999296) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783975) (lf 972891877848842320) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1026943867054456843) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 837764092583657516) (lf 16040583343) (lf 16040583343)) (node (lf 12913153249393488019486) (lf 14227783764) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244301) (lf 828752501456273430) (lf 3244301) (lf 3244301))) (node (node (lf 1261056276323049494) (lf 1053944574500093976) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115691405487) (lf 1008908577555300406) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 738672810515529750) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 999907981276201030) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919787536) (lf 774704902646890524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457193447558) (lf 864793387868880954) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742821) (lf 891795198718820374) (lf 7315742821) (lf 7315742821)) (lf 3473789))) (node (node (node (lf 79174032212100) (lf 125351036895243) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 864793387331960872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215052822) (lf 116554004594760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9187586568371679461560) (lf 7305604284502109274124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 864785691287486508) (lf 3959873587) (lf 3959873587)) (node (lf 12986944728738600517664) (lf 1035951066443415638) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 6494019610548032061466) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 589848) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 5771952182) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288167) (lf 1044926381270302758) (lf 135805324288167) (lf 135805324288167)) (lf 3457357)) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285802504266) (lf 102260353368122) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407411994799) (lf 972865489569775648) (lf 131407411994799) (lf 131407411994799)) (lf 9060024344))) (node (node (node (lf 80999653353768227677749252) (lf 9060401224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 136347495497768) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972287513) (lf 1117018059967332424) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902398014) (lf 8191120057635816423436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677893651) (lf 94560953106456) (lf 1677893651) (lf 1677893651)) (node (lf 11437512780695877238806) (lf 1116987273641558060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1153045214162190496) (lf 9150621011627589025888) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 87971467575436) (lf 125351037157400) (lf 87971467575436) (lf 87971467575436)) (node (lf 1153027619828400288) (lf 116554004594742) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755017) (lf 693631317556019212) (lf 66527500755017) (lf 66527500755017)) (lf 3375461)) (node (node (lf 6778298403) (lf 1116978477548503068) (lf 6778298403) (lf 6778298403)) (node (lf 16040730831) (lf 8634103149472806371386) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 1044926382142717990) (lf 1007667) (lf 1007667)) (lf 1105944))))) (node (node (node (node (node (lf 155659) (lf 85771235541020) (lf 155659) (lf 155659)) (node (lf 6778298373) (lf 10469605404) (lf 6778298373) (lf 6778298373)) (node (lf 16040714439) (lf 9371981919621785370682) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 972870987127914538) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 1105992) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 128649974612008) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426767385) (lf 1117021358502264904) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304358756543) (lf 936849886958714892) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5704491029) (lf 123151745089560) (lf 5704491029) (lf 5704491029)) (node (lf 2031801) (lf 8634031084182186917932) (lf 2031801) (lf 2031801)) (node (lf 7181459523) (lf 126459138850916) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 1044936279626416164) (lf 3440941) (lf 3440941))) (node (node (lf 4228128799) (lf 1026943867054456856) (lf 4228128799) (lf 4228128799)) (node (lf 1663171) (lf 1144030862041055286) (lf 1663171) (lf 1663171)) (node (lf 57731139051561) (lf 792710509358350348) (lf 57731139051561) (lf 57731139051561)) (lf 3539301))) (node (node (node (lf 1335435) (lf 5771689995) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 139648446742556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 12885524544) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 891817188951375934) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 123154362794070) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 15033172008) (lf 7449468967) (lf 7449468967)) (node (lf 6510321749) (lf 1117018059967332428) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758855778496) (lf 6051252713483388846100) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 86871553228934) (lf 105557411676184) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816283967642) (lf 9371972904725949218860) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603340847951945764) (lf 16443179144) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3522871) (lf 855785096081817648) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 837755296490520604) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 1117018059967332406) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307900334283) (lf 936830095480979476) (lf 130307900334283) (lf 130307900334283)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 102258474139659) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 4832280616) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916693) (lf 126456722931776) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161176) (lf 1071975467697684568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 1117015861950873696) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 1008900880973873196) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862863) (lf 8634085149367948017748) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 10404224882845061103626) (lf 105558888153112) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866543) (lf 1116994970222805046) (lf 140200551866543) (lf 140200551866543)) (node (lf 56631493189671) (lf 972862190162477082) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 1044949475108126800) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 864776894657511452) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333810761) (lf 8486367067296275890234) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 720660611901685786) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 1138699) (lf 102259682131979) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 12482723880) (lf 1417261) (lf 1417261)) (node (lf 48934106603545) (lf 123151745466440) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007725) (lf 7453205258689818394636) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 85765531074584) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 9371810775139363586092) (lf 169328146415636) (lf 169328146415636)) (node (lf 141302345490641) (lf 15301640278) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 7674701303260138422298) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 128649974611992) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 589878) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 122058139721822) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1144016568389828666) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712696983758) (lf 792723703497883684) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 9060286488)))) (node (node (node (node (lf 548899) (lf 954848888546885643) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 8486457122796149047324) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 139650460008506) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023651) (lf 936845488643768368) (lf 2023651) (lf 2023651))) (node (node (lf 774704907278172292) (lf 116553870311435) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062946280693907620) (lf 116554004594728) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354476007636) (lf 1026937269984591948) (lf 136354476007636) (lf 136354476007636)) (node (lf 140203773386943) (lf 7453376395475658784780) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771907383428) (lf 139646432772120) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 1026915279752052780) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 136354743648356) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1117015860944044056) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 128649974693942) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 972854494453497868) (lf 136355080093924) (lf 136355080093924)) (lf 3457387))) (node (node (node (lf 1597603) (lf 327691) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 94563100622888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 9371900858127027437632) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 909835985507401798) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 1106006) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1117018059967332392) (lf 12819243183) (lf 12819243183)) (node (lf 6241820701) (lf 16643981388) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 125351036895256) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211743) (lf 9371999926323713490988) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497681061) (lf 134704671031384) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473723) (lf 7305766433879904206896) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777241) (lf 954848888546983964) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 1144040757645852726) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 1071938084302340116) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 188423) (lf 5100716043) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 123151745204264) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232775720983) (lf 136352327729216) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 828743704692031500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 15301640203) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 1144008871808253996) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843297) (lf 125358553464916) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7969885235038023893014) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 1144019866924613656) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287689374) (lf 1008911876090232886) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 108203214782563847118798886) (lf 747687706351681572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 1044957171689521246) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821505680) (lf 1008892084880850972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175202411205714526218) (lf 102260353335354) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307833233580) (lf 738678308946083872) (lf 130307833233580) (lf 130307833233580)) (lf 9059893259))) (node (node (node (lf 614411) (lf 1026922976333217803) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1144019866924613672) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 1026943867054456904) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105581) (lf 7969732107153134878732) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 954848888546885656) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 11543314476) (lf 20669825044) (lf 20669825044)) (node (lf 123709622460577) (lf 15704342614) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 972878685319921696) (lf 3309861) (lf 3309861))) (node (node (lf 10478164982626875768844) (lf 1026937269984591896) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197695665) (lf 123151745384502) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 1044939575409836094) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162463)) (node (node (lf 12013854883) (lf 85767007830044) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 116560715481146) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 972867688593031204) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9060401176)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 1026926274868215872) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 104465953783870) (lf 1859763) (lf 1859763))) (node (node (lf 647179) (lf 125351037075467) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 14227767336) (lf 3288719403) (lf 3288719403)) (node (lf 14967005387) (lf 1144030862041055308) (lf 14967005387) (lf 14967005387)) (node (lf 1153061708313116862) (lf 8560199054298754662412) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 30238650343447) (lf 954857684640038936) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104749883086422042) (lf 1144008871808516140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772442787) (lf 139653412798566) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 7969885243834116915238) (lf 3391797) (lf 3391797))) (node (node (lf 10805829783) (lf 1053968763756265496) (lf 10805829783) (lf 10805829783)) (node (lf 15369674947) (lf 1035951066443415606) (lf 15369674947) (lf 15369674947)) (node (lf 16644907236) (lf 720657313366802452) (lf 16644907236) (lf 16644907236)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 94561624227851) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133264076821) (lf 8412724209487914467392) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 1044943974328762438) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 139646433148939) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 16643981352) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701903) (lf 1026937269984608340) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 7453250299084138692628) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685140) (lf 864793387331960856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96111964126363120197550110) (lf 102259413696566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638241445) (lf 936825696562053132) (lf 15638241445) (lf 15638241445)) (node (lf 3277119) (lf 1044939579503476798) (lf 3277119) (lf 3277119))) (node (node (lf 87045020344130017658339344) (lf 10469310492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 16643981366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 792716006916489238) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391869))) (node (node (node (lf 1237127) (lf 9328836662) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 442408) (lf 129204361715875) (lf 129204361715875)) (node (lf 65426780905495) (lf 5771984968) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 6272586616372495335436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14027071633) (lf 15704342539) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8633913990591875072044) (lf 1466419) (lf 1466419)) (node (lf 53332555735073) (lf 139652204838996) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522841) (lf 6272613645666841002010) (lf 3522841) (lf 3522841))) (node (node (lf 12550660251) (lf 123151745351704) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 1116998268757737526) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 936838890701586468) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 8560262142076933308496) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453062800) (lf 1144000075715231772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246211) (lf 1116994970222919738) (lf 15772246211) (lf 15772246211)) (node (lf 13503516619794991923246) (lf 891800696276959264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060401163))) (node (node (node (lf 1663115) (lf 1008911878707740736) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786243596) (lf 123151745351720) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769429) (lf 1117015860944044104) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 7305676342096147333132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 1053928081825431576) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 1026915279751970860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1013431976446263456) (lf 8486529217773582450784) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 828755800930730020) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 1117009263874179096) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119024) (lf 622646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755045) (lf 1044949471014486096) (lf 66527500755045) (lf 66527500755045)) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 1026906483658915868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 12482953274) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 891803994811842598) (lf 974899) (lf 974899)) (lf 123154631229464)))) (node (node (node (node (lf 1204359) (lf 9060139048) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 125354795368476) (lf 30239724216359) (lf 30239724216359)) (node (lf 123159329751184) (lf 1144019866924679232) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007269) (lf 118759604944984) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 116557561380948) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 704552) (lf 3154468903) (lf 3154468903)) (node (lf 14899888330) (lf 1053965465221333068) (lf 14899888330) (lf 14899888330)) (node (lf 17249067201) (lf 5903633724897170210836) (lf 17249067201) (lf 17249067201))) (node (node (lf 84022336846697872777953286) (lf 1053936877918584856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 9371954890327439704108) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603340847951945826) (lf 139654620758136) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3522869) (lf 7969786166841337839658) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 16643981336) (lf 12819095707) (lf 12819095707)) (node (lf 15302410372) (lf 1144037459110920246) (lf 15302410372) (lf 15302410372)) (node (lf 109412288176133265261609002) (lf 101165002981396) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506547))) (node (node (node (lf 1122437) (lf 954857684640038923) (lf 1122437) (lf 1122437)) (node (lf 10920940892388331929636) (lf 1116987273641295912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531274456545771540) (lf 9150593972437638709312) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 139654621749478) (lf 999913475613114448) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 864785690750533676) (lf 1450033) (lf 1450033)) (node (lf 12913288357932668928030) (lf 1117009263874195540) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162383) (lf 8560036930209727168534) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323049492) (lf 12482723864) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691405471) (lf 1026922976333217846) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 747680009770287126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 1044943977549987910) (lf 3408193) (lf 3408193))) (node (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 864793388137316410) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 936831194992607254) (lf 7315742797) (lf 7315742797)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 126452897726518) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 102259682132008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777753) (lf 1008922871206674504) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 7453178237092054122508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570207763) (lf 17046683659) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 864785691555921964) (lf 3691405331) (lf 3691405331)) (node (lf 12986944727638820388896) (lf 1053965465221333078) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391773) (lf 7010528444612839030810) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 136347495497752) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 123151745351734) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608413863) (lf 108864000188486) (lf 128108608413863) (lf 128108608413863)) (lf 3490125)) (node (node (lf 2886000675) (lf 9371783744745506291740) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 1008908577555447866) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485263) (lf 999887087334047776) (lf 140203773485263) (lf 140203773485263)) (lf 9060139032))) (node (node (node (lf 81000833945388945089052676) (lf 123154362794056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 139646433034280) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865689) (lf 1144039658134208584) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358953199) (lf 828759097855049740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946361877) (lf 4832165912) (lf 1946361877) (lf 1946361877)) (node (lf 11437512784544503480342) (lf 1144008871808434220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1859683) (lf 128657893703776) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7969786163542802956324) (lf 3260715) (lf 3260715))) (node (node (lf 86321998758028) (lf 128649974693912) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1026937269984591926) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 720652915320291340) (lf 66527500754985) (lf 66527500754985)) (lf 3391845)) (node (node (lf 3020234789) (lf 954848888547278876) (lf 3020234789) (lf 3020234789)) (node (lf 13893198023) (lf 125356808634426) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 1071947979906990118) (lf 811091) (lf 811091)) (lf 196619))))) (node (node (node (node (node (lf 286731) (lf 837755301926486044) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1144000075715411996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845519) (lf 128655343566906) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1044928581165973546) (lf 2007267) (lf 2007267))) (node (node (lf 702640716170477700) (lf 589835) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304007577741) (lf 622632) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930389) (lf 16643981384) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388959) (lf 972878683977744396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83418980732527781374738436) (lf 128649974317080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 116559775957036) (lf 16644571321) (lf 16644571321)) (node (lf 15504023779) (lf 128658162139236) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 1035951066443415576) (lf 6375612447) (lf 6375612447)) (node (lf 1728707) (lf 123151745466422) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 101164466110476) (lf 66527500509225) (lf 66527500509225)) (lf 3457383))) (node (node (node (lf 1597579) (lf 123154362794024) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 94561624227880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151171) (lf 1144019866924712000) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 936853185225162814) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 123154631229526) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 6510321741) (lf 1144039658134208588) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 116553870131224) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 15638241507) (lf 12349145211) (lf 15638241507) (lf 15638241507)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 864776894657396764) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 1144039658134208566) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 972858892500008980) (lf 130307900137643) (lf 130307900137643)) (lf 3449251))) (node (node (node (lf 1220741) (lf 102263909990454) (lf 1220741) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 5100716072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564368533) (lf 9371981922920320254016) (lf 14564368533) (lf 14564368533)) (node (lf 206716307046488) (lf 1044957168468295774) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805715085) (lf 1144037459715145824) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 1026915279751790636) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114587343) (lf 123159530176596) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 972878684648833046) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 1026926274868150296) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866527) (lf 105557948629046) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029808136231) (lf 738678308073668640) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 999917876880851032) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 85767007682588) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532535098593321030) (lf 105565599039546) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15906726117) (lf 101165405634586) (lf 15906726117) (lf 15906726117)) (lf 3441023))) (node (node (node (lf 106507) (lf 954865381221548043) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1144016568389681192) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348809) (lf 128649974693960) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 7674566187574735667212) (lf 1007709) (lf 1007709))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 20669939748) (lf 954857684640268332) (lf 20669939748) (lf 20669939748)) (node (lf 123710025113761) (lf 1053968763756265558) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 7674755346455666966554) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875818004) (lf 622616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744817) (lf 139646433034294) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 134705745166440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285)) (node (node (lf 12013838499) (lf 8633941003393546321948) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 8265096210403906191418) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 101166076723236) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 9060319256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 116558702215196) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750395977) (lf 9372062984415078187066) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 972874285662797872) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 9060401228) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 1008922871206674472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644776148) (lf 1035944469373550668) (lf 16644776148) (lf 16644776148)) (node (lf 1153061708850118878) (lf 7674755338759085572108) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 116558702747794) (lf 864785690750451736) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104751532957909034) (lf 1053936877918928940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 139653278580836) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 1044936279760633894) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 1053967664244621336) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 704566) (lf 15235342531) (lf 15235342531)) (node (lf 15638249700) (lf 1044912088491556876) (lf 15638249700) (lf 15638249700)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 1138728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 954857684640038952) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728707) (lf 1008911876090413120) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 936857583271673926) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 704523) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1144039658134208552) (lf 16040468655) (lf 16040468655)) (node (lf 6241755165) (lf 17046683724) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 828752501322055700) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 126450682740760) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956087) (lf 136350985551916) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789605) (lf 127552476635240) (lf 15369789605) (lf 15369789605)) (node (lf 3506491) (lf 8781623053369664536624) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293661) (lf 85767678656540) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 15704342582) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690250) (lf 720658412878430230) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3187075))) (node (node (node (lf 319495) (lf 116553870131211) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 125351036895272) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106488855) (lf 139650862661696) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 6272568601973985820684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 1117018060974129252) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 7084387488397454164012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018385) (lf 126458065109076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 8560181045397803286550) (lf 3293463) (lf 3293463))) (node (node (lf 10537361555) (lf 5100863512) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588751483038) (lf 1026926274868150326) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214755541699262988326) (lf 792723702625468452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342663) (lf 1071984267011932264) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079196) (lf 1026906483658768412) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175328513094792527882) (lf 1008908577555415098) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 747685508200841248) (lf 1957999) (lf 1957999)) (lf 9060024331))) (node (node (node (lf 1155211) (lf 12482723851) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 5100863528) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106505241) (lf 1035951066443415624) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007277) (lf 8560027917512914272268) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 85767678558232) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1116987273641525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345441441) (lf 16643981398) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162407) (lf 1044936279357980704) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 1035944469373550616) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 125351037075510) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 972886379418288198) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151)) (node (node (lf 15235080355) (lf 954848888547246108) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 9371900854828492554298) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 1044925282631090212) (lf 1007735) (lf 1007735)) (lf 9328836632)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 8634085118581622439964) (lf 125355869642884) (lf 125355869642884)) (node (lf 15034097870) (lf 1053947873035092032) (lf 15034097870) (lf 15034097870)) (node (lf 1728691) (lf 108864000294982) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1105996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1144030862041055272) (lf 3288719399) (lf 3288719399)) (node (lf 14967005339) (lf 123151745466444) (lf 14967005339) (lf 14967005339)) (node (lf 1148553160883421374) (lf 8781559983183671934988) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 47830836387863) (lf 94563771711512) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 8412724198492798189612) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 136355146301546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 7969930279830390702118) (lf 3424565) (lf 3424565))) (node (node (lf 12819112095) (lf 15435874328) (lf 12819112095) (lf 12819112095)) (node (lf 15369674885) (lf 1053965465221333046) (lf 15369674885) (lf 15369674885)) (node (lf 1925227) (lf 738671711876317204) (lf 1925227) (lf 1925227)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 837764092583575563) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1035922479140667432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531274456747122770) (lf 8486511185782886891584) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 17114800375) (lf 1071965572093034566) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 139647305891926) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 17046683688) (lf 12819226791) (lf 12819226791)) (node (lf 69825364418639) (lf 1035944469373567060) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 891813891221798932) (lf 3178765) (lf 3178765))) (node (node (lf 10330573015638421454868) (lf 102259413696536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96114251527134608856825886) (lf 102259682132022) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676901) (lf 675621316220600340) (lf 15906676901) (lf 15906676901)) (node (lf 3309887) (lf 1071961177267748926) (lf 3309887) (lf 3309887))) (node (node (lf 87046200935750735069642768) (lf 1116978477548240924) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113263053914246) (lf 17046683702) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071985919098699946) (lf 101165137199126) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3416479))) (node (node (node (lf 1368199) (lf 123154362794038) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 136347495350312) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151126) (lf 123151745384520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 828747003226963980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14027202705) (lf 16643981319) (lf 14027202705) (lf 14027202705)) (node (lf 450611) (lf 102266124582956) (lf 450611) (lf 450611)) (node (lf 53332287299617) (lf 9372062998708729348180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 828750302701420570) (lf 3195163) (lf 3195163))) (node (node (lf 12550627475) (lf 125351037042712) (lf 12550627475) (lf 12550627475)) (node (lf 35738356162593) (lf 1144019866924613686) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 1044925281758674980) (lf 131407277777095) (lf 131407277777095)) (lf 3342667)) (node (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 1144016568389795898) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773485287) (lf 909815094786474016) (lf 140203773485287) (lf 140203773485287)) (lf 85763786211339))) (node (node (node (lf 1155085) (lf 1008911876090232843) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 128649974579240) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 1053967664244621384) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529118) (lf 7453250294686092181516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 10469212184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1053936877918847020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1153045214564909216) (lf 125359358771296) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 7969759141945038684196) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 1144030862041055256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 136347495530550) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273498697) (lf 1044953869060997208) (lf 57731273498697) (lf 57731273498697)) (lf 3490145)) (node (node (lf 1351717) (lf 1053928081825792028) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 123157785346106) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 936839991085629478) (lf 1007715) (lf 1007715)) (lf 126452897726488)))) (node (node (node (node (lf 1335431) (lf 9060286504) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 126454307012636) (lf 56628540153895) (lf 56628540153895)) (node (lf 123159329751184) (lf 954868679756578880) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 122058139828318) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 1026937269984591883) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 136347495612456) (lf 4228243499) (lf 4228243499)) (node (lf 14899888282) (lf 15033172044) (lf 14899888282) (lf 14899888282)) (node (lf 17249018081) (lf 6272568606372032331796) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 11543085080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454634) (lf 8634103141776224976940) (lf 104466155454634) (lf 104466155454634)) (node (lf 13134568226422340206628) (lf 134704670924888) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359031) (lf 972878685991010346) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 17046683672) (lf 14966579355) (lf 14966579355)) (node (lf 125358554235012) (lf 1035953265466703926) (lf 125358554235012) (lf 125358554235012)) (node (lf 109412288167125515646877738) (lf 855765302188163092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667058085924) (lf 1144008871808172072) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1531274456747122708) (lf 9371954901322555981888) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2039929) (lf 1044949471886901328) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 1053965467167572064) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 94562832269356) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101321423) (lf 1144030862041071700) (lf 15101321423) (lf 15101321423)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1144016568389681176) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 1035930175722176566) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029942616103) (lf 101165137092630) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 1071965575314260038) (lf 3440961) (lf 3440961))) (node (node (lf 123705863954589) (lf 8412490002516081475612) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852103) (lf 7822284280641524072506) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 972859992011636758) (lf 7315742765) (lf 7315742765)) (lf 3539325))) (node (node (node (lf 79174032212100) (lf 1105974) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 954865381221548072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53332287348821) (lf 1035944469373550664) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 7674539165976971395084) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 1144050654123114616) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8412580083304722071596) (lf 12550824099) (lf 12550824099)) (node (lf 123710025179345) (lf 15033172054) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 116553870311448) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 125351037042742) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 114361558327376) (lf 131407143526599) (lf 131407143526599)) (lf 3375445)) (node (node (lf 3422871587) (lf 864776895194464284) (lf 3422871587) (lf 3422871587)) (node (lf 12249124504285601153036) (lf 1035930175722324026) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773485231) (lf 1044923083607834656) (lf 140203773485231) (lf 140203773485231)) (lf 3624075275))) (node (node (node (lf 81000834017446539126980612) (lf 125353386082376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 116553870311464) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769417) (lf 1053968763756265544) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358953183) (lf 7453277316283856453644) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 46731190542357) (lf 5100601368) (lf 46731190542357) (lf 46731190542357)) (node (lf 1573049) (lf 954857684774584364) (lf 1573049) (lf 1573049)) (node (lf 6913040483) (lf 9371999954911015813216) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8560081973902582349860) (lf 3309867) (lf 3309867))) (node (node (lf 87971467526284) (lf 704536) (lf 87971467526284) (lf 87971467526284)) (node (lf 5570617411) (lf 1035944469373550646) (lf 5570617411) (lf 5570617411)) (node (lf 57731273269289) (lf 738667313829806092) (lf 57731273269289) (lf 57731273269289)) (lf 3424613)) (node (node (lf 55528357437477) (lf 1008892084881031196) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 9371972912422530613306) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 792727002032767018) (lf 811059) (lf 811059)) (lf 139646432641035))))) (node (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8265096193911231774748) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 9371999934020294885434) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 101166882029616) (lf 2007251) (lf 2007251))) (node (node (lf 774698310208405636) (lf 136348502523976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 136347495530536) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 17046683720) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310388927) (lf 1044936278015803404) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108525670547) (lf 327704) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 9371900847131911159852) (lf 16644571321) (lf 16644571321)) (node (lf 15772459235) (lf 9150639028225121796196) (lf 15772459235) (lf 15772459235)) (node (lf 3506477) (lf 855785095410728998) (lf 3506477) (lf 3506477))) (node (node (lf 2080595991) (lf 1053965465221333016) (lf 2080595991) (lf 2080595991)) (node (lf 1859779) (lf 125351037157430) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 891789701160681484) (lf 136904835916005) (lf 136904835916005)) (lf 3391851))) (node (node (node (lf 1335443) (lf 125351036780555) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 837764092583575592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745107) (lf 8634031095177303195712) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 972881982244192318) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 125353386082390) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1053967664244621352) (lf 11879702699) (lf 11879702699)) (node (lf 6510321693) (lf 15704342604) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 7674566191972782178324) (lf 3227907) (lf 3227907))) (node (node (lf 10134634630) (lf 5771804696) (lf 10134634630) (lf 10134634630)) (node (lf 35738356244535) (lf 128654404042796) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 134703463071814) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 972878686393663536) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749209) (lf 85766739132444) (lf 35736342749209) (lf 35736342749209)) (node (lf 47834058006599) (lf 15435874358) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 999880490264281108) (lf 131407411962059) (lf 131407411962059)) (lf 3473785))) (node (node (node (lf 1351813) (lf 105562176487478) (lf 1351813) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 116553870131240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 128655746220096) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956299993) (lf 1071984263790706792) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879456909) (lf 1144037459110920203) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 11543167020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 17114587295) (lf 9150593983432754987092) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 1044936278686892054) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 1053947873035026456) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 105558217064502) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 101165808181280) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227975) (lf 1044953873154637912) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 954848888547098652) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477237858288402505) (lf 9150449853951027707962) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 15906726061) (lf 891797397742075930) (lf 15906726061) (lf 15906726061)) (lf 3506559))) (node (node (node (lf 221195) (lf 954865384912748602) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 12885426216) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 704584) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 828752500785184780) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 85766739034136) (lf 12013707411) (lf 12013707411)) (node (lf 20669939732) (lf 94563771940908) (lf 20669939732) (lf 20669939732)) (node (lf 141302345490593) (lf 15435874390) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244321) (lf 828753601639006240) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875817996) (lf 116554004594712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744801) (lf 116553870311478) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 127555697860712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)) (node (node (lf 15235063971) (lf 105563585773596) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 8412670162993851039802) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 891802895300214820) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 5100470283)))) (node (node (node (node (lf 1106053) (lf 85771235803164) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 9371900838335818137628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388905489) (lf 105558888218688) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023603) (lf 1044931879700856880) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 123154362794060) (lf 253963) (lf 253963)) (node (lf 1062944631225090188) (lf 1035944469373550632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644833497) (lf 14227767372) (lf 16644833497) (lf 16644833497)) (node (lf 1153061708850118846) (lf 7969903243938975268876) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 116558232961156) (lf 94562832187416) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 11543429164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 9371999958209550696550) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 15301640216) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 136347495612470) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 675621317093015572) (lf 136355080093924) (lf 136355080093924)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 136348502523944) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504774) (lf 94563771711528) (lf 126455515504774) (lf 126455515504774)) (node (lf 1728659) (lf 12885606464) (lf 1728659) (lf 1728659)) (node (lf 7986798679) (lf 972886380290703430) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 136348502523990) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 15435874344) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 1144050653250650188) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 442392) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 139649520484396) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906709733) (lf 738667312957390860) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 891817192172601406) (lf 3522875) (lf 3522875))) (node (node (lf 53328528744465) (lf 1008892084880736284) (lf 53328528744465) (lf 53328528744465)) (node (lf 98530627489893313900199942) (lf 1117021358502264886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690218) (lf 738672811387944982) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3219847))) (node (node (node (lf 581639) (lf 116557561364534) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 126450682740776) (lf 129204227498147) (lf 129204227498147)) (node (lf 47834326425623) (lf 9372062987713613070400) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185273) (lf 7453160222693544607756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 837764093523214380) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690018337) (lf 128657088397396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408153) (lf 8560226081394077073430) (lf 3408153) (lf 3408153))) (node (node (lf 12550643867) (lf 116553870278680) (lf 12550643867) (lf 12550643867)) (node (lf 1144019871287591070) (lf 1035933474257109046) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407277777123) (lf 891802894427799588) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408201) (lf 7969930297422576746566) (lf 3408201) (lf 3408201))) (node (node (lf 8265006124671624773776) (lf 10469425180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893198019) (lf 1026922976333332538) (lf 13893198019) (lf 13893198019)) (node (lf 69826438324327) (lf 792721504474628128) (lf 69826438324327) (lf 69826438324327)) (lf 9060139019))) (node (node (node (lf 1269899) (lf 105562176553024) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 116553870278696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882073) (lf 1053965465221333064) (lf 66526426882073) (lf 66526426882073)) (node (lf 17181868268) (lf 7453232280287582666764) (lf 17181868268) (lf 17181868268))) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 954857684640301100) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345375905) (lf 17046683734) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211559) (lf 8560262115688654241824) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 1053958868151468056) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 126450682921014) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 972888578441543754) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 12013887651) (lf 85767678918684) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1008908577555529786) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 792724803009511462) (lf 974947) (lf 974947)) (lf 123154362794008)))) (node (node (node (node (lf 1597573) (lf 1144000076319801372) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 123159329751184) (lf 12885491776) (lf 123159329751184) (lf 123159329751184)) (node (lf 1108019663920054450) (lf 111063023550538) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187979) (lf 622603) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 123151745466408) (lf 4228259887) (lf 4228259887)) (node (lf 14966939803) (lf 704588) (lf 14966939803) (lf 14966939803)) (node (lf 17249067257) (lf 8560262104693537964044) (lf 17249067257) (lf 17249067257))) (node (node (lf 47832447000599) (lf 1008900880973791256) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 8634085127377715462188) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 139653681234026) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 8560262118987189125158) (lf 3473717) (lf 3473717))) (node (node (lf 14966595743) (lf 15704342552) (lf 14966595743) (lf 14966595743)) (node (lf 15302557890) (lf 15033172022) (lf 15302557890) (lf 15302557890)) (node (lf 61030076604459) (lf 747678911131074580) (lf 61030076604459) (lf 61030076604459)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 94567060308012) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1053936877918584872) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544200349672429731860) (lf 8634085138372831739968) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 1044946173352017994) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1144050653250650152) (lf 16040452263) (lf 16040452263)) (node (lf 69825364418591) (lf 1053958868151484500) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 8560262109091584475156) (lf 3195149) (lf 3195149))) (node (node (lf 1261056275853262868) (lf 102260353220632) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 96114251522628260181950494) (lf 954865381221548086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041039229092) (lf 738671711003901972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 972886383511928902) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 1144000075715117084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1144050653250650166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 855766401699790870) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 1630343) (lf 123151745204235) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 139646432886824) (lf 129205167022243) (lf 129205167022243)) (node (lf 103367511405016791359471638) (lf 622664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812229816) (lf 7010456379322219577356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252833928) (lf 16643981323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 483379) (lf 9371783753541599313964) (lf 483379) (lf 483379)) (node (lf 12986944728738600517712) (lf 1026943867054456918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277083) (lf 7674566195271317061658) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 128649974579224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 5100863542) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 972868787232243750) (lf 131407277777063) (lf 131407277777063)) (lf 3391821)) (node (node (lf 2617548835) (lf 8412553052910864777244) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 954865381221695546) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 936836692550746144) (lf 131407411994831) (lf 131407411994831)) (lf 85771235328024))) (node (node (node (lf 42334217805837) (lf 12885426187) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 589864) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 15301640264) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 7969759128750899150860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 1144000075715018776) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 11543347244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564843680) (lf 126458870415456) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 87971467575444) (lf 123151745466392) (lf 87971467575444) (lf 87971467575444)) (node (lf 1153027620231053472) (lf 139646433067062) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731273498665) (lf 666609719791747084) (lf 57731273498665) (lf 57731273498665)) (lf 3514795)) (node (node (lf 2751766563) (lf 10469572636) (lf 2751766563) (lf 2751766563)) (node (lf 14966989007) (lf 9371954898024021098554) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 972868788104658982) (lf 1007699) (lf 1007699)) (lf 128652189450264)))) (node (node (node (node (lf 1597575) (lf 116553870016523) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 128653330300956) (lf 30239724199971) (lf 30239724199971)) (node (lf 15034097808) (lf 105558888251456) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 127555697967208) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1026943867054456872) (lf 7449468971) (lf 7449468971)) (node (lf 14899822746) (lf 1053967664244621388) (lf 14899822746) (lf 14899822746)) (node (lf 17249018049) (lf 828747003763834900) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546408279848181766) (lf 1144008871808172056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 125355869110316) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727339044) (lf 134705744666728) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 1044936280029069354) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 125358554235012) (lf 1053967664244621366) (lf 125358554235012) (lf 125358554235012)) (node (lf 131407546245323) (lf 891794099207192596) (lf 131407546245323) (lf 131407546245323)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527872548) (lf 102258474139688) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14564368595) (lf 125357211287616) (lf 14564368595) (lf 14564368595)) (node (lf 1693419988264484952) (lf 999917873659625560) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 94563100704812) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 17114603743) (lf 8412724220483030745172) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 105557948629016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117039) (lf 1053944574500094006) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273252903) (lf 972859991139221526) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 972888582535184458) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454623) (lf 94568469331996) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874311) (lf 8265006138411358617658) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 999881589775908886) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 9195012228) (lf 442379) (lf 9195012228) (lf 9195012228)) (node (lf 8633913990596238000266) (lf 1026922976333217832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106603593) (lf 1053958868151468104) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007723) (lf 8781343810401557757964) (lf 1007723) (lf 1007723))) (node (node (lf 3422740499) (lf 85764591550488) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 8633941012189639344172) (lf 12550824083) (lf 12550824083)) (node (lf 141302345490649) (lf 1117015860944044118) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 7674611231267590848538) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 5771984920) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 126450682888246) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 134704671424600) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)) (node (node (lf 6644097059) (lf 864776895462899740) (lf 6644097059) (lf 6644097059)) (node (lf 12249124504285802504204) (lf 1053944574500241466) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203773452495) (lf 747687707224096804) (lf 140203773452495) (lf 140203773452495)) (lf 9328574488))) (node (node (node (lf 95118293082253) (lf 126452897726536) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 123151745384488) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287234073) (lf 15435874376) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358887647) (lf 7969786150348663422988) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1677893637) (lf 116553870016536) (lf 1677893637) (lf 1677893637)) (node (lf 16644571321) (lf 8265096202707324796972) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 136354475212896) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 855785095276511268) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 136347495612440) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 14227767350) (lf 6644359235) (lf 6644359235)) (node (lf 66527500738633) (lf 747674513084563468) (lf 66527500738633) (lf 66527500738633)) (lf 3457381)) (node (node (lf 6778331173) (lf 1026906483658948636) (lf 6778331173) (lf 6778331173)) (node (lf 16040714443) (lf 8634112156672061128762) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 101166479376426) (lf 679987) (lf 679987)) (lf 139647305891864))))))
set_option maxRecDepth 524288 in
private def p29408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2260368088824b014c09246558c32195232cc6190cb1195e30c865682af01bc0ab43b980ae0ee27cbc3891f2d428601d876a84630154118509f8d3219ba379c0530de54276288802ca1371c5c382c7930e0942660c9805ea12f0314042c06d0109425614b80bd06aa0afa849c19709c2072a1ddc05707754246328848ea11f138437dc19709911b5e37d86d68e6b1dbc39a47558e6e1d52846c0d90256046a845c0e5005942260ff8f6ea10f0784842c2b72009017601c805c9ee701c47b95065880215ba360c0af20c9025636080949ff300d40288ff8a10703541fb80b280b3007400a8058a02b405403e49d593820cb44ea406180760182840c2ad059d41fe064817ca0fb02c41a84ff185363fc283dc071054e02ca83cc0d10395402604a9009023941d60c4806720e941de04f80b1059541d606e82ef024141ce04f82cea0e3405403c506f87fe17a2836c2b90bd141ae15985e88d8b1b1404a43378ce60cda834c09b015a0b2a35dc6bb0129419e7f98224a0cb02b42f447978f6a1e5c3005063865228fa830c04302151cce3c687329fff003404a8fff0d49417e058841ca0bb078c146412780a6049a3a6c7370e99416e1ae82cea02b405404a5059807e09ec82bc1e304151af635e8094a0ab0cb4605505386060dd2828c63d0605413e0718122848b0c2c1225047815a411a826c2bd06b5412e1948356a0931f0c393c7b50e4d1bee3c686faa08f026c16743b580ae0fd41c083b48dfb1e8c39e46a98dfa00343b786a884530aa411450458c82410e33487a10f6a1eca820c7170def1e4c37b503f80a6038c093503d883e136281dc6210c8140e6313864105ea08dc1ab47a38f4a1e8a361c6c3012940de3b487770f8d1d7e3da875ea06b04ac173503385ae0b9a39cc3570e4b1ce43925031838a0dda33cc62b096219e2817c2d705c940b616c8331061d1efe3e087bf1fcd40ae16b830f0e4a1f043cf8640a0530fe4059502783360d42812c09f0bd1048e029819f0245408616b9020a04700e47d446f18f3a1bc2094c19f00bf014c094403780a200dc02f4121809602548048120a0430b947ea830ea03f1f04392470b85ca1ade7f2864085830b0435b46f98df20b0638582c0a03b1ebc35b4fef9fde0b027bbc6010cd23ddc3ca46b38d6619e280dc6b31fcd404e034804d03b6404c12386ef0f5e1be280cc1c506f1405e0269012a02b1aec3d686b48d7f1afc04a47478f3a1d1a37ac6f50ede1d2a355c6ab0581404e0ed8224a0232ac41218a62a01f00e47c4500d80f20afc35b870b8f5e1c2a805d00901291c3e38780948d931e7436450098d921e7435f470f8d823e7408d46ab8d561c3a803c2b5200b015411450038f1a1b5a800c1ff19ad1b563d786d49fff1ebc35e4ffd8dc606d27fdc35105560de27fcc0c300b11bce07181228d971b2c3c686f28d8f1b943d786c6842b01c410a4ff78d561bd23c3c7c30f6a1e1a7fac2ab018e0b2a7f9c6f5012a1aac361421585620972106c20d002a08527f8c1db04453fbe04a87090f5a1aea7f6c445021d3fae02b838107713d9e00b802b0415016e01d805a8d671efc35987b18f6219a2391c0cd05950d2e3108f6686930d2c05683488d631ac43914fd59faa1c920f6c1eb03da185a171c0f703ea0b8a7f4c61d0cdd3f9e3108fd89f973f2c3924fe58f421c4e3da87128d5b1e8c356873d06ad3f8e05884c88d5f1dd4357874106b11ce635987389fc318b433c4fdf83620d627eec35905ee3f6e39c871d8f821c727ecc65d0cf11c5638a83590d5a1cf27ebc7bf1fab1f043884fd385ce3e663348f990e293f4608b82f68f331e6430047618f4a1d827e7c6350d1d1b4635786d09f9b11b46de4fcb8f821e7a7e4c1c509f13f1e356872105ed3f163ae87678f821d9a7e1c31f06420b7412d4fc18dba3efe3d287149f7b07c4159825a9f7718cc234811708a93ee615882589f6f0abc12d477389ae107e3d187a50ee5105620a809f083d3ed634b86549f6718b419682f49f63117c7d7c42308693eb6009802907313eae19e831e9f53014402f4fa79f4e38e41df8e2e8cb71a7432d4fa7878638f41e08e2c9f4b1a742c946ed85821bb43d687088e631eb43984fa38d3619ba7d0c09f015e072a1e1c3c3077a38ca7cfc05707693e763c686ca9f370294055802c9f331e943db41e783ca079c30b4f9780ae0fec1da4f95880a02ca7c9c6370cb11dae0658f8883a71eb43b541cd83a6026c0e64f918c32196a7c7c6190c6a195a7c6c4e507ee10727c5c2cf015a073a02ec051019a01727c4c05100b93e1e0688369059d3e1631a86390b113e0e15685ea89df13bc33744e389c619ba7c0c6a10cdd3dfe1fa83b780ae0e041db405b80a2033c02d4f7d87ea0ed27bdc6270902190a7bcc6070cdd3dde3e087b09eeb16847b9c2b304b93dc60f482589edf190428e8f6d8f421dee3da877a9ed719a438287930f713da6310865d0ad615bc2b885cd1ecf190433b8f658f3e3d8e3e087be9ec3189423786429ebb3d746628f5f88c233727aec46708e632e27adc58508fa1912215c6270c8510a6214842b00593d663218f578be60b92616c66105b20c9c186423183d20abc1184c11985a119c2358c10985b303c23e8c2c987730ec5ac847d170930ee233846b16b530666188c3b08ca30627aac21d0475) (ReplayFast.packedGroup 6 0x466e3cd877f0a35466600880230421465e17b918d0c8146563308756a323189c8c84fc79f8e1f128c9d18d05ed464617b918f8c86463635887aaa3170b5c7e951898c4e0b64173918798220bda72ec16302b639728c2c77d0f89447e88f8794a30744ec21a51818082021a8bfc1ef03e2185a8bec61703e20c8a26ac4c90136106a163c369058d133e26784d51c7545ee01e80c704ee021a8bcc19b0632055a8bbc6290ced45d60689173832a02ca8b8c0d122df065c059516d854e0b2a8b5c3f5083145a60f18258a2cf06541558363068d3cae1b4835f1e550eb606e818700961af435f81210d4a1bc41d682269eb30d6439d873d0e261e8c7ac51658af215cc63b47bf8f7e1e7a8b1cf6d0c81458627f8520a2bf410c21542fb85fa195a179c2f30be60bea8aec043021d04fe0c380dd027d456e3ba87b6a2b301c415880b2a013012c804513f8d321a320ccc19901d60492805c3fb227d047e0c0900b023d455e0cd831905620d1a8aac3191f71454e3af843c85a30a14063808685930b4404e82c8a2a33efc39e501d86f2407427c514f89fa14728a6c42308ba10da3e3c7750f8d452e34f866e822303940ab410d8222004c086514985620d3a8a3c4bd07a945162429138a28710142f551418192106a89fc38907750e862fe8520872f0e5c00b83a0a27b0e0c1cc513b8ec61eda89cc427088d44de25483dca26b0ca41885133829e05ea898c6a109e144be16a832d05ed16763cd878b0b3944b63088537008e0e141cc512b8e523efc819512984a20c8a893c4af0939449628385aca24707141ba5121829e127288fc761086d44763108642a2370ac41a651198f42190a88bc7a3086e17c43214167894e059a88ac4270935444e306849aa2231bf41ac510f838606f4059510d820605a2885c46121f544263c5879aa20f09442d751058cd217b43215103a08618fa880c251063943fe16b8312a1fb01ac03490f4a1f7410c32150f98d120c7a0b3c06700ca06b40b350f78f46190a87ac4ff0b3943ce1588319204d1d2e026874b0e8e3fdc35f800504491b9603680c5016506ce009820a80f306cc3728078a1e3010404250ef80860842876c61b042143ae28585aca1d33a542a28e8a806b00d404250e7855a43961fc85e6a1c706640758156a1c3142c2f450df85560b2a86ec18b05de046a86dc0e5032205b40ab50ab8b8a42aa86cc15701e6126a86bc2cb21ab02c420c50d389da19ba868c0d505954276289909c8ac30fdc264455d8aba158430b45158a2a185a867c06d02f543360568124871b0aac166438b871a0e2c30b50cb85560d7486050c9870e0e62863c2ab01a20d8c16350c58de2088a861c0cd00c1430606a82cea17f009c08550bd80263e2285dc2ad058d42e605681c8a16f035420c50b5832a0722859c0d1083142c60d18346a1070cec059501d8556068c8414f9583463e52372d01d0dc942be20083ba9f2b0ae47ca50ad88020eda855c5070b6542a61c090a788023e7a852c2d70619428e04e809b068d425e17287130e760d5a143c2870cdd0d861b0866ea11b0e047cf507587020e62833c02b073540b637682249ffb1aec7fe5015a02a0d1a815c1e70425408620183b6a0371a9c388501585721a32809c5c70515403634582b9069d3f8606480869f4f171c1464f8f8cd21d0c1ac4387870e0e1430b468185721a041a74f8b8d2e3e3a60cc2f518231c7438846f9852609940ec86f9048d1f063db877509ad1ef614a8233017200c413587bc85830b0403c4173807a05cc84b46f58dea0ec23dec06520191eee03290148f73013483346b38cba1aca3dac6272055091603482448f670a8483a47af8cba406a1a5c65d06951eb62b88fa68f4b03447c5479d982230623ccc18121191e4e14d90128f231984810478f8cc240b23c6c65d1fc1167632f859c8b37197c2cd45998cbe166209fc067027d088e026822280fb019403e424780d2091a0a0c0670281050e03381428763013c1d8407980ca01e21d7c04f075d0ece02783b2844f01341134225809a089208ec04b0239047e025811e8237012c08d43cb80d60f2a03dc06500f50f3603583cc8ceb197433a430d8cc20c32189c66106250c463308310861f198418746778cba19da3bec7a50f311c863d287208eef1e943be47578f6a1eca3a9c7b50ead1c063da87008db71ed436d400d8f3a003235dc7ad0d751d163d687528e871d143a1472f8e8a1cba38dc7450e351b863a286e08da71d1436947758eee1dd23b4c7770ed11d8e3bb87628eb71ddc3ad46df8eee1b7a3c5c7930f151e163c987848eb31e4c3ac47518f261d423bfc7930efd1a9e3e086a68e6f1cdc3c8476f8ede1e3a375c76f0dd51db63c6876c8dd31e3437446a58f5e1a92334c7bd0cd11ede3dd86688f671ecc334479b8f7219a23cac7b70cd118063cd86008d4f1e54300400d8d4e0032352c6a500193fc60268ff08453015411446798cba19e27dec0711f793ede0388fb69f7301c47dc4fb58c323ed232dc6190cb53e4e30c8f929efb015c7be4f8d81a63e32045c06d0115021e03680868a6f186c29b43d580e60f52116c055045908ae02a822a845f0154117426180e2098212cc07104b1096e038825a84bb01c412e4f7180e23dc212fc07104bd194e30c8652888f18742234f7580e23dd2041c06d0105)) (q (ReplayFast.packedGroup 6 0x15b43058568a44f029c04c81d0a44b007c007861d0c360e728f6c53323d9488e297866ea443188433a411f85de0a8408f4e4388fa1194457489586be074242dc40d11291a1602a80511bee014c6de86850c721a24721885b1c4d48763d092158e260b928ffc1ff205d47ce6bc8d931aee05746c84d799af235ec0af8dc29af3058c0ad8d78908f029c04c81d11c8920760538099243a2074423865123e607442228e450ff147ce054809900aa014400f800f1be20e744148533059e47ca43cc715206521c602b80511c2a0efc70f486f80ae01446d483bf1b3d211e42380a7103a02640e8805300a221c44378dac90e3211c3fc91ff10b9211e053881d01321fe40e88879241621c49088117108d484602b805300a237041df8db8a417015c0288ddd077e374a8fac05700a215f41d58e329f6b18d47da51178b82445a75ac3ab1d69207640e87f89c8b0144908481d903a22ac42e8117243a1944467c05300a236d242dc2ef10b521462e48fa2903b1a7c90e887900a6014440e8e4510360efc6e091f500a6206c02883bf1b8201546fc864d003e003c00e885123e208441ce8ded088a08cc6d48e0f02560da46ee485180a2206c1df80551bf2233c10e83ab10a1206e326805700aa0144007801d1be638cc40d857d046a379c10891f1119d206e028805700a6206c6dc4e4590f2014432a9215241621fe1df8e44903b2124029805123fe015440e8db090fb1724337481d80a60144007801d103a087443f863723e221f410881ff1b5d487602887e300aa014c00f800f244248548fb86970ca636f46fb91f5243a0e6a910c0511c7d425e16a9096a43b161c90e521f80ae015402883bd1be5406e80d82e4a43b217410e88cea43708cc706521990a60b92721c05700a2390c2a28e2ea3ef02ac05384c890f736cc0968d9890f347dc3f1c7e310f6228c23f887890f711a4236887a8fc71fbc3f184650fd5485605580a7242947de8fb80ab0132014420e8e389b7f015c02980511c7e36fc2268e30a42f113445552158c6a1322906ce1b025e36d28fbc0ab014e47dc264920ca42348446cd805300a2484e0958db4a42301446e8520f9b7604ac6d1520d80a247ac71d4fc589463f12870c56b21c215b2905c0571e714826196878d240f0d5c902c7430f91480e1198e0ea403053c0bb484790aa06c442351f98e260b9a437c87b0fc606c44374871914606c443851f7a3ee47ac029805123ea36ea8fbd1f70ca218d40558099083a47e28ffc11710f147e602b805500a2003c00e91f9042247c47168e3d1bea14fc46751fd8152026416751fb867a0dda8fcc05123f237a402a8051046a37d28fcc0511c791fd63fa87e307561faa8fbc0ab0132014420e8e18a3eb1f6440dc821022e206a8f9cde50466381a8f8c05700aa47be282856aa3db003c00e8210a3d702ac04c841c9f8b108c8f58fc51f7547ae080914ca3d33e248f3c0152009479614a87b89fbb061c0c48fdca3c703c40738176a3c3075c8efc2a30449477601d8fa8a3b7100c1dd51d98a1616d28ebc0af013e07428eac1ed20090cde0c782a5066d474e025818d0d8547461af831ca39f026404b8383008a00b28e6c29b044d472e0b881108dff091c37f87370ba547260d891110c89471e1ff85a707220f528e2c6250c4e2e328e1d10f09ed1e2e3cd878b0b3147063d0877b0a3546fe31c868ca37316fc8dc51bd89fe146a8ddc5f10be6469a8dcc57f0a3546de3359030a36b188431f51b382f205dc01e8086a27b14dc023913ca363041c0be51af865a0d628d5c0410115467631b869f0ca946663ca8fbf05c93afe75f8f0505de3c8a07ec4ab01fa46b2738c26b1ce1445e0fe85229fa316dc3374e9f80e601bc24f4e9d8616009400883989d370b8430b4e99a2b61362725c5cd0ced39267528e9f02ba392a45ac7a10e2640ca452c2e711371c6c3d586428fd303dc3f4486980da01c414682890b924662433c51d10a71dfc38b484f85aa03ec173484585aa0b9a3f6c06d00de1fb2407c331069520367cc902e900b1e84389902e900713fc28e47ff80e601bc25f849e8fdb07140bc47e9894611cc3db87950ec6445a099c1330fc301b4010801100de0c2c3efc10f02f51f5e07b817a826704cc185c07300de467a099c30b026621143ef8803109e0b5c17387190ec612ac8d6885286170c2c07d81030fd10c2e3eb8101101904ce039806f061604cc25588050fae0b6417384a1093e1c44210880f095e1d9c319811708c61152185c0210022042c8ce807100de1fa443382d905ce1c4438e889b0c66045c18582f682670084008810b012e3e248ce81330fae363c08b880e82670084008810b0146008c80280971f1246743f687e105aa0b9c38c86d10ffe06941af81331b3a0bbc6cb47ff80da01bc3ff811710d11ffe74c8e4902ba3a6a185ce9d06163a623f9c6331fa11fb601080110216028c04b8f89014201cc037849f094212bc21087ed097e0d4445287f30ffd22968d588b50fe70cc46ce47ed85b21fcc17387190ec6453421b84750fd91fce3f991ab114946b62118463086d46ae2558633022e118c07e84551f8a10da8d4c4a50f29469e21b91a585ce468e38d8764a34301b40378178a33f109c250519d81420084092454f8a9e185a876c06d002201c40118fa321da0a3a395c78b0e55) (ReplayFast.packedGroup 6 0x21c41df88cd08b63874270885b10aa207446180511c3a014c6da80551be2015c17782f11c26369c31f88c50f421a2c344877b1c42151445d87490add06e6028811b1c3200741f280df00a636d406c80551be202a405380491ba21f2c0c080bf10b61fbc10f86c921ba1e6408e8e1308a238741f380950dd2047e0dc8353023d0f9e02880551be2086c3ec421f80a2014c6da818100aa37c4024801b0dce1afc0da82a1053605640ad8e131b4637fa08dc0ab01320f9c20e407b805e019406c818100f602dc35c86b50d92003435d821f02350f9e1f3801d00a213ac2728e1b1c3a11243f543e780a2014c6da801d1ba23e743f58e1b08a2137470e4337831a114408e42cd8f9e1c3a08ac11501bd0b1e8699226844f02640078084803b015c02880df1c2a00741138dd30fc60b1c0ee8e2c858f132c028805700a636e40c080d90256047436486e70132003c05f81b502b2058c0428d8680f7058c05b807a844f015c02882271c5e014c6dc80d9059a0b1c8f58e2c858f489c028805700a636e41af8e23031601546f983691c120a5417782c701820cdc09087b300ca371c0b78d86866f102c45f42cd80ae01441138e2f00a636e46f480d9058e071418342c780aa015c0288df300a636e40538099212607240e58e3106d20d7c275818d1c12388c716829501820bbc1f387d30241089e028805700a636e409687ea803b037c00e811581ee44e42a1401d80a2015c6d58e2d0fc6037c0298db901b23854693801f001e1fe408b812b022a374c27684e11c6237a4337801d0b920e6a00ec3e700aa015c0288df301520264163801d052a0a847048f2b05990076715805500ae01446f980a90092007404a86bf20061ccc37882271c02096412d83090b4238d40a183371b8e0c647114e2b8152015c028801d00d201ac7008e2b0b4a096a163c0a90132015c02880c1058e3822113c1db05363fc411385390b2247d26f4c4850a8536ae3f1805100ae014c6dc80df1b56374c6e2c12b0ff136ae028805700a636e427284eb1c62112c71747e380a2015c3f18e149037216c45f47e380a2015c3f18e2f091e194440d87f89b4745e46e24d2984d601f2418c4eb23d5088e3d3864483bf11443f540df8446003c00f8051073211140ef80df00a620c244ac645115d20a691587d1a3fa114e1b5866e83bf114c0ef464f82de0212267c35d23f9114e2298222899b1c6c17543ed8c4a190a111c0df095e01540298051003a133c0ee88cd105213341f687790c9e383471c8dbd1bee030414a84510fa643bc8e98deb1fee075c119822305de389c3e888ab09e11f460538099112a1f42327c4cd0ef212bc224864f0fc5133602b80510f5a12bc0298e2d1c5e36e471984cd0896228c327c4f10c9e22bc24187ea916f19047f282e6915702a405386a10d320d3a418c7471b1d20a602b8051116e367a267c4cf03ba23323bcc05700a21eb43bc83bd1c79133e06f84cf06d647f23a3c4511155133e257874709ea47ac26787e30fa3014c0288dd91c7236f426884511145133e8f584af00ae014c0288dd31c5e133c6dc844b11451de602b80510f5a39023a3c0ab014e02641b481d1216613c2227c8530a450df614d9016823f12fc1a740df8e8e113c06f805700a200740ee87ad023e0df471990ef1bce1de435091fd105238223bcc05100ae349c6d1411f80ae01443d68779003e003c00e811f1a5638e472083e521de37ac6c8805500a237dc0eb80531b7a02a405386a10d32139c8fe8dd91c1a02fc11987d1069e389a3e8c29503020124177835504461f447f9411f80ae01443d6877900aa014c00e83bd1bea36ec71e844d21de37a469486a10d321a7427391fd1bae382c0978233106220bc05e80490c4240ec3cf8f630cea3f641f783550fa2047a6d3c7bf207534a60288d291b47007c6d0c00f1b2319bc690c52f0735233602b80510f77385470d83bd1c310ea614a81d704d61eec03e83a90d721bc41124829846620a245ec23323c922c631a865291371adc422486f8baa1a3a3bccdbf11551d1e22980de8a8f226c8194543803e003c1cc44538036003c7f6444f9c8622fa1bfc7a10e2621121bec05700aa3c4c90f8f1081bf037c0efc05700a2367a0eec0ab0132106206fc0511b4e390c06f881d0fc6123c6d240df80a201546cb80531b1e366c02488bd1b2606047ce8da509ba368c43783e5077e02fc32880df0756113c22981dd06fa077c03580671b42125c6c8437d80a201546cb80a901320a8414a8d9d20b636620efc181012a1b0c3748ff706f907760288da51b36194469080551b2e075c0ef81dd1b2a1de43cf85330a3e18fc466437d8302089c08b830506a606e20eec1df03ba1a9a06fc0511a4201546cb80531b1e01243e988af05da0df415082ef0d7e04843a3800901be03841d985470a8648c21bec051116236aa176c54505461afc3a383b300120dfc1be812105e20bb4918c63f0d4e1e7a7cec12f089a1faa45ec4e109ca22de6d283bd1b4522c66ce834b0d1622c23a4c4fb0a4a142c45b88bd0b72146a001c7490e8e3e7435f80030239390e265881d1c8648c2919c7170dee08f2918c81d10b602ac04c8051083a123c71c522f89fe16e428e522d8a0a14da901d2031bf148ae05480990b261724165522989fa146a877c53321dd15b638982ea8ad3))) (q (q (ReplayFast.packedGroup 6 0x3f3a3dec2af1ee11ece25688908e0f169413f86eb8dd61db404346b98d721714465889700ca01ac2db80690b8e210410082710e0e1e663ad83dc8ef30e0c1ea476d802a005c3a4c25b01620f523a3c14f093d1d060a78733893a185419146f180ce01a487f46eb813a027c12d802b07a91ae635c88d28dcf101415980b28d731ae432f85b710821e6c03280690e0a09c40fd882a8d773f0417346b98cbe16dc2e488cb221243f2342c60f0639179610082708bc7071427b4543829e0812267c5872152159225cc1e12009105e08091ac881f183432b440b867a1a3a1f3c2a9045d0f0e01380130421073e1b481ce875b078411643a98a0e171429b42ed85ca17fc21a42cd81920222163c3ff056616ac2f341db83b6473214dc6990d21089e1138d050b7e329a113c5bb0b72328210fce3d0786390201ac0c300690816213849c8223067408841dd8c2e0e1c091c50f0059046e0f48fb6822b03ac09140df81be07ec0ff89bc81bf267c10089b081b7067c1a740ab8bc602c42f240a784a20a2a04cc46308d211bc66340958b7e146a024c62309fa4704320401f85aa3dda00ec54523bd003e08a81dd001e014c0288dbb242200748f68dae803b014c00780511b76046c00e92252422194406f88291b6603041df83e500aa36c422d80490066075c11987d9105e1f34410829507560e8c31291e5044a18fc377879f0f521a943b386d101b604e40c28454801f081404a80ab0236026405388310ca215c404a845b003a01441e387510f4e003c2708e3b08a22252007d225003e003c10f8d90815701440ee8dd681330254053811b003a037c10287f90156026402881dd1bae123c27087471c7502ae00f800f073a02ac8f8864d091902ae02a80510156089c29f8df510623732113c101113d02663268485103a114404c88a70156160c41040ab80a238f44188ddc813302ac04c805500a247c420b88a91c7a14fc6fa42059b8a037a0c6c6751eca190a04ac0df1b8a0252089c1d71179025600e83bf014e046c04a8113031a4244905418da44a0264028801f001e087c1cd866f0a5e17240438d8c8227025400e80a70236037c08980a709da00741df922500a2007c007839b031a0b346c6418d8132003c1138087038a1724163411387ca489404c805500a2007c0078dcd241635ec32888291b9e030414a839b010e145c297853304c6372c337803303ae08cc26f82051bb61bac22887d323a5025600e80a701be046c028802f017602540c6829b241637541eb805100aa37349128049003e003c1cd87e50a5e14cc6e581130fa2373a14dd225003e003c27684e10736488c1df80511c6e21fc1eb845111190636912801f001e0634913821f06d219bc3fc839b01760efc02a8051009214bc29a8df91c6e383c6f683d70225063600f800f241619441cd852f0319025604a881a843f0db4913418d801e007c1cd8075244a014490585331052372c1488dcf04d620f42068836812b00740538543017601941df83e508b602ac02a80510092007c2658485043e482c6fc8d2d09c221fc0c68451115e0bb472383d50b5612e4702876d0536025210fc0a7043e13b4166c01f244a368210fc0a7003a150c242801f244a0144007839b0a5e14cc6e5821f09be1d1c6ed421f803a014402a8dcd03ae02ec06f802f00ea01941df83e5080e046c07b84f7043e12bc24b84bf1b9e35e40ba8dc3052a205440b87bd075a0cb46d3421f88a60c1a089c1d7052a08cc69483a90d72044c86241df8d5a19120dcd15b09b504fe0c080bd201101e60b180b700f1047e30d8f80814f029c90b801c814f007410f80a7074e1faa053c21f00a2037c09f87cb1bb201546fb811b003a06e41778e27014e014471c885b0fde22ac27c40a7830201540288df701b202ac04c80492196383414a80bd012a402437484511b7e107405480a70996047a0dcc7cb0302014406c804903721c3c05f81dd1c7106e602a80511bee0a541508e0d099e389a09fc13f043e1f6a09fc0a70236037c06c821f00a2077c71c801d07ca0b3405480551bee0bbc713834f027e22ac2788685201a03dc02b87f50ade150c3088446827f046c00e81df081e037c06c821f00a238e41f282cd0152029c04c8049039e05641f381b91c4e102c1a383090d760254801813f029e372235dc05103be38e435d811910b6228a35dc11b003a077c3bc80511c72037c06c821f07ca0b3420581b9014e02640e783e7081e069469580551bee0124387818d10b6207443988c31052209470682331eb1103e02a80511bee02a414a8f871c19102e209840f111d06e60288055037237da1f3c06500ce362c0b78dc8859b01540288df700920da41af8e0d1c4e0a5406082ef03160b320efc21f003a02ac04c81df08390bc63ba874083bf014427281df1c7d087e02880df0256376402a8df70236029c04c821f03a20d7c0dc8e26843f007402880df025637640ee8779003e003c690801d00a234ac33784e70e8e38fa08dc0df00a2046c10f88cf025a386a10fc05100a636d4028811b01be348c07b8e4510623864438821f108e13b433785430a5e12142c9421f80a2046c06f80f71c8a20c470c8871003e003c1cd852f00aa014408d80df1be2348c07b8e450cde0d9c70981b985de217208dc05100a636d400e81df0372014400e811b1c32) (ReplayFast.packedGroup 6 0xa9c12d42fb8d2e0bea93fc69b067a3f0c19082b30d1d49f6312862717091b1e335868e836b0c742d48616820b041436381b4a4f71a6c19e8690a4f3186c16e85090c2d498e93185bb0b7a2bda93bc40d19012be693b85bb0b7a2be293bcb290b8632a290ec241243919662c38658a4eb07041bb52738c1a10fc3295207a40e19da938c1fb05c949be2b585670807100c7cf526d815a068c7e14d2383ce082a381cd230e051f5e3ca879b1f7e1c14174827100ea1f5a935c0f724d306940bb526783f64492932c7570e760d6a3a4c7490e81498e65385c3164d453634b914ca42334142bf8c80904b209434d9210a4c3189487d488f911e17b42fc88a4a4bf40ec90acf6f0f4217f490a525d8be6486292dcb2b0b82342236ec6dd0dc23efc33485f905d1496636e86e11f7e19a42fc82e6a4af129487d525590a6453a0b2c4a702c9494e10081ff14611c5607d81a90e29494610081ff1475493e191831f0562096a926d15f1749492e16a88a4a493103426b52478c260c7235dc2d501f61aec0b44f6d9eda18fa922c8cd1449490e89c8383248301141cd523f81ee2112447d0fb0f2a17cc447523d9f2e15a291dc1fb153d48e68f487da95bb16e456e523788b645dc42247878f0e129425389fea2ef03dc89c49af895a26ba3c3cc99095a284a2ccc5cf0b321e1c8bb46ad8d5a190291ac773236946f61969096a2c716e48b191bca46316643c38628a45717043ab5227840207fc514407b809a01ea912c60f200a15ba911c101086d3d5e38d8f56a43f16fc8c146298b9e18a433a511985aa1e5c88c4b138202361a48fcacb1626045c48f521d827a0c8290bc47317212b762de8adc8fcb03343f25211867a1a12905d1a5087947f616a80df05c947d625886748a930eac2bc846b0a9147b60a98345093a183434845498c861e9c3c28548a3d70b5431886a6a3d3214c17551e58ec63eba8efc743209947362448652a393126430b518b8202239a8bcc2011cb33964215517585aa487432151618c861e843bd87da9ef3053c7bc515ba34a105a8a9c1a506b5453631a868ca113188c844514b807e022a89dc201224b0b5417244cd899a19a266bc46108e6335a884c5b92211166628085cf0b311f7e03b83dc8e931d243b686eb029e1f7a7bccf790939327e1ff80b295eb327c2e085bf15e9327e58e85c3193d44262de85bb15e53226306849c8e93009c01487488f331e643db4a0788e627f60818d8693f727f464489fb094a281a644c4a7095a32224fec4a9094612ac4fe50fd807e021260ecc1d095a2782862c2d5218943de0d68f8e8f070cb47c747818f021e0c38d876321ba0ba287ac2bb051543be1f984f09b0f46ec6c34715865a1c5286ec5ff0875328e2dd85b91945434e0648084a1973f9431f50c583ea0b92859c42f02aa1272848c60f1f55422e1f983d4a11315cc320505b8e321c6c3b186690bee10ea80bc5bf0091205640a843aa01b44ec21e4e5f89623a621fdc38907f60f52342c6850d21396616a921c8f17197c27f85b90f15394603280671cbe3964695806700ca234411885451ca1400e31b856e9fe740cc17382d516753fc60d681a913053fb62b686429fab01cc21484470706041c016483d907a278a7e7cfcf18d6120c4c14fcf88fa12044aa4fcd815e0d3a7dec1ad11e53ede03984470706422a7cec62121ed3e1e072810a9eef436c27a48a3864e228a7b8c6971041221e00788869eb30cb445147ef8c4a1fba795c19b06990bc6178835a9e2703dc8194f118052005c0874e4582f603dc1734e4388461df271fc2d505d138ee08082e69c6f1864718c69d0cdd38b630885649c57119c6594e218b7243d2707c62d065a19da700c699237d37fe34d868c9bd318e4282856e9bb73f548524dd58cc2462a6e3c32920763f2c8524dc58ec61e026e1d0331fca40ea6dfc6390add36ae0f881e30a6d227e44f87c49b4711cc2308cda9b43118423b8c669b2321146c5cfd70ced361e3218d7ba2a61e826bcc5ff086d34b690e86448e2b1c544224825867a2092438c65d10e134ae2c385051a4d34a689d843a9a4f18dc2b24d239f7e0baa690c71105c925162e78c7e91cb045c7e6481b8206040447b47ad88ea206a2b6c56d0f41087e3d6821e919f040c08088e4919b160484448c5802e0842461c6030cdd22fe239843c917b0b1414848258d36209245dc619229522c605681d0915f43fc7ea902e91571efc32148a986522fca238c47108ba31921bfc37f0855229e3b2871b1089228e888842a913f1e8c81d48959442040c668488f9f7e0b9a446c191016521fe7df884490e707d417548718eae1e8481d485b86521e4242ac65d0eae1e848da4847854e0b3a41ec1ab128920de081843d1063468c1754165835a0592417cc5f08ca32da00fc423003d20a60f482af04c1209634986910c720b1a410c6350d212076238847308ba31a240dc47108ba254240bc1e30421167632f85b90b3920562ff82e68b3b13fc2ce47f98cba188487d47f5a08619123f7c46721f51fae24091c88f6b19843da40498ae6012226ac3f709a9073e06881ce814f171c05347e5855247a23f1c5b923790a761559174848b0a7412241eb83d608b23edc5b922c11f66196878c8fa7068c80647d1894645323e7c5c522491f3634b88b08b5316a47de47cb8d2e)) (q (ReplayFast.packedGroup 6 0x1ddc7df83a105c92b760a78add0be52ca60a78add863e1874213854319761a248be47d78b022ad23a2c5f30866007c66984a308e61f5c595925b0e891f5e2f9843319a611cc251814f0646090432f85b90f2a16743b083c909421d1c21084af24d517ce884801f1a16442467f9109165a2b7421985f305a6128c8848b291a3246622f9cadd221210cc2518b291a32053c18f8323064a090461385f3175e08043eb45f3829e0c8c120831f064a128c594875725ae16743e185f307924ae47ec4c27a56a2eda594c5c10b722ca256ed10919a11f5e0a7862d05aa1f5c3598241095e1cca219c43315ba2be600f8cf495bb2b74219801f1996128c57c8b1d0cbe309c5854af995ba007c2198ccb08e6128c57c4c2795ea442a57ccd050cbe16f48af9261170d2b76219801f0efb442468547458402326a35ac7450d69088e3bf822288672be4219476d8c4e4462219c76d198a1df4613865f0b7210cc56e4c27962e336c5ca82011623118472c44338cca49f427f843304022c24561846108464462219d161086648e256ec79522163efc584913b17091df68848cfe8edb007c57a877d184e2b7423984a30ed92b7e09e92c695bb442468a9109184e128c32f84ff0f2a1ddc3ed82011622390c564477d803e1df42e08add15bd1df6613877d08e6128c954477d984e128c8848c311892108c32f85b909fe1e543be8b52984f44246138cd0a5b349d4059527fa4fe32ea80dc2d5203538ee16a8e3aa56b080416a87d68efb0b54319877c9c870b543198e42a2134ad400f86190d3e442296bc2010fad4b563ec8fd79fae4492381c2010e0609c2401c1ff100545f68be924ea56b4ad49554cbb829e44842508cbb25294b4e2518cca90a707fc51c4803a24a214c4015219a432200a417c82f14ed4b46065817ca59f1c4c367454b843a152a966c6970f96101441051998402466295fc1fb154d467e0a7919e85f718d417d52b5803e1a5c30c91098b9619ba57ad10915e94a4e1c583baa34b04048d2527782ee05e401e810e98c70adc8ea4953808e082a3a4c74918c6118c4a951df8c863d9433b497789a20f6a267c505099d25ce0778126883702bc20d482f8362477c334474988be11e44bb401fa53a007c314c14f0e9218a49279293002a25ca314c14f0c2a0b7c25083fd07aa005c08792a6803f18a494e92ab003e1fa624487cc88e3103460b401fa53a1fa495f841524c6007c238865f0cd21c6c95a882f24ee1eb496652cb88ba319a93bc40d14ee2d8c9338aea905f498c41792cd164f32e42328c60905f10346304471964e329c93b8d7108e220ba00fd29d0fd218a495f858724c6116c32892cb0cbe4b34334871b256a10345b18c7f18ce007c63052cba57e10545938ca724ee3572964c4af064a3dc2961c2fd1f694b0695392bd808205ea95acaf716e6499c5424b27a4c619a438d8b271562499c5d6401f8a0218c400f526b886e49ac74c52aba53a053c3a48cbb22921854936d2950941456e94491498646452418f4af9829e49fa547c10122b51fa6547929d19f6197c95e86690e362c645cb82d5256919d604f84c88c534a740a78af924fe1d2425787e919fe3464931814f24da334425187570f86345468d8bb30f1a18a431683251a2219d4190831f0b9a046c30a860f0ade0fec2504f5f8eae1f0c33a47e9a53a2be43a484af1ebe053c931929d2556128c23992c10cbe3a640d287e902ed4b0623984a3029e49fc93187f91a2d4aae64784a51eba4b0293fc33d24fd3d7e93192ab258633ec5cb865f1ebe457a961d2bb25552be694e92c315f24b249658cd0a59b1d5c3b8814f0372135c0d284af02f21ccc375849ea597128c68a8ced0cbe117421191829a33197432f8d18a5934b0c67f52c587fa0f52961d29d24c64b0c61384a308e61db496252c781ee05da962c4730946498c9544c279eba498c95b8c26a587498c94e927d255632742548f5d21f61db432f8c36a2a7190c45287ab01ee1d0c8a98176a553311c9548b50984f1db461392a916911db60a7888f220a03dc3a192a702ee00540d2924f06b2185419284a10eda0c82960cccf25522dfa95fc4a3256d4af666292bb895232723a4c14f0e92127a95cc4af0e8d4ade2528c8ea4d304f493452b585ca07ec55152b385aa3f4a958c47b1625442e312910aa55f12bc34852ad85aa0bda955d29d19894aa632f915e8ee71dcc32152a782ee05ec0628086a54b00540158398a54731442528c5a9937441438d82e50bf217cc87d4a8f951e16ec2de8af0951f326c2e18b1694df2a3c2bc857b14dd2a3e62e8585151d4a7e16a862705e949b63098509249d331e15e835699770284936401980de006494748bf894622fa4b9c027021d2076944831c8133331c40e928312e6026465d4cc7998e3d7c94f4fc589623f12663ccb1198e11ac62d52a19f3e15a294fcc7308be337a94ec4270a86053c94dc4a125330ff43bc529787fa0ffc8a6529587fa1322949d24f02ee05ec00a81c1010d4a460ca8176a51f0c7c190807125114a3603780710641074604b80a103a24682945d28b08de120c631528b92a611ac4bb4883801e220a944c2dd05be00b2867c06f219d49fe190831f00e2183c93f5091a12249ea943c33d06e94a1619e9052a507119c240897ca50305dc0bd80c503a144163d5910484b7) (ReplayFast.packedGroup 6 0xcfc05951b78d320cfc34782ad236d368e25f84f6998716145584c5f9b46317c23e8cc2a5b734542dd8caa8f7f1efc8da48bd80fe22f20bac041008a05d2812c09d20494b5e03780730941006605080a3069e0062963c1c502f924861948920869b068c1a652a3a546128c2548c54a57f12943f7511ba23606540cd8178a48b1424103853691630274458515d82fa05e4072915c989f491462752b9805a052c94752b5865a1ab23e0c4b10f814aa60ca91489b170ca46c5902ea42737449098d9aa4d70b5c9544f1b8f5618fa78cc26506ad3bee330865f180d3bd613290a49de701bc03883229ce33c647388ef29cff01cc9354e7783460c7a735ce6b1e3639fc1348efa9cd739ac132826b1ced39ae73582671de94aae196832915714aa6194830e94b7296c2548a5c8ac3158424f4849829a2122945c4c9093d0a9e15382ad0b5d4a1604e8258a4ff0c14798441b8136106a4a9c50712a545f67918e8104d63bfa4a9c537008e45f20f2c1e512a506ce01381b2a4d70e0c0164bc997922f3423b8be4979311cc5e4525fa4be3692930c0d90239497e6de925d8256376292dc2b104c1003e283800ea49b0ad41154145828a05dc0c980f4a25f18b48975245981a0c9c5db523986520d62910cf311e8a19cc7a44f9b885e05347cd91f7a58a12827cdc49b093a0f540a68f9aa3e3052424e51938b862a227ebc621232644725e3cfd7178d478e1948b32a3bf295c532832714d5418e8b090631481446688c8de4a37b4a0c945423b83f608ea5e4c47d179146660fd902e95d30efc70a4ae595d211cc572517d8a0e16cc82b8536a2eb01047f05119a232381a007c00f0b5d4586196833114b1454e31091de831b18840c65147894a451a444c88925012f1e5e3833116a5451e20684daa0930ca47ec9049062144661198df0a12f10a40168107088d42067988f2706aa3baa82ac329061924f6193893c964f1eb4593501b85c20e1a5dec045021d2d265de833116913f5e196832916853da639087c499f3039c074861696230bf432a477d8c421df202bc0571c0d22260cb817690c3201481d40a99fae383a00dc21d1f65003e2e38507003614dc10380470b660e0c00783ff00e6186c430866f0d4602a4283861b0c6e17648f88617005a039c8f180f102f612740cb86e48153003c2e385070b66006c29b8047040e0e0c43083ff00e617ac05480ad005a0534444401b8b8e14cc00d488989921272443caa5043a33e2007c5c7001e006a42ec07f02f12126217849c80370a3c145807f2101003e399861b0b8e19bc71b85070b660ffc03981f5040e0824007838310c2406c42485d90036187c443885d110600b4887814d020e05da443cbb31a3646f4625485d910e217484b832720a9217642e8b7f171a2d04016846105ae05348a94887985e2d445888c2890c30ffc039860d085e00b405491f10bd521262e382bb051a01fc28385b307fe1ccc71b861b0cde081c104800f07060bfc0fa807320361764802801b0c3e3e2470f805714ee2acc5298a9b08d645d202bc2371be1006e30d861723e20b8488791e2801f0ffc039850707a6006c306842f005a015402b80a9001e17ac4438889109221841988f6880370f4c1ff80730a0e186c80d85d90aa6185c17091e30036443a80dc3ff00e617ac054802d029a1274273863b23c6185a399c5070b8e09442d7901b029e1ccc3e98320a213068c1a7489f913e4882841c41909e5406e28385c704a216bc2d980730c36390c80d50378672420a80dce2b029e1ccc1908fa323ee3e527cec1470641390e2e38f809c5701fc162828c9a0f10b41ea4cfd99de11ac6434ce199a2266c2318cec99b7368465c846f12e1335e6078b45022e24fa65dc6210c4e2ed265bc20124bd31262bf8aea9863053c2504b79803e109c0a7924f0056150c8a384a09657053c18f4b29813a026c1a74b1d8afe160453b44338d4210ca58bc1171d892c36155834e95f30cb41ab4add829e49da3d7c4bf22411df6315862d171d17ce2e58e3688670714942401f8be62be42f99109003e10cc683877d08ce33823bec01f221217cc2198d07163a2e7c95f8e5888672b742198615161910ce59485f3003e4b4c00f85f30efa2c5c219865f029e0c7c1928af5249a1ebc8af84b1170d2b7656e92aa962f335c715490385aa240c8af4add8866109c56e477d803e17cc3be4917922e120c5744add829e2b72481c45b1206111a2f9c5f30c2a053c65d8add95ba4482586c14f24fd2b7625084c50ef1240e07b8fd28e8b497428e45f3965217ca091c50d024517ce3a28903162e08042e085f3086633f4310925f0b022a82481cadd09fe16e42f9874524fa240a56ec433197610842f9874524fa13fc2dc865f119a1db45254903919a2a3423d8902948f18ac08b87d9206e115248ac48108ce2452455c6211155088e111851c8e8b2ca456e87450c421974219814f19760c7c1918421148e119c2398baf16f232dc10084ff2035291e2198cbb064a10845238b2b161a309e33c8f9d0f892cae00f8af50c42197427f876d2489291e08d8241064a10cc65d86110c1a1084310865d1656128c667801f15ea13fc3b688cd148d2ebe233847315f92cae10085c1029e188432e92d70f2a1d5c35985fd0eee1f0c25784b10a3a19dc24f85730b9a0fec2b78ce68743)))) (q (q (q (ReplayFast.packedGroup 6 0x244c08188e08df302f437c470f81b21c3a6afc48b1abd4fa647f810311bd4026804800300120eba9f3ce1f1be208d46f253e58646066c18e528ba7ae185a491c8f10202282a02bc0571c3d24864908922a407372c11a8dcca3c70ca41968b389bdf4a2c0594ddf9b32377c6d44de381e2055a6efc2371b2d30ae9018def1bbe37bc6f14bed865a478a5c1cb8317da0c9c6154defa40608e411a8dee9bbf08dc6ef53e38b8609c2178c1b105e2136286ec10321ba3f4a646c4ab095a32329cbc103272d4f862158fcb18594f7e07d888ea6ef4ddc3ec528b814a0284039806f25154f7603680710cd60a3a8ecc4b905113aae13482671d55461e039807123b1159630786130ac943de25390f69d4718cc08b91869c6b06a407d8ea29b0714fc71a4d819b024f746be82651b054f7613382691bc54f6e19886b29bfb0094008839a9bc3029405084c89b0336046f0826b1bf94f6691982e88adb16040ff856d20754f5e015802905c14f562829394a7a7197c2dd84ad0ead4f462dc8802a69312849a4849aa79f09dc1558323033602ca9e6c667271716049c553cba792093440e53c9805a055494753c784a20b7c0aa8322a78b01c403990aaa787094405393c1851e031c04253bf894e1d5a9dec2b90b5d4eee0b784a0a773249408188e2a76f0ffc24d52538c4e1adc892523ba4a648ec58a5001a0022a5a9dac5fd05c94b6697992d8a76703249ad5043a08642229c9c5c127254ec60e284f4a75f034414853ad8c4e44429d5cccb0ae633329d4c58119c54e9e23d8978a74b04044cd53a391da040c4b353a185ae090c189539f8b8e4e7628585aea73707fc430454b8c62152a820cf0d1d8e0bbc799423ba08208ea848c197032242420dac31b092a06d29ccc50b0baa16ba87ac327185a0d5c12090f4a72f12ac7e95395855e15ba088c4a10222126a9c9c2010e894e469c6856ea71f09341915067802a419a045c03d01154e3615a91d4a71707fc3a253898b9214da267c4cf22994b7e20292dea5ff17548a6518d8662189c2bd92ff231a40ea73bc19d1ced4e1e31c85d50acd4bfe10e92fea70b186c33785c92301480e9018deca707012c0278db8836f13440db4cb78c42170465b410581b206040824fe1807e3f829c0c33105b20c328e4d1c906453b562e3825106420c7430984970b653956202906c988b311476a8e548ddb09ac05c86ec81d30394074849ca5d301c415992e8988b058c72a4bc39e5e14fc7834b4f988a2f0c1988b4ea6ff060c05f86c4a6fb02ac2f384050d214dee15982608e7330b419387389e0b3c147818f2904663c32782d37b047208d4782537b9dee08dc77853798d364b743485377a40a46ba9b9c4f101a613d2730c69d090a194a454cc2f115233ba72ace6102b6395200ec3ef00393b560af8ed4a6df4dc49b78ab2a6e34dc49b98aa8a6eb07fc0fd8ac4a6e715cc55753718af61604681536f9a1615dc688536d8b06342a386c28304191ba60db86e90e194dae6d9812f1c194da66f5812f1b5d4d9e04e8418a6cb037408e42538bb2094c2d74259a2fe09629b1c04502154d862998212a6bf45fc7dc535d8c7a164a9adc3f308314d661cd802902154d5e27a90b787ee42da9aac6270c4a2d629a9c05f26a3026c0578418a69f0fcc3bc534d82ae4d060099340a6970b641875349833a055a9a3c1a100bd4d16023802d0726084a9a1c06900ce394a9a0c0290735406e015802920354cfe2e38e36a67b1a7427c42af83d20abc802533b897200e404e8f88a19b4c8411780ef21994a0694090bd832605da3dcc05f024e026c85e400b800e002c3dc4f83855a41cc7c144d787e20fa426b53198b8a4c62930c04b009a0be2006c6c9001a10949305339897e127299bc2b7045d47e608091f8a1df12f4877849aa42b127425083fd070640dc9474745a42a17bc3a25215a42a19026c3c1030956361a28cc4230cba1db428c8e58a66b116c72c4213808e084a999c4a71d31309e2338c26a66303dc223532f8c2212742508391258946168c28fd8a65b0f4c24d532b895a21c297bc0471cfd03ae23092f72239014e029928f01d600b2994c5450a7a3cea993cab1264b16ec5424fc78c5a3f1c3c64ca98b7e32a212ac2550492007a991c19102ad4c860f6822ca63f032c27c425d80e20abc05941f184ba09640f885aca63b0fcc1668085002e00fc05383d4a63716ac83553198a0e16ba98bd3050e754c563af874ea6273c2c1778f308fa3468c3e852af864a4aba988cf7106014c3e2859106a61b18ac7e38678a617053c984c615063d43e6307860d029e43e48905307894a1d5a982c72726014c0e0818844904b1834412849aa6030b5c18752ff85b20bd297ec13d0f1d10f6255843ca5f704ac6ee52f985b20c9c17a52f78f421d7c7d752f5a20e094492351078b8e441a943c12b25e9491634d92868bc71a842f148218d2e20827eec5c924893bee32e8efa8e1f012c38746f582fe3f72001c04b0005133e31b84ce803b151437a801ca5eb060493047c789ae1f1c7ec52f3858a0b0c0594da38d32368a8d2c41705ae4692978c50d1f3d208631a868d05722082977c6390bc21a3a873d0e70d254bb60819032a5d701141cc52e981a640a2973c24906414b960e392dca223444432052e385ae4b8607d88a4a5bf0ab48b852dd8682) (ReplayFast.packedGroup 6 0x9841444c378c4e2dda50ac9e5186e28540d48986a86326244a481ad11e950be47389dd036227c2a0ac23104560adc98c5411a1de50429dfc3f102854d968e3849a9597056c91c4abba3460ba24feca1b199627f468546cb95762b2a1bed34b061a4d94365837c9b230cc46c84bb78efa18cc5db4fc3a51a3f0a9d8c50b277d4e6e0699414a3eb18ac8fa53878b024e6a98ec0c926393e6e0138f9aa21b12ac886531b8d424ec272ac68b1ca94506285938684a7143c129425d87e6450202ac3ff2635009602a825c8033009400c44c38d32130a9a1c06526851e0e32e8782a43316e490c45498c4a1522a16c197024901ee095807a9f37004c7cd45e58b821792381c5c10e054976096925c8033004400c4ce199b633828f6c4c723d9281e2558a068c9f03143275365830e4d92371c04109770e0c1cd42c186ca19ba05cc0b90581074e25d81d30dc550ae242869d09e1048e084810702453ef615a822e93cb3ef40d581b113c93ef67de8946a8531914a13c7a10ef61e8c28d54258f2a440c3bb85ef2371508e25785428f8f12c43e35421864e5062a0fc72105e9507619287f29f571854306927b092a3eaaa0dc7b1203e4d2a9edc1c106f14c1634d9304a38312c49ed503da07a0fb2843c6371a5647bc843922c8beb440c31f85f52381479625191e4a8330b643f952058c560ca482592051fb103be242844681c7038c0778446a03b1a8480e8f12a82f186c43e541587f2248258bc46f162d504e37e9238a057011c8155411a6e61064278443d820610f2a07cd110b9e3452376c2330dd950360c281830f7d502e33585b30b62184433f849aa813131c24f849b0336183434a5407893e126c86c860d0c2249ec34a91570b6950167b580b3098e4de27b5c4c50bb637fa139c077095a3dac13953bf8baa43ac2da85c70f7932f60a792a69963142c287826098b7170c9df4b27997a11ec4c049698b6616b415985ea8e932c9c3a48c5b12d211b4658439d888a0e72a01c21d022e0be294ac117252907ce12b81f2a8030cf49ffc5d50f954ff602284451f5a043a8a7d1e9229d4fee297858ca7f3121432d5305a60a1a429fbc62720894fd619e930524f54fce0ff93f08f2f198416c8796a7e31e6c334877f0e3614729f7c5c104024ed63bd87130a3b4ed428e4e4b89f617bc72585ae900b201488e4e2d8c1a38b29f6c13d27413bc622e8c449d733bc477f82ef1d7149262529248a7d7053c1a849e181f604044f053ad8aae4cda261c6390986177c34653058d360dd41b992df0d1d0e760228f110739099e03a82671ce14b861c58f9ea1630ad485850b9813a42e2491c923020603ec4b652cf818a022241bc4ab106d4aae31c8690a02b40543484c1b864e0cc460d451b8f2a17d428d472b8b361cac18650d38b8e22ea01ec03d21a54a5607d8135259e2112906c4c123e13db65e0857f1ed9373e23991029b97372c6e782331b99083e0138013041d45ce33090faa2df171c128828ea2db0cf49665153864e06a49d651278bea3dba891c029002e042a84dc10101f6283264fc07300aa0adc64f509580e60ff48b7502981f628827ccc66b06e53c4e35091229ba348346e84cc785aa4b825f7c26f21360b925f2c5cd26312f1e306860f0c72300c5f286370c3e18345e38bef091e111c8de80f70a8d2f1e5fa8b97178e0cc45f2860d198e1e3445587c308b61c4c7898446998f2e5c5e3833117ca1834663845b0896111c07b9188998f18345e38f99172d2f965cb8bc70c72187c307860d19ba300c6638be505b20cc47cc90290f1a369c3e187c50e261c8417a8a8d046a40ba814c33105b2187c30684af0896127417b813d260a1c7a7ccc3311f31331e306860f178e2e5c66e86391806118488e879f1ec6331c814878c998f2f1c306860f172e18e460184af198e40a61988bf4998f183424d8bc719ba118488e879f0e3a2e5c66391530b9a48f410b929e9f33447445587a1095e1c9c24e813d26013df67cc9266998f18343078639178e2e5c7be8c030ae240ec3d08727198e2fd27bec63701311b5e17b844b0f19050636b81409c930cc416c811708de3f5a6bbc2432701331e3c78331027a449c4554c4f865a331a622c423095210d2601d121180630c2620c2d523f21e847b04c039cee4a525e3c6391a012f062bf85229267068c26449318b8e09442d94921857245ca459c10d24251b5605e86d48eab2484498832d066224ca3a5c0ab0bd60ffc2d946ff818e09dc8b646d585321afa02cc55b00b119ce2e38fa2875f03541d743b38ce622ca005c74b00160eca2b1c59f0cdd03ce07880f30ac51af6058822a8ac7157c2b1861687df47746bb43b187de15141d843af855a40a2001c003075d0f368bf826080b30164116405180a20334059429f87163df202cc059013e00ac7cf4143853e1bfa004c6c50d7a1d5436a83cd0012050a5dfc23304ca1e4a5d5d12b26011ba684a835503061ba22a7c5530a9d2d3e03f817c969b17042df8afa967b11ec2408cbe95c731147244acd969e300c1938baa95972e94620832717f92aee55d8b4d06622f0255dc32d06522cea4a5cb4f065a0ca459e493d927a2aec566833115c524f69558acb064e2b5a498c921127a252a490c92112612d2e5e38c4e93772d2c1988bbe92eb206c4ba4913922603ec08089ba9227)) (q (ReplayFast.packedGroup 6 0x1dec446851a98b3220c213830b0c3a0e4c1ca9279251200b430b8155265d223e222888e8dbb19942fc866305ce1c4c3b889f118d6315403b81a904021b724f2c0090cca197c2fc8c1512ae511c637488f9106109c30e86af008a223c0a78543233e3f541c182dd18b1223e21380450d5e223c6348635001227946a08883084e0c2c30e83832512363c92149e5839a197c4ab8c6518de27942348d4898d318d42428a74911f03dc21380090d5e19943318d431f2e34fc25f86990f5e4ce48f68199287e116c1808d5b1ac634f4228888f18d134fe4418d430616109c30e86af091e01141c192891a7e053c2a18c591fa934fe2478d3b001207346a4942f207e34fca2c8cd69a87109c3578c311a8312840aa93629a3b220c84e49e593ca31ba62cc883251e0c8c344917e94eb220c25f87ff273606d2437cb5913de4c0c62c43438baa4c3a0dac4bf227d061e1a185dd0d1d0026a5c84bf110652e4357833d251a1a6c7d584c5098e29d463e886f0c32500431a87cb2642177402f8415016602d40048321092e434c855858d041a35ac6a08d551ab20bbc9ba8a42801342b432f8661058e09442d081b51fd212243a48d711aae35b46b78d431ad2013415083e500d6061c004486f8d5e0cf463e8a750d36123c69d8d751a3a17142c48f8510dd347668e8fa29a77256ca264be584822f9263ec65f190129d6357833d14ea197c34d86390d1e17546404a75a9721abc7d5865f297e186431a9321268e480c6328c7d14ea2d844ab821d022e34ea901c8830d3615c43e6833d251a12247f487cb0c6a131c26285dd21a617142cf9405041a467c53b94c122e201449018c7113ee06ac4ac54c186ee032c61554bf8d36197c9b78c81297b186ca5dc5c50cdd52e63578825904a49eaa5bc5d5237d52d625f869909e9511ea2382e6a967171c33754b1891e44e2357c66117a1136e35784daa95f220c3a09121049a51c2a56c50b0baa16bc33591bea95716343e6484781a2211aa54c50b0b8e16d43de9002a94f03dc45b54a58846447aa51c1f51cb1528679b8f0b0a8a3d2280cc6a12031527e257931aa93b0c0c1b8549b86064912197c5c70b5d086e16c821b065e0bd2a4cc61b0b923e029b5c61d213d4da66d882331b5d372e6e5936b025e4da41198db0a92f3984242860d088d52569018ddca92717247f4549185aa2a3a78cc3271e3230b281ec46720794c4e27092009d8b4c4c762548f888a2ef2a46c6370cad36fe28585d51b7d21760e0885ca9171854a38948984ae0c8a95ec0452579521e2e3825122520c843048613034619bc3409106a7eb185c18d8258a4230cf494693f4a0b713141024ea7a5ba4c12631c6230c4e293a2b2c6130c1e18542b58c630ac939962d685b305660962694cbd1081a2f82608d34702523dc2355d05b05ce17e42ff8d288a13304417c415f8a12078429b411d8d5604720aece6502be05747534e6587de056c732488da4223452037c06f111952166b2936da6da520e58e8c7729031614554536d990a4db4559547f84ca399aa3ec3471bfe0d4255dc43d02062aea804c4a918a5000e2269009000e000a72dc06500d6396aa3dc46119a551e659782bd189951de15e8b2ca8eb01a4032806b1ce951ce30b9471885e10b4016546f9766312c1938c08a8db11842398a96a8d7287c2dd8a02a8d300e41085467a18202c4639546593aa25a29cdc699053613d49cd84f0a8c724c41ff9106935f12944d75461890611ac4be545f8136027425f83470d254bb69768cca981b19743308c0ca8bb33d467184b11a19516e60b89f728b306b4638467d89be027c04d867d0991144e2e38513049e16ba26ec4dd0829515e1288fa6a8ab12ac08184cca87750ec50184a71939514e0aa80f5885e03d2373c0710dcd51460cd83171bc5274e5ad8b9307562e120c4c9d30312276a28fc4fd03fe147a7b2c42b1eca383a75dc04b009a3aeaa27c4ad095227b24aec4ad12b92b9e573890f157a4a544dc49c39e9a4ca478645118a220f4c2da48f5a136040c47a45a38c22168c250458f8b1e270a755ceab07dd456e8ad8348a5bf1a3c96f869098e7035420e495ba37a31cc234895aa81f503c68d4e7380d2019473951fb8d3647ea36ec6dd02d551368de897f18d211fc66f544b8c1e184c2b353158b8216fc57b525583fe47fc2bb92549f63117c7d8931507895126970856e8a3f15dc28f54478e261dc2a22c47f027522d645a8f5aa887432c8194bd597da2f52a20c5d521d550962bf85bf28494c5e311857b0c814a1e19486fc9fbf333c2dd8c8e8ee31dc439d81b1250e3f7a957cf011e4e08cc7855287a55e13628c4d31706b1363e28386168d9b279c07d89488d570c9c16c86270e3e1cec3d0903905ea0bdc1ac8357250e02f414a86aa823b189c19382d923120b9c388871b0e261c7480f87ab0e764a7c9a5903906b20d5c14a86f501ba04bc05e811d0d571aac3664975825e363a37ec3590dfa40ea40dc81b12ea03ec5074ec9980a16ec5f049e997c216fc5fd49d58bb243aa4e9c18913a9270e9b78f468313274c4f483311385061e0c481871d9150fe9b981c909e950f633087f4a05340a44cd543b894a12b450b5439864e4d2a4e9c329064e274aa1bc78f02b6451a90cc2d703fe4862a09d413223927665f5810313b150d60958ec0a867) (ReplayFast.packedGroup 6 0x4452567c635110b010484a44419d3a34e2204c3031e2505960b28415072e102408484410c723e1481f848f1a764dbc7a98ed120ce31bc7a888851d2e0f5c4a68c53022e2d5a442cff91c8111061cb842708812206181837888830594247909688130e5ca588165831e0e5c30e869b0cde16dc20488810c3e18e444280f702ca116c9b78441206e2bb42a38ace910b071496391751b45220630e869b0cde172c25f81b50b3e4452220cbcf18f24d542a34409872e063c34d861d0cde220422d84090c3e18e45e88c8526de110407b944291031a6c0b2444191024b1a204c61d0d3619bc2e381c50812110425f8da3036a44541fc91c725160f52440c285105f0c0c80c44098c3a4b1c0409094831f305c2048c71031e31dc84e89588823490c8cf4409872e41ec0c741b9829e150c8cf905b290e1de20c7ccd7072e063c63b8c1712b22bac5e487af18e220bc2528c56831f305c1318cd7072e31dc64289590f5e31c424081b1110222140048c1318ae4e2c25292651f1e06e474c8297082210240c78feea0ff11bc62947af884e1eba66bcc1720fe31dc66b895918e2427631a86970012304c62b8c67094a11a43ab8770a12f18742238109212b406c1cd507f99ae0e5c83dc48505f535ae31a8d6b22992b3e5999179159d40de3a28c8499af335c1808d3b091e164c9b68f46a03b06649404fd58ad649bc7dbd3d725c1335e25f8cd69f2b184430a944895db08045764cd78d323e54955869326de162481083011e663d2c79d8cd71d8e017c81f8199037a05da66bccd708a22f2c1938b589f2b1a64183859312aa0d1c04e82b50556018402b8a769ef3354c622907f0165255605080ad12a93a9e0cd92909cff040c8c549f9a79a4fca4f7c9f908c227ba412c4bf104938d699992c921ed37be06380889107220ca4546e791061b9a037c88300dd363e4418ea69aeb220ca394d6f910651c26b6c883242135ae441939a9ad3220c96f4d639106456a091c8830245356e441901c9ab3220ca024d5791064c126aac8832129354e44191c29aa3220c97b43af91060eba490c8831241353e44193ce9a97220c96c4d4991064f226a2c8831bdd350e44193789a83220c9a24d3f91064ba240ec883103934f644192f29a73220c96e4d3791064b9269ac883242934be44192b89a4b220c73f4d21910640da65ec883212d320e441928898fb220c9474c7591063eda637c8831fa9077644181dc98d7220c83d4c65910645c262cc88322b10a76441829c8dcb220c3724c459106443a618c8831f2902ce44180b2805b220c0164429910610a260acd1d220d304e2df8c5697a716e46404bc98b822baa573c4bf2672341c24f4ad99f2e15ba4fac4ab095227aa4f9d113036921e60d480fb10f120be004882e93cb045c63349dda1b2127a4abc8830bc60ebc80c4955910602bc9a891c2927f00243fa45f1a30617c487d490f910618e4261937891cf07fc27e82d523d63482447cbc917a50986130937b05621a3a444c46118cd1b76441930506823a9c97993da8d5f16347da46658a1617542da45a781921062288c251248e24c225dc883072a4f2a1bdc5a506410bc69858c30801319740048c8680f74c4c89c400998fa002422d818700f631c49658c6080130bc434b8619297601ec630837b00f6002463043ed8f961684190400987da1abc0a78009290e319c5758c7718ae2d8c89d91a318890fb603d8c6105e21abc34b80d706f719942fc85f713ee040c8d342f198fa0bc41bd863907d717543e793191f2e4f521bdc3eb05e2141c2e2807b06f61f3a1f5c3eb05e2171430d867f0cdd0fae17886af21664f1428385c500f64a9410980470b2214da1bdc59122790bc603d83968427220ca38932d0059061e34c8165897e29d43069410827312fc308860b0936169c0da40d78e8e3de42d2874080f7220c35781390d2e47b4447807b072a059431a8187061601048998213098a02cc0049145039a00ec20a82f10576035a178c009111e04e48a286af00f6010489981cd072a011c89c845b02ca45bc1f5837b042612bc1788009111e1abc03d8395008e01048998139228a073489c845b02ca45bc1f5837b00261a5c8f681250c6a03ec69a86dd19ad0dee49f88e71a7a2552178c66513ba0bc44f842138c6a109c30e914d1ee2081488a85a728a2185a09cc07b001200ec1808d2480f71abc32f807b02ca04e4641863518b104e60b2865f12ae002460a888f2272116c35786650cc644143698c7521f22d8463289f5022e06a409c41658cbe255c447913908b60024357821302ca1a5c31a89e501f627d40a788890a85059632f888f2272116c0b242138cbe223c89c845b090a05966328c8318de0fb203dc883084e223c89c830b0c3a1abc03d85c50a0e0e4c94486170c6a427c247407b8d5e1874213830b111e144489c845b0012199433184bb073600ac1bd8383070232f48d59115094212fc0cc813d039a123c34b8635030e08ac20a821300f60fac48789f3040203ec6098c6b24b205924f9c20112a9243e10089f287d72b644878ae7035226e203dcd371a5e35446a78d4b1aa6351469c83eb07ae01ea69ec2011c6a34bc03b894c8a23220c31c850b0baa185c16e82df251239fc288831b094112ee2e382510cde12eca054c7598b21aba637c65f18ea199433187a10f46))) (q (q (ReplayFast.packedGroup 6 0x462c80d825f05c20e649758617008210840be9183110a470c2488e6a994f520c2b88ca6a01b04341f75009958e273c9328b72994f2aec0fa922d0b6e329a55dce591576197c5d64ca7a48e317c5d689cf0cbe403262fc62722be492c32f8103143d2b966538477111e520c2b890dd16c62b943b0d0c50ec12b9623b800908c21c6c8048668911f32042de8aea8ec3118423b922d0b6e19ac80484770012116c33487950e361cbc3b0881501ee4b0409e8c5f111e2b9262fcfc922ea4b1a447c63d18be007c9d0888ea1bb329ca41857108ee43740fa800919022bac90189f6a1bb11dc004922d0b6e27d43ca876121ba27da653ccbb194e07d488fd15b1cb224ba55dcabb1cb217fc5d68ac7139e16f4255911e994f520c2b8922d0b6e45c492c8571245a16dc8b89243038a45c465d85f10c8612a43d08b73195a2bdc6538727249635dc07b920117c12aee72c8abb139d499603b810307dd49662f89247895612a45015243a31617c290ac5f7086948468318676a40716f4a2a500d820640328f5c24327c13f2e422912f111b04ac7ac442b8c7a22345d08b1f17f610ac7e58d76a3b7071400f51c7872632f28e1c6610cbe2b4a8dac611097e4d940da50afa3b642bc34651b39a7a071c1bb4043807e010c0be51a78a0a47bc1c0926ea34732042dd8c569987197c6618008952f2a5c63851939ade126a8c5d18b256e33128c5c4a3257545c632e865f1a2d4046808858519022f441218aeaa023404451c515b820211ec7f6515994fa12b44d5511d895226a287bc477152515e62bc8a770af631fa2bcc5850af22aba84bd46d212d33668c98a3c9983345c2dd8cac996b43dc5494a978b0a2a8a545c4c109ed29ce08189b893d72a2c4f5846714e52a2e239846119b215ec54b4a73998215ec54649eb996a15ec54549b99372170c4f54a7194e2119c53950fda1fa0a3277ac61303ca14da402d11d0f561d0c3d087270652201477a904a9fa312b43fc4cb39fa24e9c6594a018952280288fc103223d25ae4c1847312d545462df9306991712b46454c7b8cc231ea89fc4a9197d443e0dd8149236507c60f885b0a20b4d341024111884e044287bc4a3095229fa33ac09b0ce9437e0e08176a13b18742138616a12f2a2c2338a8c98eb40dc63a490188d6120c4804bcb88de120c5e541238c22048c22348fd895a23f283dc5690ace10049785037808a111a818c4a925612c9ea3d8b26a0570f2488a4eef884e3bba7e9c84924ed09ce2e182729fa311bc230896a9f0b40bc8a8904a9eef12f424d85e3079e0f448454f538bc2177c0594f51820e00b2777c61d2055356e32e865f1a1131ee32f8bf898a312c4233818c97734db45dc49f593ea513c6284bb996c605945dc87a10e2631dc16a82e503fe29da60dc3031e8d0416095810480f701ec2a14b6587a616b21bec37d1909290e08b82d90662290c3f947b586623d8c80f87b50f192d7608b930c94871c7c5218fc68f6b12bc3da4a43895e1c9c3dacb6526950df69b6837d02ca2f445ae8a430f6a321a5b2c13d0409290e5218b6496bb059463d8b5d0f6b0cc43da8da7114b04f43dfc4af04091e5e350903086fb0df464247938482392a28cc103116d0df66308bd1183631dc6ad879322ca22242c0833105b2188432188a51fae1e843cf81010e4e1c7428c837d253d1e4e60d8889066218848da87bf0f421e7c25787270e3a1e3c9c0813d093a10843cb84fd09fe4e1c8bc8793253d356e63b8bd11836290e9c38a42983705946434bed838a1fb46ad931a97ab527c6d34bb98c8240ec3138b6493df27bc4f645d78bae17640594b4597aa2d145ea8c1b17712f565ea832717da2d9256ccad921d523ee47d811714e13b468bf825e979f131c7b8819b0409200e0048427120505965b1816513ee25644018c711793319c49fc1ab08d24a52401cc7717920e5c49f8ed112b22d8c31a84851cc252ac2b88a7710062f3c9ff8c809da305947688e979d2e27da5e7cc67064a0cf45e894190e3e1c9c9a5813d179d3b465e48165190a27dc4ac93df1ad311bc6334c13a6fa1a3a5e4c93f0d363b441cb493f9ad20bec6098d6902ca3d440e68c7713ee3214a2d8c7112b2120449f8bc917a60d0c9b785891ddd3d460b28c131ad21a648f684bf287d304e0b280091ea22f4463b8c7112b227dc25382d701f6304c7e94f519ad20e5c74cc699084e44e499c84bf1eed38d607493629ad3305c1cb8e990d2e3b44242816508b600246b4945b1c6a31c2768c5b71fd13a6674c848e927f31c42538c8526da24fa74ccd6908b60e5c30e80090d3232148e28fd121f63a5e2568c569ad305944fb4bcf884e4ce24f8c9f1095a129c62a49f193e212944f5418f831e1a4a576c09f015e07220c7c195068d05961cb8165031e10421f6c04105a1063e0c78165067a0e5c30e869b0cde2f3c8b687cb1ee231e457685cb029e0fb2576d1fb067a4a34576817919af051c69e4c79838206ec3738c6f829e0c825e7c165031e526c0c781c5091d2bb619e828504fe47ec0b78320959f437c1ba48858d360d8c6b4416582ca18d41cb8acf072e11144424acf884e425a442c165031e0e5c21386350c3a2b3c442817c959f4d0483390cf0c3a0704567817b15da18d434d84c500de34e497787cb0bba145680d82e10a292bb631a8d43252e) (ReplayFast.packedGroup 6 0x49dc01380e7249d1bbe9009133034a020426c84af295d1a9e330865f167d140e07c85028d4b260c25388ee8a071c7408b87f305f2075c15082250dde1a9428184250d4d330e04d910e994f19ac1454c99829e4522649c4c30d3238042f08d52988331046174c8da0622dca645d3a91535038e07181268327017c094819306e911ee5bf847b125d317e3138a4891d312a44744c1d983a2e8253ac63914e93076665898f1882338a505c69b067a4aaa4cbca1f109e265a2b9cba10ae62e9a500ca0b191a2802602cb91094e27324d8c9b1095a2a025dccb6d095a27325d8d0e706ed2d265a48a52971344945bf4b83895a286a5becba10b02294a5b5c0e526c52d9e5c6846f125d2d861fb83f928f92d5e3128627170d2d262bd8ba6967b2fac5c183291691258647784ad12c12cce16a8b409627491c64784ad14191a060cd868095d3185430791d528952b3631386231739252e4a58acc8acb18242b24ae58cc2197c5304a0988e62f9a4e5c9cb1411200e311880295174b4c89f8c989413322c5044a0b991a282a538ce5912b5283e5c9847316f9281616f945292d72cf44b549ff95f6129458d495b92b6129c2568b6a93bf277c50784a91409277e25584ad192526be60e84ab0952277a4d4c9af14fe129c4d449cb895612a44ff49c5837e2a2a47ec8fd11bd256e4e284a51395240e32e865f176123ee47d8b67095a271a47dc4ab09522712444d15909564472401c6250c4e2e2208ec11d0af11e76004915e8a8f04f435d44bba1fa0a2a215c4ab0206482a176c2d5272d097e30591b4823b151c215825f0c7a3a742b8811d177214147ee839527120e4c0fa8cbd266a2d8a08ec42b1d2e151c40188fb085615c4282938903ea097c7ee8e9d072a10a41c980090c3a04741768b63182e0b5489289030e221c6c3898cc10e3a1eac39d832d207229da176c6390986185c7cf8564823b151c401863d11f610ac12f85050ae23a741c9938903ea098c25d8889182e449472c871b0e261eac4ad811d05d912ee0fa8a710f3a0c9425d4a7180122d845ad8b5716b216ec3f7479d8c7a0b548928e590e221c6c389879d14e21c743d5873b207123ee12f8547100617242158abb13e210ac2a388030ae214149c481f5001223ec5b14abb8c3a3e0254bc0c5051923ee892871b234619a2444c00916c22d5c59985bb1019200e21587af8c7a2ee22a3c25f10062b942a387af04be109c215863d177214145728547098618e42b8825f0c3a3f54401861703da0b8467c80f12581151e54b88031112151c1bf80f7029e4b02444c547085622245a28a9705aa189c72c8c5f232208d447d480388563a5c40148899112097c215863d0a8e2b9457486391576187431c84c30c7a2ee42b885051faa085c20483251626116c74c4b138c4e317a574c25f15ca22240e286a10a8e2ba4653845b1f924d3c8cf4ae98d42301422d931b1f920fdc20c935101aa02745894ae58856097c31e85470c4e34ec247917724952aee1818d6c952f10ac447cd6912b12226215825f1006151c21388890d42223c22d913921de40dc3bc8f870941223e55d89f6900710ac447825f1006151a444c42b0a8e2bac313842b13e2223c00490fb13e20024334871b24ce29c22a3c42b16c50446088913888571614480842b0b0a15c444485052712528c529442b8b0a24042a3842b152e161412f8ae90f5e294c5338ab5065a508c45549f5897e2b922a3c585120227d4215c585120216145298a970856151c0e28ca786fe03dc9004547952e10ac9318585104a2a144d98fd1156910ae12f8a9715d218742bf842b0ae2151c28291c50c3a18f4602863909863f5410b8409064a317e8c7929e980b07141bf80f702fa460404e809b179b031c589c3510f2d151e54b8ae9038a47145d68ac71682151c32180f70f4205dc39393ec8857172c215909f1a192ba6931825f152e16144448505150a26cc25687f9156a18e426184bf15ce4274572d45105352aee31384ad198e259254bc58514a62ac46618a97150a189c992847d24ad27d62c28a532022299c9f08a6293df4afc5c649559576498c5f08935894a457a444c57f290121be064828c8ec32ba470c425fa906141412f876118c2520c282825f0ae21d84282938903ea2d8c6d08e588ec315c49c481f50b0a43dc72c8a5284bf097c630825f0b0a2a4a176cbcd16663dec49a425f84be1d84444425fa906097c3b0888f10de2d8c57582ed03f63962437c63d12aa21bc25589ee90df2554230800910dd25564fa89548ec3097ca4185710ec211dc2c2948305db15c417684a9238a190c3d087ab0e4e1d0c5298e59249603dc9608c2315ee053c78c8be08be3007c67d8c39172e2c648f58bf485db2c4c176865f132d0bb61768627175a2b1c2de85f09577198432f8c0485db190c3d0875f0e2643ec2db922d03ea0bb23b0c477157607d491685b7248e46ac0868c5f2011097ea41857115ca18e412f8477111e329c5b190c508ee00243ca8fbf0ec1431623b845b14ea4a8a653c477001211844fa886f8f2a3efc4374955801217c212fc25f03ea471488f425f994e2b9434d863929063a742b8922d0b6e097c26191c5236e190c3d0875f1cd612a45b9924b097e03dc4aa8f789cd748542f8425fa90615c49168fad254a16dc57286390a0a186c31e8e9d003e)) (q (ReplayFast.packedGroup 6 0x314c2338c5488af2c1c9338a9486b718f42c8432b9ff2430c14841198656046417b42478c72088e4fa8616843712fc7004141884e47dc10240dd81ba05045b342198c4e197c82241b992be11ac4a6414181ba336c313811d027719043d08713246d037609d8bad02760474313863f0f421c4c0dc890501ba499c48d40dd827606e44a3890501ba23cc08e86270c7e1e843898141260625ba0a0c61d027606e44a3890501ba0474313863f0f3e1c743d087130be2051419688ef1332172484f811d0c4e18fc3d087130c7a0c1409d81b9128e241406e814511de172489281f50f561d0c50a81cd1dcd0376131811d0c4e18fc3cf871d0f421c9c0ac822312720b64193943925f24f8410d82f70dea086412380dd0281088e08e86270c7e1e7c38e87a10e26088c4b787f7023a189c31f87a90eea1e7c38e87a10e2621142f881451882258c07b832d0c3617242548999213e1bbc4c342238fee04742f88145064a26341c983951a5e093440e41b9837204ec08e86270c7e1e843898996837306e4111811d0c4e18fc3d587430f3e1c743d087270e2604ec71d845706b62c0c9338a9088af449408e84570be2499c4f14457946e3c64530435b823a189c31f87a10e26211407b81b900f6007a11fc219277d06e631e811d0276189c31f82230f421c4c3d587430372172430d879f0e3a0c1411f85f106b60cb484f8d16847f04ec55841b9823a189c31f87a10e26088c71d879f0e3a04ec11f84570be20514196832717f206e4684445784460474313863f0f421c4c31e8305027638ec11f8227108a03dc3cf871d0e4e1dec5538a83227250a425292291326228c550423f9992051454842238276311a0a2c1ff224904ee0a2892f027605145a8811d14a62b1c32287a70dee0af40fd823e8277047422b8223028a19143d486d1139e06a407d813a8447051464681450d5a088c2e48457028a186c84f811d0c8a1e84389863d060a2ed42138e5b241a04943668b41069240cca09832928691b362a1919f097a1de2356cc29023a19143d0865f0eae2dcc2528b96844704740a28a5304462e8222bc14516a1088e27f85b903fe088a0a2c457028a1b3408e86270c7e1e8438986ad109e499c4df46cd828a278408e89350c4e18fc3d087130d9a1ab42e4861b0f3e1c7442785f1065a286249ac63d060a189c31f87a10e261b340e68eeb105706a44f346ad909e26ca0a2c14508af278408e86270c7e1e84389890708ae499c48e44579292241c30d86270c7e1e7c38e87a10e26172422b909f133a0cb42f8c627224a1ab4119929e88af262432f89650b7624d20a2c145023a189c31f87a10e26115c2f847eb857a2c3a2f8ce3b1526140e9338b0488af140c22b814513c2186c2e4909f023a189c31f879f0e3a1e843898e3b1f95140e0a287ea88af051408e86270c7e1e84389865f1c763f7c8c590fa828b05142818a230c7a0c144f0811d0c4e18fc3cf871d0f421c4c422926701ee115c587942100f62b5222bd1dd2926396c89c812709da484a0a2c63d060a0474313863f0f421c4c415884501ee29dc54d811708ae0eac29c814486b7449442281f501ee0d6a281ca2313c20474672811d0c4e18fc31e83050f561d0c3d08713224a21140fa80f706b6007c2f8850312a90d6e2e4901d23ba484c0d28ae106b5339632f8aa3264a2ffc5424a2393c2288c6724ae185764464157828a944718f4182861b023a189c31f87a10e26299c9338ae10b92427c6268c2f1c92288c2138fe9178a137c8904ce59a1e30e432f915f094a308a4f0c9e119ca04744c786270c7e1e84389884f1435404672d8adc99cb27844c7811d13c218f41828ce3022e164c58b8ec693c30474672494180c23fe401b92d0919f233c4f089409dcf0d6c15d823305160abc7735009824e484a753c14b1d4e358a7f8c60d05353bae2478eea991b24bc6468b7e9607246c71d8b0291eb23d484d89708d9b1b344224fcb99a63f2c4b84fd59eb240d48974d0f8b76308a672c62722c531066648e3b131930ce85c86e4985316ec5b94bff894a4fda474c4ab11d12c5e02f8199207e42f2511ce1b0f722c5a3f5cc411851140e19387ea88af1e84389879f224a140c42241458f3e1d9c22b84211fd63b0c093805f01da05124c9cce51326288c08b912f0372343a511cce5132650845ff49e793ce06c450b4a19a13e288a477ca19109e263241ec8ef1fe220f46194fc99d3e52ba5dbc625176d35262f68d48836f02fc0db49f58c1e27d27cdc6a11f91396e0148f9a8daf019c72d40e18c561b5a006c0e100191bb614a86ec9a6b4b5c69a4fd18cba46126e7c4a31b9d2c4634e8b109a9f01b46a74e518b0e421a6a4c663224d331e3138cc684cf0aec13346e9817a1ba2649d28d1a91301e2e393c295a703149c241b7830a06da029d28d00a52036330880c92a717144a9400f8b8e003a509ce5126852076946881c8a0700cc38e82d524c2197c28148a3a19e284c0d284eb09c2228c7ac8c930a86301a509c17d02ee3fe409e81992872484c900893893c70c9c56948ef93c623bc0d88a129287120c4a14f958c1a3e527bdc0991e8d27d630a89f5267136869bd85689ad302bc88244438bbe363a1c3c617070e110c975494388d6250a28dc11d0c8a1e843bd87a30fea146c63d4b3f867a304a4c1c14f2402) (q (ReplayFast.packedGroup 6 0x17142228bbb1fd213b490987551c250d6e06e816106b60106603804122dd0d6e06e835b08531b1c56c4225801227c43fa416181ba0d6c1d4890915b20b2431e82ff15ae05841128a2d122e11dc2f689da844b03741d4835b02c23eb4952890915b20b2431e82ff0b8a141c9e28ad70c36089488c8061007602746b78d251432283c2a993f50941089632287a10ebe245c42a416181ba0ea448482c90c7a0bfc51680dd06b60ea44848ad90c7a2b5c48b89a7120203741d4835b12122b6431e8ad7122e269c17f8161082a26a453c8d5d0fe9058606e8161088a2b5c31e835b0752242456c86450f3e3d8c48b839507260bfc2e28507278a47745dd8cbb12161f3c1e4822503e62812112c7df1fd213b490988fc82c32b5c31e835b01ba0ea44848ad90c8a1e843938713072a46ac16482ff0a723c0478581611e4e3a140eb84290dda0892485c0dd072a0d6c1d4890915b22b5c2e684292422242a2a7ceff1e0e08cc791442987260ea428393c50c36320c0f984290a9d28b68ee911883e70b740f9481583f6494a23bc63d111219043d087130ebe205443889a708ee2a524edc88910e2276a40ac667145a11dc539881490ab22247358854945b28b42e18a7c9467170c64e8a07140510f621e89be86b70374136c35b075106264df8ac7109e24720b0c34923562b5c6b08f011d0a3cc449e8189146609a413680770fea2ddc5f1884502c243fa535c24f001d29963d587430f421c9c52b8a6521ea29aa0f9c3a9121207ca670c48d19c249fa69dc5bf0b822afa4dbd315136d3366310865d207641143d089b7245616fc5154ad78ae20ea408e4a33927a06245a385c31a75276e52b8cd927ed26de51985c31501242e48589b714d6295c8a98a648fbf190c3d08753208a1fe433089db15ae1f7c5f1446b915211ac5a24f3d9e7a2aca7bdcf2b0516031c1474f73a95a124c33242cda59e0b3427c4f5f87f20fdc3494a37946e38a251dc9b5150e01dc51d4f5b9be608cc7044a05940a00b279ed47718953cb62b8914126e12b6628385c50c72175456c4f2b8bba176c0594f0f8cfe283a784c3e706ed3bae64785c316092ea65d48aa89dcf45fc1304ea98d360cfc9774ea78c4e0b648cb46c78baa0abc9cf86c69bd32b1c2e18b72848f109c12f82468aab17542aa89091bd1317e3128c5e8aab15542c94e498c2216b2674c5bf16e52ea62df8a84871b0c141c6462f99d22e3c3178ba899d318c43198ce894bb1714116890902bd245e51c85c31509245648a89168bef18fc88187a10cc217dc3af843514b938061a08156995332a45964dfb923a170c4b24da18baa283a511cba1131e045c671438d891e288a0a8c38d0d2503d60a880f49b0f20842f34aa19542059250ac933210125a6305860d12d22852684cd0926824d22482c3ff0d191686115924d120908567b982150d1d135e2d084d69953170c6554ca5898e47c2607d409280d2f2e67a85bf193925fe4bf895896b3120c2378bcb16b230b46074b659d563aa25a6cb4d19492856795834d0939283e50a80711a3a2d94016496985720ac42d747bd880a25a2363c50b0baa18e43de94ad0b5e42c436346238c46189c50744d7a6be1a3a259cb7b09522db20c6c4d7096606325cdc5bf0cd126ee5cd91e31375328e6518ca8994b32942e18b2295b716fc2e08ada9b0712a490f49df905236824d7d20d01650d3e18e93e5069d23ee4ef88fb135d35a680590210b5934ee9958b46926f32ec32087a10e4e11ac2418981124e4e0449b4a6d94da36a2207c485081e03ba5ddc199268e08122fac5ed0be9275628589d522d216ca5a3cb4706620cb45dd4b47966a0ca45a34d0fa1c61bcc0d0849c9a134a646b4877899cb053c62ac42d07a6128261ec0b11f992fde62a8d0a97372fdc61e83271735337e04e809f0bd533263168677283e1f1264ac65d1ebd31562df8caa98a74f041454c47a7563342620c9650b7e263a47dc32d11f52fe631b848e976332742398c8e96cf16941914b07a4da1272581d315163e170c65043cd85120a442e383cc95c3164c9b68490959741dc6394aa18b121d82248c4911ef50d4604d835095234d5c27c4a838552475253dcd950466365a53ccaa3081a2a12536d2fb1b81269e5368a79134e4cac53d4225a3c2089414a8f2c94c334e45d84a379b820bbc6fc497f92fe2622511c53d1e8d242615793ad26310e6e023839a8a7b14f469d4901920224224a2c945190125fe20689648a7f1a7ca46453da37a25fa29dc53b0a7a14fc79e453b9e1214ec78749e193c237cc29d8dfa94333494855474b8e9616ba2aacf970aaa1f3a50ac5af0b6201cc68e42298452401c1bb49e39bee486c6f549e18a7a360a4cec8032205266604e80ad0395215642a8a94921324242368a9c932f0fdc27a498b81aa435a3b0c7611c3d25fe4c5847f08ca25fa4c5c98b08da337a4a2c945190d264e2068caa930f068c83e893292df0ab42f3496387563ec24aacc4502e925360148156928f109c0a08383094124e69358acb206524d62df8870883f11f48a3841f1eb5246e23b8d86920b0adc34748efa42e2dea451c5b90b762db23fbd4270c811f8e33093f68bf717ec21d47778cc241122a5c5010b9e152a28cc2d50a311bd63bb87e28ddf129482246ad9a5e3a9c01645f18be211f42358c948be3) (ReplayFast.packedGroup 6 0x190415387a10e26172430d863d062222f4030831306d648fc0bb436b917a0184243819913c60dac1608ec486230ea448483110d450c4e1b7836d22310a9e03a85c90c3618f47c0831301b907de56b83c703ee3d7448541f7878e0a9c0fb92630c4e2b5c8e18b051b9e2c621e3c07503ee037456b863d03120f1c933890b0e361eac81d8b26878f18f403a81f701ba06241538ad715aa0f1c597845b06622f521e3c2a703ee470c9318af7160a12a48af42a780ea07dc31480dc849b071480841f78c7a0ea448483c703ee0bfc16491191f5a4a9401d8061250a28620fbc3c70c7a01d41268ad70b8a189c30d866f0d3619043d087130e4e1d7c93383d9054e2ebc0fb43d995de2bc45688afb117e03dc3c7813d258107de31386410f421c4c93387a90eea1c9c2ca82a7094a2cbc56a818d10c2203c9c081f7231a050a153c88f15fe12a415343c780ea33940a792eb258109362e2861b1f020932153c871163506260e28da3131620ba0b0c3a90b220e541c9850712124f142e2816103120b2415382cf14d6070c03f91b100590c4e17f8507075224242e2861b049a1ccc195909f0b223eb495282e12232003c15388470dfe0b3c0be8387239e154c875424d875224241648188823f040c8dd8d7b0c7d01d603a8ad71626047c5bf89cf0206471423d863f0f421c4c3af86ec823f01d4589811f15ae09346678fdf04310936313811f15ae093432087a10e264c0ca35424d80ea047c589824d15ae0c4a126c24d143d0c4e3138518849b2b5c10c411f823e01d45b189cf12362dfa0b0c5d50435047e313807502c22b5c30d86410f421ea438987270ebe1dd408f89fb049a01047ae87df13b219cc1898faf26062842189cc8f18c2283466994371989093603a811f13f62b5c31386410f421d7c3898f5d049a10f47358502849b2a4c98189b2823f171408f816083130c0c516415b819a0a4203ac18900ea30ec03a81890be22b5c31386410f4201d427685c90c7a0e54629818925060c4a03ac07516e601d4276816102b62b5c32287a10f3e3d8c39385c9072a314c1208393044a32b49c08be1049a325c33c8325192508962e4861b1f45056e03a8189193901d656b86450f421c9c27685c9072a314c03a8189078e256c5cb815b044a19143d487750f421d4c206924907b212bc815415b848230a45d689cf16c6094420f8b4105ae056c45a43c795ae0f7c2aa84a5078e1e722aac63d031213b42e4839518a62b5c32287a106271c9c50b93d306250f7e56b86450f421c9c27685c90c7a0e546298241031216ec18983c719020ea4128859117a24e042aa8c86878f19143d38751081a0f1a189c24119f60ea4128859117ea4e042aa8d0080eb1adc53b847d14a613b435b85c90312058403a82c515ae189c32087a90eea1e843898845150a105430d89b314ee29e48a3816321e2114c741407595ae189c320818909da1adc2e48291051601d41208313150a2b5c31386410f421d4c4d4822514f20f7a189c7a10e264c9442288a91509056e0ad831291531ea43ba87a10e4e26cc53b8ab1228e029c0ad90ff14c51ade0c48aa289db06242768ad70d6e11f45b1847d13e2002431393f70c8226e43d08aeb18b617c235bc1890d6e13b456b8b9708b6189c32087a10e26499c447893689db23ec5638ad7031222a411286270c7e1e8438988fb0d6e13b46f7841511fa50ec57b89bf22be2114206841f02c634ca454cad70c4e18fc3d08713108a03dc3d487750f421c4c35b88a9227123ee56b86b7121606246f488fa9217189c86592668bf319043d0871324ce49c44ad85f9208923ee3228fe511f513b635b818915ae242c2768915126e205461d4937926e11f400489f127ee2af249bcac30c4e45dc44d4915882a19143d0871311f650ec58c8aeb15ee1fd42068d7089db062427686b724c60ea41ca890912163ea44f1490b8312105435b8ad708b619143d087a90e261dd445488fb11fa50ec5758af7081a116c31e87f50606357247ec189163123ee0fd926712b6326a454c45b031218f493183a90b22223c6f4926715d62bdc9248555161e12c4597488f9bd2499c58c46b7831226a456b8415122e1adc5518a7714a611f453c8d7127ed1ade56b8189122e10544d481610c7a116c3228c5f0f521dd45518a77150a492453c88710fea45cc2578ab51ae6298c505859083130584350941715ae471444786b7031207ec93382eb139e03ec497488f9366223c07d8906911f471444d8a5290ab29dc52989b30906331a3efc8b711360b5c5a0475580c2032c1bc46ed908a0b9c6bc8b7e8d8f2e5c5fa87b51a0110f67758a330879153e20287ce89db17c42e1891488d75184447435b92120c4656c859082c30c4466d831108b60d6c06e816100820d2456b863d08d60bfc21391390222343c7cb8ec11e5e11342358cbb069219043d0872709da09045ac893712a113b62768e12862318f406e816106b601041a48ad719760c4431f87a10ebe338447d8b3d1f5e22a223bc8a9168a0eac4a5431186b632ec56b863d0c7e1e9c3a887a10e4e03741d4890905fe109c0b0804108ee1b1c1a490c300c213b404d8241160e04f437683110a9e298a376cb4513760f1c2068b4719591b1e2478e1a89db3fe4861828888ef18f417f91dd1c36037431e816123ba0d6c17f80410692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e5d4814519d11bfe310865d00ea1e1c82280750082089a363ca1b140e332a353ca85270e07fc9178bde8c53109c684456d885201d42b6861d1c86089c31486a727162a12353d38b10e212b44d94629994218747218b830d4d15b603a86c70c5223d42b646ed8b7e1d5a363c0751396188432e904518824ac466546b7a70e2f82356c9e925da286a314cba90c511a9e310865d044e4112346cbd7270e29f2314d38b111221c22fbd0f302f117c62e388bd014e45bca318d4f0a31155630e8e4286a302741a845539cee13221a8c35106ed1466128851106424bd41ff8cd68a07171c128910727ca175c3a544ed93d21ed45d0442980ea520c21444b38fae343223dccb30ff110f66248b1e885310f403a847b085226dc28c8cb70cba28c45158bff144910a603a843d08f610a45a681ff272635244ff93f0885301d421e847b20761e8438984290cba27e223dc47b0a06146223dc4b320761e84389847b09da2bca23dd03b0f421c4c310865d08f6170c377923b224a2e4223dcb15094a154a21ec47b00ea146431e83030aaa10f223dc0750c7a11ec0ff83030b263c0a23dc47b00ea12ce5d28815164511ee259863d08f60c0c2aacbed1e26406422d85f088f7155403a863d08f607f4181935d1e0511ee30e847a8be30c9445584af1316178a2aad03b0f421c4c03a85f120761e7c38e86a10c7a2b1457982d5160615540e2830312322c2ca0e83748aab4cac4de44b380ea40ec3d0877b0aaa445c81d87a10e2613b42e1887124ce12ca2aad03b0f421c4c2aa85f188524e2a2aacb0115e612a42a9cb0310e1146651e93931559140e54f8a81094a3362276d26716d9121e23e9248887b26dc81d87a10e2610f49f788f9133e213c512447b887a16dc7c044579f7a4f9a21ed03b0f421c4c4388bb912c2213c8fe443386060dca214c1451a75107e15c837687bf34948c943d983f63bda1c2c6990d1a439427b436b932e13e2189cf5b1bcd07ce7cd90b7263506e61e88f9e830f06e4241907e82c34d440ab413b9496129452240758276058406e838500ea526430d85c91f46240c1b540758276058403a81f3030e2b5c00f86a7070a30ec32287f5128e1e8409e872706262cd42528b3886d72dcc4f78b9686270c4c2528b7127422afa189cb9527422b0a0f9cad700ea04ec0b0863d01ba07cc0c480dd176a2d046e180f7062507ce03a816101ba061c31e8ad7086632ec5bc807b05a6529a0b0c075030e04ec56b861b0c7a17140b081f306d60f647d183de87b32b5c09d816116e62e5c5da8b6318761294206923509622e321b5cde916e62e5c61d8b41094a50f2188c69b1fd10a9e252887083e74f1439981f306d505862e2861b213e171403a861b1f0218f40c3816102762b5c18883d9054e003a1ecc075030e171430d8f81062204ec5638b41176a2d8c4978b51090620121c2cc2917590a9e1208a41147e371c52b4187991a04ee1ec8075054e03740c383850c3617247d18efb15ae189c09d8399878e4c9c82243858b9222f40a792bd128e0e641c28d3487bf109c2e48fe9278a1a8c65283df1ef64c621efd3c5049e0bde24782f687b301d4153818702762b5c3139263003e2b9482283c79546129454242a7854e0ea41b7c63d06b50dae1ca8393197a00b4222814b25810a9e56b8075030e04ec1b586270c821e8439382a686d74f140a78ce5257a320c4418c0285ef0e548e3418785ee01d40c3845b01ba41445f6418785ee116c0c38ad70276189c03a861b0b8a19043d08727278a07dc15342f785ee172430d8075213e2b5c313863f02763e0406e8733069218f417f8a650656458470942a7956a0a9c53142f786d601d417b80dd15ae189c31f87a10e2604ec31e8ab1247e07143938177027a28e49d0843314c50db6181921286d70bdc56b86270c7e1e8403a80dd038a1c4c1b5923f0627330c18992c686d748fc9004313a30202745e64311872a0e4c9e281f31ea21ab20f9c50703e50bde2e2861b213e2b5c313863f0f421c4c2e280750c363e049e281f70f561d0c3cf87270622449438e83130f6a0bda189c2d5178a302c7ea893a8623171403a861b15ae189c31f87a10e264f140fb87270276245c2fb8a5b054e115c2548a8885ef313478c8b2e854f203c5f2938083ef3e040a78ce5213e4af463e8883241a358a09dc1f70c4e2b5c09d81f700ea0a9c17b80dd15ae186c18885c929263e8c4a3814f0626189c31f879f0d8e0dac65687b517c10dae313863f0f421c9c252836c8623189c31f87a31216007c8e19263163246a457b42f780ea0a9c06e81f705aa189c56b863d0d4207143f6830306ea40645f683250556116c31f890b29261e7c83b898b0e3a354c17b84af1b4e062448f42a78c7a01d40fb8161237a18f403a81f702c20ea42c889090b8a189c56b861b0c7e242c3d0879f0f521c4c3ba82a70e660c447d184288623105436394b101ee111481983031a523d02153caeb15b22c6457b8b2f249212c458741618b8a186c7c0816083ef07dc1538f5d00ea07dca0b82a70622186c2e480dd1f460dac1e3831386de0a441458ff910520c4a1e3d18b15ae189c32087a10e4e0db677d86271136457c07b8177027a3b243c78cc086d7172445e941727ba053c95292bd1ade34d2188c1f7054e3d7403a81f70752242456b8627282e) (ReplayFast.packedGroup 6 0xa1478f8e8700d200c405b9070861b01d407581af031a062419e833f02761a6c434830d0c7246fc2628d39117a217403f866d092a0f32186c07501d606bc0c6813b0c7a21a40c4833d0d360c942c58fbd10060c341878d3920b604f41cc86410f421c9c9808a62861b03ac0c48fbd0c7a01d40d7818d02760cfc19e830d059a089c1d88333196a425c3fa43b18b160e661818f04861f0704440430d859a07140da8da3097e183424d86091eee0f549d982c5005650ca166c5c7117a3e8c87686031ab1062609d807501d606bc0c6869b0c7a10cc1618189059a1a6c17692ab0bbe131c3f08d4a85db179c9be83ff080a444a166c075027618f407581af031a1a6c21982c30d361a3c3068693098e131496b8d4a831304ec31e80eb00ea06bc0c6869b08660b140c48e9d1e5606ec82941898b8e1a6c461868e827704ec03a80eb035e063434d863d19860b342e583110cde3a74176868b061a0622176c69b0b9619bc74e86030c7a0c0c6ab42cd80ea03ac0d7818d027618f42ed85d50bba0bb4192833d08820c3c18182cc861f318c1538641116e1e8407b872721be28e409e93ef061e297a186c30312ad0bb631e85dd0d3610cc16581c120a50b367de858b059a1c8c782413b80ea03ac34d863d0276172c188866f0c0606d40c4c3030132357a09dc0eb0d3601d40d7818d198618f409d833f067a3a7418181890d1213146ac81c106f201440638179092a125c176858b1c3d0bb6a2086650cda135a166c58b08ad062609d80eb0d3604a431e830300ea06bca5b8dff0b163ef43068f0d1e9a3b1c7a5849b20163cec994845119cd04ee31e80eb00ea06bc0c681890d362c0c219868f0d2618e42c583e706064d1c6b38f03208248ec9ba8a4902761fba10ccc891bfd06be34d863d023a4dbc79686390baa142c157868f1ee616bc336938c831b06bc0758075031a08644d48ba905da0b3418683338cc2298a166cba913521a6c19e8247059a294432f830d98be4112166cba913520b32176c9a900ea29349fb86610cbe297c0208aa6843303ac0d7818d043207fc6a493cd05da33a49f842ed81d606bc0c68219049b07fc929421980ea1e1c10c824d044e31ec176424d80ea093434d85c71fd10bb65ab904484331a6c19e8247044e1e1c5d082191a0909363638cf4831b06bc0758075031a2ea4126882505da2b94314888927ee1e5437a8bac85db2ea434d85c70aaa222462f863d05da12fca5b858a849b2ea44d88a4d104a189c3bb8a5e831b01d40c6824d238a19043d081ff0e2640bc4f4938a85db411468f866e831b01d407581af104a2d5c32087a1031a1554314418d8e26272c35691950319091e1288ed50d0906be0d78075048e2c0c9c589a927262894166c6270fed091e0d780eb00ea093458182ed059a091c4449393144e1f8c51242ed80ea2c0c12681af059a4e4c5138a351456267c33084ad20850b3603a8b03271606ba153c2d505ae28fa0d7c075035e2d5c5548b030bf22c7a123c61d048d096e12d881c835f01d4581824d035e297c4d88661208a189454c41af80ea03ac0d7861d0d36091c03a863d0b1601d458f8ca11742286c0fd8077121639b422d82cc849b209407541af97422c7c659890a831b275c5f38bf108c2047a075c075085203ac08e818d096619741768581054e09343c781af078e0c32153c0eb05da160403a8429096619740c6811d0c7a0a9c4d4878f035e0c363f78a9a85db01d407584b30c7a01d421480eb023a0a9c0c68cf517f62df41988c2719150a9e74e80a704a20b149b7850b261e518c2eb823f9a42054c190418d81d6047421480750c7a155411f84b30cba06342c08b7d152626cc5d482ec847f171c72188bd105e181c3a5418d885203ac08e855500ea272c0c6847b1752188408e85550b2a098c2bd8bfb0d5a2df46658a1b05ae1c4419881031ec61c7480f8fe7061a4a7c11f8d90831b10a4075811d1d3a15c403a863d014e0b0c162936f0a1624c42818f970ac903ae0c680eb03e64e2c55a41f38b7e32b20c6c0eb00ea3432075c18d00ea03ac3c781f3054e1adc54241f3831a03ac0f981af97ea4e1c55140eb80ea32840d784a501d6063481d879f00ea13b443841af83e601d467a40eb831a07cc310865d00ea03ac3c781af0d1a373c37f41af80ea1e3c310865d0dde197481d87a10dda24d49e68a8c81d707cc03a8a8b199603ac671418d83e615b42148075049a089c0c686210cba06bc27f88cd073106be81d87a10ef62ac40ff8522831b0d4c650830920761ea43ba879f0ece1c743108cf5119623244c7945d094a12046d3889f090e063426c8773054a50340d7937f0d861d3439a833305aa338c5118fbb05f2116421283b0849b171c053916f117a01b404085191a42518c3098d1d029644a20f9c56d08520934350863d1fd220bc14281f3088a4b1a126d03b0f421dec32e824d0ea217c43ce86ed0d4d1e76549938703fe48bc5f4475180ea17c41138ca110e212a466545f18ada10a42e38e43117a181c2f8874b858618263f68f77135d17c631e882e849b10a42b6824d0fda390c30486050be11bfe5ed938714fd1bb625486ec8adb01d42b686ff0e961d443c7c5bf0d6e2ea23a5c78710e22f2c62084810c4227a49718a1a8dff15b481d87a10e2610a403a86ff0e961d46438938b1351)) (q (ReplayFast.packedGroup 6 0x18dc2c385051ca20e04438926e847705945b182d514ee256417d8aeb24ce1c4438e823b116a31fa11dc23b182e223c5e8863516c6059417d89590d2e0cf43478ea90baa3f0c412814f18e22f244fb42fb8d2e186443e423b96c605944418aeb05f615c42c38c7f14ee087411d42fb94ee1f3422d888315d60bec6308b63113e499c638871923ca319a441c6190d2e21f40b242fb86a60bea11dd267057a08ea17dcb63111e2f4434b816512b20bec2428c710ee3319c49f89f71fd2524c2e2801e88eb128c08084750ee21c4c3af8882911f2d8c0b288b70b0e31fc53b869712b218c410e82d702ca223c388871d115122de53b82d7061218d434b81650c322d8c4ac888f0e221c7463386330fe6045c19282f9259a085c10e87f523de31fa45ac21d0c6222a64f282f8911f38ec4478c60913f0d4c5b1863502ca499c0fd82bd16221c5c2b885870dee3d5463f489b8d2e524a447d19929262baa444c1f5016d1cae198872a91070b9c2ff922290e312e4434c0b121191bce3798c3e90c30ef46cf812d1b7119b6336898e90a712fc21391391d3242cc8909362908f1d0c38d872f127120f61818a3b1b0920be1048207005920ae7048e33046e37ca078c61703ce03c46a845278a4e0f0a40ec69f06ed20564f381ab105630e2407c66b0592411c635828e900b161c9c447f985020372123c69b048d1fde89486131261084602382108feb3edc7cf47e3821a3a923efc7df0fc624323a6c74d0fea08cc7ad844d1b611fd66f3844d1b5d1fbe0ca81971ee11fae92f87eb24ba04c46d647eb92ea364a3f1c2bd12391f7e15e894887170e2c857474d8e9a11346d947d79b96278a3e3d06323bd1006270932309390a7e970829f08011f0654d87bd8fd630ba332c6651f2e36fa3dad0c101aa43523cec0b120e51e4e1df8e228f1f389c6ce812d1b6d1dde030805b01964cf23b9cddf0ee61ddc0968db3046e36c23bbcdf7046e38323b9ce41025a37023b3d2a9063d1d4603080cf263d0aae15587ca8e9b3d6c77c474b9f7a4cdc3e54735a11a3cda391caf7081a2c62385c3f90bd51bfe20290648deb161c32a46f395520af458f4401880213da377cd87229905760ae8ed702ba397475046ad8d5a0dd225dca9709751bb62e28f808dbb109c30e80471a451b1e3e486788d6f3f040b546ada0f20dca353c48707991a3610088528d130fbc755826b1d6119b610081ff11f118a6379901c8c4b19ac1bc45f98cba1f022faccff132632122f8c427160d17be127856c8bdb1c4c39384908bb7052c191458f8f7a16b22a4c58f237a15222c7c2810c7a145c1c6c593071915b642481b685032c7414045498b02145c5be9179147114763068f768a333fec1ba4457891e163a1f0cd5512090e6626285df237d0a0e31e82828623068c0cd8fd28507145c1818ae0850302dc0fa851905020a0c18885b7237a0e643224283816e07d414083e10c8a1e8438980b703ea1dec22b851c8503146428b8481016e110c31e828106220a0c41742818886145c24080b70c7a0a0228cc0b703ea14642a484571ede188461b45498b7e32ec7b745198bde17f438543e187c21d12281c02b118913b67158d2085030714181915d0502406226bc1c5296912468198adf2601095e12b8d2e890f0a1c8ae407b80f6053c672919f0212320c5b34481841a02da23dd399055e450222cc4fd0a91095e12b881c848f0cf412344438a2e110a22bd25319d1110e22b858108862a1222bc24d03ea494c12681f519d21d12221c24d03ea16fc221874487630b5c5994399a76a1e82126c075049a328423d8075016e09345ab83990f0e0ec431e84570602073441e8d4688af1e5488592bf21f63efc65f923717210e6605b807508ae0e64259869901ba18f425f94b726dd0e6603a824d0731115e22b84ad00ea093422c83b10cba1fe43d88ce309020b541968460890301d41268ba088f7093403a8ce288c33d8c38e80e0876301d412684571742338c1d88c4088b302dc03a824d187d115e12680751435088e30e842704be088a193cdc706521e4a126c3270b020934674938a864f2a1403a8327088715fc3d743278b7e02dc06e807508ae1d1422184ad1342037c02089a3064e237c4d681171d4d115e05b80dd148202dc4d284ad0b7e4e4c9fb8a290cc2010452c44438b7e1fdc2f785ed2335109623e8424885319743ca44258b7e17d4a1243e18b7e2ec21e3c8e912ba23aa1d8c46f198d0e665ab898f0732338c38d846f1e350e664c78a1b109e2e82199c447206e4d62166c5171945084e35089c4809718ac8e0400d809600320e9c097236506de74f8212835f52a4875418d8d32517a0c4c62b0f8d04ee71a913881d7253484540b781d601d40d7818d0276062419e82cd22ce18f405b835d058a1a2c343834102b219c41a98e9f06660ebc22183e10b163d2c7768f43030a13440e981b6859b062407580b70d0e04ec03a81af031a1a6c31e8869059a177c18186dc859b01d407581af031a04ec31e8189016e162c345833f059a179c1ff83f9222a178c186835f09210c3634d8880816f03ac0c4833d067e0d0409d8075035e063434d863d059a396c092830d058a459c05b91bf098a0cce8d08d38816f459c1ae826302b2162c7de8e9d1d763bb46b28f031e1a3d347638d3d0cde0a8c0c083e104f2) (ReplayFast.packedGroup 6 0xcfc34c84bf06824ff47bc4089897e209434c80b1013e02bc0448da307e63d7c1fc872b13b9022634c8399015e027c058810f097e20940e289dd01120fcc1ff929707c213c4349860d08020d7c1b18027002649343b581b3049a175a087c4bf104a1a64a0b8905021e242424d8213015e0fcc1e883ff02ae368c34980270026193c1b1925b07860a22109c4bf0d322094482810f1212126c3ff82132966180c34882e7036a356469b85ab058a368c0648fa6821f241425f88250ffe178c0a48903067e147469e9019021e18d4181410f897e043c3ff85e3120a0524481833f0d32209428e8f791a7a40648e581c506061a6430c8c690d4d043e26b87ff097e178c482814912060cfc34c88250a3a3de469e90192396071442486070c1a109c72187f5090e123408783850512194400a89de8a3b14745b04213897e1a6441289051212126c1ea802902ae4c8c04d8213121e2982484c60d085e38043484905897e1a6499c849f0432181c21683ff29660f52481c6990f2e3d7c69e48ff898a0ffc88a48fd9e563052429c1f500e9214680d924081cf187422d869b10a2039c7f485c510a63a6429787cd0a79214e34d833d003e476c548837681cf116c0739138870f47cc47040e7872a187422d810b01ce214c31a87cd0a4a0e1a429c45b10a614f2454c5871151227e24694b481d703ac86c483d884e44b23dbc89f12460eac9d147699ba604ac6dc4537808e14da387c2351afd196619d83768baf446441e453b8a76270a22ec6591e05047e255811e88ab071c0df8ea9098602ca152c5d7261d060e2068b72817f18ac258842308ba197472f94a50bf21edc64a86b3030602fc3b483e9054a1c3c22a48fb912a403247cc5a702f11e4e0d193ea8e5751f4304c60d0c11173e71487931c4916062838931040e08249e383d3005911be1248339064110f610e88bc8657408c19542438a02173c121426b83324d1c13543d9841a10f458f830707b110f621e872b0d1a11bc9298ac688df1cac9c9843d8e56083421e82ff16fa0f642c09179120e11bc64543d985921bcc1ec8aa88e570b2479e820d0cb20c1c77b42e7897e06d415c829a854f0a9c173440b845e18e48ea42d98d36102a121c5bd04860b6439546258cd62b3c31248eba3164112474cbc31e651ad618c925a87971ad41e548df80ae241a135c973093902e61358239053202e2466c587072d23162068008917f0ef400448bda3ba37c20afc15f21091e060a782510f0117be2e38291202602042f748b783ea2b5a45ac637091922a631b8652913f39fc4a780fb13d9223e18186ac910726ac07d88fe90fb28441d58a1c902b2054a184781a90e1d0235bc66b00fe4ebc5a745fb894e03ec42781ab0d6d0ba617487810e3214843b185fa90e3186c376437b95220dec1a8c35108311f6e29983968e9b1d344f147b18b2652123d7c1170f6219447f587af0f7238ba3d8cfeb0f5e1ee471947af9d9a194476546898d122d923b8c015217d1bd65d9828117411aee1d7840509ed19e60e080b28b1f163c24d4659a4a22aac0fd8b208973068c62c42f18c6e1962004c009190a12e43d7811d0ae20ea40fa82f0897300246428b630972321c0b285f380ea07d492944b9801232143d78009190a40ec3d08713097207d48928b628a1341640bd44b9801201d46424461855e4c6217cc6691eae4112178cb6308d6396211dcddb206500262308c7118ae04d463b823b190e0bc400491510f860be2230c46113ee2d8c16a82f112b2213c388871d0fe6319a230cc6709722f445b182d9047604d463b8c570b7e0bc464380090a12318425484230f6211848c1450997a2290c4ac44b9826a12e424284108973319c09a8c7718ae002463084231b06118c4ac437b838a1a747cd931b15220fdc40e8d21029e03240bc42f1826a08ec6438b6306622f4425c82f106f617cc00f42f185e20dee4fb84b915d608ec6438b6306622f44192813518ee315c74b807712b203ec35d921d0e050bc611d8c8716c60cc45e8832d182e0c9445d82f1029e0dea25cc4b916c629dc09a8c77028a1c6c004850917a63a5c33445098476321c5b1832d21a6305a25cc23b190e2d8c192833117a231bc09a8c770476321c5b18a77028a1c5c3bf81ff06622f4412887db190104d609a8958881f18dc37a40418e66010217cc67918cd04d609a8c71081e2f4411d8c8716c60be425c832d182e1a7c3b844b985aa08ec6438b5d18cd0be65b1823b190e04d46388c611f8a319a17ac62d05ea3da43c641358d3a12e463082f918ce08ec6438b6308c6040416a811723f21b3c38f81350fe644bc0d2832506ea305a25cc2f918ce12140718b63022e1ddc6da440f85f208ec64382d709721a745b18c6706621fcc38f871323f2211463080f7081d12e663882d70476321c5b18c6706622d7217ccc67097231fc11d8c8716c618b44ac811705f22bac53b82d5043a142493342f996c6256408b84b918fe08ec643862d05aa21c417c821d14ed21c62e484b90476321c5b186190d621f24438894523ea383c6388f81182d21c686982fc89732d8c31b85870a0a0bec1d4880518ce469c10b895915d6320411d8c870c5a0b5408b82f90e3e1c4c39391f9109e35dc63089f717a2398400f42fb85f617247b385050b0e18dc93784b901620adc7cf8d2a85f7))) (q (q (ReplayFast.packedGroup 6 0x72a1c3c2d5183221121c2c6271f7e1e8c89288b70c810bee27e814503fe15dc43342b785f60ada1b0c10111050d4688c810686230114891810b2482149467c43018cda40ba083c0fd15462a140838009081a241c20a91dd1536294c5dd81171b750bb63038f9485cf189c9564041a78a01020afd3ad02bd0b1e254843a82131a8408442b981da049a15bc50510090a9e401862e853b0c2c8c541d39d3e0f7a08cc6330231042604d81d281fb00f455a80fd14ce294c14e890681fb03f455982b9152618747c08281155214d403a40fd81fa1214083c2b9152503f654d80fd120e20b415c8a93020e525c3e680f7156a097c52982d514c60a9c1988ea2820f4c6c7cd9347038a016c3f584271c6e04240838bed0c964c6c7cd83f70c320714350852f27f62a4447c885103ba0c5c40e40fd920e0adc07e80f7021a294c42287110e3a0b5454d87f3064a448c01e8089156a01141988c7d14c50ae654284a9120e294c16a8a8f15350ade42a8ab281fb294c4d98a9b109e1c643b180fd228a2a4a14eca9b053a2a4c15b87d90f8a1c8408b912e853b2a6c14e842308c6291a14ec2b7095e0a740d489b3034a0cb41a986711536045c135884905fa3b0456e8348856f12bc14e81a913662a6c2a18a4314c50a7654d832d053a2a8c23484b116ba17fc523429d865a0d4c3388a9b022e0a7415c8a63056e12bc2608fc705a6326215cd2391fb6508215bc29d06a619c4890814f0a8618548a4831f037a0c4214eca9b065a0d4c4d991af26ee1cec39e84af0ebe1e8c39080fd1ec250645498ab314c61214102869d02a650fa14dd0c324ea018212fc48526363e6c1fb81c5029e23e2111c887173104be1af8fbd1b9a37dc098812f1b2e413c6d8421b9f7a22f2109c69b24ea0ddc0cb8f528393057c8d341b59aaa4ec437f40418b0201020c6d479156905863ef8906827316fc2c181ff089e0512075c03d084e1a847cd81c51eee2a441a8408996d6451201ec03d027218e4111808901d504e601e81390436178425f8699296e4aac26187ff15ce066c7bc4139897e03a401e948f14e903ae2468a74811300f463488cd01123ed201ec03d0113022417e403d807a03ac25f8da302721bbc35785c51c6d054650e8575143500f601e933702a100f62c880eb1b4652d425f803d013612349ad9114807b0224180815101d6368c09c803d296a1ffc1d78161016612340678bbb2426237a0b0c15101d6368c25f82e70bba18349a7849a82a312fc34c8693011206d4306933922ae182c8a681610602126c8058fbd0a76344406e832f02a20f620b0c151097e45342c44151897e022434c8693036a183499c9157093603ac6d1813926321de209cc4bf07e60fe44f9403d897e03ac6d180e902a200f40868161040900f60a8803d084e043201ec18d027205444fa803d0c3218d430b403d8d3207240c684bf02a203ac6d1803d0ffe47b41d79457011203a444f810b072a0f620e4c4bf0112063409c8699229a06d4349860d2672455c98c832f07b106360a880eb1b4607240da83f9031907266d184bf0c1a126c891908a831b0b9c2f381b482a303ac6d18089097e1a640a8860d0c0618d487c849b07e6230c0e48213031a1062109c0eb1b4612fc306849b07e61a64343936705d9072604486990b8a063ea5983d882a31a6407582e7097e1a44044838501ae428c0da80eb1b460fe420c410f906210e2075c0eb01121ffc25f8699021e3dc414d86930c1a126c99c8199032205447958c9f26224dbc0c7858b2081063e06e8bb282a3043c25f829b0c1a126c8058f7101d6022406980cb06022a82087c0eb021e02240a8809d013e0314851818f18d20e5a0c7c4bf031e06d4306860b093607248838778839302241ec418f8112179ca2b83d882a3065404487ff097e054449082b907fe0d1c3a381c882a30654075810f011212fc0da860d0c16126c99c915702a202c4109818f065e0a2428183d4831f12fc044914d07b1054625f81b50c1a4ce404487ff0d32063c059410f81121ffc087879d0539043e06884bf0d320a6c349860d055a126c1ff810e81d7022425f869901d60344a0b90bb02a103ae04484bf0d3203ac24f849b03221834348901505ce06d48ab814f21562bb42f3421382de30ca075c4bf01d61a643498089036a183499c915726321de40c7c0b115da053c0c740eb8c361a641ff80eb0ac6179a087c7ff097e01bc4908ff1267103ae34c9417013a0b9c3069339033212fc41085dd20160adc15c82c70d321a1404480dd1a22186c34c866f060203ac0308f3d22323afc52a40eb81ba14c4a3788e881131ffc25f8699104a022407581c5037e34dc0e389dd01660a6c34985dd0c1a4ce4991802907a903ae08784bf104a1a646d1821304be0864349834102ae009c075915526324d0212fc2131b46022441284bf0d320f8404d825f296e03ac573425f84260f0ca5a825f091a088c343949c84bf12fc6d183e10426209413584010c36026c4ee809d0112179c2cf82c704be032406783c313ea043c31a8c691ee2185c08683610e9610bc24c9213254a35441c3911927d21a22200c4bf042620941f0809b13ba027404485e70b3e4dac1cb43e1897e02242208f71293a0f0e6d1810f055a4342109cda3097e1a64109879705361a4c15680d50c11084e04494b50ffe) (ReplayFast.packedGroup 6 0x186408580090222075447287af03320ae484c887d02ea4322088c009082a25fc4ca80eb843a0eac78a80eb1e9d042e0848571174e0224071918b008a00245bf818312c50426044810881c7044434f80e31152104407181110d3e22a46fe81232682419c01b810b0c960b8484e411182161a7c9fd8fe882174774044869f0ca618dc084c009082a0a6a081c29b0011038e071813a81d70ee431b855b0ca50396232800881bf48ec33681ab01bd038e213803701c601149a38089020e1a7c81b84470216251c25090d307fa06cc07291dd066642343a688a914b9039686984a10c320d74229859f20d21f2c58340e3892a40dc7c38446811304e407580890272081407580370272477402280e3020e1a7c081835f06d222ec12f88a9282e1714856929902121d340d9906101ca525a084c1eb063e0442081c0eb02721a7c27c836b1522106404e8103019204242aa94991caa0ccc30686530b1a0bb415791d882071a7c09c84f906d6106404e804501c64774075908d1522041c12f88a9045e1d340d990610206525a12fc13901d6109c19940eb8272097c07541398d3e04e40e28f9b06d60e942d392c6874b3c4497541398272017c84c9347013602bc84141398d3e04e4116c8a9072d04e609c90ad1efe44c209cc10d008a1a7c09c8923140208b41d2875106250e9662e949116bd0c4e2368da4845b28044918009125a25b416a845f241504e608380450626101c02d813900120f1c1d5857d254a12ac116821d1be504e601b831300b6043408386190fd60da4277813901ca0eb41d24139806e0434189805b0fd6071c083813921aa08ba255cfb112490c4e01b8107008a1a7c8ee92a5045a002414d83ab0fb60c4c1b48a9088ff348418f44799b1a1c3c6be43e79b2e08d46ca43a59056377c3b987b6870f0abc1f3828a8623203449d4265813a417a122c1fb03fe2c7a0ead18b127e52446624135a83217b438f4045820e099412280450d3e18dc3298587026a0c4410681ff23ba36540ea897c8623011434f86370ca615c4132861929662e349e88cea84cb011434f86370ca6161c6714245808a1a7c31b86530b0e04d48919240847b07fc2bb914e83ab03ec50841398fd60da409c41318b7e2e82097c23103d63ef418e41038a661632073d3b901f604044e340e58a621632022c12f026a249c08188450e2e1e143bf8ce70c6208741c38c670afa147c4bc80450e9629744c0854b12f5011601b91dd124e04c46cb83252246043402280e702162604072833118fa24ea098c6191d5e0c4478b4103826a04bc47680f7020644e44b3412f99ce04d411e8479043a477407b8c67006e04bc098823103d608b41d6822f07ce0ee418e802703aa027405680b102ae049c3c7938308fe38bc6de8e0d1c0637ac6e483a501b201a413280330d52091223fc0f718ce04b443084191b7504c66fb8131025a373484c8db088f303ec4e4423d98ce339c2be8135006e08f48ee84ab0ee208b425f821d13922e1423f81ab08f2376436783690e2621cc4f144bf8c3237e4188c64b062112ae2be86191b4a36a423f864b170a08746cb822f219a26643f5423d98ce339c2be84ab097e08f456044bfa1a62e2c26b82eb0e2e1dfc91784be89af07fc25fd499170d12ae6338ce70afa087416a93d903fe12ac34f941719c512ae16a8c670afa08749ec81fb161d11e60d59444887714d410642e9895207fc2df82e8827310ec4f14135826a1a7c09c86530c6e339a09cc69f0272071498d8f9b06d62a4447c8419103a02741bdc03d0f2504e6633813519ce161c1bd892712be04e44bc437b882a319c4a08cdd08fe38e42068c96826b14e4633837b026a16321bdc69f0f9a0cac20a81c50fda0dac1bd432ba3ba0a6e7f5821e826b04d463385390d3e18642e48fe906563e043a492a5082a08b471c8df7043a060c5c241358a721a7c4be81350c1a25cc329858d053607143bb8e37152212ac29887d685371a7c29c8c6712fa105423c8ac116121c8c10e847f053511e62be81fb171a08749199266826b319c01b897d0afa12fc23c8135047911e62238c670afa14e430c8ac115fa087423c81011d6e3abc3259320897f319c2be80f7161e08f60fd82eb0e2e1bdc11e821d171912ae7de8f0885373c5471c8fbd0535121e2fb8288826b03dc080851c806f12fc01b84870d3e14fc7c884d717422e3429781351fd613f42558bed1576043475a44ab8a7e3fac25544d789ae00da25fc037090e041c28f81ff23d112ae20a87ba87730ee41db802b0d7900de01b853f19ee1a7c7c8853f0b1a14cc2558ce7164a2abc004846503f63c02255c69f282e1a7c7c8853f0b1900de34f86570c1a2fb4255803729320cca01bc69f0cae18342558f9101de2fb4022810b004e4d84071853f006e08b40839119097e262c27c44bfa18e2e9c59281fb1d7112ae29f8ccd17da14fc6738ba7143a12aca488994890f121c25f853f132a0404666451d888e32e227ed0c30ea912fe25f84d78d3e14fc083821d117a130e7de83e706e512fe243846388c62dfa243c69f0cae18349984463820224ba227c575001110ee21d887b025a4da221dca7b1b310aae15682aa887330ac083440182da04321fbc2630b950bd616a92d5065a482411982f487c340bc5fa43df88ca17e21e1c33d167e47ec347809d18f2)) (q (ReplayFast.packedGroup 6 0x6ac8c588c11082002c46d88970cba170c3cd400b80d601943ac88db10be225c196862d0b861acc4bb87828003000403380690016236c43b886d209218ac456400b8002230446d84b111590006003806300ce01a431a869700024a5c005801d1ee2453402a8ee121462484769934300ce01a412e8edf09a2230202ac5ab042900760058001000e019c034801d2686015402c8ed3018a22c46aa405980d2019c76d806700d20b2476c835510ed01560008007001600749a192bd2146021a00ec6970c6a186410a85ab0f96124c9af400b8002125c7b8882103360d1a000c6970c6a001c30c8159011a000403580690016015402c817102de066c33786b9231610c4213862926be45d475e8eb3003a3ba202cc055000e1a5c31a861900ce01ac0348edd042a4d7c158805903e21ae4213918a80b301ac03380691dba001c34b861900b1015600386970c32019c03580690f96015476e80599eea19ba02ac7cb1ee2001c00586970c320564046800100d601a40b8816f033a19bc35c8f7523163acc77484310c5245d475e801d9e42134c082400b8d2e18d430c806b00ca01a473a86d7042a002c7b887cb092a3dd42d48e6480171a5c31a806500d601a473a82150dae18647dc935f03de125474892ff0716045474582c91c9e114473e87bd1045001e003800b029e1e0436b817923ae1de2005c6190016462c00e869704bd0076003806700ca01a443b801d1ca6446c72b88db065221b2005c007001600740bc8205032e17c2005c4270c3218d434b8bcf29663b9c9a19475092e4052003c619000e002c34b866f29661ae44a3918a804b44a412882df06420d1447e400b800e230443b889711b60024206800b065a217a005c02500fe0204033806b00d23b9476f8ee304f609dc158800b1f920ff40d18d448017002c1a685ee804b097420d8560800f001c34b801d9182019c034814f10ee236c4369135065222b439786c680171294033806b00ca01a443b88db11a621b42dd913507b61d6c396400782de1864a0b866f04fe1b8c20a806b00d23ba479086b909a62302001c0bb00ce01ac03480551c6e000c13f80071dba0f1c06b4007a67e4a640038173228a0e92003c69d276613da001d33f00ca01a4001934328ea0fec73984971cf2066472684511159000e1e380ef0dae01ac032933f1c6e09f473482791cfa1a740318e8f00063a4427a84f126e635ac0de8d3f1d2a45ac7458449000e39bc0f486b507663a22003c06b00ca3a2c0468093011e024411990e90015000e032806b01de1b5c99f8e3704fa39a413c8e7d04c61a748ab8e8900063a2c083806b00ca08cc11c8e6f1b12016474940038dae0674032806b1d1e001c73788290296000c1b584f9004a033c6c440038dae0234049808f012201ac032816d09ca50b41f78e8d1c9e0ef40968002800f132c0ac806b00ca08cc00386e91cc5001e36b819d000e00140358065038613943738e8d1d2a0ef400e40efa67e03bc94c933f01fa50ac1d240fda11610b424e40ef829e4cfc34e8499092e03bc86d934f09ed03be07783a481af1a740b7933d06d6169a02ac0551c6e1ae406b837d1c6e03f44658517082103f62e2929c81af38dc35c87fb0402035c07e829a840312a4100429b906a0a6c07b914481fb21b40338069115e07ec07e4055890a38dc35c805501ae12a43f3820182020a6c43140d780ce01a441d8865115e07ec40f40559c6e121410084e11c6e1a7401e814f01ae1d1c3a085cb07f601543838a1284030ccc41d814f040249dc44e85c51cb50cce18486b900ca01a425488390fce0ccc08085c50e06224a05dc0bb11ae00dc1e3c485074b38dc35c837d914212a444b420180ce019403482010e0622bc07b920110c90cce4c188628627518c15cc5c704a213b214dd12b0de102ee05d88d684bf1ae433741d1894e129440440bb8d3e186433788c10d72129444b40498a2e18f414087f90506187405d854929664d04833822d06fa15fc02484a50849012628b863d05021fe42a482830c3a52cc8339341045a0df42bf80bb0b7e01242e3927d17ea19043d087ab0ef61c9c3a18bc103ea074461a90f51725074605d85170c7a0a043fc85490506187422194b3084e419c9a0822d06fa15fc93e86410f421dec8dc84fb178e3a6a05dc0bb15ee0a0c30e87f90502145c31e94b32682419c11681d106f908b611686e31aa245ba116c2510b8e14443fb86810b61074614184270c7a0744247903683a3110c14085170ff2074464e847d20ce4d042e38d251a3a16b42d985cd048208b4628845904be0a6c5ee93e116dd0a6e141861d0ff252cc2e382810c7a5104351425f984a1754610422d983e2f649f08b6883d718f41ec41d58a26010e2f780430ad906ae2138ce5029e300c0c1d2bd190502ee140863d04c6145c1ec407d81760f5c1e5807c82b7483c6eb413ba0ba0a4209cc669208a1c6c8928572824700b4641938e8223111410f410b98ca05e2084cff902b63e22075ca69136a06b455240e38efa2edc678403781c61a7c1168036811324ac4c889190cba3df2022c9950aee263a01bd1dd01c6022408380450d3e1d2420a8037198a0424004897f125203ac4c24109a316105c080875d0e3a04245ad8c6d0c660b54a014109874a0c4a01bc69f006e0114083808901c604242b8864b0e92) (ReplayFast.packedGroup 6 0x1c9c34d849b17f64c0419280650ef108560f88219050207a401e869b0d2237fc1928215044e3a7c111422798f6047401e839911fe462c23582271339088e192828103e207a469c81c1169e03dc5d58bfa842b04741268787042a07d492988a3173d08660f881e9050200f434d8209027a2bd42e58fe91186462c3488325042b31ec334872f023a4fdc9808b3a8413127410c849f085a0ffc1ea4201841e055a0fec63d16ae52c447541f1867a4a3431e830303df018c6ab41e980ea1a6c30d85350cdd074e31e8c1a80d7278403541d18b9e00220e4c1951619036ea47900880a7036c02941ada166074a075c0eb1a22088c10e8b53035a2742089ce0f0fb20fc419682d50e861c6c358835706b244947d980bd030a044a0dec5870c6e2c420d5c1c90a0a11842b341a38c6a47320cec57d1a21065e6c08a25133e28bc49f8a30830714dc82b4171860224ea05fc20900e9000600080be82df00047fe416d80021b52006c001001905a60008ffe82270004089413f800204fa0b3c00123a5055600086c4826b000435f412180021b0a08fc001024104560008fee820b1014345893281f7337c055870b07f24d6ca3240ef83fe16fc17485fd0bfe14846e282c681af0eb41c340d5880a1bea067ce2f0ca238ca05dc485006d024e8d2899a812339c413382691ded023e1c483910add023609d946880df015c083406b9bf238cc2a28e4680d316449c44065898a4edc34940638c6a0c0c00bc065007a1a6c31c84c306ea0dcc06886350c06089433782cb20ee0ab400b8535016d005e03488bd04463444031899b08d2005c7c483930916386a034cd11077614bc29d406787620b92032c0650d3618e426183750c6a162c9b790992081019601e869b0c72130c45e86350c06183c0328b2b0cde16dc034828100ce2e1c59d8661257e2db2034cd111746295492a8b4280cb00f434d8639098622f41b983750c6a01a46888223174629545c7857703fe01947f4858b0e1a3c0a034c03d01a2069434d86390502019c5c38a4d173a2734602903d08ce15ec08f84af16f61a4c10288ff055a01ba033ccf3153e08745c8406597024e943e882ea80c72e3c21e8a9c80ab0cec0a3865902ee05e48bd83208017002c604854300a9002e00580630bc61a840e2837701aa3d7c20c40639a364c6c2f181c5091a018c0be817901ee04f45d583311765018e9d9911480ab33449d281c500aa30248198bb30e22407c01e8fd325fa346a02ac1c5029e3f4a005c32519da07145d98135133500168c5880c8007094428582a506263e72000c1070006236c000800b00aa1e8442f80bb262e234428580050f861cec7078c4f0b9a441c42040038176002c00080550f424c5c468800506862104001885e800b21b4034800b10be30b43948fbf00021ce402a87a10c4e190438f92f9046e0234002809100c6422489d902c80c701a4000800b10be30b4394838500aa1e8431386410e721c7c97c8237104d015639386f110da019c005800100aa1d4c38080bb06a6018c035806500d2023c03a824d1196179441c85bf07ba12940a78ce50a8620fc95e8c831cee00f464c408f8e261c040fa91251096033c419406781761c4c02a800b0002171c1a980630f023fa412681f5008e0b941699129220205543408c1480ab01544458055011e019c39386db0176002c1a980650de2443443187811011023e049808f107207d4380800b00ca01a413782bd020d024e465870100ca01a42f28838811f01d400040558002024c02a808f00ea232a047c7130e0207d4067912510650156393808f03ea0152047c0bb00160d4c0008075049a1e0404740558e4e1c4c36d80bb224a1bc402a88590e66210a067c06500d24f8a049c7530e4e1c04005800100ca01a42df8093088621346168865019e20ec13881fd103d033e05d800b06a61e0205dc00100160d4c06e400b8002002c08391c50c8201662c28008801721dc0058058812701ac03285bf226d023e378886a80b3000414088ca80171e84389800a80ab019c0328801221a2132005c85f0002214c8924001817621dc00580011081002e08381fb057a002c032806904de01540d480030fb90156382873f209900760fd8106800f1c94825400385aa019403482bd03f62fba000c001000e129c35c88d700061a5c30c866e800f000c01e801d0002019c03280550e321b7c00387b302d10156003884480070074000800300b20154463405980ca17ec3fe401d8006007446d40558006000446b8e370d7212b444c401d807a215c46b869700021864253825e8003000c46b8001103200f434b8811003a3fa40e886b8803b02ec00088070006206401e881111ae1a5c31a880b08ea1f52003c03d01f61fc2001c0bb10ee001c001865d00ce01a400584a702ce1b64370901f226a225c5cd886d0082232a005c0011025001e00185c711ae186405d80071c6221d2003c0030b8e197446b8001000e010471b8891117216fc40884ad00d601943cc400790da0ca4000881310f21fea001c00311a6001c44b88d7001600040358069102612b42ce94171195002e34e88c0800f00040e8865d000e204c0b386e10cd1001e2dd8896800702ec43b400191ae02ec0018001029e001c00f8ce50c32018c00586350d2e19bc2d186b92316060c84e400b8002001c00f887700c6)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c0fa8c831006185c21080990c861e843af843514de01e209cc13104a21714283863d04da16440c1413180c602fc1f580ca817f00f4028918b088625ac0a0407185ba5222028c05100da018c06580430c7a0f6403880430c7a0f641ad80ca80e31714283861b075214dc77a895320ae4722036c0cb00861e02012c06d00fe0204012814b028e23f2028c165007a0a0c05f8b570346032c2e38071007a0a0c02180bf00c6190c3d0871300a20f4c09d9399026207d41478081073d04c6141918b026204e209dc5c7109216ac125824f0d2a283c1a3819b032a05d2028c0cb0b8e3a7c021849f0936052430890150b5a3cac028813b1fe501c601e8283017e2d5c4b586430f421c4c3d48775231612bc0f284d9034a01c47f980f7169e059209dc1f501ee1ada038c0bf007a0a0c4b58b570c861ea43ba918b095e1e840f284d9034a131426380cb00e204ec8d08f2a80e301c40e080b283cb2fd45e59194827700f414180bf16ae25ac32187a90eea1e8438984af0196462c26c81a502ca171c09d85b082cb02fc0b241c185062d5c4b586430f42462c1258b03232a2fea05fc063007a02fc03a81f50c7a026401e918b01a502fe06593c50a0e186ca0b80bf00ea081c2b68d750cfe0b8498c87cf092e33e428441b593d6188c32087a10e260f84239902f17d5068e01e828312d5065e48c85bd1319059602181ea828318f44fe40d39cb237a464d40cb8086037203cd25316fd018e01e806301960a0c6658063019601e430f86430f421c4c03a81f51711032e031828300f2032c21180d300ea528c5c640d38846338a065d18b00f2018c30f86430f421d7c21a4017802e47ea05ac0bd02d1024e00b924480c718d466880b50c6a18e468880792316187c5d98ced05aa108c04980631a2a197c28086010ec610dc87c889480c718d45d981070c72344452e843d05fe0cf403140938c6a33b40498c08816b02d431a8d0a816b02d431a8ab30c6a18e468880cb01a6108c17d85bf1921034e31a8cec8197239c33182fa816b18d45d940798c6a026200bc03d00220cf434d8079002e49ea03cc011067a1a6c03c8c790d1e005e00b843280f30cf4848869b111d004631a801124f600dc6b684e106d20cf43e5916d0fde186403c8f8d214231e47d590931332423405a840b0d36032c31a80371fd249ec6b693470ca20cf4184867106a60f0c2b591ef0a1a05942e5839b0b9e098c6158a791c160a5c15f87090e620cd40c58dba819700dc31a8d6d0ca21fa2008d0a101a63ed400880cb020e14cc31a874b1d3a221488c40d3819600dc008863500f21a6c1af83690ca21f2c609874b05662b4c21c86350c3214d429680d3225a0a340f2861681a718d444d86dc8197004403c8635006e18648338397268210fc28a40238b1a14bc45d40118fde18d401b861900f21a6c7548011229a3dc42ef916706be1b942208fb5081e071c06581c101a6155c0109067072e406c1cd8261087e0f3488c8196804325fc70c40119d5200448028021099e419a010cea90022401401586190816125401b807909c21a6c9d681410345004601b863500f207f43e592cd0022221410980210ca218d430c87f50ad647bc0f740218c6a00dc30c80790d36103c80d81b4802318d430c80230022008418582e1219107f634d81fd073211020fec69b06be103c01b868b0c6a186403c809f03821fd480181ef8a1a06d6270848902824d0499140798d3601e431c8ea90a1652dc2ea868f067a06d404f81ef0c3207f43fa900283fb4ec4249840a836b18e434d85d50d1e0d7c19e9187296e142c75481b51b1d07be03c86390d361754347835f230e11540218181891e10542fa853d1e810246738809128fe39ea03cc079030207bc0fe936f00861a6c6b294b3041a11720fec18100f2162a0f7c303030306043f78635006e01e474e9337110a3cac06581ef0ca210e40f8c503073507be03c86ae83031f2c03c835f0d5d01e630d869b297500be017818100f107a65038b3680cf1e843898066802f0da400b4171855a107a032d1dd0ec1010e0f48043007a0a04235824d03ea1e1c1044051a05e396459d40438fc2010c26384c50c7a1a6c0288d3d061a070403240518c7a1a6c028830f00a21f8402184c50c7a1a6c032cd39086501463f08051218e018c44240518c7a07a4021806508d607c408e87e10c8a1e84389817115ea131c262803d05024d1c1818c7b03de07f428d833f231601442228dd080cb010c26384c500ca080434d85c721da230c7958d390d1d08060f4848080cb07a403285c7090104ee24b817701ee3fca032c0430d3607040f4806506ee1a2c33786050b5a125c42e848080cb0b14240404383d201941008215043212040e0809b1d3e171c69e807f0276010a10cc2151d3e1a6c69c8d430d2618346528f2a842b0f448898f6a84030a040f4869b00ca52dc56681f1007a0804126878703ea08545818eef0271085634d81f100ca09340fa81e9007a0a043c394b7159a18f42e38fe902722f2c098847311de311c9294139993604e43308a0917e908060318065049a182c0f881e906821a1c10a8c89065e080210ac69b00ca1a1c60781e9049a07d401e82810f0e16947f4896b0413326c098ce5902622db2032c065027a0822032c1f103d20a0408e82150c1a187c235863f0f42) (ReplayFast.packedGroup 6 0x6c31e820712820c0c17b887126d6003c13a82af0a6601ba01dc01b001a18f406e811d007601442358303091e14cc7a3403b8272003400d811d019603740fa8cbb0c821e84389902f00762d0400f85351f0100ee08e85f30019006e03a800d872e01b400d80090afe02dc01d903b0f421e7c3d587131ec61c7402185bf030e003467440438012006c2bf80b7007640ec3d0806d0092010c02c832d20761e7c38e87a10e264fbc8978845122204ac37e4059a7de2afa021c0490012006c2bf80b7007640ec3cf871d1ec61e8439387130f56010c0368443030e00343a280bf03ea04ec59a400da25e2114446800c8093002400d857f016e00ec81d87a10ef61e7c7b187ab008601b4221804901ba165480b80950a4617f403d80590226171c9c58327147d01662bf903b0f4203849ba93ef00b22ae2070c57f20761eac3cf8f63022502de09c863d0086037400d80490d32063a01dc04301ba006c221804900f60d2431e830500da00242bf8cfd04d602dc0ef82bb1d8200ec77f90231c2500ee0fa8e131ff200ec8be891f0b8e042205bc1f327161f1a036c1390c7a002400d857f08860124021803d01ba0c140368943016e52cc7d289411c3d02de56d92271ed901ee185807b0a86104426f8fe880db18843138b548037010c61f8ba1016e010c31e80dd0c4e038400d8fcf0c864f843cf82410e3a4be410b8665060a115a00dc0f1008602dc00d8bfb00da2c7a078c0430259038601e80b7808607ac02180b700362e8205bcba1008603743c080b70086038468640b79976010c06e86410f421e7c3d58f630e8602dc88881a50f020d5c15d80f10bda2ff2078c78d069612bc2e681d4816f307402180dd0b8e3fa419286cb22020b7416f822c801b0dfc72c803305aa189c93087430cba3d647b2832d11563f5c0898af91f660fc414c81850a82088405e8135001a1db2021c48100860a0431e8fcf26da164c24781d2808704e40788e43023a18f4021903b0f421c4c05b80f701ea1bd205bc139038a1a840be8287016d03d64448e3e80870a040218d0c81e303c414080431ab6047412681f524a62e7c5dc88a305f103c609c8e4281d3161408340a98ae2002403380e9075207d4600902f0e22407c6218ba7185a090498c85cd01524b0c68940e98afa041a033c0090af206740834065822217140748dab26320ea441e806500ce141c6b4800901f6337c807876081d3171441e806500ce141c29b8d250b1d019e28385c50a6e019c78781b680cf04e41d485c51b56079c33d931880cb04e42e2883d0a0e35a40a183a903ea14dc0138fad00ca126c24e81ad18ea03c422d861f01d219eca0a853b1a22019c32140e98272171441e850700ca126c1d4849d01e2050c31d406581ea141c2e28d6900ca03a207ac3d10a9d01960048699082a0192074c5070b8a20f47d68d6900120ea40a3860f01d203d426f832a828f04e47d685070b8a20f467c844709ba141c2e28d6902cd04460a393c50a0e171429b8fdd1ade052c0148149214e06e424d40f58012132433a81a101ea403c08841498b8a4f142838537028e3f746b7814b1f5a11ec0b380e9882a052427480e9088d052e6d0802d036e0e040a58008828f04e41d485070b8a14dc9e2883d02aa0e4c23d814703660594016895320ae3bd4129923d069e1574350841502cf01940044165875217144ea815508f6051c91e85d907a200240a18f97234e059424b902702ce05b435184e900c905b63508bf882cf44e486d800902ce1a841b884152186087a0b3c0090d460b24279805b1c36015c4804165801208140a4816502ce477410f416789be19f484786a305960dc20b2c9690d42261a0aac0090a0e171429b883d227a41d4a20849b029701940a4c13909c613520a3c5c502be051a0a1c5c51c6e141c00491dd028635a420a87608287171431b81aa827f25046da40598f561d0c3d087272472412c37c905480a3172455d404d80b2041a00dc01b088630fa00dc01b00a212cc026405181ba01349b880510c7204fc2e38eef049904fe026857101ba11ec9b8404da4a607d4126401ba906006c19680dd0c4e19041a58da70f3e1eac38e874306ae0a641f8832d0b2a46bc0c280bd0ba61cdc3b7815502ce0134179401b8286110c196853901ba189c31e936f020e1bcc4648a1b0c820d2c6d3918d043a171c3d3879f0ba22fec88887851ec61c741288185035205b400d82f31c961b2409f41438a72189c31e936f256904fe16d83370a9904ee06e87810499038633886cb01ba2fec1d8812d163e171c070412d8c7a04ea070cba1187e03748b286210b2a340c28581430292429411d93e10e521cbc39387210f921cec94f82e70cee3f9c0708359052a04b406c83f1027d05262ca82410b5e17346c58bbf1991050e31092071f0a1ce490483f103b2050a0a3c2af273904e609c861b0c321ec20a0c245020d04ee13183d8827318641814119865a1c7c39d87c31f661fcc08c83570fb2383c15180bd096a05ba098c2fd27f102fe94381a50652124204cc3fd0df501e677e90c31bd9018e244803680a3032c05f803d02620144031826d03ea01e404c8bf51cb207a44e04099807a04c4031807904da07d472c82d7169234b203cc26d03ea06d2031c63d007a141c03185c5278a186c098918b027242ac1b783a90a6e)) (q (ReplayFast.packedGroup 6 0x48c40d041418236050c0a78103282e37840a083fd09421854216842f063e20bc091836706ca020424341418206050c0a7885d1bc211fc37d861505be0b740ba8d250941046e399814f282e040c341831f0c2a4a6a081c14f0e8e212424e8073071e4af409140fd829e1854191831f0562007c08d803d097a17a417640f5905e01a206ec00d03e6041c103800b0479022e045803f007a1a841818518811741a435081bf098213dc02d820b06060dc480c819b033e0814459403f807e06dc0e2814f01ba05e201fc051007a002c01f81b50b8a05641138303041a0504756808b01ea399a071c303048500fe0ac822700a216dc01e820b00161a841818165108a0b5438887190e3a1b7c07e84af01c6040c0b581a506ea0c9401f410382b2089c08140fd801600f40b2859502b2089c350810302b2089c105854701f903d608180f481fb081424f820901fa4b3c27b410383ea21147df80c900ee4acc32e81a881eb061c03b81c0819310a40ce403f8d661fcc0ca400b8016040c47a400b81ee00fc0a186a1038a4b1c27b80c9263607447fc80871fc200540058651131608a421c400b807e002a06ec1c50d420c0c0e8403f81ee07140bb92c70d4200fc04e80c706f649d201fc0f7038a05dc963814d007e06647fc836d041500fe0e292c70d42074412e8941038a1fb46188143258e1a841ae86510c9a00fc21c8fbd00ea0ad406e861101ea349a01fc03f010d053607b825d038a05dc0a192c70d423c4c1bb819905760b2c15482ad00a23fe420486510c9a41ec0a78495029a041c12f82670256098412c899484cf14ac10642618ca201e4294866c84bf040c00792a505c109765f680370605090e0a08593041a4db478141d186f2006c06382850c49040e0e880f702064b1c80c8f1302863fd20e8c0bb0605051e6eb8dd3048a3772081c0bb03cd034e122876881530e4c1ca80671d3a15c48ee8103087e003c64180670ae2477412c8feb01524b0c1a4894b03a102a6033857123ba040c054843f00de11141ca869f1fd2505c29a80d304861de424d8147020e05f41688c2a848709642b8809f20ee021c6158d81146902a62e280a90d3e3fa211dc93b11e2238447b88e3048623ca0afc63723de34ac282856502be19ac939800e80cf15c411d80670c6e398420a423b882a15c4181823a849f07fc006423b849e08ea033c067082904c6098844f04722932098ca4f046e2e72033c57100ce02ec09842598472041a127c57127f213ac222805b04164d4c909423b80b6386c02d824f04760ed470a4253891a22d432a424fa3ba387a004c3c5001109361d1800884970e9c0044245877e002211fc413001108ee1e08008847315f400442378b06002211ac46d001102e61d5800880fb0f8c03e405583760152018c031017107261b181c88003128c00042338cc2506a116c5d50c720b620a4c251014e518c0a44119865a1cec08c8358844f06e425681b68257525453683e7025636bc11a8db0844708341ce91dd242619b46f24221841a525406f8d94843f01342d042198076084210bc55b2231085616f85da84270f7c004400d801a342a075c00d01d50606006818080170034005420b801a266a071c00d01c5082600688fa840f00346884201801a49420fec00d0be907de00682cc83eb003465441f3801a2fda0f7c00d181907b60068f3c83d70034a3741e9801a22520f3c00d20510796006940e83c700345a541e1801a34620efc00d11b1077600688d483b3003446e41d5801a33b20e9c00d189507060068b748373003465541b7801a28820dac00d1a2906b60068aa48357003455b41a9801a2cc20d1c00d19fd06860068d1a833b00346574195801a33c20c7c00d19a906360068c08830f00345644185801a2a1a0c1c00d19a105be0808dd481270c0c049416da5ce02ca0b3c00d25b505960068bb282ab003459641518d821aec2f4408d9ff20174046414b964a0af46214149858a08fc69e41478022423a0a1d49912820e5c05d936d0b260c0c70f4007800e49aa09dc02522dd04e62a88559001d04d61d48c2b18260d74164412d9bbe041a08ec36127d1044e0a88008822304e469141098272425207dc139081503d609c829e81e704e4a5940f1827219ca074c1390799038609c8a8281bb04e457440d382723b42065c139058102fe09c80f2816f04e484f409582724e4203dc13904b101d609c938c80df04e4990406d82724a4a032c13903b9016609c845280a304e47c0404d827207b2024c13923a9010e09c917e808304e47d1403b8272079a00dc1390cdd003e09c8616801b11ac006801b03ea471472c84631fd9003600d90230272003401d800f0dda04e431e8305001a00ec2e2801b0a660194337400f801a0024074800f090611f42f98928801f0024006801b001e03a401d81f50c8a1e843898e59205e01045a0400f801e006c0fa91bd14e2006c0fa80d28077006c31e8303001a14cc08e8e1e801f003401d801b0c7a0024007804310e2105429990230606254c7cb87608087003c006803b003618f40218415060a00241c985330092078c811895326321d841ff8f9e80930e541054043801e003401d801b072a082c09c800d003614cc31e83050b8a4f140f181e120460b24026931900ae3ca42e6803d03ee1f1c1a5818c801f003401d85c5278a) (ReplayFast.packedGroup 6 0xfdc03e408fa002231464b40858dc64eea010c0370b0e01a432880bb2682036c0104075806e111401b865101761a7c03a809f0136027404b86ad01320dd203ac69f011e00dc3288193017618dc2c38069087e01d40428317001e143c1088351058a0344111408f8c6e02ec01b86510b0e4d0404f809b013a025c092808502ae02645a78222810b027c846843f040a128408280950a161de2034c0370ca21a7c27e40359c3e091470c4015810e005419d8153064209440da80af20d6090404d847f0c26183c30a8003044e128424e83c9006a1674006403580d242a49ea4015810e00541618339049202dc1454015814e023c06180870d42014405b8015006a128424d8319097a0a243728880806b021c00586a100060f2404283230512125c01a931d09ee0d7c0b98d9a810b021ca4c86a101e606d4006800b048238843c4887f02c90056053808f010e526406e86a101e61834308801520de12641fd9395064500562138087014e014404780c3016e1a84079800b002a40948368c3107f2127c27b831906be10041448ff91b35005602880b72932037435080150166071c44040158c221834001809f097a127c18c8289010a005480285930acd030e043949901ba1a8407980511a7a09e425e831d039213dc0a883f507e6164c716849a811f021ca4c80dd0d4203cc30a860f0c26023c69e80e1097a126c83783fb0add023e3078615010e526406e86a101e601440018049016e514403884a120de023a05bc3031f31029e0018087016e183c3098149034207840b380c30c2a012406280cb014e032405940cb82ce184c30786151a7a038406280c9844e126c25786ff0191031600681b5044e0f2483783fb0ade07943c5407180e21282053c0a7010e40940f081b50c26183c30a800302ce030c00680cb194e0a24062837728a2128424e83c907f612bc9188095040d032e30a8003044e090418d814081930a9c0f28c948187000c06180c7844e05940f492b281870e4c1ca8c82816f021c0018227034202dc0d1816703aa07f410940b78b8e094488080cb2025021e0018086814b4acc0b240a382aa06e425681f501461334139800b03d9028e32e803d034101de03b82c903da34c4139408783a606840db81650e2a082a03fc02b0b8a0062039d1ff035501c6962849c805b05947be8106805701fc012802d0006007c00685c102ca041c93382fb00e61c643b18fbf0e36021c0168071004a000c00f800d0b82075406486691de219740ec802b031d021e01681a280e708b41034071a316000c00f829d005500b60438003029e00640168ef3063e0c8c01582b10b4a1d1c25084bd085e311493b402d829e01c462a80030c2a0b7c2508073005a05d40e283d8810f000c2e580188057053c95e814f18aa01c47a892a68033053c0158087012e028405180a5003201446a24087803600ac05b80510206030c0388c55010e1854217831f064600b41588954810f31540388003093a139c0bc8175010e2ca469740c3816e040c00d810b0e8e1284273861502f20c7c19184b9018e030c72a80510056000c07e81e503da3842085c0b700a2006c015800302161274273817902ea1bac08d809d010d042e05b8d070207014401580af097a127430a9148816f006c0158003003e040c05b83d10e8e12842028e488207095419183210c264ef205bc003003e315403880b702ea34bc641802d0646212433a84b8816f1a8c04cc1bb0cf100ae00180b7003e053c038801b18aa026403992bd005502660a7874709421a0c984407f80060f62015c257005a1a0c424402582aa000e0018025067a00ac1828180805700f4001402598de0094946824904ee01fc0158003029e1314085407f8c1e2caa015c0030d2200ac34a402598de0924120928d004a000c081800d0132053c18f861505a6183c24e84a10d1e131426383c90cd602cc710807f0f120a440bd8fbf05c502660a7802b0206003401285b909fe31bc12085cd0b361e247df831f05a6006c13f8e448057000c33f814f063e185424e40258006040c0da8343027600949b7858b28ae091c17f805d1c3d000e0a7809902f6000c42482051779000e0018143003202640bc8123038600aa091c321063e092430a8c45097a127204cc00302860064040807f013212f409184c102d9048e00181430032020404c807f00550266424849d085a048a015c0030286040c0f99487097a12e40a681a08007040c006802b036a13fc0a781a10efa05ac19280030e8e128425784211fa20b540b2400382d60c940a7809908de2174081800d005607dc0da81a1079201cc1fd906f0b32348410383cf07fa000c424860d0c22048c8f3856e82d70264081800d005607dc0da814f03424a3418f86150942127400183c9095e48c41034099829e1a8c00d816b06420c7c13f861502f2128404c849c82d7040c006802b03ee053c0d0814d04fe0c543b38178829b0c940da814f064618543078613094212741e483fb02361f4c2cc82b50ade081a015c14f04a21fdc079832100e60f4415c86a2800711bc42e8003094212741fd906f258a0ff4015850d244a154a0a0c4a10792167208dd1090641040e08d814100321ccc0da8167029e040ca0b84af0d46130425e84e702ea05e403f80b3049208541918321024618543078e55056a12841e4808f040e))) (q (q (ReplayFast.packedGroup 6 0x1944869822503e2041c615835d0586304a00bc001017610540008023006e00648ee86510c9a10fc34f806f282e07c421c8001006e0064011869f0ca247747f594172682049c326843f088a02ec22d835d002d008e0119069000200dc21f80190c9a008c050865123ba02b4117802c8067000405d841a8047000405d8023082a000401b8019117610ec097805f1fd64774328864d088a10fc00680bb00660aec0e7835d028e041c095803b01be011403c403b87260e541d4927904b500ce00088bb087604bc0008019006e477432884388047000400c803723ba1944326843f026601bc011802d887206cc01d8d408047000400c80370c9a10fc32891dd00be0074037800d2356111405d82bb039e016408380210a6a14a42e2812b001e08ec4bf8de302b900860008037003247743288feb028e193421f806f001a46ac22280bb041a037c110847902c6044c03c40198002006400091dd005a0084011402d80024674015c035004b3fac70a401d8002006605d8414802b000434f804d0451003600088bb000200dc222843f0176003400a864d003200742e485050b8a469c0af92c1003e003c02680bf05c100760008019006e0054326800d088a10fc9a09067003a171c28592c1001e15941708f970702100c18d85b4803b000401b9341087e00543268219003200944a0800d0b96007401580b1009210e2015c001006e10fc00a864d04320064012800d088a433c846856500ca02040be82890492026200ed0670212020414480e910d2277a00cc0010176105400e8018804b000400a8037088a0da4004401d800200dc00a864d087e0034037894106ba041c615853503e100660008037002a193421f800d00de3fac4a08b17088a02ec22d869f002e171401292cd0d1e00444b7881c802f4e0c0378017003a00640218df91b52370451b8e3d1c52084406c89d307ca062c1508ded047e047c01981d7049a05a2012c0011fd6250458b85c50a5202ac054806b146e2e9a00ed383002e00646fc8da91b8228dc71e8e291c0a03644e983e503160a8411f8121023e3fdc05c81da803304c41228df51c4a0bbc6dd40178002033c6dc8df31c460bbc0984015800200348ce8feb1282387c70a806700690036000802127f500261f6817c800f073440a87e280030054000800700120e5401f8671010e0c1c7d481e30692384a004c02d001200340aa81b7003a028a006c1fd002e0094004c009031a002400a803f0652005c17f834923ba384a004c00100fe1b3403a4007801a002411b8007035a00340048237030a00342df88c5094a001c00b8018801300541c68007802e0054020803f000e0634016832903e6003400081d50402216c1d0813d0f8a01da003c051041600fc0c68001001a00b41948263005607540ee862b000e013c39d87c3001248e433b807701820fa40d38299027a04541278790809f0ca400087130e4e17b4819926b22ee04f42708204801318ac11a83290e761d3c3e19239001219dc7ec80bd034e08dc14c84b5022900ae00b81a10002082c0158015001a07540e98329009d00ae039802b031901de31587bf1fb1013e003862b009e092c12680771fb219dc25784b70532081409e885b23122eac0fc8203017a01f2003d205114a001a03bc7c30f921c4c3938743205e40cc8529301247207e401980f9052605fc05a4073802a005c071808700a3089c0f9802d036e0634006801703de19a43ca8fbf108e01ca01fc017034100b60e98015802e0144016803f293237f48338211002900fe016803f00a301440f7802d0016055403b8107044e07ec0fa84cc80ef014401681c501150146000802d0aaa52640da800d020e06349b692188097000c6aa402d86060602012c1f5044e00660d081d50426068a001c0ad1fc50006016800304c6060c0dc84a90032005c0d0865d009600940a1818d034605bc00081d480970064063402d830606e42548019002e068432e802d02a9000e00181e90306089c00c86aa8083021c1ec400382b20064020830900ea01fc26581b50006197c0ee818303a605940d081b903aa0b542548757023101060c181d3002e078c0c6801902ca06e42548dd501ee198411992691f1d00060258000803307d40ea80410032021c0c681830cce469410540198b6e01440d180410342060c33381650f5a07f416a842b036e00640c683310312075200bc017099601dc8c5800305ae060c0ea8a8f041501de03b81b880fb03e40b44077802e12942658003008237542479176802f00f40d14003800606340dc8093002e00f403a4017802e0b240aa8107036e07ec13980772296353200bc2bb002e07b2001c07d031a06d40428003044e197c02080a4810b000c0f3407d807a171c03e818d00320d0c12880d726de162c07882ff117a03ac77687a5097501f60c693c50a0e01f2020c1df03e6059c0fa85070082063403ec93106864f1c1e980f4808316dc02081d3061200f40d18667041606c40e981d5034607f407281eb09b501d603f8003003d008605d8415004101a67d0908c8043008403a8037017610fc03481cb2126064424e4069806e10fc03490a91f2e126a034c037088a161c05d865100d2008421f869f1fd202140bd90670022084470c81990b0e25fc6cd8db51c2a37946c280ff011e11441268e1d092e03540a78e17035e) (ReplayFast.packedGroup 6 0x1600880230012006c00e801f01720014083401f8022021200ec01d1e4d006e0088015004600247bf801b010a3c9200dc01500123dfc79c8f370086007c306844b1d86066424e40158022005401d801f004600ba00ac00d23ba0092008d1dd00120054021801b008e0052004c03b003e010c01b807700de00440068009211a022a008c077002100de01d801f005f010c001401d917e003402d8e068037505c2c64003a3ba000c00ac415004a0032001c003020e005420a800c802b0114039808b03e2085a001c003003600ec00f866b00e6386c7938ff9002a3c04148868d00f9006e001803b003e01dc037800d00120046066805d1ff201fa004c0590e69000e02880091e8a19d4001808d005e3d24083804b1e3a004400d80371e7e00742cb8d16802301440048f450cea000c017808d1e92041c0258f1d002200dc79f803905ea165c5d6404b846201a201cc7cf003a08c470d92af0072205a01bc0510cea0ff40258a14803b16c42da866b0c16007a008c0091e8a0044006801d009a00da008c05109a90026028800919ce0044689400984b23d1c004810700a24eb466f805500d3386c80792ae801312bc0348f37294200247de9220801301440044069895e01441dc83b700d24884083843d176902360019142804b0164012406180c2385202cc8bf1c3500c6018809100b23c8a018c09100b23bfc7998f3500623a02045c8bf1c290016002814a8113001423b4053800a014a000c001000a06f2043c0052169021600287c0810300140b0407f800a203a03ec0050de501e600287b480ef00143ce4075800a411a039c2f1000101c63bb800080df0014a33406b881e0002034c0051879019e00288ce80cb30440004063800a252a02cc005127901560028f8280a33e2c000404f800a2ca2026c00508e1012671b8000808f196c00040459f260002021c69d000101063248000807f191c000403b8c6e000201bc005184500ce0028348805f0014167402d800a0732011c0050591008632a8000803f195c000401d800a30e200dc005189900662428000802b0234106400da3ba3862005c00505f9002605c8cee800f001447a8006800b002400080190d3e505c000800b006e116c00282d508550016006800511ea0054083400b801a001447a81070016286c0778a0280170004083800b000a003447a8019021a00dc32891dd1b5208e415b8a1c803300040028107006e116c00688f5001200644df81fb021e108c50840198002041c01b845b085620dc16a81fb158d0026000800d000a23d401b845b141a25c45bf884f0e321b4409b81171971001600080050016002401b40058036041c006800512e224bc4c4801d131e07fc07780f712fa3bc43b2871b24ce40bc48e801912750076002800d2316041c00e891d1bf6007c0fd8310803b000434f9416800b000400d800d020e1a7c00287650e3600745bf810101de40cc5d08b41282e007a00ec001020e00143b2871b24ce003434f801d1c76505c582401d820e001416a801b00420404174801d19c5008608380050eca1c6c006814519950016002800d072d0016000869f282e00348c5801f004200145828101235a2c3a00fc0010d3e52f400f4021801a2fac08091ad17e5001608381fb0036170c0068004803700348c58c8f12ca040400d91ad192d006e5b98965001a323c08088a68033000434f801b0016053c00c817702f6185413f91d0803b00043b286d3006e116c08b81368033000496b869f0036171c0a7805508de21742508071079e02ca00bc10d002d002e005800d021a23d400bd1dd1b3500565b980ef174100462588cf68017000400581c50021002e000800d006e002c0a184888017000434f837506f23fd401b93fd02f9002600581c50ca238dc0008941001a00dc34f93fd254a0024114812c8023018c006c001002e00dc00c86510c9a10fc00680bb0d3e00440588999211a05c400a85688023000400e80370032005c01082b72682049c326843f043219448ee844500920044083812b046e263a00ec001006e006400b8021056e4d04093864d087e086445d8651003a098c8ee844501760d4c0118049002210e4142802c8023000401b80190ca2005c326800d01763e84034801121c100b6536810712fe525423c8da9005e3b3a011c001006e006400b8021056e193421f821923ba194400680bb0586266400a84388043000405d802104ca000400c80370ca2005c01083b502be083474e91dd0c9a10fc024856900660ebc21c40218002008400b8037003219443268023024e017c01380ad015e401484690e0804700040108017006e0064328864d087e003405d80231f422664034804921c1008e0008021002e00dc00c86510c9a003405d8107088a10fc0118f9721524452011c00123ba15940af8147001e083406f850b004600b411b8dec805b1a940cb8088804729b40ad80d31b2900860008017006e0064328864d087e3aa407d802d234e450401085cb00b100868ee8438802f000401b801923ba1944326843f01761a7c00b821f004600b40108acb087100860008037087e00643268017004600b434f821f23ba19440108438805b011c08840218002008c01b843f0032193434f8017043e477432882bb06d201641558107087604d40104023800200dc21f80190c9a1a7c00b821f23ba)) (q (ReplayFast.packedGroup 4 0x54021866b013600242af8005000d005601480130002009c0568053013625cc834808300f6083c5718030801b000409380290026009c02f80ad000601940088053007e04a405780ed001208ac2f5806d00190046000812701da00a4013805f015e02b4094806503320024010803b045617ac1dd831f001b14ec0318e1280131ee40004007806a0182002cc7310de1072000c005128200240068001000e25fc6da8b97022e3372004c0010829001e0028001082a001c00688c5192e2dcc08b813e800b000c0028001005a477400384452425001e20a897f0019001600380018002010c035800300320e5a000cfeb00060064000800901ce248c0028011002e1edc79780150435005e0018019000200f44598e13009e021a008c0030032000400480e71246004445e8015843a0472008cff904624cec3f280910512244a004d1dd00060064000810d1b35001601e80030032000400b881b01ce0cb403340019282000c00c8043020e00040048253000a04bc03c80568013012400180190a5e0e5a000c003003200240008396801300f40198feb1c2a022470940058006006402182530055000e0048005000500260088022800b0044011800500e24d1c6da8e1b00120074226801e8013005400284e500e24d1c6e88011004600247bf80811e49) (q (ReplayFast.packedGroup 2 0x3b40028003027208aa001c00100be049c0028003000225cc0768041001e002403a852706a1001600081270052017c05780ed015a000c0328973002200fc007800d0a1617a49508001024e00a4009802700be02b400180650022014c0768129015e25cc01f800f001a32c40cc903f21322c5c282850b0bd2) (ReplayFast.packedGroup 0 0x5800112e6017c09380ad004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29408 : (runProg 6 (evenMask 217) (s29408,get4 s29408 0) p29408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h102 h107 h109 h110 h120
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4063 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z882 26),(R Z5007 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2021 71),(R (R Z5578 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6822 u4 4),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z290,(R (R (R Z4501 u56 56) u100 100) u120 120),Z290,Z290⟩,⟨Z1114,(R (R Z5142 u84 84) u102 102),Z1114,Z1114⟩,⟨Z2261,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2261,Z2261⟩,⟨Z3246,(R Z6992 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5271,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u57 Z2518 57),(R (R Z5851 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7527 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5471 u91 91),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2681,(R Z6719 u4 4),Z2681,Z2681⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5054 u56 56) u120 120),Z932,Z932⟩,⟨Z2083,(R Z5603 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R (R Z6847 u4 4) u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4579 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5174 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R Z5740 u56 56) u102 102) u120 120),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u126 Z3306 126),Z7063,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,(R (R Z4799 u76 76) u91 91),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),Z5301,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z5959 u4 4),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4906 u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u98 Z1764 98) u100 100) u102 102),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R (R u98 Z1764 98) u100 100) u102 102),(R (R (R u98 Z1764 98) u100 100) u102 102)⟩,⟨Z2749,(R Z6742 u4 4),Z2749,Z2749⟩,Z3859⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4243 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,(R (R Z5089 u84 84) u91 91),Z1023,Z1023⟩,⟨Z2166,Z5642,Z2166,Z2166⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6879 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4663 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R Z5213 u91 91) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2431 109),Z5769,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z621 u45 45),(R Z4828 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1589,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1589,Z1589⟩,⟨Z2626,Z6227,Z2626,Z2626⟩,⟨Z3618,(R Z7759 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z798,(R Z4952 u91 91),Z798,Z798⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R u62 Z2790 62),(R Z6762 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4374 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1075,(R Z5111 u84 84),Z1075,Z1075⟩,⟨Z2245,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4734 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5244 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2487,(R Z5803 u107 107),Z2487,Z2487⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨Z659,(R (R Z4853 u76 76) u102 102),Z659,Z659⟩,⟨Z1639,(R (R Z5450 u91 91) u100 100),Z1639,Z1639⟩,⟨Z2656,(R Z6555 u28 28),Z2656,Z2656⟩,Z3710⟩,⟨⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1977,Z1977⟩,⟨Z2869,(R Z6794 u4 4),Z2869,Z2869⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4079 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5015,Z909,Z909⟩,⟨Z2032,(R (R Z5584 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2953 121),(R Z6832 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4510 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1123 u94 94),(R (R Z5147 u84 84) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5710 u102 102),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3256,Z7003,Z3256,Z3256⟩⟩,⟨⟨Z484,(R (R Z4766 u76 76) u84 84),Z484,Z484⟩,⟨Z1447,(R Z5278 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z5859,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R Z5476 u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6725 u4 4),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5060 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2117 121),(R (R Z5614 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z6854 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2365 62),(R Z5748 u102 102),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3325,Z7083,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4806 u76 76) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1557,Z5308,Z1557,Z1557⟩,⟨(R u98 Z2592 98),(R Z6010 u4 4),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3593,(R Z7695 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z770,(R (R Z4910 u84 84) u102 102),Z770,Z770⟩,⟨Z1771,(R Z5501 u91 91),Z1771,Z1771⟩,⟨Z2758,(R Z6746 u4 4),Z2758,Z2758⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R (R Z4322 u91 91) u100 100),Z88,Z88⟩,⟨Z1051,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1051,Z1051⟩,⟨Z2194,Z5648,Z2194,Z2194⟩,⟨Z3105,Z6884,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4681 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2452 u107 107),Z5775,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3425,Z7261,Z3425,Z3425⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1601 u91 91),(R Z5433 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2634,Z6335,Z2634,Z2634⟩,⟨Z3647,(R Z7765 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4957 u91 91) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1871,(R Z5522 u100 100),Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z6775 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5125 u84 84),Z1082,Z1082⟩,⟨Z2249,(R (R Z5678 u100 100) u107 107),Z2249,Z2249⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6953,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4740 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5251 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2497,(R Z5809 u107 107),Z2497,Z2497⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),(R Z4861 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1649,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1649,Z1649⟩,⟨Z2662,Z6587,Z2662,Z2662⟩,Z3722⟩,⟨⟨(R u65 Z849 65),Z4990,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z5547,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u120 120),(R Z6801 u4 4),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2045,(R Z5591 u100 100),Z2045,Z2045⟩,⟨(R u121 Z2961 121),(R Z6838 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4527 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z5153 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5715 u102 102),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3260 u125 125),Z7024,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4773 u76 76) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5283 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2550 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z733 71),(R Z4893 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5488 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6732 u4 4),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4186 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R Z5066 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2136,(R Z5623 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6866 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4618 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2407,(R Z5754 u107 107),Z2407,Z2407⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩,⟨⟨Z559,(R (R Z4812 u76 76) u91 91),Z559,Z559⟩,⟨Z1566,Z5312,Z1566,Z1566⟩,⟨Z2599,Z6059,Z2599,Z2599⟩,⟨Z3606,(R Z7737 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z777,(R Z4915 u84 84),Z777,Z777⟩,⟨Z1788,(R Z5505 u91 91),Z1788,Z1788⟩,⟨(R Z2769 u125 125),(R Z6751 u4 4),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4334 u91 91) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z5098 u84 84) u91 91),Z1058,Z1058⟩,⟨Z2207,(R (R Z5653 u100 100) u102 102),Z2207,Z2207⟩,⟨Z3117,Z6919,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4699 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5224 u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2463,(R (R Z5786 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3437,Z7288,Z3437,Z3437⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1605 u91 91),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2643,Z6379,Z2643,Z2643⟩,⟨Z3656,Z7838,Z3656,Z3656⟩⟩,⟨⟨(R Z809 u76 76),(R Z4964 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u109 Z1911 109),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2842,(R (R Z6783 u4 4) u28 28),Z2842,Z2842⟩,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2253,Z2253⟩,⟨Z3211,(R Z6972 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5261 u102 102),Z1361,Z1361⟩,⟨(R Z2501 u110 110),(R Z5816 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R (R Z4865 u56 56) u76 76) u120 120),Z683,Z683⟩,⟨(R Z1653 u94 94),(R (R Z5460 u91 91) u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2666,Z6675,Z2666,Z2666⟩,Z3759⟩,⟨⟨(R u65 Z856 65),(R Z4995 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R Z5553 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R (R Z6808 u4 4) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,Z5043,Z919,Z919⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5596 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6843 u4 4) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4551 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z2339 109),(R Z5732 u102 102),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 Z3293 126),Z7037,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z512,(R Z4778 u76 76),Z512,Z512⟩,⟨Z1487,(R (R Z5295 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2564,Z5871,Z2564,Z2564⟩,⟨Z3569,(R Z7633 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z4900 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),(R Z5492 u91 91),(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨Z2740,(R Z6737 u4 4),Z2740,Z2740⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4211 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R (R Z5070 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R (R Z2160 u34 34) u58 58),(R (R Z5635 u56 56) u120 120),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u121 Z3055 121),(R Z6874 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4651,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5208 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2423 u45 45),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3375,(R Z7205 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4822 u76 76),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1581,(R Z5424 u91 91),Z1581,Z1581⟩,⟨Z2613,Z6179,Z2613,Z2613⟩,⟨Z3614,(R Z7751 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z783,(R Z4925 u100 100),Z783,Z783⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5509 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2777 62),(R Z6757 u4 4),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4347 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,(R Z5102 u84 84),Z1070,Z1070⟩,⟨Z2214,(R (R Z5663 u100 100) u107 107),Z2214,Z2214⟩,⟨Z3121,Z6925,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4724 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5235 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2477 u64 64),(R Z5797 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3451,Z7332,Z3451,Z3451⟩⟩,⟨⟨Z652,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z6443,Z2648,Z2648⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R (R Z4976 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u34 34),(R (R Z5533 u102 102) u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2864,(R Z6789 u4 4),Z2864,Z2864⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4478 u100 100) u107 107),Z268,Z268⟩,⟨Z1106,(R (R Z5136 u84 84) u100 100),Z1106,Z1106⟩,⟨Z2257,(R Z5696 u100 100),Z2257,Z2257⟩,⟨(R Z3234 u64 64),Z6979,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4751 u76 76) u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R Z1365 u28 28),(R Z5266 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2506 u110 110),Z5845,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4870 u76 76) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1658 u94 94),(R (R Z5464 u91 91) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2674,(R Z6715 u4 4),Z2674,Z2674⟩,Z3775⟩,⟨⟨(R u26 Z873 26),(R Z5000 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2013 71),Z5573,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),(R Z6816 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z884 26),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2022 71),Z5580,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6825 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R (R (R Z4502 u56 56) u100 100) u120 120),Z294,Z294⟩,⟨Z1115,(R (R Z5144 u84 84) u102 102),Z1115,Z1115⟩,⟨Z2262,(R Z5703 u100 100),Z2262,Z2262⟩,⟨Z3247,(R Z6996 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4761 u76 76) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5273,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2524 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,(R Z7529 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z713 7),(R Z4883 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5472 u91 91),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2682,(R Z6720 u4 4),Z2682,Z2682⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4155 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R (R Z5055 u56 56) u120 120),Z938,Z938⟩,⟨(R u57 Z2086 57),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6849 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2360 62),(R Z5741 u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3315 u120 120),Z7068,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4800 u76 76) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5302,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2586 u34 34) u58 58),(R (R Z5990 u4 4) u28 28),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3579,(R Z7688 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z4907 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,(R Z5497 u91 91),Z1767,Z1767⟩,⟨Z2751,(R Z6743 u4 4),Z2751,Z2751⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4315 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1032,Z1032⟩,⟨(R u98 Z2171 98),(R (R Z5644 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6880 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4666,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R Z5215 u91 91),Z1210,Z1210⟩,⟨Z2435,Z5770,Z2435,Z2435⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4829 u76 76) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1594,(R Z5429 u91 91),Z1594,Z1594⟩,⟨Z2629,Z6279,Z2629,Z2629⟩,⟨Z3619,(R Z7761 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z799,(R Z4953 u91 91),Z799,Z799⟩,⟨Z1835,Z5516,Z1835,Z1835⟩,⟨(R u62 Z2792 62),(R Z6764 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩⟩,⟨⟨⟨Z194,(R Z4379 u102 102),Z194,Z194⟩,⟨Z1076,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨Z2246,(R (R Z5673 u100 100) u107 107),Z2246,Z2246⟩,⟨(R u62 Z3181 62),Z6940,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4736 u76 76) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5246,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2488,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2488,Z2488⟩,⟨Z3469,Z7365,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z4855 u76 76) u102 102),Z663,Z663⟩,⟨Z1640,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1640,Z1640⟩,⟨Z2659,(R Z6559 u28 28),Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z5541 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u120 120),(R Z6795 u4 4),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4083,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5016,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,(R (R Z5585 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u121 Z2955 121),(R Z6834 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4515 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1124 u94 94),(R (R Z5148 u84 84) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5711 u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3257,Z7016,Z3257,Z3257⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4767 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,(R Z5279 u107 107),Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5477 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6727 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5062 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z5616,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z6863 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5181 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2367 62),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z547,(R (R Z4807 u76 76) u91 91),Z547,Z547⟩,⟨Z1559,Z5309,Z1559,Z1559⟩,⟨Z2593,(R Z6014 u4 4),Z2593,Z2593⟩,⟨Z3594,Z7698,Z3594,Z3594⟩⟩,⟨⟨Z771,(R Z4911 u84 84),Z771,Z771⟩,⟨Z1773,(R Z5502 u91 91),Z1773,Z1773⟩,⟨Z2761,(R Z6747 u4 4),Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4327 u91 91) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R Z5095 u84 84) u91 91),Z1053,Z1053⟩,⟨Z2196,(R (R Z5650 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3106,(R Z6891 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4683 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5221 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2454,(R (R Z5776 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3427,Z7274,Z3427,Z3427⟩⟩,⟨⟨Z631,(R Z4837 u76 76),Z631,Z631⟩,⟨(R Z1602 u91 91),(R Z5436 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2635,Z6351,Z2635,Z2635⟩,⟨Z3649,(R Z7766 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z806 u76 76),(R Z4959 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1893 u45 45),(R (R Z5523 u100 100) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2821 u102 102) u120 120),(R Z6779 u4 4),(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4399,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5126 u84 84),Z1088,Z1088⟩,⟨Z2250,(R Z5687 u100 100),Z2250,Z2250⟩,⟨(R u126 Z3201 126),Z6955,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4741 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2498,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2498,Z2498⟩,⟨Z3495,(R Z7449 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z678 u30 30),(R Z4862 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1650,(R (R Z5457 u91 91) u102 102),Z1650,Z1650⟩,⟨Z2663,Z6595,Z2663,Z2663⟩,Z3750⟩,⟨⟨(R u65 Z851 65),(R (R Z4991 u100 100) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u120 120),(R Z6802 u4 4),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4111 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),Z5036,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2048,(R Z5592 u100 100),Z2048,Z2048⟩,⟨(R u121 Z2962 121),(R (R Z6839 u4 4) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4531 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u109 Z2332 109),(R Z5716 u102 102),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R Z3261 u125 125),Z7025,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z499,(R Z4774 u76 76),Z499,Z499⟩,⟨(R Z1472 u30 30),(R Z5284 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2551 121),(R (R Z5867 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z736 71),(R Z4894 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1746 98),(R Z5489 u91 91),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6733 u4 4),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4195 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨Z2149,Z5632,Z2149,Z2149⟩,⟨(R u57 Z3034 57),(R Z6867 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4619 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2409,(R Z5755 u107 107),Z2409,Z2409⟩,⟨Z3341,Z7112,Z3341,Z3341⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4813 u76 76),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1574,(R (R Z5419 u91 91) u100 100),Z1574,Z1574⟩,⟨(R u98 Z2602 98),Z6083,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3610,(R Z7739 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z779,(R (R (R Z4918 u56 56) u84 84) u120 120),Z779,Z779⟩,⟨Z1791,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1791,Z1791⟩,⟨(R Z2770 u125 125),(R Z6753 u4 4),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4336 u91 91) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1062,Z1062⟩,⟨Z2209,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2209,Z2209⟩,⟨Z3118,Z6920,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4711 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨Z2469,(R (R Z5787 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3439,Z7295,Z3439,Z3439⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4842 u76 76) u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1606,(R Z5441 u91 91),Z1606,Z1606⟩,⟨Z2644,Z6383,Z2644,Z2644⟩,⟨Z3661,Z7844,Z3661,Z3661⟩⟩,⟨⟨(R Z810 u76 76),(R Z4965 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u109 Z1914 109),(R Z5530 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2848 u56 56),(R Z6786 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4442,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5131 u84 84) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2254,(R Z5691 u100 100),Z2254,Z2254⟩,⟨Z3231,Z6975,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R Z5262 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2502 u110 110),Z5838,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3503,(R Z7502 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z689,(R Z4866 u76 76),Z689,Z689⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2668,Z6683,Z2668,Z2668⟩,Z3760⟩,⟨⟨Z859,(R Z4996 u100 100),Z859,Z859⟩,⟨(R u71 Z2007 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z6811 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u84 84) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z5044 u56 56) u120 120),Z922,Z922⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5597 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6844 u4 4) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4556 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5734 u102 102),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u126 Z3294 126),Z7038,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z514,(R Z4780 u76 76),Z514,Z514⟩,⟨Z1490,Z5297,Z1490,Z1490⟩,⟨(R (R Z2581 u34 34) u58 58),(R (R Z5872 u56 56) u120 120),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3570,Z7639,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u98 Z1761 98) u100 100) u102 102),(R Z5493 u91 91),(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R (R u98 Z1761 98) u100 100) u102 102)⟩,⟨Z2741,(R (R Z6738 u4 4) u28 28),Z2741,Z2741⟩,Z3840⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4215,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z992 u28 28),(R Z5071 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5636,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6875 u4 4),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5209 u91 91),Z1182,Z1182⟩,⟨(R Z2425 u45 45),(R Z5759 u107 107),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3382,Z7225,Z3382,Z3382⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1582,(R Z5425 u91 91),Z1582,Z1582⟩,⟨Z2619,Z6183,Z2619,Z2619⟩,⟨Z3615,(R Z7752 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z787,Z4927,Z787,Z787⟩,⟨(R Z1817 u107 107),(R Z5510 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2780 62),(R Z6759 u4 4),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4350 u91 91),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,(R (R Z5104 u84 84) u102 102),Z1072,Z1072⟩,⟨Z2242,(R Z5665 u100 100),Z2242,Z2242⟩,⟨Z3123,Z6926,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4727 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),(R Z5236 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2480 u64 64),(R Z5798 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩,⟨⟨Z653,(R (R Z4847 u76 76) u100 100),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5447 u91 91) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2649,(R Z6543 u28 28),Z2649,Z2649⟩,Z3677⟩,⟨⟨(R u1 Z823 1),Z4978,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,(R Z5535 u102 102),Z1948,Z1948⟩,⟨Z2865,(R Z6790 u4 4),Z2865,Z2865⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨Z269,(R Z4486 u100 100),Z269,Z269⟩,⟨Z1108,(R (R Z5137 u84 84) u100 100),Z1108,Z1108⟩,⟨Z2258,(R Z5697 u100 100),Z2258,Z2258⟩,⟨Z3242,(R Z6982 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1366 u28 28),(R Z5267 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2507,(R (R Z5847 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3522,Z7518,Z3522,Z3522⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4872 u76 76) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,(R Z5467 u91 91),Z1659,Z1659⟩,⟨Z2675,(R Z6716 u4 4),Z2675,Z2675⟩,Z3776⟩,⟨⟨(R u26 Z875 26),(R Z5002 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2016 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6817 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4068,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5011 u102 102),Z887,Z887⟩,⟨(R u71 Z2023 71),(R (R Z5581 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z6827 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1118,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1118,Z1118⟩,⟨Z2280,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2280,Z2280⟩,⟨Z3254,(R Z6997 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z462,(R (R Z4764 u76 76) u84 84),Z462,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5274 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u121 Z2535 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R Z4884 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5474 u91 91) u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2686,(R (R Z6721 u4 4) u28 28),Z2686,Z2686⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5058 u84 84) u91 91),Z940,Z940⟩,⟨(R u57 Z2097 57),(R Z5607 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R Z6851 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4596 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2362 62),(R Z5742 u102 102),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4803 u76 76) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5304 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u98 Z2589 98),(R (R Z5991 u4 4) u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4908 u84 84),Z758,Z758⟩,⟨Z1768,(R Z5498 u91 91),Z1768,Z1768⟩,⟨Z2755,(R Z6744 u4 4),Z2755,Z2755⟩,Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4316 u91 91),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1044,(R (R (R Z5091 u84 84) u91 91) u102 102),Z1044,Z1044⟩,⟨(R u98 Z2177 98),Z5646,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6881 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4670,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R Z5216 u91 91),Z1222,Z1222⟩,⟨(R u109 Z2441 109),(R (R Z5771 u56 56) u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3390,(R Z7253 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z4832 u76 76),Z626,Z626⟩,⟨Z1595,(R (R Z5431 u91 91) u100 100),Z1595,Z1595⟩,⟨Z2632,Z6295,Z2632,Z2632⟩,⟨Z3620,(R Z7763 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z800,(R (R Z4955 u91 91) u102 102),Z800,Z800⟩,⟨(R Z1839 u34 34),(R (R Z5518 u56 56) u120 120),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u126 Z2803 126),(R (R Z6769 u4 4) u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4383,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5114 u84 84),Z1077,Z1077⟩,⟨Z2247,(R (R Z5676 u100 100) u107 107),Z2247,Z2247⟩,⟨(R u62 Z3182 62),Z6941,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4738 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5248 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2489,(R Z5807 u107 107),Z2489,Z2489⟩,⟨Z3470,Z7383,Z3470,Z3470⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1641,(R (R Z5453 u91 91) u100 100),Z1641,Z1641⟩,⟨Z2660,(R Z6562 u28 28),Z2660,Z2660⟩,Z3715⟩,⟨⟨(R u65 Z845 65),Z4987,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z5544,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u120 120),(R (R Z6796 u4 4) u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2041,Z5586,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z6835 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4518 u102 102) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),(R Z5150 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5712 u102 102),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R Z3258 u125 125),Z7022,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4771 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5281 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z5861 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,(R Z7595 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R Z4890 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6729 u4 4),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5063 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5618 u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3031 57),(R Z6864 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5182 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2368 62),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,(R Z7085 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z550,(R (R Z4808 u76 76) u91 91),Z550,Z550⟩,⟨Z1560,(R (R Z5310 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u98 Z2596 98),(R Z6023 u4 4),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3595,Z7729,Z3595,Z3595⟩⟩,⟨⟨Z774,(R (R Z4912 u84 84) u107 107),Z774,Z774⟩,⟨Z1779,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1779,Z1779⟩,⟨(R Z2766 u125 125),(R Z6749 u4 4),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4331 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5096 u84 84) u91 91),Z1054,Z1054⟩,⟨Z2198,(R (R Z5651 u56 56) u120 120),Z2198,Z2198⟩,⟨Z3107,Z6905,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),Z4686,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),Z5222,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2459,(R (R Z5780 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3428,Z7276,Z3428,Z3428⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1603,(R Z5437 u91 91),Z1603,Z1603⟩,⟨Z2637,Z6359,Z2637,Z2637⟩,⟨Z3651,(R Z7768 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z807 u76 76),(R Z4960 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1897 u45 45),(R Z5525 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2825,(R Z6780 u4 4),Z2825,Z2825⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1095,Z1095⟩,⟨Z2251,(R Z5688 u100 100),Z2251,Z2251⟩,⟨(R u126 Z3204 126),Z6957,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4742 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5256 u100 100),Z1355,Z1355⟩,⟨Z2499,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2499,Z2499⟩,⟨Z3498,(R Z7451 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z679,(R Z4863 u76 76),Z679,Z679⟩,⟨Z1651,(R (R Z5458 u91 91) u102 102),Z1651,Z1651⟩,⟨Z2664,Z6639,Z2664,Z2664⟩,Z3754⟩,⟨⟨(R u65 Z853 65),(R Z4992 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z5550,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),(R Z6804 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5038,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5594 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2963 121),(R (R Z6841 u4 4) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5156 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u109 Z2334 109),(R (R Z5718 u102 102) u107 107),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3263 u125 125),Z7026,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z500,(R (R Z4775 u76 76) u107 107),Z500,Z500⟩,⟨Z1484,Z5292,Z1484,Z1484⟩,⟨Z2556,(R (R Z5869 u56 56) u120 120),Z2556,Z2556⟩,⟨Z3566,Z7623,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1758 98),(R Z5490 u91 91),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2719,(R Z6734 u4 4),Z2719,Z2719⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4199,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,(R Z5068 u84 84),Z974,Z974⟩,⟨(R (R Z2157 u34 34) u58 58),Z5633,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u121 Z3045 121),(R Z6868 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R Z4620 u107 107),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2418,(R Z5756 u107 107),Z2418,Z2418⟩,⟨Z3372,(R Z7130 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4814 u76 76) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1577,(R (R Z5420 u91 91) u102 102),Z1577,Z1577⟩,⟨(R u98 Z2605 98),Z6103,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3611,(R Z7740 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z780,(R Z4919 u84 84),Z780,Z780⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),(R (R Z6754 u4 4) u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4342 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z5100 u84 84) u91 91),Z1064,Z1064⟩,⟨Z2212,(R (R Z5656 u100 100) u102 102),Z2212,Z2212⟩,⟨Z3119,(R Z6922 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4721 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5232 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2472,Z5788,Z2472,Z2472⟩,⟨Z3443,(R Z7297 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4843 u76 76) u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1614,(R Z5442 u91 91),Z1614,Z1614⟩,⟨Z2645,Z6395,Z2645,Z2645⟩,Z3670⟩,⟨⟨Z811,Z4966,Z811,Z811⟩,⟨(R Z1920 u102 102),(R Z5531 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2862,(R Z6787 u4 4),Z2862,Z2862⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z247,Z4443,Z247,Z247⟩,⟨Z1103,(R (R Z5134 u84 84) u100 100),Z1103,Z1103⟩,⟨Z2255,(R Z5694 u100 100),Z2255,Z2255⟩,⟨(R Z3232 u64 64),Z6976,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4748 u56 56) u76 76) u120 120),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5264 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2503 u110 110),(R (R Z5840 u56 56) u120 120),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3505,Z7508,Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),(R Z4867 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1655 u94 94),(R (R Z5462 u91 91) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2669,Z6695,Z2669,Z2669⟩,Z3762⟩,⟨⟨Z864,(R Z4998 u100 100),Z864,Z864⟩,⟨(R u71 Z2010 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),(R Z6813 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5048 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5598 u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6845 u4 4) u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R Z5735 u56 56) u102 102) u120 120),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u126 Z3302 126),Z7041,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,(R (R (R Z4781 u56 56) u76 76) u120 120),Z515,Z515⟩,⟨(R (R Z1495 u94 94) u125 125),Z5299,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2582 u58 58),Z5939,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3572,(R Z7648 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5494 u91 91),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2744,(R Z6739 u4 4),Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z5072 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5637,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3071,(R Z6876 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4658,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R (R Z5210 u91 91) u100 100),Z1193,Z1193⟩,⟨(R u109 Z2429 109),(R Z5760 u107 107),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4825 u76 76),Z599,Z599⟩,⟨Z1583,(R Z5426 u91 91),Z1583,Z1583⟩,⟨Z2620,(R Z6195 u28 28),Z2620,Z2620⟩,⟨Z3616,(R Z7753 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z788,Z4931,Z788,Z788⟩,⟨Z1823,Z5511,Z1823,Z1823⟩,⟨(R u62 Z2781 62),(R Z6760 u4 4),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1073,(R Z5105 u84 84),Z1073,Z1073⟩,⟨Z2243,(R Z5667 u100 100),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6927,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5241,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2485,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2485,Z2485⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩,⟨⟨Z654,(R (R Z4849 u76 76) u102 102),Z654,Z654⟩,⟨Z1637,(R (R Z5448 u91 91) u100 100),Z1637,Z1637⟩,⟨Z2651,(R Z6551 u28 28),Z2651,Z2651⟩,Z3707⟩,⟨⟨(R u1 Z825 1),(R Z4979 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1949 u34 34),(R Z5537 u102 102),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2866,(R Z6791 u4 4),Z2866,Z2866⟩,(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨⟨Z270,(R Z4490 u100 100),Z270,Z270⟩,⟨Z1109,(R (R Z5138 u84 84) u102 102),Z1109,Z1109⟩,⟨Z2259,(R Z5698 u100 100),Z2259,Z2259⟩,⟨Z3243,Z6986,Z3243,Z3243⟩⟩,⟨⟨Z453,(R (R (R Z4757 u76 76) u84 84) u102 102),Z453,Z453⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5268 u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),Z5849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7520,Z3524,Z3524⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R Z5468 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2676,(R Z6717 u4 4),Z2676,Z2676⟩,Z3778⟩,⟨⟨Z877,(R Z5005 u102 102),Z877,Z877⟩,⟨(R u71 Z2018 71),Z5576,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6818 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4047 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5014,Z897,Z897⟩,⟨Z2030,Z5583,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R (R Z6829 u4 4) u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4506 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1121,(R (R Z5146 u84 84) u102 102),Z1121,Z1121⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3255,(R Z6999 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z473,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5276,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),Z5858,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3533,(R Z7588 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5475 u91 91) u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2694,(R Z6724 u4 4),Z2694,Z2694⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5059 u84 84),Z943,Z943⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5613,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3022 57),(R Z6852 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4598 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5179 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2364 62),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3321,Z7077,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4804 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1554,(R (R Z5307 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2590,(R Z6002 u4 4),Z2590,Z2590⟩,⟨Z3591,(R Z7693 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z764,(R (R Z4909 u84 84) u100 100),Z764,Z764⟩,⟨Z1770,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1770,Z1770⟩,⟨Z2757,(R Z6745 u4 4),Z2757,Z2757⟩,Z3862⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4318 u91 91),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1046,(R (R Z5092 u84 84) u91 91),Z1046,Z1046⟩,⟨(R Z2185 u110 110),(R (R Z5647 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3103,(R Z6883 u4 4),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z363 71),Z4671,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2443 109),Z5772,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3413,(R Z7255 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z628,(R Z4834 u76 76),Z628,Z628⟩,⟨(R Z1600 u91 91),(R (R Z5432 u91 91) u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2633,(R Z6311 u28 28),Z2633,Z2633⟩,⟨Z3645,(R Z7764 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z804,(R Z4956 u91 91),Z804,Z804⟩,⟨(R (R Z1844 u4 4) u34 34),Z5519,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u126 Z2807 126),(R Z6772 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4384,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨Z2248,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z6949 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4739 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5249 u100 100) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2490,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2490,Z2490⟩,⟨Z3471,(R Z7413 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4859 u76 76) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1642,(R (R Z5454 u91 91) u102 102),Z1642,Z1642⟩,⟨Z2661,(R Z6563 u28 28),Z2661,Z2661⟩,Z3716⟩,⟨⟨(R u65 Z847 65),(R (R Z4988 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z5545,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u120 120),(R Z6799 u4 4),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4007 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z5020,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2043,(R (R Z5589 u100 100) u107 107),Z2043,Z2043⟩,⟨(R u121 Z2957 121),(R Z6837 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4526 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1127 u94 94),(R Z5152 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z5714 u56 56) u102 102) u120 120),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R Z3259 u125 125),Z7023,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4772 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z5865,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5479 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6731 u4 4),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5064 u84 84) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3032 57),(R Z6865 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,(R Z5752 u102 102),Z2401,Z2401⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩,⟨⟨Z553,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z553,Z553⟩,⟨Z1564,(R (R Z5311 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u98 Z2598 98),Z6047,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3596,(R Z7734 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z776,(R Z4914 u84 84),Z776,Z776⟩,⟨Z1787,(R Z5504 u91 91),Z1787,Z1787⟩,⟨(R Z2767 u125 125),(R Z6750 u4 4),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4332 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5097 u84 84) u91 91),Z1056,Z1056⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨Z3115,Z6911,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4698 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5223 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2461,(R (R Z5783 u56 56) u120 120),Z2461,Z2461⟩,⟨Z3433,Z7285,Z3433,Z3433⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4839 u76 76) u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1604 u91 91),(R Z5438 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2640,Z6375,Z2640,Z2640⟩,⟨Z3653,Z7823,Z3653,Z3653⟩⟩,⟨⟨Z808,(R (R (R Z4963 u56 56) u91 91) u120 120),Z808,Z808⟩,⟨(R u109 Z1908 109),(R Z5526 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2836,(R Z6782 u4 4),Z2836,Z2836⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5128 u84 84) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2252,(R Z5689 u100 100),Z2252,Z2252⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6965,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5258 u102 102),Z1358,Z1358⟩,⟨Z2500,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2500,Z2500⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4864 u76 76),Z680,Z680⟩,⟨Z1652,(R (R Z5459 u91 91) u102 102),Z1652,Z1652⟩,⟨Z2665,Z6659,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u65 Z854 65),(R (R Z4993 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z5552 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z6807 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5039 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6842 u4 4) u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u109 Z2336 109),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3291 126),Z7032,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z503,(R Z4777 u76 76),Z503,Z503⟩,⟨Z1485,Z5294,Z1485,Z1485⟩,⟨Z2560,(R (R Z5870 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3568,Z7628,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R (R u98 Z1759 98) u100 100) u102 102)⟩,⟨Z2735,(R Z6735 u4 4),Z2735,Z2735⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4210 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z5069 u84 84),Z977,Z977⟩,⟨(R Z2159 u58 58),Z5634,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6872 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5192 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2420,(R Z5757 u107 107),Z2420,Z2420⟩,⟨Z3373,Z7168,Z3373,Z3373⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4817 u76 76) u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1579,(R Z5421 u91 91),Z1579,Z1579⟩,⟨Z2608,Z6115,Z2608,Z2608⟩,⟨Z3613,(R Z7750 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z782,(R Z4920 u84 84),Z782,Z782⟩,⟨(R Z1814 u100 100),(R Z5508 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2772,(R Z6755 u4 4),Z2772,Z2772⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R (R Z5101 u84 84) u91 91),Z1067,Z1067⟩,⟨Z2213,(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),Z2213,Z2213⟩,⟨Z3120,Z6923,Z3120,Z3120⟩⟩,⟨⟨Z386,(R (R Z4723 u56 56) u120 120),Z386,Z386⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5234,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2475 u64 64),(R Z5796 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3446,Z7302,Z3446,Z3446⟩⟩,⟨⟨Z646,(R (R Z4845 u76 76) u100 100),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5443 u91 91) u100 100) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6435,Z2646,Z2646⟩,Z3672⟩,⟨⟨(R u1 Z814 1),Z4973,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z5532 u102 102),Z1928,Z1928⟩,⟨Z2863,(R Z6788 u4 4),Z2863,Z2863⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4459 u56 56) u120 120),Z267,Z267⟩,⟨Z1105,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1105,Z1105⟩,⟨Z2256,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2256,Z2256⟩,⟨(R Z3233 u64 64),Z6978,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R Z4750 u76 76),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u110 110),(R (R Z5844 u56 56) u120 120),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4869 u76 76) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1656 u94 94),(R (R Z5463 u91 91) u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2670,(R Z6713 u4 4),Z2670,Z2670⟩,Z3763⟩,⟨⟨(R u26 Z866 26),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2012 71),Z5571,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),(R Z6814 u4 4),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4151 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R (R Z5051 u56 56) u120 120),Z928,Z928⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5599 u102 102) u107 107),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3018,(R (R Z6846 u4 4) u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5172 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5739 u102 102),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u126 Z3303 126),(R Z7058 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z518,(R Z4783 u76 76),Z518,Z518⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5300 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2584 u34 34) u58 58),Z5947,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3574,(R Z7650 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u98 Z1763 98) u102 102),(R Z5495 u91 91),(R (R u98 Z1763 98) u102 102),(R (R u98 Z1763 98) u102 102)⟩,⟨Z2748,(R Z6741 u4 4),Z2748,Z2748⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5088 u84 84) u91 91),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u98 Z2164 98),(R (R Z5640 u56 56) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6878 u4 4),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4662 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R (R Z5211 u91 91) u102 102),Z1203,Z1203⟩,⟨(R u109 Z2430 109),Z5768,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3385,(R Z7238 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z620,(R (R Z4826 u76 76) u100 100),Z620,Z620⟩,⟨Z1588,(R Z5427 u91 91),Z1588,Z1588⟩,⟨Z2623,Z6219,Z2623,Z2623⟩,⟨Z3617,(R Z7755 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z794,(R (R Z4934 u56 56) u120 120),Z794,Z794⟩,⟨Z1824,Z5514,Z1824,Z1824⟩,⟨(R u62 Z2789 62),(R Z6761 u4 4),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1074,(R Z5109 u84 84),Z1074,Z1074⟩,⟨Z2244,(R Z5668 u100 100),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6931,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4733 u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z5243,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2486,(R Z5800 u107 107),Z2486,Z2486⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R (R Z4850 u76 76) u102 102) u107 107),Z657,Z657⟩,⟨Z1638,(R (R Z5449 u91 91) u100 100),Z1638,Z1638⟩,⟨Z2655,(R Z6554 u28 28),Z2655,Z2655⟩,Z3708⟩,⟨⟨(R u1 Z827 1),(R Z4980 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1950 u34 34),(R Z5538 u102 102),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2868,(R Z6793 u4 4),Z2868,Z2868⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4494 u100 100),Z287,Z287⟩,⟨Z1112,(R (R Z5141 u84 84) u102 102),Z1112,Z1112⟩,⟨Z2260,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2260,Z2260⟩,⟨Z3245,Z6988,Z3245,Z3245⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4758 u76 76) u84 84),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5270,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2512 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7522 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2680,(R Z6718 u4 4),Z2680,Z2680⟩,Z3780⟩,⟨⟨(R u26 Z879 26),(R Z5006 u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2019 71),Z5577,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R (R Z6819 u4 4) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4048 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29408 ok29408)
