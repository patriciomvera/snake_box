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
private def s36068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1044936279626416164) (lf 90117)) (node (lf 11208532131) (lf 12885426200) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1035933474257109046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638249700) (lf 134705745166440) (lf 15638249700) (lf 15638249700))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 972888582535184458) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 1008892084880850972) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151171) (lf 102260353368122) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 7453277316283856453644) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 116553870016523) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 5100716072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 14227767368) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887615) (lf 936849887495585812) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164982626875818004) (lf 1026943867054456843) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200686117023) (lf 1144008871808253996) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139264549) (lf 15435874390) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375389) (lf 6051252716781923729434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3391829) (lf 909828290939273254) (lf 1204359)) (node (lf 6778363941) (lf 116554004594712) (lf 6778363941) (lf 6778363941)) (node (lf 15772278987) (lf 126450682921014) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458690250) (lf 6272559594774731063308) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 85770966892568) (lf 8560226107782356140102) (lf 647199)) (node (lf 11068262641749675245580) (lf 9371810766343270563868) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564368533) (lf 125356808634426) (lf 14564368533) (lf 14564368533)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747794) (lf 11543085067) (lf 116558702747794) (lf 116558702747794)) (node (lf 169328146415636) (lf 1144016568389681192) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101321423) (lf 15704342600) (lf 15101321423) (lf 15101321423)) (node (lf 1157564758855778496) (lf 6125039690877872898070) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228128799) (lf 954848888546885656) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 11543314476) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 139653278580836) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7674737332057157451802) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 855785095679164458) (lf 2483200005)) (node (lf 56628540137507) (lf 15033171992) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 1035951066443415606) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 9328836632) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 8412670146501176623132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348809) (lf 105558888251456) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307046488) (lf 6051252713483388846100) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10134634630) (lf 954865381221548043) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 136347495530536) (lf 1531963) (lf 1531963)) (node (lf 12986944727638820388896) (lf 15301640268) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260681) (lf 8560027923010472411158) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 136347495235608) (lf 14966579351) (lf 14966579351)) (node (lf 11880144581317376917571) (lf 1026915279752052780) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 135805324288167) (lf 675621316220600340) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 855785095008075808) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972293469110276) (lf 3424627) (lf 7969930285327948841008) (lf 1188972293469110276)) (node (lf 3288670247) (lf 85766739132444) (lf 3288670247) (lf 3288670247)) (node (lf 44535523156041) (lf 1144050653250650166) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983726) (lf 6125057699778824273932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879587985) (lf 864776894657298443) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 837764092583575592) (lf 11745452199) (lf 11745452199)) (node (lf 103971162662587912732344344) (lf 125357211287616) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007675) (lf 6494001592850987663380) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 139647037456456) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 1053967664244621352) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 123159530176596) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 936849887629803542) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 125351036895256) (lf 106113677893777) (lf 106113677893777)) (node (lf 15302557828) (lf 9371999926323713490988) (lf 15302557828) (lf 15302557828)) (node (lf 66527500755045) (lf 101166076616740) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 6494001601647080685604) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8560181053094384680996) (lf 155659)) (node (lf 11476983971) (lf 5771952152) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 5100863542) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 1103500669249847366) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3359103) (lf 999917876880851032) (lf 95118293049477)) (node (lf 129205167022243) (lf 7084387479601361141788) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728707) (lf 12482871354) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 936849886958714892) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 125351036780555) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 125351036895272) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820701) (lf 136347495612488) (lf 6241820701) (lf 6241820701)) (node (lf 140203773386943) (lf 7674701299961603538964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397525) (lf 15301640203) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287689390) (lf 8633913990591875072044) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1603340847750594596) (lf 125359358771296) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1044936279760633894) (lf 1335435)) (node (lf 94569074278532) (lf 1053958868151468056) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285802504266) (lf 116554004594742) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 9328459800) (lf 8781695123058330501190) (lf 1187975)) (node (lf 130304007577771) (lf 1008892084880998428) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106488855) (lf 128655343566906) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 828744804740546580) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 5100716043) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 116553870278696) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587343) (lf 1008922871206674508) (lf 17114587343) (lf 17114587343)) (node (lf 3252619) (lf 7674566193072293806102) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1053928081825431576) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 1026915279751970860) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808365607) (lf 136355146301546) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195179) (lf 7305649331493499338784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 7674755355251759988778) (lf 11074183301)) (node (lf 10847144912192706764834) (lf 1144039658134208536) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14027448523) (lf 1035953265466703926) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 828747003226963980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 126452897726488) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 10469687324) (lf 4228259887) (lf 4228259887)) (node (lf 48934106505241) (lf 8634031095177303195712) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775325369) (lf 7305631310497920057364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945346069) (lf 105562176553024) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 1035944469373550632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345490641) (lf 16643981388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 94563100622872) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 1144008871808516140) (lf 1859779) (lf 1859779)) (node (lf 127008828350631) (lf 738672810515529750) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424565) (lf 999900283084193824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188989886728962064) (lf 3375481) (lf 891817192172601406) (lf 1188989886728962064)) (node (lf 57727649128485) (lf 1008892084880736284) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553310987325458780586000) (lf 8412580091001303466042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372022478413690945710) (lf 8560027917512914272268) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 954848892238331932) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 954857684640038952) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 128655746220096) (lf 136354476007636) (lf 136354476007636)) (node (lf 208915397443676) (lf 7674593213570546450452) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10537361555) (lf 1105996) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956087) (lf 15435874344) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 126458065109076) (lf 7181492323) (lf 7181492323)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 864793387331960856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47834058006599) (lf 102259682132022) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 1044925281758674980) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277119) (lf 7969741127546529169444) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 828755801064947750) (lf 548883)) (node (lf 15235113123) (lf 589848) (lf 15235113123) (lf 15235113123)) (node (lf 7047159881) (lf 126450682888246) (lf 7047159881) (lf 7047159881)) (node (lf 131407546245323) (lf 972891876976427088) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907479523466) (lf 3506559) (lf 1071984267011932264) (lf 774704907479523466)) (node (lf 8633913990596238000266) (lf 864776895194464284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531274456747122770) (lf 8634031091878768312378) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1859763) (lf 7453376395475658784780) (lf 1859763) (lf 1859763))) (node (node (lf 1946361877) (lf 327691) (lf 1946361877) (lf 1946361877)) (node (lf 483379) (lf 136347495350312) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 15033172040) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708313116862) (lf 8560181044298291658772) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 720662262378037388) (lf 16643981323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019321196232862) (lf 864785691555921964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15906676963) (lf 9371999954911015813216) (lf 15906676963) (lf 15906676963)) (node (lf 3277089) (lf 6494019610548032061466) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7969885243834116915238) (lf 1597603)) (node (lf 1026915284114751620) (lf 123151745466392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802504204) (lf 1117009263874179126) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7315742765) (lf 8191020978444014092300) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 102263909990424) (lf 8781623070961850581072) (lf 1302667)) (node (lf 97318390243469) (lf 1116978477548503068) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 105558888218688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 7969669061156398088212) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832447000599) (lf 123154362794038) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 589864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018385) (lf 1117009263874179148) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 8781370837496880168982) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 102258474024984) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 1144008871808434220) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 134704670924888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326251) (lf 7305658338692754096160) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3162479) (lf 972878686393663536) (lf 1368199)) (node (lf 95668720124038) (lf 15704342552) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 1144039658134208566) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485287) (lf 7674539165976971395084) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 401425) (lf 136348502523928) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 123155772080156) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 12885606464) (lf 53332287332377) (lf 53332287332377)) (node (lf 136904835801273) (lf 6125057704176870785044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797333) (lf 9060401224) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 123151745466408) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 1035944469373567060) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 1053936877918584856) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9371954890327439704108) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 972859991139221526) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352267) (lf 3473785) (lf 1044939579503476798) (lf 352267)) (node (lf 1400875) (lf 1144000075715117084) (lf 1400875) (lf 1400875)) (node (lf 15034097870) (lf 954865381221662778) (lf 15034097870) (lf 15034097870)) (node (lf 974899) (lf 8560036924712169029644) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1144000075715018763) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 1035922479140667432) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005387) (lf 116553870311496) (lf 14967005387) (lf 14967005387)) (node (lf 2089087) (lf 7453250299084138692628) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 1026937269984591883) (lf 12550627475) (lf 12550627475)) (node (lf 96111964126363120197550110) (lf 837764092583657516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1026943867054456918) (lf 15369789603) (lf 15369789603)) (node (lf 3408153) (lf 8191246163922941165590) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079184) (lf 12482723864) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347394) (lf 1035930175722176566) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 57731139051561) (lf 972868787232243750) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7969786164642314584102) (lf 1138821)) (node (lf 6778298403) (lf 5771984920) (lf 6778298403) (lf 6778298403)) (node (lf 12175202411205714526218) (lf 116553870311478) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407411962059) (lf 5682263784414951669772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 9060139019) (lf 7969930293024530235454) (lf 385041)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531274456747122708) (lf 1026922976333447226) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2007269) (lf 8191264172823892541452) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 837764092583575563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 954865381221548072) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418639) (lf 1117018059967332424) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067201) (lf 8781587009179482718228) (lf 17249067201) (lf 17249067201))) (node (node (lf 87971467526284) (lf 85765531074584) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926223028256) (lf 9371810775139363586092) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307766132901) (lf 128658162139236) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 8191120065332397817882) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3490145) (lf 8191327237512327004198) (lf 172037)) (node (lf 56627600613411) (lf 139646433148952) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 126450683002934) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 6272568601973985820684) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 5100470283) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 1035913683047907356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 12885491776) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 828747003763834900) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291973655) (lf 442379) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16644571321) (lf 123151745384488) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 1026943867054456908) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 5771690008) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231053472) (lf 8634031084182186917932) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108608643239) (lf 738667312957390860) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506477) (lf 8560036935707285307424) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899282949) (lf 3342703) (lf 7969885249331675054128) (lf 4899282949)) (node (lf 1035923583015338118) (lf 774704900767809564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1117021358502264886) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 828750301761896460) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436219409) (lf 85771235426332) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 128653330300956) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 8486511185782886891584) (lf 66526963769417) (lf 66526963769417)) (node (lf 9187586568371679461560) (lf 7305649324896429572116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 128649974579211) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 1026943867054456872) (lf 104466155389082) (lf 104466155389082)) (node (lf 1013431976446263456) (lf 1144030862041071700) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293455) (lf 7674638250666331865110) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 105557411676184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14228668548) (lf 9371972904725949218860) (lf 14228668548) (lf 14228668548)) (node (lf 9076843046387410583718) (lf 101165808181280) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 7969930276531855818784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1400971) (lf 3219847) (lf 999907981276201030) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 837755296490635292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159329751184) (lf 12482838586) (lf 123159329751184) (lf 123159329751184)) (node (lf 811091) (lf 7969759128750899150860) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 105562176487464) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 1144008871808172072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14899888330) (lf 116554004594760) (lf 14899888330) (lf 14899888330)) (node (lf 14093884496544902398014) (lf 7969786154746709934100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236557) (lf 1106006) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1008900880973873196) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442819) (lf 1117015860944044118) (lf 15772442819) (lf 15772442819)) (node (lf 3244315) (lf 8560226081394077073430) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 105558888153112) (lf 2885984291) (lf 2885984291)) (node (lf 113263053914246) (lf 105557948629046) (lf 113263053914246) (lf 113263053914246)) (node (lf 13282196222757367775272) (lf 114361558327376) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3522881) (lf 855785095276511268) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7305766427282834440228) (lf 155653)) (node (lf 11476967587) (lf 1144019866924613656) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 12885426230) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093924) (lf 127555697860712) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 972891881070067792) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 1026906483658768412) (lf 129204227498147) (lf 129204227498147)) (node (lf 1745107) (lf 1008908577555447866) (lf 1745107) (lf 1745107)) (node (lf 2007267) (lf 7969786150348663422988) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 9060401192) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 116553870131240) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321741) (lf 123151745466440) (lf 6510321741) (lf 6510321741)) (node (lf 141304358756543) (lf 972878684514615316) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10478164982626875817996) (lf 15033171979) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551866543) (lf 7084387488397454164012) (lf 140200551866543) (lf 140200551866543)) (node (lf 1603340847951945826) (lf 16643981398) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3391773) (lf 6125039693076896153626) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3424597) (lf 936849888703545382) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1008922871206674456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772246211) (lf 128649974612022) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690218) (lf 6493920523659648335884) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 85763786211339) (lf 8191327255104513048646) (lf 647215)) (node (lf 11068532857727317475340) (lf 85767007830044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070630109332) (lf 9371972912422530613306) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147479) (lf 6051207677487115059220) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558232961156) (lf 102258474139659) (lf 116558232961156) (lf 116558232961156)) (node (lf 20669825044) (lf 12885426216) (lf 20669825044) (lf 20669825044)) (node (lf 17114603743) (lf 1117021358502264904) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 828750302432985110) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 85767678558232) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 1116987273641525292) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616135) (lf 9371999958209550696550) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326247) (lf 7674755346455666966554) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 972878685991010346) (lf 10000375941)) (node (lf 56628540203047) (lf 1117015860944044056) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1053965465221333046) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 6051225687487578062860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 123154362794008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 1035933474257207360) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 6125039689778361270292) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10604437638) (lf 954865384912748602) (lf 10604437638) (lf 10604437638)) (node (lf 34638576050203) (lf 139646433067048) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 1144039658134208588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 139646432772120) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 1053936877918928940) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 738671711003901972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326257) (lf 891813892027105312) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188989885655154692) (lf 3473779) (lf 8560226095687728234544) (lf 1188989885655154692)) (node (lf 57727649128487) (lf 85767007567900) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412365) (lf 864793387868880954) (lf 53331750412365) (lf 53331750412365)) (node (lf 1076488969238724782) (lf 828752500785184780) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027071633) (lf 85771235688476) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 864785690750451752) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 9371972915721065496640) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 828753600833699860) (lf 1007725) (lf 1007725))) (node (node (lf 102815008792731) (lf 116553870311435) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 15301640232) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 972878684648833046) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938193) (lf 126450682740760) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 136350985551916) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 891802894427799588) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 828753601907441700) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3408201) (lf 7969930278730879074340) (lf 286731)) (node (lf 12013854883) (lf 123151745351704) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 5771952182) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 972886379418288198) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 1044953873154637912) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8412553052910864777244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728659) (lf 1144016568389828666) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 972878683977744396) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 126453166161960) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 126450682740776) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241755165) (lf 1026943867054456904) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708850118878) (lf 7674737328758622568468) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 88521223397517) (lf 15436144742) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689374) (lf 102266124582956) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1603340847951945764) (lf 126458870415456) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1071957877524906022) (lf 1597579)) (node (lf 125355869642914) (lf 14227767320) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249052440094493458444) (lf 1026937269984591926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 9060139032) (lf 8560262138778398425162) (lf 1302673)) (node (lf 95119232770189) (lf 1026906483658915868) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 9371999934020294885434) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 7010438369321756573716) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 116553870131211) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437260579116744491030) (lf 5771952168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114587295) (lf 1026937269984591948) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 7969714098252183502870) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 10469212184) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 1053936877918847020) (lf 106115288670369) (lf 106115288670369)) (node (lf 56631493189671) (lf 139653681234026) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244331) (lf 7969732118148251156512) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3309929) (lf 855785096081817648) (lf 1220741)) (node (lf 10847144912193109426215) (lf 1053968763756265496) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14027448519) (lf 1053967664244621366) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 7010456379322219577356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 128652189450264) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 116561118134336) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185305) (lf 7674566191972782178324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214797335) (lf 1008911878707740736) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 1053958868151468072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025113761) (lf 17046683724) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 94563771711512) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 8412724198492798189612) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 747680009770287126) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473717) (lf 1044936279357980704) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138699) (lf 3408249) (lf 936853188446388286) (lf 1138699)) (node (lf 7046766629) (lf 1026906483658653724) (lf 7046766629) (lf 7046766629)) (node (lf 12396576851988690042896) (lf 8486367067296275890234) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 828753600296828940) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 85771235803164) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 94563771711528) (lf 16040583343) (lf 16040583343)) (node (lf 16644776148) (lf 9150639008433912496192) (lf 16644776148) (lf 16644776148)) (node (lf 2105581) (lf 7969741118750436147220) (lf 2105581) (lf 2105581))) (node (node (lf 12550643867) (lf 622603) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956063) (lf 15704342568) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459523) (lf 128657088397396) (lf 7181459523) (lf 7181459523)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 102259413696536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 954865381221548086) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 134702523793446) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309887) (lf 8560036937906308562980) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 828759099599880230) (lf 548899)) (node (lf 8338730055520019054755) (lf 136347495497752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593321030) (lf 128649974579254) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407546245291) (lf 1044949471014486096) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 774704907278172292) (lf 3539327) (lf 7674737351848366751806) (lf 774704907278172292)) (node (lf 8633913991695749628042) (lf 864776895462899740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544200349672429731860) (lf 116560715481146) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1728691) (lf 7674737324360576057356) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 1138728) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 139646432886824) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001951) (lf 1117015860944044104) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 7969930269934786052116) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87971467575444) (lf 17046683659) (lf 87971467575444) (lf 87971467575444)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 136354475212896) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326241) (lf 7010528444612839030810) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 125351037157400) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 1144030862041055286) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 8559955859918876213260) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 105562176487448) (lf 1433739) (lf 1433739)) (node (lf 130304007577765) (lf 954848888547278876) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 1008911876090298432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 8559964871516177481748) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836371475) (lf 123151745204235) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512784544503480342) (lf 136347495497768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690018337) (lf 1144030862041055308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 4832165912) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 954857684774584364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214755541699262988326) (lf 134705744666728) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391789) (lf 7674593220167616217120) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3244399) (lf 1044936280431722544) (lf 1630343)) (node (lf 1035923583015338118) (lf 1144042956669141016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 15435874358) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 8781343810401557757964) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 663569) (lf 139647037456408) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 8634103132980131954716) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 1116998268757917760) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 6272631656766815633428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5972893717) (lf 123154362794056) (lf 5972893717) (lf 5972893717)) (node (lf 102816351084699) (lf 125351037157416) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 1053958868151484500) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 87045020344130017658339344) (lf 11543085080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674947) (lf 8634103141776224976940) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266394310) (lf 1044917585177280534) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 7969885240535582031904) (lf 3408183) (lf 3408183)))) (node (node (node (lf 614411) (lf 3506553) (lf 1071961177267748926) (lf 614411)) (node (lf 58827831877675) (lf 774704902646890524) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329751184) (lf 102260353335354) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007715) (lf 828755799320117260) (lf 1007715) (lf 1007715))) (node (node (lf 3422740499) (lf 9060139048) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605737) (lf 1053936877918584872) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005339) (lf 5771984968) (lf 14967005339) (lf 14967005339)) (node (lf 69826438225983) (lf 7010555462912068419604) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 14227767307) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 864785690750533676) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772475619) (lf 1035951066443415638) (lf 15772475619) (lf 15772475619)) (node (lf 3522841) (lf 8560181045397803286550) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453062800) (lf 1144016568389681176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504854519879) (lf 1053944574500094006) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500509225) (lf 1044926381270302758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 7305703376888051138596) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 8560081975002093977638) (lf 1204357)) (node (lf 3020234789) (lf 125351037075480) (lf 3020234789) (lf 3020234789)) (node (lf 99740291179273090748661770) (lf 5771984950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 9060286475) (lf 8560226103384309628990) (lf 647185)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368595) (lf 12482953274) (lf 14564368595) (lf 14564368595)) (node (lf 2007253) (lf 7969930265536739541004) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 94563100622859) (lf 117108525670547) (lf 117108525670547)) (node (lf 102266595197074) (lf 1026922976333217832) (lf 102266595197074) (lf 102266595197074)) (node (lf 12913153249393488019486) (lf 1144039658134208584) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17249018081) (lf 8560262109091584475156) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 864776894657298456) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 954857684640268332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638241445) (lf 9150639028225121796196) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3514795) (lf 828759099868315690) (lf 303109)) (node (lf 30239724216359) (lf 1026943867054456856) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747535) (lf 704566) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 6493929530858903093260) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 116557292929048) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 10469605404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106603593) (lf 1116998268757803072) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264484952) (lf 7010456383720266088468) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777044239291965458) (lf 102263641669690) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2031801) (lf 125351037075496) (lf 2031801) (lf 2031801)) (node (lf 12986944728738600517712) (lf 1053965465221333068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 123151745089560) (lf 12819095707) (lf 12819095707)) (node (lf 1153027619828400288) (lf 116559775957036) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805726957799) (lf 1103490769752735756) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178801) (lf 7305676353091263610912) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4899151889) (lf 3482023) (lf 8191246178216592326704) (lf 4899151889)) (node (lf 26940786663461) (lf 85765531172892) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1144042956669141046) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 7010483400919983849484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715085) (lf 85765531074571) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 53332287234073) (lf 8634085138372831739968) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854496202495295672) (lf 7674584206371291693076) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85231410240267290920763402) (lf 1105992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 1053965465221333032) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214564909216) (lf 8412724220483030745172) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326223) (lf 7969786155846221561878) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 116553870131224) (lf 106113677910173) (lf 106113677910173)) (node (lf 15302410372) (lf 126455380754476) (lf 15302410372) (lf 15302410372)) (node (lf 9076870068535266164902) (lf 1103490771094913056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 8560226086891635212320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1663115) (lf 3375485) (lf 1044943977549987910) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 864776894657511452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15034097808) (lf 1116994970222919738) (lf 15034097808) (lf 15034097808)) (node (lf 811059) (lf 8191120057635816423436) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 9060286504) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132547092496) (lf 102258474139688) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14899888282) (lf 1008922871206674504) (lf 14899888282) (lf 14899888282)) (node (lf 141304358953199) (lf 8560081965106489327636) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15944730714125) (lf 704523) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 1026915279751790636) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442787) (lf 1053967664244621398) (lf 15772442787) (lf 15772442787)) (node (lf 3277083) (lf 8191327228716233981974) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1026926274868150296) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 105558217064502) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 134704671424600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 7674737337554715590692) (lf 286725)) (node (lf 12013838499) (lf 5100863512) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 1116998268757737526) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907238) (lf 972881981371777086) (lf 16644907238) (lf 16644907238))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 999913478834339920) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 10469425180) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916739) (lf 1035930175722324026) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 855785093665898508) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 5771689995) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 5771804712) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321693) (lf 128649974693960) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 999900282278887444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164980977407000588) (lf 1117015861950873696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 837764093523214380) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134568226422340206628) (lf 17046683734) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440925) (lf 6272613645666841002010) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3490133) (lf 972878685722574886) (lf 1597575)) (node (lf 125905692565667) (lf 1026937269984591896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 622646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458493610) (lf 828743704692031500) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9961593105864873607178) (lf 85771235328024) (lf 8560262136579375169606) (lf 9961593105864873607178)) (node (lf 97318390292645) (lf 954848888547246108) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 8634112156672061128762) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 6124994653782087483412) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 102263909990454) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1144019866924613672) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321375) (lf 16643981384) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 7010483406417541988374) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 954857684640301100) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 136354877866086) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457321) (lf 8560262112390119358490) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 1044936280029069354) (lf 11074117765)) (node (lf 10846928735012546469922) (lf 1053967664244621336) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7449731143) (lf 15033172022) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 6125012663782550487052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 123151744958475) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 116558702215196) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348761) (lf 12885524544) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456473) (lf 828750302298767380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143619768341) (lf 1026922976333217803) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 116554004594728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 15704342604) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 864785690750451736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 11543429164) (lf 1663171) (lf 1663171)) (node (lf 131407143526599) (lf 101165002874900) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375413) (lf 936849888300892192) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188989886728896516) (lf 3506547) (lf 8191327243009885143088) (lf 1188989886728896516)) (node (lf 7046766631) (lf 954848888546983964) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 864793388137316410) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696787118) (lf 7453223273088327909388) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14027202705) (lf 85767007469579) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 94562832187432) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007636) (lf 126456722931776) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007709) (lf 7010510426915794632724) (lf 1007709) (lf 1007709))) (node (node (lf 10671595675) (lf 123151745384459) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211759) (lf 1117018059967332392) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 8634103163766457532500) (lf 7181475939) (lf 7181475939)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 442392) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 139649520484396) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498665) (lf 909817292937314340) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162431) (lf 7305658340891777351716) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 8560226089090658467876) (lf 548875)) (node (lf 15235080355) (lf 125351037042712) (lf 15235080355) (lf 15235080355)) (node (lf 5973352521) (lf 123151745351734) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133265261609002) (lf 972888578441543754) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 702640716170477700) (lf 3408255) (lf 1071975470918910040) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 102265050841116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 8265096210403906191418) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1044936278015803404) (lf 2023603) (lf 2023603))) (node (node (lf 1677893651) (lf 128652189450280) (lf 1677893651) (lf 1677893651)) (node (lf 1466419) (lf 128649974431784) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1035951066443415624) (lf 1826911) (lf 1826911)) (node (lf 1153061708850118846) (lf 7969885233938512265236) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 9371783753541599313964) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638241507) (lf 9150621011627589025888) (lf 15638241507) (lf 15638241507)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7305766428382346068006) (lf 1335443)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1035944469373550646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742821) (lf 7674512144379207122956) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 3624075275) (lf 8191327260602071187536) (lf 1433745)) (node (lf 130303739125925) (lf 1053928081825792028) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 136351925076026) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 116557561364534) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 123151745351720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621381278) (lf 1035944469373550668) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293443) (lf 8191075027137100775446) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 1144000075715018776) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 11543347244) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 9372063010803357253738) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260715) (lf 8560027928508030550048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1351813) (lf 3359083) (lf 891813893100847152) (lf 1351813)) (node (lf 10847144912193109418018) (lf 15435874328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966989007) (lf 15301640246) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 7305604284502109274124) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 1105944) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 9371900858127027437632) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185273) (lf 7969714097152671875092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48930482233367) (lf 1008911876090232843) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 14227767336) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490593) (lf 1008922871206690900) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260685) (lf 8191102048734865047574) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 1008900880973791256) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 101165137092630) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506485) (lf 1071957877122252832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106507) (lf 3424633) (lf 972881985465417790) (lf 106507)) (node (lf 7046832169) (lf 10469310492) (lf 7046832169) (lf 7046832169)) (node (lf 12396644407632502292496) (lf 105565599039546) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 7305658327697637818380) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1008892084880637963) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1008900880973791272) (lf 1450033) (lf 1450033)) (node (lf 16644833497) (lf 136352327729216) (lf 16644833497) (lf 16644833497)) (node (lf 2007277) (lf 8560036929110215540756) (lf 2007277) (lf 2007277))) (node (node (lf 10671579283) (lf 139646433067019) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 16643981352) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 136353669906516) (lf 15504023779) (lf 15504023779)) (node (lf 3293463) (lf 7674737329858134196246) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079196) (lf 102260353220632) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687883331) (lf 1008908577555300406) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 101166210834470) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490125) (lf 7305703377987562766374) (lf 9518817198302440800260)) (node (lf 1351717) (lf 139646433034264) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 589878) (lf 1663051) (lf 1663051)) (node (lf 130307900334283) (lf 1044953869060997208) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 139275) (lf 9059893259) (lf 7969885257028256448574) (lf 139275)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 9371900854828492554298) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1108019663920054450) (lf 7969885229540465754124) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5704458261) (lf 136348502523944) (lf 5704458261) (lf 5704458261)) (node (lf 3691405331) (lf 864793387331960872) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701903) (lf 1053967664244621384) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249067257) (lf 8191291198819703324692) (lf 17249067257) (lf 17249067257))) (node (node (lf 87971467575436) (lf 85764591550488) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356162593) (lf 8633941012189639344172) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 139653010145376) (lf 15369789605) (lf 15369789605)) (node (lf 3195173) (lf 7453250302382673575962) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3408225) (lf 7969930279830390702118) (lf 1089541)) (node (lf 1368103) (lf 704536) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 123151745466422) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 8781316788803793485836) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 9060286488) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 1008892084881031196) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215052822) (lf 1026926274868215872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 6051225691885624573972) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632915856673923090) (lf 125351036895243) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1573049) (lf 139646433034280) (lf 1573049) (lf 1573049)) (node (lf 53332689952801) (lf 123151745466444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 5100601368) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119024) (lf 8265096202707324796972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777123) (lf 1103463281961631756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440941) (lf 7969741125347505913888) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2751668229) (lf 3285391) (lf 7305766433879904206896) (lf 2751668229)) (node (lf 126455045701766) (lf 16643981336) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 1144040757645852726) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 6051252709085342334988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288604689) (lf 139646432641035) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 125354795368476) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 1144019866924793920) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445854497302812360888) (lf 6493992585651732906004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972959257) (lf 125353386082376) (lf 5972959257) (lf 5972959257)) (node (lf 104466155454634) (lf 704552) (lf 104466155454634) (lf 104466155454634)) (node (lf 141302345375905) (lf 14227783764) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303))) (node (node (lf 87046200935750735069642768) (lf 1144008871808172056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369674885) (lf 125355869110316) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266394278) (lf 972862190162477082) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 8191246169420499304480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155211) (lf 3539321) (lf 936857586492899398) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 8412490002516081475612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027440272) (lf 1008908577555415098) (lf 14027440272) (lf 14027440272)) (node (lf 1007699) (lf 7305676342096147333132) (lf 1007699) (lf 1007699))) (node (node (lf 5570224147) (lf 3624206347) (lf 5570224147) (lf 5570224147)) (node (lf 91880723694654925561987088) (lf 11543085096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966939803) (lf 123151745384520) (lf 14966939803) (lf 14966939803)) (node (lf 14093884496544902529118) (lf 7305703368091958116372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286173) (lf 123154362794070) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 94562832269356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 1053965465221333078) (lf 15504007363) (lf 15504007363)) (node (lf 3162395) (lf 7969930271034297679894) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 105557948629016) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 12482723894) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282128667113555558440) (lf 134703463465030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473729) (lf 7969786163542802956324) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 855785095410728998) (lf 1335429)) (node (lf 55528357437477) (lf 128649974611992) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328513094792527882) (lf 123151745384502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 9060401163) (lf 7969930297422576746566) (lf 385035)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 123157785346106) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 954857684640038923) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669939748) (lf 1053944574500093992) (lf 20669939748) (lf 20669939748)) (node (lf 12913288357932668928030) (lf 1053968763756265544) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 17249018049) (lf 8560289130689348747284) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 85766739034136) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 94563771940908) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676901) (lf 9371999957110039068772) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7305703380186586021930) (lf 1409392645)) (node (lf 56628540153895) (lf 1035951066443415576) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 136347495612470) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 7305586270103599759372) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 116557561364504) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 1144000075715411996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 1144019866924679232) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161192) (lf 7305604288900155785236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86871553228934) (lf 102263910105146) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 128649974612008) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600517664) (lf 15033172044) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 128649974317080) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 891789700288266252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211569) (lf 7453250305681208459296) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4899282961) (lf 3359091) (lf 8560181059691454447664) (lf 4899282961)) (node (lf 2751782949) (lf 837755296490520604) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 16643981366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452463) (lf 7305631306099873546252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 85771235541020) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 139648446742556) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 123158187999296) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 7969732111551181389844) (lf 1040507) (lf 1040507))) (node (node (lf 10404098780955983101962) (lf 589835) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855786745484361882) (lf 15033172008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564843680) (lf 8486511196778003169364) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954589) (lf 5771804696) (lf 123705863954589) (lf 123705863954589)) (node (lf 125358554235012) (lf 128654404042796) (lf 125358554235012) (lf 125358554235012)) (node (lf 9076870067985174806694) (lf 972865488697360416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 8560262115688654241824) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155085) (lf 3391869) (lf 1071965575314260038) (lf 1155085)) (node (lf 102816082665643) (lf 85767007682588) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1144016568389795898) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 9328721960) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 105557411676200) (lf 106114751783085) (lf 106114751783085)) (node (lf 14899822746) (lf 1035944469373550664) (lf 14899822746) (lf 14899822746)) (node (lf 141304358953183) (lf 855785094202769428) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 51129237069845) (lf 136348502523990) (lf 51129237069845) (lf 51129237069845)) (node (lf 140200686117051) (lf 11543167020) (lf 140200686117051) (lf 140200686117051)) (node (lf 8634112179769926238370) (lf 15301640278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293467) (lf 8560262110191096102934) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 1035933474257109016) (lf 3422871587) (lf 3422871587)) (node (lf 126457193447558) (lf 954868679756480566) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093924) (lf 118759604838488) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457347) (lf 936849888569327652) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 7969885242734605287460) (lf 548869)) (node (lf 15235063971) (lf 116553870278680) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 1144019866924613686) (lf 5436416071) (lf 5436416071)) (node (lf 16644907236) (lf 1044939575409836094) (lf 16644907236) (lf 16644907236))) (node (node (lf 95118293082253) (lf 3539325) (lf 1044949475108126800) (lf 95118293082253)) (node (lf 129204361715875) (lf 1144000075715231772) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916691) (lf 1053944574500241466) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 891813890684928012) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 123154362794024) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 123151745204264) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820749) (lf 704584) (lf 6241820749) (lf 6241820749)) (node (lf 140204310257855) (lf 7305766418486741418004) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10478164982626875768844) (lf 1144037459110920203) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 864796144299262110) (lf 837764093791649836) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603338648727339044) (lf 8486529217773582450784) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490077) (lf 828750302701420570) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3539285) (lf 999900283486847014) (lf 1204363)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 139646433067062) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 7010429357724455305228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 9060024344) (lf 8560289158177139441734) (lf 1187979)) (node (lf 97318390292621) (lf 85767678918684) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 9371981919621785370682) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 6272568606372032331796) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558702747780) (lf 9060286518) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638307581975) (lf 5100863528) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 17046683720) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 1035913683047514136) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 1008900880974053420) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273252903) (lf 139653412798566) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162411) (lf 6125057710773940551712) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155205) (lf 3457383) (lf 7674737340853250474026) (lf 1155205)) (node (lf 10847144907794660253730) (lf 15301640216) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7449862223) (lf 1117015860944044086) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 6272586616372495335436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139277) (lf 123154631229464) (lf 139277) (lf 139277)) (node (lf 3288719399) (lf 9371900838335818137628) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 1144019866924712000) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456441) (lf 7010483405318030360596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 12482723851) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909018) (lf 1008922871206674472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025179297) (lf 1117021358502264908) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 94562832187416) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1116987273641639980) (lf 1728707) (lf 1728707)) (node (lf 131407143526567) (lf 936830094608564244) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391797) (lf 972878685319921696) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188989886728962052) (lf 3252619) (lf 8781623053369664536624) (lf 1188989886728962052)) (node (lf 3288670245) (lf 85767678656540) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395921) (lf 7822284280641524072506) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712428351662) (lf 7969732107153134878732) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936845490254913676) (lf 954848888546885643) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819226791) (lf 94563100622888) (lf 12819226791) (lf 12819226791)) (node (lf 15034163412) (lf 9371981922920320254016) (lf 15034163412) (lf 15034163412)) (node (lf 893021) (lf 7305658332095684329492) (lf 893021) (lf 893021))) (node (node (lf 102814874558611) (lf 125351037075467) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211743) (lf 1144039658134208552) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 125358553464916) (lf 6778806339) (lf 6778806339)) (node (lf 3211543) (lf 1044936278686892054) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 139646432886808) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 102259413696566) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755017) (lf 936838890701586468) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244351) (lf 7674593222366639472676) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 8560262117887677497380) (lf 286739)) (node (lf 12013887651) (lf 128649974579224) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 125351037042742) (lf 7047094345) (lf 7047094345)) (node (lf 109412288167125515646877738) (lf 1103500669920936016) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774698310208405636) (lf 3441023) (lf 1044957171689521246) (lf 774698310208405636)) (node (lf 8633913991695816810634) (lf 9371783744745506291740) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51133264076821) (lf 8412670162993851039802) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 7305766414088694906892) (lf 1859795) (lf 1859795))) (node (node (lf 15944596496389) (lf 1105960) (lf 15944596496389) (lf 15944596496389)) (node (lf 450611) (lf 442408) (lf 450611) (lf 450611)) (node (lf 53332690001999) (lf 1053965465221333064) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153061708849987774) (lf 8191246162823429537812) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 88521223348365) (lf 15704342539) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 864785691287486508) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108474425509) (lf 128657893703776) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244321) (lf 828753601236353050) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3162463) (lf 7674737338654227218470) (lf 1597587)) (node (lf 125355399856260) (lf 1144030862041055256) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153036) (lf 14227767350) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315742797) (lf 7969660049559096819724) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 9328574488) (lf 8560262142076933308496) (lf 1695889)) (node (lf 130303739125901) (lf 10469572636) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 139650460008506) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 9328836662) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 128649974579240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 14227767372) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 94560953106456) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 1116987273641558060) (lf 141300197695649) (lf 141300197695649)) (node (lf 65427854647335) (lf 139654620758136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3457387) (lf 936849889374634032) (lf 1237127)) (node (lf 127005338427555) (lf 1144040757645852696) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730831) (lf 1117018059967332406) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 7453178237092054122508) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 270353) (lf 196619) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 8634085118581622439964) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1008911876090413120) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956054201) (lf 8560009907512451268628) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972893719) (lf 12885426187) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 1144030862041055272) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441489) (lf 1026937269984608340) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326221) (lf 8560036930209727168534) (lf 3326221) (lf 3326221))) (node (node (lf 53328528744465) (lf 1026915279751708696) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235342531) (lf 123156845821996) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 7305766425083811184672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 3449251) (lf 999903583229689918) (lf 221195)) (node (lf 10920940892388331929636) (lf 1116978477548240924) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396644407632502259728) (lf 9371810782835944980538) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 10469212171) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 1026915279751708712) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007636) (lf 139650862661696) (lf 136354476007636) (lf 136354476007636)) (node (lf 17181868268) (lf 6494019607249497178132) (lf 17181868268) (lf 17181868268))) (node (node (lf 12550660251) (lf 116557561380948) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 17046683688) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 139652204838996) (lf 15772459235) (lf 15772459235)) (node (lf 3326231) (lf 7969885235038023893014) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624773776) (lf 1053944574500093976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027664488512367419458) (lf 1026922976333217846) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66527500738601) (lf 1103490771497566246) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375425) (lf 7969759141945038684196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7674638259462424887334) (lf 1106053)) (node (lf 2751766563) (lf 116553870311448) (lf 2751766563) (lf 2751766563)) (node (lf 58829174300739) (lf 139646433034294) (lf 58829174300739) (lf 58829174300739)) (node (lf 130307900137643) (lf 5534689831825006821388) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 9060024331) (lf 8560181067388035842110) (lf 253969)) (node (lf 26941055131685) (lf 864776896133988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545771540) (lf 1008908577555529786) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2040053) (lf 8560181039900245147660) (lf 2040053) (lf 2040053))) (node (node (lf 5704491029) (lf 94561624227851) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 102259682132008) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 15301640264) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067233) (lf 8560226080294565445652) (lf 17249067233) (lf 17249067233))) (node (node (lf 86321998758028) (lf 774704900767711256) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926223028272) (lf 105564659515436) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 126459138850916) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 7674611231267590848538) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3440993) (lf 8560226090190170095654) (lf 106501)) (node (lf 30239321546787) (lf 136347495612440) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 125351037157430) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 6051207673089068548108) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 9060319256) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 1026906483658948636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1053947873035092032) (lf 1777753) (lf 1777753)) (node (lf 139654621749478) (lf 6125012668180596998164) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256777031044749778962) (lf 1105974) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16644571321) (lf 116553870311464) (lf 16644571321) (lf 16644571321)) (node (lf 53332555735073) (lf 704588) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 116553870016536) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231119008) (lf 8412670155297269645356) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608643271) (lf 666609718919331852) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457325) (lf 8191102054232423186464) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151877) (lf 3309935) (lf 7674737344151785357360) (lf 4899151877)) (node (lf 126455515504774) (lf 17046683672) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 15704342582) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485263) (lf 6125039685380314759180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436088337) (lf 139647305891864) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 126454307012636) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 8412724209487914467392) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812229816) (lf 828752501322055700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573015638421454868) (lf 126452897726536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104466155454618) (lf 136347495612456) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564909264) (lf 1117009263874195540) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260687) (lf 7305703369191469744150) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 102258474139672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15302557890) (lf 9150611975841031946284) (lf 15302557890) (lf 15302557890)) (node (lf 8781695141208057757862) (lf 738678308073668640) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522871) (lf 8560181050895361425440) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1269899) (lf 3187075) (lf 972886383511928902) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 94568469331996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751184) (lf 1026922976333332538) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007667) (lf 7453250294686092181516) (lf 1007667) (lf 1007667))) (node (node (lf 10134659219) (lf 102263909990440) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1116987273641295912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161633435) (lf 622664) (lf 14161633435) (lf 14161633435)) (node (lf 14093884496544902529086) (lf 7674638249566820237332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236565) (lf 123154631229526) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 94563100704812) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 15033172054) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 8191291199919214952470) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 954868679756480536) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1116994970222805046) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751456828358694338600) (lf 108864000188486) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506497) (lf 8560081973902582349860) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 891813892429758502) (lf 1597573)) (node (lf 6778331173) (lf 622616) (lf 6778331173) (lf 6778331173)) (node (lf 13893198019) (lf 125351037075510) (lf 13893198019) (lf 13893198019)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 123154362793995) (lf 8191291226307494019142) (lf 385055)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 8634103149472806371386) (lf 14295916693) (lf 14295916693)) (node (lf 8523817079) (lf 5682272796012252938260) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 1008900880973791243) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939732) (lf 12482723880) (lf 20669939732) (lf 20669939732)) (node (lf 12913288357382309134366) (lf 15435874376) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17248821441) (lf 7305604289999667413014) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 85767007469592) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1008900880974020652) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 136354743648356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 7674701303260138422298) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 30239724199971) (lf 1053965465221333016) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 1026943867054456886) (lf 6375989323) (lf 6375989323)) (node (lf 130307833233580) (lf 7453160222693544607756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1695903) (lf 9060401176) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603545) (lf 954868679756578880) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161176) (lf 7674539170375017906196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86871553228934) (lf 102259682131979) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 622632) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738332016672) (lf 1053967664244621388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227913) (lf 7969732112650693017622) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 327704) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1008900880974135340) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 936825696562053132) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899282969) (lf 3391859) (lf 7674755358550294872112) (lf 4899282969)) (node (lf 57727112241189) (lf 864776894657396764) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 17046683702) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 7674566187574735667212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026940557) (lf 837755301926486044) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 94561624227880) (lf 16040468655) (lf 16040468655)) (node (lf 66526426767385) (lf 9150593972437638709312) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007723) (lf 8560027921910960783380) (lf 1007723) (lf 1007723))) (node (node (lf 10404224882845061103626) (lf 136348502523976) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 1117015860944044072) (lf 1564735) (lf 1564735)) (node (lf 1153045214162190496) (lf 8634085149367948017748) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 123151745204248) (lf 123708011454623) (lf 123708011454623)) (node (lf 125358554235012) (lf 9150638997438796218412) (lf 125358554235012) (lf 125358554235012)) (node (lf 1908841) (lf 747687706351681572) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 8560289137286418513952) (lf 3473723) (lf 3473723)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 936859785516154954) (lf 42334217805837)) (node (lf 129204361732267) (lf 954848888547098652) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 954865381221695546) (lf 5839167571) (lf 5839167571)) (node (lf 13651140118577370775602) (lf 7305703363693911605260) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10403111059) (lf 9060319272) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 4832280616) (lf 106114751766673) (lf 106114751766673)) (node (lf 14094516378) (lf 1053958868151468104) (lf 14094516378) (lf 14094516378)) (node (lf 141304358887647) (lf 891813891221798932) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888187405) (lf 139647305891926) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 1116987273641377836) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 1053968763756265558) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 8560289131788860375062) (lf 3326235) (lf 3326235))) (node (node (lf 6644097059) (lf 1053947873035026456) (lf 6644097059) (lf 6644097059)) (node (lf 126457663250566) (lf 1026926274868150326) (lf 126457663250566) (lf 126457663250566)) (node (lf 136355080093924) (lf 122058139721822) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162439) (lf 972878685588357156) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91a42fc87f10be19fa916c36315f548ae2a88478a453012408f522784ba00ec03052258e7e1efa911c14b019e098416387a0a32b0e5417c516f833602ac05e86f306ea0e4c18447a1a32a20c43d08245001e00148b751958e861db48ca518ba316092a3f4c8550fd1488614a8300a2eb005405291750e491ebe41887aea43f03dc90d521d818211e290dc04f038204fa90cc3a1067d484e02780f72425485e10182bc8283013c0a05215809e484e0d9813e90131fb44045211873e0c223ccc7990149483e02282ab241b080c11447538ea602928bbc343014a45dc0ad520b86d232ba904d1e70739481e8e181d2a40b0cec1db52038d720cea900c0c70102018c8ffc73f0e9509d61a18274a2b301448ac51f1817a47c28fec07104e947ee179839ca3f30d8c1cb51f7911a1f6e43f87daa3eb033c0cf81d3026a47ce3b4878e8f5b21543d651f181560c228f7c6d1067d47b607083088e9f20743f6874e87f3014c22583c307f147ae06e82b1060147a616d8308a35301d406e82b12351479e43687f28e5f1cbc40e51e585b609428f1c6bd23c31ba4435887f10f9477e3e587a590b61e928eec04f01ee05028acc2db22b1476e23d853ca3b31a7c35e51d78d4a1af41968263072d21b6437886c91231d64052482b905620ec448482190fe2082884c145063d1fbe188831e8f4f1e9c88482f48fb30e5c3f787d8a3ab07941dc46f98d52144437c51d386220c728e8c31306de0d1a444c88b1112453a8e7c311068e1f6444588690d79473622780c2a39706ec1c8413d809e06fc09e51bb862246ea3d4c0a522ea1ea28e4c8770f4d471e0fd85ad04991e76433879ca38b06fc0a151c38f1e1cfe433873e8287013c0a151af84c246ba8e0c39305f146fe0a581d2a37b02948c6813aa3770c7489d8346a373222c3ec51b781c615440f851b5817e0e428d9c31d0f7b453435e47498f7a1d228d8c7a90f7b1ef417b51af807201828d6c8790e91457e8af82f6a1a719fc37490d310b91ce639c86f8a3571ce48a751a9808a022a8d3c07103f6467c13b879b234b21e43d4518ba3161e728c3c1e507751e663a888770e8d1cc6404872f814a1cc43ad47238f321e84391872f0e76201c8c348038eaa0292394c0a50ea21d5439187290e76200c8c3d18700c9468e4338802a3431f0417b519f83f6091a8cec3bf233712b41fa5199949a295c3218a50a32f2dac1398b1ea32b01840018134a327020417a87490f7b21e43de519180f61124061518fa31a02928c4d18901491da64338768a31b1da48c5c8670ea946263ab90ff02691f0639787c0a30f001c1f8476590ee1d928c2c03b019e052c8c1c06122bb02948ae873aa3030b9c8bfc05104a145f642a877aa2db45b43cc517b834a04d28bcc8770f311dde43c87768fff21dc3ff51778eee45d643c8752a2e71e2c0ea517181ee04f23b5c76b10aa1e7a8b7c13500c21d948b6c8770e7545ae3c6875f90f21d7a119c079046545a639787a0a2cf0b7406e8304a2cb1e84052872f0eb108ce171828e845708ac00e8232a2c707ec122516185ea457e05287bb22bb21dc3a8515b80a20b9c8acc20104a1455e2508122a2ab1a7c37b90c10d75430e02983c307f921ee00f803104511ce644487390faf21ec374438b8d3e430a1c4c38b017a0e2239bc7370fad44ee89d87d8a2a7082c1068694a2a31a6c377514f8d3e44fa899d1330fb1453643587c790fe1f1a399c86d0e661fcc1cb48178e46205c235514b818214b239ac8390e6a1fdc1cc47ef8e721fba8a4c203008a08b28a3c6ab0df145160e88398a2870e6419791418fde1f4644587d0a27f1b7437c47c98f920e6439987f2a27b222489dc88b0f8944e618f90fb8dd243ec3e4513782620cba430c8610cfd208e4378822a26b1ac43865133911621a2898c1e50abd44be39987d5065d44b640f8829911620a2895c35706b20c5c14651298f0a449e43787c8a24b0844172828ca2471abc262813109614486171828aa23f0b8414648378a7611ee436886f106d11c623880af08f5447638a86d4a2371aac1b4832ca23312ec88bc47f0921445600d802f07b1444e102820306b544461ab835b00f2080c171828ca21f0df41ab46db8e361b6a886c71b0c0d442e17b8799221321dc3dd47e590ee1f92883c7190ddd441605780bf03d5440e02983f8a203201487fc8550ed543f605a80bb006543ee4378880840f08141038694a1f3014c22883f8a1ef116c06150f58d661b62879c43508d920be43b882e83e702a405b81ee83db07cc05581eca1e31a5c36d50ef8d2e1ac436b50ed8a9643ae2268478a1d30384873c3ab0611439635886b50bf9438e16f86668aab155437750e18a921bba86fc71f0ddd437622590db80a60f0c1fd50d988960fe286bc6a509ba1afa86ac6850ddd434e445887aa1a3184c867c2e5051d4336104828aa1971af42c290c990d620f643f883ca18f173c12c50c58d3e1b742ec85dd0bbe1904861c6bd0dee430643490bf9116222285ec6a309961afa85cd0b91ac242ee25e8d76a173130c2678d54a16f17cc26c86c0890f1a9435f4485890a121c01950b58ce20c72667c6e106260d841a2425984120b8412c4cb3999e130c2638cb2999f32c426c8cce99bf337c60584d91869337e26184c7181932ee6698cdf098232ea859c23d04dd) (ReplayFast.packedGroup 6 0x47b2983c1b503d14c161688802a607038423a53018a9607ba97fc3a506114bf60e18386a5f70d0c0d3815aa5f30e7c16e8308a5ef0dec06152f585ba070c93c50f7838643da979c63b057d4bc602683d8a5df00bc88152eda35a1e32961c45b25851ff622b840087830f043fe50f785d643da975c45721b54ba62b78626a5cf470c0ea52e587864b8e22b9102a5871c2496152e186220d1296fc0ad01560e1a96ec031045d4b6e18e87c70fe20e5a96cc5bd08011cae09b90ff0e554b5e2cd86d10c0d4b5615b86ee87470e8c37752d38786440a968c3c307b14b3e01883daa59b20ec3ad873b10120194965c00707dd4b2616385a5258f442c12352c5895a04ea8b9c83b22e54b0e1758666a583150c23c47038e061bba956d2ad070d4afe0118228a57b0a5404752bb83f6472413d92b986820e1a95bc7c105f14ad62d08400a567081c11852b188b2436a925c0d1058a0a5c92552af8e5a1f12956c2eb0e154aae31d82baa553116406152978e1214b2945c70905d60e3a93dc59b07b949b61a08393070d496606f808ea4ab166c1e183dca49707e401d8277249e0182924c63b05791e9e038829703f21e9a91dc3a1066948de37487f9073148ce1e483c70d2948c602282b7011d1c061758701071d43be38a90eea4471f443e251b1858a0a5c0fc91b104ed480643e88390a754746163825b2327032c01f829d23251d263a48080a39f052c8bd51bb8da218128d5c043031e4a5a3d3c2c50f4d464e03691928e731b7439c51a78d4a473a8cec073246546561639248a30b10f49365155833e461213ac07104e9451e1649194997701cc91b4cb385a64962445c43f2339221e36e91aa910b01b4900438b8dba0e2a441ccb3197522060cf928a90ff014c93d4879833e48ea43bc19f244521be21b924a90cf01b492a4865859a469a430c6e12375216e37091d090b31b748aa48578dba451a307c6df0c1d183636f860c82b701bc0ad408580da021213bc07104ed0576037815c82bf01bc0af408180da020220dc073083510660398418810701b4041427b80e209ea20ec07308391bd636e86f4868b1b841a2434b8dc20d2a1a4c6e106910d1e37083468def1b7437b427980e209e242ac86f10c11f5643787d4907f21bc41f485190fe2192408c87f10211ece43f87b28f0721fc3c1472790ce1c9a424c86710911d864338760907721dc91847fb90ee21423fcc7fb0ff11f8e3fd87e28f9f1fec3e747898ff61e223b9c7fb0ee520e641d8838904b20ec4124815907620523c3c83b0f0d0f0642d83c0909f216c427484790b6211a409c85b1025210642d88408e5b222c396484d911621323f6c7ed10b120ce3f68832903b1fb440e48319062215a425c83110951e5e4188796905b2154416479190aa1e42392c8790e491e5643c87948dd3221c374487d910a1ba2432c87d0dd1218e44186e890bb2204374467f90ca19fa3fec8630cfd1cb642e867e87831ff41e040158e5a0052395c72b00291c9e39380148e4b1c9400a5207819e481a953c343034e0b3c1b8517b81e245ea94fc19d253d4a9622583fea3cb01448f246f98dba1be2892c0792249447e03c911ea24301e4890511d8d2e447236dc6970db543d634b90f4a1b3014c86c50ed81c643b2049c0750125023e03a808e8b3f1a642cf50c780a2431a212c07b08490956028825484a70144129425780a2095a149c07905250a2e03c828a851b01e4146428f80f20a3a866c07921990a4603c82908da71a5c36944a38d36128a868c07921a1022e03a808a812301d4048413f809e04fa36ac6970da91b6634b86d88daf1a5c36b417380ee05ca1fec05307f943e61e590f884b3014412c52a38e2e1bba3d3c7a704ed4a860aa81d4a40f481c0305171809e45c294fc06f01da05dc0ad529d8af200ca94dc7cb0f6f216c3db51af81a246ba94cc1b302854a5e06d808d80ea023294ac2c901aa0e5417a52938b360f6a1fdc021005e0fea948c1b70a8e07aa947c54703d9100602984008f5b151c0db852c8ef71eb43bd47eb90621faa407c7ed101d1dd643b8774a51b01b4065829d007e0202945c0eb028a04d2944c077037a49e2943c0f900654a1610f90caa5070804940c2e922fd49fe0d980c2a4fb080411747a98f5209ea867c079219d1d5e22b85dc814b1d5c052527b81ca112c061527981ca49de22680c2951329e41b48a88a4eb0b7c184476390aa1d8a939c29505ed49c61ca81d2902f037c0cc4751814a205c3a8526f8ffe1cea936c0730e624932935c777100149a6060839087ff01442e183fe8eb302943ac883110ae1bcc3265237877e48da8c5d18b0149458e1669162a4cf2004406c8791019499603c82d90185498e052875110ee1cec0328005245d498607081eaa31b02948c68136a4bf014416d80c2a4b3069c0379258a4bb02bc0608304a4b70c9c3d0525981e2495e19391bca4ab00dc0425253814a1d6441888570c9949460578308a49f1cfc3d5523381a210f4919524d886a0efc925c40707e1492606884430b4e48ca3aac7550149491e3cc8080a48b0bac332524385ca19923aac75524831cfc032475b8eb6029291fc6f306ed48f625084eea477052c09b5239815602f418252378c161072128c0bd016e094291ac73f103548ce136840b0e5147d60a591f4a4631d44052522fa2ca)) (q (ReplayFast.packedGroup 6 0x14f274fc6410ded396e7628eb902f238924bfc86b0f8e1fba4bbc31f12df1f3c43a86be918f042c463494380ea01e415e82b90c7a50fa49ec585125f21043e5492d861e044418f4925861e0c7a46bc07500ee235a47bc44124a523ae76081791c3923a61b7838a91c743ec8e948df90d61f1c8e948dd8aca161246cc07b00ee148c27e48d783ca0652463c501099e21f442e8825272d229645288bd80ea009c00c8077115222c60918196915f042c0cb48a5914a22a603d807728a1229645288a9124a22bc46e892d06220c7c3e688250a12517c49748a5914a044408b88bc914b229408a88e8915301ec03b88b11152142446f88a506260c7c27f84fd0f8a11f4475850d10521abc09884bf096122c60138019023e513c03c8077117a250c189831f0f8a1f444b786af0262231c19748a991522364452805f11c522a645488b111ee017c49e48c79d4e0d0c74f48c18d5e44da454c0270032047c059802922fe513c058807b00ee13f427f850d08fa23042918391118e22a446b836f1dca396c13083ab1de5231e189945d12fe0c7c1b787cd1d5620940a7849291830c4c463831f0f9a20949e7849309a22302463c8c728ba25daa2fc47f097e124aa2ec5090d5e04c425f8113096244b4249545b8a062172a2cc49328af0c7ca2ac7cf104d514e03a80770329514624184fea89f02c4013813ea89b00dc03045b58b6a1a529acc075003201e4014910726b20afa3efc84f0fbd512643188410b054d8e21e9362a87f0064014822ea25f0cbc8ff86bc9d771b844284e5b80ea01dc72d8eba9d8f1a94a244e5ba87e3b1c0bd8e5a9f1344bc4474ebb9d763e22a25d1ff065d512619794478d7e47fe39b887490cf00dc03191ff10cd51163528313063e510e911832e9ca305fc0bb8e50a73f4e7c42e5441a77a124275dcebb02fe392aa1fc17702f2389aa1ec2db286550ee023808ea873083c1088694a86f1a54108835aa86b01c41628890a867080412954318a5a02ac23b5267887a0efc1fa9267083950be2d683f2a85b03c48c6542b80e610fc41d542984da40a2a13c2d3035e200aa12c04328470374153808ea84306ec1a88172a83f1a9c37b541d81c2506e0da80c2a8330384a0bc1b70185505616c8304a827112c23a541185b20a94a07c203051550360da82dd074a0e1aa05c5e70bc2345a444c88910d1502686486bca80f15942c45405a3c2121a9a9d35307dd500e717814f1c2d500619a86d6a6bf038c06d8e2c866710dc203935f07e50cae195867106654ffe01b842701054ff60248122a7f70694078815aa46b48d423553f9a3fe02029fbc83910f94fd62a58472a7e701e417180c2a7e303ac0788e18a7df0f0c023808f0c7a0f7a927d24f23f94fb614c93eb83f647f29f4c04d27cf166c11753e58e2e1c2a9f1c2c503f20a5c13b53e1888a168c1f8518f837203fc09f43e188a20f8209cc19f231e04e29efc1bb06a20b8c1c353dd86a244829edc82109314f66306835f04e20d529ebc2b5061703740474303861602b418153d5a24e1fca9e9c3bb25ea157a9e8c5630b094f3e23f84b909254f3638e86eea79703e40b94121824e006c09053c985c60e3a9e3c52108494f1627193baa787116c33353c181be11da1f0c3cb08010f5e1eb801f07c14efe1e283d8a77b209443e53bb8906128a9dcc62d26e94ede283842ea76b0d8c1a453b382d6065a9d8c71f0aad4ebe1878369065d183e431884f0c1d4eb6347859f009a0f1c1ec53ab8fba449c3f753a9850a0d6a9d3c50d09f54e962b78620a74707941db53a182d613ea9cfc82309254e7634f86bea7370b8c1c6539990d61afa9cbc86d092619bc35f41838a0a060a9cac48309f14e4e34584f8a723479c1cc538f83c60774061538d822e06129c5c4bd26f54e264278862a70f0a1431153858dd219ac35f5383a3c21aea9c0c28506a94dfe188834aa6fb080c146537580e601c49ba537ba3c21afa9bcc70706ad060e037806d039a060a9bbc86d0d7d4dd62b2860ea6e70b8c1a891caa6e3201c8d191691006002c123536f80e6110441d536d80ea036c061536b803608a2976c1d325da02029b4c04701194d9e024822ea603038c9805365a35a20029b1c3bf08164d861f8935fa4de019293bc1b701c649da880c4ad1116440409d535d82fe02029adc2c9072a0dc29acc699045d4d5e2b98620a6ab0b241ca88910fd60dc29a9d26f00c54d4616f934f889e198a9a6c0ff24294d2e0dc80ff02e54d262b98664a68f168c325534585ba0c129a1c1ab064e04d2925c26124960b340fd91af0e7645e48e4916304f60c9c430534181f206c40c48172a5d318e4974533f82e6041c27c533d860a4cee0608474a6730394182529d8af64a722e5c44d0a5917162e285cb0d2915f62be8694a66f01d40cb43cf85ba0c1a1e6c3cf079a1a528bbc071059e45da3d4c071059e0d0c3d4516da2da091a99ac55108e14cce16e839f26494cc691983d8a65b4cb4997c3b10ddd4cb62aa921d06114cae15a808ea6530b7407083a50601444e889822ea64f07dc913916d04894c960728308a647038497f53218e7610e441d531f809e06fc061531d8a9607c298dc59b0c0d4c668ff8082a62f2074237531585be0c02989c2df060949fe027927ea62302f40f4530f87864b62986c0e508e94c2e1d2930985ba) (q (ReplayFast.packedGroup 6 0x22d405481f11166254436888ab00a60144027889b1292249c7e18faf1e463f2421b832701a604b40988fc125163f3416a8731285d254605b88b5015223340f888b31e42052c0a3895109423dfa790cf3f016e22d405481f11156252406980bb016e014c028804f1e5a3cbc7938f210a5a099421b85a70e463cc479282469e63004c00293609e4b0b541698f310e123c9279fc0b7116a02a446681f11156014c027840f080e3dcc0a58fd69e671ac488e498b8c6a4e5a4abc3eb1dfd22d645a88cc92ab013c7db48b5916622d436888ab12a2256c2038053009e3d7c0a384a11dfd254627388b2825704b4095917491e74d9404148b5915622d42038053009e103c02f94c51ee522d6493804f1fce1c7434b80b90152014400b802311f622d47a7826d04d63d0c7998305045e232631e86ee916b013c00b802311f608f44ab86b3297a2554117821f04ca3d02459c04f12a623cc7ea871d11661b4c45a8927119225440988f7a9167243c479895300a2013c45a89271166262c7f38f4a9167243c7ea895300a2005c0118fdf045e3cfc4598fe90756099c80c4f3f84ba098479f83ab1fe93b76775825d1db93f564a9833529ad23ce4a988ab21463f54a6d805300a2013c20394d91ede40c41d088cd212a017c19388f2a9b702dc05481f129b3536446650a380a6101c85154d980a6013c2038f6f02963f4aa6bcfd521115326913873b048620ea96dc30f25b5262e2fd898aa96712a479952af80a601447f2cfe504ce4052858d2af0639262e49b823d13153ed6497831c9f5702dc029804f1eea427419385ad21324a2c8584f65817602dc2964f4d86124182455c8ab066a3d9279fc04f1e7e052c7d5497584c2054c76a48b380a2013c7a5814b1f6922ae45980511156254ca589034915722ac4a9cf4d12a625d426d895092a7131426489529e9b230c45a84c1117d232605d80b71e9922ae7b288c9116652c40278f750e3a02ec05b8017004614b4a6286b104c20974369906120160eac1178fd90bf6052c4555065a64a4192464c8b31eed22ae45388c91155416e992905a9ecb22cc7ea8f649eef013c02980bb015211e48568f772966427a7b2d08900a641e40278f65296712a44bc4fd5817602dc7ea87150a593f5605d80b71fa93f7e05d80b70152013ca59814f02aa3d947ef8f22a96702ec05b80a9009e42247b1814b1f8e3f7e0f8871d1fab1b5c7a6c6b10a5922ce05d80b7116614b47a64fb79f6e052c0a88ea89f6f3b140a38f229eff014c7648ecf29923dfa7d9c24d0ed604ea7b8c1471ec13d3646680b70152013ca5986d10d923d340f894b11eee3ecca624f4d919a52cc3688051009e3edc7b88f4c9f6f014c0a58fb71fbe3f547bfc40b11f53dc6029804f1efe3dc4205826511f544b6280912ca69317649a485daa9a70e4ca6754d186d2215ca63c397297f1fe4449503782d6064a80bc7c7063d25264a988b503a2252247cc14b02a23aba459d4bf0da2014c02788b311f652c4a6294ae916752fc36888b30d6202ec05488f908f23eca7f3c13112a13ece00b80231fce08bca5e8051009e017c4938957047a40dc7a4826d0296405c1d58fb291f31ac40288017004622d445594b11fce08bca6a94bd206e232611e88c891671c5434b80bb015223e4a6888b329a611e445a80b9015201447f394d5206e098483194c70601535602980510816099481754d383a2017c4a948b39292017c45954d1816e02a40f880bb08f23eca47cc0b7015207c402988a7120e23ec47c81d129623f442058fdaa99f02e405483089f6f01447db82651fbd53361528300a9970df41dc54c980a23b3c1328ec29df73bec1328ee09f6701447d982651fb53f9e02894c904d609947f354c980a240dc12e900ca98f0acc37754bf8d2e02ec05c80a900a2013c23c8f61204652fca62826104ba413c7fe83050566441aa62c8a7120604c447954c384c209747f854bf80a2408c05c80b7015207c418494bf209e530613088a6a97f013c7b0814b1f8952f60298051297715b42ec54b980a609747fd54b780a6098482654b5802e008c11754b3a10a52c605d80a908f152be7b6840b1ef144b623f94af225a448aa57c115279d52b63a08805080e0fbc00380628c3f187430f85d2a6b706849ad54ab858e48baa54c723048d450e0d281a72285529e8a08398a94b041407d8192a94707dca50c2d5048d527e22c8400a93b15cc314549b817e02bc0f8549985c20aa41825497815e02b43848668a92b0b2c0658802a927454c8bf523f835e0b5c91f5491835a2242a47c3a106a9523605480a7078a012c019548b859a0932a44c18d2795521e0d5813a8f6309dc3d887ed0c9552160e89483a7221b02a40c4550c320f44212547f8d461a9461d547da71e1572a3dc05104a600a4061547990d620f42c154778d6a1c2aa38c63328e151d62b28582a8e719bc3389458a8e317b42c1546f8dd64752a36c1b527e551ae34f86baa8d306540c98043011d4efe2cf804d277d519e2b7827f0c45519608d8198a8c70da41cc4093808e024aa30d0112042182c815545d8d661c7436a544f90ba449c18e516da2da01927aacf5520260c9c82541138a12044ca2f4e73853a39ca9cbc21d0b1544de31586ee9de701ec03b84fc9dcb00a48bf4eb9915200ac00c83d89d570c6c34a4ea7a7ee) (ReplayFast.packedGroup 6 0x130426387311309240e1938876917f052c973806091770a74042489f8aa252c228dc8710d8107f625688be81e703cc012801707b212840fe851b017602a4027840708ea254c757412b82562166a67872f875a1bba29fc72f08d9146e29f81fd00a622ac44f8f0b12d2014c0278ead1176014c481804f1d5a06b421c80d31b8e200c3ad879d1066146c029840f1e22013c75680511dce009400b88592526017c0988ed903ee09126e3c0a900a6005c036806f1c523af448ac18b0119240e02880531dce0b1c1698ef51e0e0e7ca67489f9b8e03ca29fc8ab0a7d22763e783228d9b153c377453f81e614fc6e38f008a7f101c07980531b8e3bfa0ffc6a30d7d03ce0fe81ff11563c34029804f01e6234c29f840d1eda415c25389028a7f014c25588d30a1a013c011909d20b23dbc069843904c20b1c0d68fd50a7e00ec36689151fa614d444f91548d9b02dc05480530aae156438f81e902ea063c74a806d053a491a079cedb0a1a01440278023088615242058409080e40d47088f7520c23f540d684ad01a20984832900b113a015c0fb8e9b2956155c1f386cd01e5425635e914d063d419622181ad095a22747ecc0d104c20b1c41d918d0e76000c030490384c2240a790c4a7117d3c4e1d593249e1b014c7898f0d081a3c2a789c409080e3c4a0ffc1ff11563b6e029897992f21024203908292f341dc206907483ff07f40ff83ad299d254e256897883ff14340ff855b12a6533a2a4c4090a91254ea58839f12a6110c028804f080e10247ec90351eea4264067814b095a227409c4953a962014c4a994d921391526203840b215d07fe05d80b701520eac0f893030aad07f60fe81ff1db61522707c1fb245d3826497858a8a93152445584090816101c0128017215e383c78e41fd83fa07fc76d854900a6013c01188ab0956234c704840d1eda3f540a78f212009382602984ab004a005c7048f1ca0b70b348cf503984ba4c9a818c2ed04c24aba2a4c0b900a61c7c818903920ca152482d506580a6533c82b840d20b140e638f80b9080e102481c8549299e418281cd065215940c605d80a900a240c420384092072425423a90aca12b1c5c38f80b9016e013c2a685491fb23dd443b8327071e426281cd0390a9240d2818c053206241dc83c840d0a9241d2818c71b0e3e0cda803c1ab24b53f9e44491d89e9b005c78ec6ef0b2e0f6a78cc29d22bd3c5e3ce82469e2b096ca554f0f8d621b4a784c7bd12493ba6328870c9dbb02e405483049db7371c0fe496f92de1fba764c025002e0f626e3c021002e455a4bec25d1ff9245605b80a900a607ac0f88175031e0e4c8e88e94920f21ac3e3892491ff0c9c84948d380a60144818840d205d14fe803840d200912ae255840d081e4292255d09d082242820fec1fd03ff14fc25541fd83fa014c0ff8f0b081a3c34787804f1d5a151c45dcec902962166029840f1e2201447738025002e0f6c2cd8f211db107fe02981fd1e1e013c75694b10a863c340a788bf098e12ec46893c5117507f605d80a9080e102c20481fd1e363c5c9608f1c83fb14fc0fe94b103fd12be130890683ff101c0ff44ab9186017c48341ff83fe3d3c76d41ff80a23ba412e890683fb102420584070a7e013c47f89151e023c4c36885471d96033c47c8dc700a23ba4780804f1d5e22fc44a88d107d612ac25783e90d7621a40fe81ff05aa0b4c78c8f0910b2234a48ac04f0a86152c7588ecd02964eec0288f7b1dba229a47fcf15115702ec054847483ff067c05288910f2245a40cf824d02620cf41c981d883fb07fc0fe872c8bb720148d190ff1006002409b453f8a5e14fa2d7c5650c5a16122d5c56d0b3d04ae05c80a90c0e18f418240f3858e1d4c44894ab0e4a45a42d785ab01e603d4122872d025621a435d88d08a7f22ac47f85df0bb625a4011897d081224543608873107214fc29d85051faa3d327efc80d0f353eae2b185829eef0b4c92d4f4d819e02ec05c80a900a2013c7bb84791eea40d4805814b033e00ec12e81f700c2481c39d839322f23d340289035009e3dd416388771f56091a48ac97d081223fc2ed89690e6202ec0548051004611e481a8fd52016097448a4e9b80a240d4163825d009e3dd405b80a902963f640f581f102ea063c1c991931d353f562cd936692fb1cc44be8969017602a40298fe691ff176c4b480bb0152014c47f8fd508223f7c7f3c47921393f7e398923c9fab1cc44be80530e6213b485248d38e12234a47fc4090816176c4b48731017602a491e8479215d176e4b480bb015223fc2ed840b08f23c5a7e6c7c70645176e4b480bb0152014c7e645d78bb61a242eb48ff92d202ec054805311fe3f3623c8f0a91ff25a420494b111fe1cc43034fc9816e02a40f848ff80a23ba42ef87310b363b6c12e891511fe1b0428188369f17009400b869b0d320f727bfcf7f0822102483d4f7fa0ee102c8454f7b804a005c93d4f4f8b3652d27a0cf411f1605ec72e4f4182fe05dc7264f3f80a6013c79381471d913cb644b883a9e4b1a7c37a4f2184ba229a09cc32705a604e24bec4d9098225f24b4c46512d1254639884e492930694a16490f90d622d63e3831c9167087c8e948ab89da1cc645588b3116a25443688731017202a40298051080e407c4878309296d1cc639888cc91371f243f74731816e)))) (q (q (ReplayFast.packedGroup 6 0x7f605b8409017602a491580b72962152c0fe908881df22ac079804f112a1cec3b2873d016e101c01c80511f8a3d848118881033e03ac09b83e507d203bc3924307835a12b409b40ef847e20ea05bc32500a602dc07780bb01520c1c83d840f245641d2183c32501e6013c02980b71ebe051c028901f01de005c011889f20ea034c183873b244e4f9c7fd4307816e03cc02780531ebe051c07580ef064a227c83a80d30736151c83c81ad087211842a98df5082e41341d283070ddd105e0298051203e09841638f2c873702dc02980f301de013c7af8147064a227c83a80d300a2407c1cd9079035a10e4257904d082e0b1c8d78f2d0e7512be05b80f3009e014c7af814701d603bc192889f20ea034c1cd9079035a10e423080b901524bfa230c04f00a63d7c028901f20d20b4c193889923110e6e05b805301de013c7af8325113e41d42ef84b700a2407c286873112d22614230839b064e24c21cdc053209a071c83483a512960e6c8f386c088c3014c05b80ef064a227c83a896900a212bc80f432581e6013c02980b71ebe051c077897920ee52c42a58f2120f102de05b83019d3603ca05bc0f301de0c04029804f113e02dc3688f4f1e0e0c940a3805b1eae3cec1e08f690a1e38f475e8461031603b478f450f809e014c02881471e8e0444163919307260cda230c04f00a601447a382c70152005c75e84610efa1f0495e82f688c3013c029817503163c7c0d3815c87831b4490c4329853a0202192c0f301de0c04029889f016e3d3c78386d10072013c19280d300c21cec3b2832929823d5c075934324324152194c053113e02dc7a786d1060200e40289015009e014c0288f4701a6225478380610e76486481682c9035620ec23088b6864b03bc029889f0602014481794c120ad02de18080b9016e02a40298051064a051c075889506520e847e481e90a8e05d41e0840f205e415c84f91af035a1cec3ba838702ba05ac7d043c1828e014c02890332142417485382c701a646bc0d6932086530c940298051065240cc850905d212e0b1c0698261200d0ca60298051081e5354817905721260b1c0689006864b014c0278f6d081e3dca183c0b90152009400b8dc7060d0c061d594ce81df03cc02980ef1f860c947df83011dba0ad40298ddb10b10c06029804f1e4e03ac0288fb102163cfc01c8025002e3974063830106521d2c04082951db23ea4913873d0ebe046424683d886530c040298e5d018e013c79380eb00a23ec40858f3f00721cfc3b08061244e04641328fa9091a3dec7eb430180a63974063804f1e4e03ac0288fb102163cfc01c80b9016e02a401081751e8205cc1a083c11f9e06ac16983272686496c3b6825d0fd63ea41b8839306020a5415283291f750f0601080b702e60d0405c80a900a60e7ca108fbb24420ca602880531f6207ec16680c7004a005c8fe87ab0e7e018491382651f524a4c7eb432581e6014c02780ef1e4e03ac0288fb102163cfc05b8021235e0b1c39d91c90eca4d0c7e7832502ea0ca472e8f41284205cc7dd834127d90ca607980ef00a60c940ba810b1e7e01447d891af0e861f04163826101a202a400b927301150c96029804f1e4e03ac0858f3f00a23ec48d7873d0ebe00e408c848d1d9103be079803900a60144027815111560c941e08329013e067c0d08f5f1e8e3db47ab840d081e46bc1308f6f1ee61cec39e86d122f21d7c764848d0232003c07782451d8e2342194c0f302a2033c01c805300a2013c287902f1eda415c07591af04c20b1c39d88bf0eca14bc43c8953213a225c194450f81e60544067803900a60144027840f12d207543c7873f0ec2018478388c3235e3d1c28790329187014c027905d1eae143e7bd80eb091a046220bc05300a252dc80f43c1864a033c079803900a6042c05c80a900a2013c1e0841712d2143c6fa901f1ebe230c0cf88bf033252e491890df23d5143e28788a1873e0cd2287c0f3064a105c20788ab1142103447f80eb29a6143a450c05300a2234c6f788a1206523fe029804f1b9e3dbc7b988a18da204aa287c151019e00e4029819f23ea074c90383270f1e097484b8761200604642468f7a882f0c9445580f300a601440279075205e3db407594cf07260e7c47f91f487830c94079815111410ca60cf80eb02a2033c01c873b0e7a1d043b2883b0ebe1e4443c811903aa1234297850f12a10c9645580f302a2033c05b80a900a601440278021002e05d40bf8177064a40bc7b68e931f42067c0458173052a0d0419491a9054e4014823922703ee0b349274329804202dc0b98341009e014c7b68051205e415c78691af04c2496c39d9093239250849f59046864b03cc0bf817500a602a40278017064a023471e432582ea03cc0bf80530152014400b8325011a39b2192c19f01e603ac0ba8021081e3c2c206817702fe0544067803900a63af46de8e871d2e36ec74a86d1025639fc78691af04c221dc92d873b0e7a0ca41928e8f0eca508443c8e7500e2492c757883b0902105c2b583c09e1b014c01082c705a60b3482a942120793c2e0ba80530152005c0468f40918722ac079815100a641d44b488c29e0f40c402992af1deb09747f94ed9802e4afa75ec0a9002e0232756c17f1d593abe03881fb0e493ab606480829d37042c9dd8ec89b8f18f41ed4953894e) (ReplayFast.packedGroup 6 0xc3c4874e4d80da01bc7298e4d23d601bc036898d04b216b472253db8d6617729e7c7ef063e0c3c5f753cd839a072451d53cb9f9a1afa9d2c07b090a128c1e2811b006542868508a98a72f4e5c68584df14754e5e26c84dd14194e2605f838ea6ef07344d4528780f6128c1e29286a6eb1a7c9bb536781f2047a9b2d3410ab544461b09110a6c31c5482c495f802e257a9aec369222140b6351902ca68f06ec1c641fd83fa0e729a1c10b0fdd4cae017801f02454c9e23f8854a6430c3c1905303822a0c7a980c69725ff1c6c3775209a4121afa976c4c31a9d4b9e35583690ded4b2638b9476a5831c6438552bf8d6a15b42ee513ba2764b8295ec36323b244cc97052af904a210a950c7ef229a476294ac6b50bb94a4e10882030b3d4406880888ea517133c25e8d74a50b12f42698d06a4f72494927d13d0ded492e35f923da7b621aa90cc67d0925481e48786c08f931f24492506186fa41828fac6dd214d47ae2fd856d23a31acc2e951c7a24e0c8a8d7c7c5063946a63218d1ea34f045c08a89aca08f13448234fcd9f9a21aa4cdc117022a266a8cfc5ef2509464e00f822ea30b1a043775177899e12628bac2ff0581418638c9060a2af1a5c9e65147817a07c289ad37f2276474a892c8890d7d447e1b18c9a899b133425c8d04920f241c243511d904e1f3c4925111a722121a880c86d23b1434e56d81171ad94336893831ea15b06c406150a790a221ac8ec50a58dba2144435946aa1470b6418450a1839627ea84fc11709324266a2a8322a10b07340c0506b99fe13046a940b788fe02da832c20905c20a4a830c7110e1e1ad46de50598d621c3a82ac4cd099e12e46845047899a12e450441ef836207ba307c6df0c5a183a81ec67d063d183e2b2860ea0631b7434f937aa05f4784360502d89864dea45fc0cf117d402e26e9484a00f01349495005834e45da3d4c1a70f51400e37091a681df1784077432981aa0ca27f9c0d329593f9603694949fab036417c4fd3819e4a827e7c44d28610cce06983329f9306b48804fc3888a4d1a7dfc26325913eee06991849c83038472047f78c761fda45dc03f11753ea60d4815e9f4318b4a3a4f8b81ca504a7bfc2dd28393dee01e935c84eb0b3c13a4f7581aa451a65dc43d19753dce16891c6910b00dc4424f71841609524a9c04d12a53dbe16d88a69d5b00f47564f6985be43a27acc63b28cd3d5e31694069e9f0da442b4f4d83864a2a7a4c501279d3d1e0db93009e83037c9954f3f8c724e92787c7151e1d186e30d91249e7b1c5489a4f3b85c24332796c50b12c93bd630b82af1db33bd478f808e8f733b6431c898912d601b4039862b00e218ec490822105461ee4793c815085d3c861e284249e3f007400f8f1d851a03042124f158b5a36ea788c16b09f93c360b58f0b89f61a4c1ad4f0780de01c49bf4ef5815a02bc146803108493b6676c898e9dbb116c17280c29db33b6436f862b1242218c03680710f6e0a8c10d89109db744a418f4ed98dbe18ac31e898927124dd2764c68d06a93af611082a29d5f07942ae4e9b82d6254274bc5fb25ca174a74ac20122fd3a4e08a945e9d1f1a2c36b4e7f85b6095a72ec02d003608ba720c3ab03dd38f610082549beb15bc31c859e9bdf0c7433e84909bb703446dd4dcf81be02426e3c297252936f622a82e50c3a198a6ddcf31295126160fd948a92d31c5c387495592aa36643198d4492ab18bc3168d408a930d6c15291108957152425548b7806e22da4a9c2a50b36080c1164951890613ea4a5c1bd279524c634a923311ff15dc01948d386b60e42468c5bd293d2336104911e9187166c026822d0c0e0ab436586ee916f031c9fc806091573f941308ef4914f16fc12b413d81fe04f2440c8810436087c53a488194b208845354661837e0e3a32fc65f018219823fbc28505751e563ca879a860301bc07881a522e904ae25f84c50996358a079c6330b0503be350856328f21af205bc30f21a500962d694a0802f0c0445380ef016e1fdc079804f017602a40128017080e102c7c584731e5222047bc40f38fee229c07780b701e63e2c0a880cf0816101c01c804f017602a40288025002e11cc7a48f7907b61b442bf859b02563cf47ac825d03ee489c39e91ad0f2a0ca411192bd1c810ca60bf83288fef22ac05b88a7009e03bc079810b080e102c7bc86d10fee3ca447c88a7016e102c02784071ef23e2c07788b702563d6245bc8a7009e02dc203805129823d22440c8811e39229e07981471199226637a90c10d7d22560fb8f1491030ebc7e447f78aa600947c58f4c8e631ccc360450fa2d2091a257d3f70a8111860cf80d52319105e0bf83a981924bb21cdc69921bd08fe1ce854103fb20e43fb40ef81e603bc0a381fd016e013c2048f6283fb03cc08580ef12aa02dc0278407113e3dc20f9c03d00da03ac0cf8ead01921d2c3a387690e4e20ec11f813481df03bc02e88a681df02dc205840700a203bc4559023210e489c7a78ffc81df02dc2058407017602a402981f31efe421c91580ee83e71cec3b2873d016e101c0798051009e03bc0fe8edb1ec2408c075934320d607cc2a38307210907ce07980b7080e013c7b080eb1f161d7c01c8025002e0f641ed848d0b2e04640ba81f3064b0ea437741fd81de02dc20480bb0152013c0fe922b1ec5)) (q (ReplayFast.packedGroup 6 0x3094a948b3e97bb507c37487cf17ba2daca948c56816f15a435680b6aa57124ca958ea6aa5b55840b588b120aa42ec34994adaab613fa9e4d54d21770d6c9e48356975f05acaa04b49822a52b2463cb492ac2363c36f95830dd21f3c5e78c45061e55ea37ac0af0a591a9eab0816b175e5504458850d118e364c6d6941f02d654b46b6850110a222346d48daf18ba215c35386ab06be369437a835906ae190446686930d1a17749f584fe918f55845d788b10a1a42ec0b5941f2ac255c428084cf2b0e1b7c75381c7118e064aac3c4cf0a0205acaa0941f206236aaab8cd2f0a0642e4ac3554186fa550285dd41f2ae256246c78c450dbe42eca025589ab0255c25d7d5612b122ebcac795911ad93b66428883502d612bc29d81c70a1a06547858ed909f956462808da91b061b7c25c847f288136b636e86df1b59563eac48d92ab17114c2125589aac2507cac48cc90a02133c78f958aab1b042c0c9558b899e1404a0f956e999342e4a0f957d19915626a0f95612a7e55c469e850721724dec78f86df19b552a635f897710ea042c3fc94a9032555be674956f1805332678f8cc92ade2ff278fc16b219a4e1408587f92ada064c00e81c72a220e64349835f09fe3c7c1ac55879ad655bc61755858a0255f2ac1cd612b03141c69e48b182d622c427e557f8a1a3c42abec5031a5d55ee18e821b16b955e61879138aaef135c5e4538b8d464e2aabac50d0e1d55ce187832eaae355846b0556f8dbe501241bc8370d7d55b60c9819701b6023aab5c01d00620f62ab4ccf10a0633ea69dd3850f9e0c7433b867126f52d265a4862f0c622e9a5a4cd3b0c6e2f32594cb490bce17a45944b4999fa17cc5a45565861e1a94196552d8d2215c4a88517785e60e5a82ac0b12a59358e28091769aaf00b40914a2daa9a0d52095cd6320aa551c516812b1aad358e6b190bb2ac944b6288912c9ac735346b184c719f5559e88185d6aacb344c25d8d78aac73d8c81290511f8e240c836556189063a6c0b584ff2abf114c790555d88a61154a50555b88a614b2aacd5110326065c00e81e1011d555e0da8192aaab0d5c1ac80792a99554e03b807906b1554605380b103e2514aaa7d54f0996137c681554f9416131c518495b802e256aaa6c317063200ca99bc077266d55061ac835700f21a34aa0554b86fa0edaaa4c37d2409551e26184dd146955160c9819701b607c29c2c8752709550e16c828ca8031c54a0055418e320df4895835905ca1c32a9fc6a30d4a30d2a9ec6eb0e1954ee1aa861b0d2945ae08c916b03a954e638c837d0e1d549634c83170ae21a52a0fd5250c5e18c45d653d988ca34826a3c5690c864f64a0f4baf9a8e18bc3188bae9a8f2f7c31b8d46a9cb09c4a7246d98bf61b62a9bc1e1077154d6345849b0da5531ea6386f6aa67086c18e55318bb21754a97c459220554b605e81c32255471e10382288f6b471c3da48af90ba218c89387b706420a8c03e88aeaa57042c0e38192aa53086ca45552790a21fc41ce48b191623c32a92cd450c6e2f72a50c7152941537e6cc85ed1a414186830871929bd548e351937aa19b4334335867712ed54868ec88b5a19621ac33d88b49f6b19c47da551f9f9a1b02a8ecbe10c6a36723c2c7850f12449c37486770641546e3c28789224e1ba433b831eaa33140c9bd53d1925e4f42842c5052109545e110821f15d91f2608881c90f9154562bb8694aa27088410f8af6aa230d6c1ab82e30519543ea028c50aa1b0c3c4bb550b88ca14eaa84c2612045541e34883549db70c3c0888edb0309432686486baaa0b467c56f5503a7760f14a80c04b07b553fe0858924a19b4dec42e8671219953f687c85d6a9f7086c5ac54f9a9aa3d5a5c9c62d172553de25b94f5124953cea7985030a0a2adaa7ac10b277529a62858a68a9e734e42858aca8e671ccc35e54f1906e51aaa3ac36925b55026316940928e953be31a8850a9db088410f8ae2a9d7045424954e98f9e42d2a73c63328811a9e32186a70de94e66187885f27312f2608a924a93ab2e045e4813113a953960ac8358a9c7133c61f4b938c622e4aa70c4ad1c61537e1be8ec8a9bb515c24c54db861e220418e54d98a221bd22d8c3eb0bce131c2d8438582de0e1427d868b0e1d16c635f8871108e16c2a6bc30f0d5a1cb2a6ac92f0645534e4129116a98b1fe48fd54c189ce1b4aa5cc4f70d2952de08a899ca96b0884729ce53090d243e187890f0d7d52c635f886b107a3d5a86ac16b21a952b6a2b8e92830305640c054a9838e0e72a50c6b10e154fde35093f6a92b0884a45c30f0639227644e86e89ae312f42678d709e4f18b47934d2980fe10ba458cd291e3e3b640b588b0a1ab435427d4d3f88aa030a5d5cd3f0c6a18cc5d54d3f97a618dc69f4f278c6218bc5d44f1d8d1613ea694c02d005e3c7243ecf2710f92afe2678ab5822e492a559cab51a522acc2818abe9a5314142858d28956b141c2808509156932fe65f850b1529504e1879412a90b073491b484586d248da421c843108a1f3c412942f0641519e17682baa86311242ab524ba8e6492a3e4c3690f9150be33e8496a85b037c046541da29a1aeaa09c2150639501e245817109f54fe62248424a7ef178435e53ed8c6603ba81ed03d092d4ef69de8498a7d70f2c9f3c45108493b26764870e9ca7) (q (ReplayFast.packedGroup 6 0x52a24b0ccd118062efc665495f88aa01ec345848b006602e4a5e8666921f18ec2b7862708aa0a546bd93010d321bbc1128227124e0f1419b821500f6182478585a10caa45fc49d869d12be09b45988b6d161e2d54263890e92bf40a4822826110c924ee34c8695297a0c6c9c794a4924f115403d856f08463c94345848b0066014402980b9002e199c4af8961124e24ec1b790c49e4b108c22a807b0ade1a6478586550b761a5418d94a500424e3a785c45500f6199c05c803302d213ec2a686b7294a1a526bdc56f0c760a143118d7b02d63c2c7a683589e3f44047924dad88ea15626bdc56f0c760a14311862700f61a646c88d7a9b370de497b4d7b9af605ac7858359220e3d9487b4d918c76437a6bdc08705fe0af26bac489084935c66c284c71a4d35566b68a55097e360a6a9d2851aaa132c5154ceb9c120c72669ccb117f204c44fa4cc98d3e1a9462f4c618442548262cc5ed174130d60b584fe916f0a7445b4c29816e120c0b5951100623a6c9e384fe97c305ac1ab4bdf815a02ac1c74bd38bda17bc598448f8e3e123a5e6c1311ec52f1e1b48396978705acaac4b038a464e82338c63f2601123e0f29548816f19c461a86711e4e02dc2478d9b1606130c6bd4b03816e3c9c338848f1b362f4c625958f1ca5123e581848f0d262f0a247cbe10ce202dcacc80b70ce22f1c5e6848f0dbe05ac1ab835f1756543c44394050a2230da581cb032a592f366b892ec93770c3c4dd94049607123c2418b02978f02dc3388bc6939b273426f8b9e960705ac58149bb896e26ec25146718ce21a4c0b5905516072c0c9d04bc382d65502581c4ff0a523c824ddc10b227123fe7da85848ce32f8433848af8aea23fa338c8af13762f3411086350ce2123c6c8869f2a4217bc5ad49bb960615943168671115e54fc4dd4b03891e415423e8671115e54fc2b2862d0dbe467c42a8b069377467c5a384d7137520ae35481311e9e20ac25849cb89ba130c4e548cd8d3e449228dc51b0b0922be5f08bdf115e1a7c36e848f02d641541ab835b08fa233426184cf176630a46a982210aca42c2466c48f20aa0d7c23e88cd16062f0c602c6f926ea223a581c0b717561a7c36e856510aa5412466c8cd04e20d7c24790550d1e1a2c23e869f0dba30142808d6b016e2eac2b28855233e2c0a5d9c4c3099e2eca602c2210c6a05ac34f86dd2b36217442887390cf620fc446850d0a22161437b84fd0bc219049f585dd1b012f7e0b58bdf0ce12f860b58bdf86ae1a6c2418e9b20aa1c1ca1b4b958bde2dba457c671091e02dc6b78501099e22bc5f0951d172922be338848f1ade133c280816b06b609c436f862d10ba183c411841509fe3c4423e850d2a5519c679380b71b3e3c9c6c98f2717c630142478671061a14047938bdf1b5a513a338cc051e4e123c2808bdf1b5a05ac1ab835b06be09c4630867118b20884457467182d60d6c138835706be14045ef88512b36183c4468671082a55fc89f4c61ab0a31825efc6350c5a2f7a602cf271ad922be0b586ab061e22bc39c82710a1a3c2a247c48f180a30d605b8d88980b301424780b71ace140461a8bd30dbe33245e04c35980a02dc2478d67099e140461a4cc997564e2a61acd990dbe18c4a029523186d301624780b7178f3c9c6cf4baf81b211aa5cac2211a75146e420851a96ff0364165915e891f2ebc24748558d4a4e62247c8551ac22dfc5e386df0c5a123c5ca4bc7979a35d46218221177f12f4729448f8dca54fc2b2848f04422efc5bc84bd08fe4e62247d4b1091e53e25cac85d2716449c5df949518692dfe7938d9290ab02dc5d5885519922dfc26785011e3d2e4e0ac958c96ff3c9c6d48f271992140436f856510ba20fc7ab8221178e4c9c5bf4855816e215431a8b93172921566648855099e1404ab74855999214047938cd319d611fc36f862d0aca217442a8c0499933c9c6648d6cab3f515424b559daa6e030aaa0d54120a942c618790b0a6070c3c981558584420c3c4574855861e1abc42a5327861e1abc9934f27ab0a02dc34b871d1e4d3d6e0a38f5aab370884457513d9e9e44f4a4547b584421ed415148dd843e2372a1bd4372a215616ac2952ca0ab05ac9d084ff20aa556aaccc5011acd24be10f8af491bb522c49788dc916322c45985597a28a56569ea831eab271f1c3b855918e2a3cf422d9058a553014c954544f8442513aac7c21b16c151460b59450a8031ac4a005585816e1c5434b8f278c7e1bba5d5cf27175555c61e68400a8af0454a2b5559832606540218122a98b0ba4a4953d9809a08a226ac4d51a0612fc5054ed98d7e430437b4e978a6a10b26abc56d1d2d2f76081814088ef02fc23b48b183a2531437444d58976135451840b7aac202dc353c16b11621a9ca889559003a355a353c16b0d260c6427f8453084a007c091956c816f1a9cab0952d016e231e2738f0e899b119465c40b7aac2231cac28471283e02dc26686df0dd21f3cab88bdd27b2411c76c55898972341a9ecc46516623054a948ba097bb507c5ee8ed920d735542608d0097bb119468044cd97ba35149ec8e11099a41aa05bd561118e1a9cac285fb283e12dc36895890dbe3b6437487cf2ae2119460a8d1f1a0e02dc6805589ab0a11c45ee8d4527b237e2ac3c50d06be4d82ac1d56d2af7011c0cb5571975a) (ReplayFast.packedGroup 6 0x52c8e14f1b8812102c78d56358096047ab19c59b046158c6a1c9120a44b489417a562f8d72181ab16c44908e958ae1ed802f023d58a61338060ac4f156cb12c44d2619588e25484e0ac4300dc031561f8d4a1a8c605561d815602fc23a561b89522822b0cc4491e41585e0b9960b8036582ab0ac313068d584e0de8172ac2307040a1560f809a00cc1e98230ac1b01c40378e468f4f388c70e87a71c41582e01783da9ecb00c40178f64ac1310ec14e8b7eac0f01c4162829722c1581616282f8959b18ec9804a9b959a269c0e88a9aac071c6c2af56018ada17ec2cf55ff84120b848bf5545aa8a57f60d98192abf70034009922e952f2a5c0e881cd13452a5e4fc81cb152d57e616f925121c557de318864a8a77111c21d853aaba318e4ae855f58ed21c9c240951cabe7148c27d55f185d2095a80bc115202d50c6290943109f123fe27d84ff08a60f146cd9554916b22d433688fe916b22d435e524b822e1424925458188fe1b7442a85811ca557be25b8e528463013411855ed8a0a3a9a602c4c3180957ae08584a287a31a3c27d84ff07a2562aaf4c42309f1579e28591f4abcb013474155b5897a56d49ce55e3809e555407f8032abc316b42d2907a9bb70b1c6ed55df96d657763178b3e9f131aac7c48856abb706c40b955d9a2a60952aebc03901da05dc067815d2ade018aaeac07905c2030aae9c43d077e0fba7e9c0ed033a0572108c28f0516084431045338a66068c7e952c5835a4b12921c61d248557462b786229017208440555cfa04a0c9c8364f49a8aa3d22abac35f2ae957360688064ab974d8419c55c98ae64e1aae3c6a91f121be2ae2c16b0d260d5a9bcc68d0d1605ac9bc93a0ab87140c42855c18fb656f2adfc11712494186345906109f156f61888346ab770c4c19651c3819e074c8e18062ab73056442d44998a121262adbc31306c20cb2adac86b1042445aad9d387050a541a9c3c63b270d0ca601e83289fab0b2c7ea55b1828a56c2aa5c7192a953abe38f8eae9177032c45d4f7b81923dea82cc71520b1550631e95409fdb1b747f6516f85ae45ba47bc07311ed450e0ce9142a6ab06849aa532d81be4cb295dc2cd257525d612e89749aaf1acc6ab55b1833e54729a9c79f0e82018400282469fe7052c7f9840721fe21e4008800326a556be17f82fd0185563638b958ca8af3a4c1889456ab5b15d488150598d621c2c1759058ab571ad432e870ca6a34d4438855a9822e1fbaad3c04b07b1569607191ccab47079cac75391a7221af2ad0c3112b3704444bb559585be5062ac7c38106fe030aa37c71706fe1c3416f946eab1b148c2ae528bab2a52f26afc5f316d533fe9458cff09b2357a444c88928d545d604391748323011c0258190ab0b01dc03d84feaaff1a2c3468108aadf1ddc39e556983ca06624ebc36313ad0e360e1838caa9f55a4280850719e95526281902ca7374e6c0da81bb032955062b882250b3d451e0569146a7fb06640ca80f927f954b612e901caa5700cc0b39554a49f0da4399503f86c6493c8e9503b90ea1aea7f7c297072d3fb637086df19553b3614b92e09ce740ec7398fec9d0701ec7664e7983860d5a733ce67207e3a0c14d8ff49ccf399c14b829d1cf1399e73382991fdd548e1b4836316e12c5e58b85071631172e2e584fc926f05a449b55218a5a13f29ecc2d905be188a9b5c33d20d911de0558476a5b715bc2cf804d25b5081610293d89e5700b49b54ecd878a00ca638cc7118ea134c6464c71899e31c2758cf2b1d9a052c758551d81d604da795c14702a23caaa87c2e3052554163058276921f15bc48754f9a0a2098481254c385ce094a0b0c161032606cc08453af8d564eba4a4c4ad129152f61b18398a9630d0c4d854a9a0da4224379908ca8eb122c0b49475294b562c27f547589f213ec212816921f9513e0b284faa89718dc5a154378d3e512c9ce53c786c62f9a9ccc03900c54dd65898b2106c22c92916d1f7245a2bf27dacfb529863f8a993d5472a9d09be10d826e98e3136463852f78436474a976c1030d292e7e05680ab07192e6e5cf84cf17354b6e2b78627241a167a905c04724b13ed61338fb4921f243c31151f786d20dbc58a48fb802e23ea76cc69f1db1226634f8898a27f140c89f4b5f96be551289fc4650a814496812825d1ffd44061b1913f23ee0d22862d05304c240a2858c4850066046c251506ba0da41441ca8fc6a0ab0d8c1a249f386c227ca823d04720d53ed6a6190129ecb0c6c9194c678096048a5fecc6706de2ff2793c7d5111d3c9607d80fd0d293c2e19a86d49b1b09b4132901296bf06dc0c9495f91be4762493c23d2235243e31d856f124e167c112804d0c4e0f14487845500f61a644af86ef0e422d7c2b786990d661954a5e8695006603eca528105032e13ec0db936c96bf243c31d856f0c4e249c2cf804d044a0f144af845500f6199c05c80bd006605a45af4bbf81f20652493c63b0b36249a5afc52d09f525865af823d1b19243e31d890f124d24ee0438194926f122c27d4927857e0aec0439274921f35ec34c863b0dde4c042b7862708aa01ec10a8225044e249c1e2895f1e16243c32a893b0d3a258449b895b00664e3c0b4811b0325258662e8daf28ea33b249bc961126e4b6c1b0920a926f24dc6178c3b17ea00cc25e831102d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f562038f149f87096c14b88649f7f111421d84411c5238b471583cb21b1396e2d28263058e36dc038806f0016388470c8fbf048e0d4417182950f460a3c3f686090c9536de163922f1122457c0fa81fb10620a54710864b27ba4484304834d2a2121362d2884d2d912ebe0d781a71c6213d470c48878286385a426c001001645b23fdc5a100a6173c2de8e1f1c660b1c1318eb9109a49dc716840f0ff6214e039843524c521362de8e330b9e387c13182c70b420b94710807103f648bc8768e2d086a1fee87c8e2a8f87385ca01925a8ea304fc70b45f589ea38640d2840599c6385a006c00d077a0dac71982cb01b210dc3ad88910ea220743f687af08de101432585a10b5a387c8038e1d27c6096471044058a060efc6db862f10f90dae3e1836b04da3f521b5c26d0f86168c20282cb01b210dc6db82f70ff60fc440391a3109620c440d85f50bf23f0c32695f7175e11bc28194ef0fae223442693b910060dac28b914e8ff70b2c06c87c305ee168c2028437001a1fec1f988072346212c418881b100617e432695f7175e11bc1b585170a06221a3fdc00d059603643e182f70b46101421b87fb1036214c4018baf08de1934afb85030a261aa41b587388ff7001c06c840524811f0e2d184050596036421b87bf0f761f0c8d187fb103a4f841f98fc30c9a11bc1de83bf0a221824715958b1c6139268c78e1899c7066c0a14ca7a75656f2634c2b1241516d62dd85b498ab021c0cc4c018c6a18cc5d84bff89ae13746ad4bf19c92396a5cccc01194e0d8462a4b8398a2338c1b08ca297032e045ff836f18d12e061b4836317dd2dce600836906c62fc24f9c9f316e62e0c1b78b9893e7548c5c083611719279e4eb89f31405275e4eb89e69e473f1c0a78f229d43053c0a981551d4138ee06791be9c6f38dc14d82971c7538de71b82991e6d28be8d38a2ead9703548d84dfb89d237ea433c0c710cd5b2616a826524c55b1e4db811713295b16069840d262d5b0e2239154847f141411f552180220fba9e3d3c72002097481453c784ca09ac7f150c586b606ec1aa4febad5a1a526c6c9a7022a2b0a4eccd8d2189275e4eb89d89f4f09ac1328fa69df754840614ee19df63b841308eec9fc304140b94ccd9fc23faa64ac369278d30ce6198c9506c23332b60c637054507f60e881fd0a795afe0188230a85f045ca1791389a5b14242858d2cace3045cb3856bd890e44cc66756bb82224332a5fd4bf1e9d548605a80b100f601dca9056b980ea01e437582be9dc309941368ee0ad6f3a5415c4ed585360a6476a549d80f601e4a4e54858d1a1a442e954438a0a5212945cfc102963d727c0c1471df93b06357813128853ad6188928a91d723ac75a4e559caa3e040bd8ec0ad6b07240888ec09fc30994136826b1fc1395e0bd8e56ad6700ac00c83daad6305e40ea526b89420f72445c88b24d63ea2b57c30905713f362f7821f1f9a4762b56c031005e0c6ab37c56d2cdd5aae36f862f0a162142a8ac6b52a29584e27f961309f15aa615382dd06b606ec06156a78dce599e2f79666ad4b5a8c1408a2cad4700cc0b89554ad430a1418c817106b55a7e03c807b25d15a7614287f72d370afcb4cc0dd01195a5e2828850ad2b062c27f569393b6045c4cc569188aa13e2124c1f704ba0922a8bc6a50f7a522a98bc063262e1d1296ec04d25ba0f72a7dd51729f62f2ab47c67b06395676ad7959cad1b49bcae9568b81be58b28f0d1e127ed59b631a966cad1307942ad56878e760182b42c0e105815a0e10195e4ad031a949c8567f9ace17846b4567d8bde35f2519c4d71465288608a8a549347268c08b8a20acf70c44139834aacf318ecb3bc5730c4559d610f895ea3bf40a47b3832720e109be8ef826eaa770d4c279953aace715cc3288622a8cf0d84667839704e2519ab38c509227159beaff85dc929713fc4a584f8acdb088445a566bacd21772967c01d259d59a61739492accf087c45a56658c7a167a6abcd572941565622d9594a3ff1944a50501b86de1a942f4901b23fe476273cc1bd1cf156ee35a86510ba9406e11e95ba9fef1a64377863d28753fae7f5826104ba3fda7f5cfeb04ce406a0ebc53503ad598e06882c501494896b1482672449318634f863518c159860bf803d0192020431b8eaca2d703ac0cf916aa4b3011492c565f86de0c4c1a254b9a9720d6a922c63b050a0d641aa869109ea189a7c3c45b24893926b2f8f871c91442e14e80cb221503f607c80fd09f5569603c82e52b49597e0bf8e489c8b05fc0bb8e4499cf41a42d3901c98d70b4c1254c0199ce31ac1b78c009e2b111478a565d875649d2b2dc1a101ae1d6ab2cc65f0cc6116c387565785ca0a4a3eccccf06c21f62b2ad6552002414c12d9028acab5954134825f202559567f882631fc5594e38c958f0e1d52fea5f9462ac9f155c071855aa23f1c6c27186d29d87334488f8d849d6f387c75b81791d85392672c81771c913e1e0bd8f86ac975934b258b6cac9b5934b278b62aca3087c10d8b7aac9f17845b4564d8bd217bc6cb564b9b3e17946d256498be2367a772cee5018558a601d9628ac8f00ec0315645856608aab21c15502963d8a9a9c26126a5590601b8080ac7f02b423a563d81e204dab1dc0f102b90a1e32a82870c450a2ea1c828aac7300b40a05637833e) (ReplayFast.packedGroup 6 0x714719819b0b4216fc2e18e351c5211141068e17037e06e40e081b31c4e38647188e1b05ae1bcc03780cf24a5083605580bd22fe080470e82671c460c2471282671c460eac1cf820d1c3552c61ae94b0a5e73874135826721cf38cc9798e229e2745fc70f484d909a38bca0181550366386a426c84d1e26386a426c84d1c66052c70b8e250da206e40e0895109d53c4e7df80bd036606c40db81b51c2e38647188e2721ce389470f96fd01a2034c7118f131c595bf616b86f300de066c05f875b19661fb4256864d2df738a48b7c5a121b521367df80bd109a387c87396391c2d21362d2826505aa066c8b78e170366386c067884d0816103c71496c387f238b28b7c2d50336052c70d81b1036e06d470c8e311c4e01bc193824b23161e7c06887e922de388a873c14b1c36389405580bd2d86034487356f1895a0fcab61c1b51c4e0b5c0db8e310de6111c0d88e1900de066c05e875b0fda5bc432650e7a1ce388aa70c0bd22fe57fc1008e211c3a01c416894e12bfe38841688071017a45fc1008e1d04ae04a48aa8e33088a170c714420d825238cc0678e27033602f46da8e9522fe57fc12b8e1d003a00c4106820b1c42170c2e085bf0d2a38a471a84452da61cfcb2384091c5e126c1ec52f3817e02ac05e85bf2626198c12c92f2825302f4b7e96c3025238d40678e27033602f46da91591c3a00ecaf8917f2bfe01842d085cd0b9e388439f91531c525b4c9b184431c5613c471856c3825238d405e8e231eeb09b471383950592033c74a8e1d0076489414a82971c4208248638259051a38a42d0861d26c638aa094c0cf1c4e02f40948e2304da3dd43df8e950e7e58a470e4129819e04a470c81bd2d8602f4b7d96fd84d65332b7dce31088e456470e96f9a2aa5bdeaff80711c415ba6152830482535b0c0cd806f025238a42d1844508161ca40e2c25104d6080470e4129838e04a40ac81c500de5b0c05f8db504a200c41008e1d080209ac2e8915522a611042788e2aad8702f41688e21041245fa28bc2d504ca10cc22b844b08a219347188e2d1c56103c06988530a2e11baa8ac0d30ea953860da81c31c365b0c71841338412388403882011c3a385cb7b82e7095a38c40e181f50b4236d404f8e35088a5384a8a8e2b026638b49af80e51c36388c1339154aa2b082410582e7038613c4a8a84f511a5538670e8e17095a38c40fa80290046030c22684531c5a38ac099c3bf007649347dd880102661c9204fc2091c42080470e802900465ba42e7809f29c238a2b74c2091c42080470e80310052008ca4f8e29095a12a47188e2f08b643dc38481c32dd21eb4b6880e6adef082471082011c3a00c4014802305a238d4b7a90f71c6212b471485cf293d5bd61688e35058a388c04f96e8ad9b5b342d095f0ad9b0264b7a8e2322b25b3470e56f5858a5bceaff8e20ade3168412b5639ac7245fab76c5f504d64bb68ac8e1c8013002409a40d98b42036471682e11c4201c416d8e2305d238d41619435107620c43c5864d018202f437886f31c6214b4297854b0a86386c7178395029a076206cc2e11c4201c416d8e2305d238d416180d908761d6c3a987ed0eee192c326860b0de638ac71884f51c324fc48b6c34302bd3ece0d583270b8e200c8de879d001e09322e3c00900163eca199d6e503b1027e2e78e290b7e38cc062803b081609ac032873b0e86027c3e08e2305ef0b1414b82f6813f0394716809f086e10ec71485cf1c69027e0708e1b01ca38b406280af015600ec2d080711b6a5bac7148407066617d43a0879122da027c16782d11c4e38d42e385cd25da385c0a584ad1c621c247a6852d072614bc0ec52ed827e0404976516da2aa45b441d56eb815e4b4ab74c0e51c5a5bac06280e51c5a038470d96e91c3e02b4b788e292dda094ab78c0e11c36052c0cf807101ca38b406284071fe612b4b238e310e761cfc41d96d305a2389cb77d2c31c695bb601880af08015bae21a84371c560f8471456e980e2052c0cf82cd04ba45547bb8439087638947138e311c6a5b9e1cf8f4cadcb052c3a8526d858a0a5c912926d23f95b8e2568750adc31ffc86382591c5216842df83f3081638cab6fc61d09fd5b768ad8e1cadb7168433356d9880e102471685431c5d5b5e1a0817502e55b560d082c910755b4e03882cf10051fee04d80a1086e10d421c843b1c5238ac7188e3500f60f84aca87fb1c455b4622787090a8614b286cc3cd21b139260d681a91c915b3e711826701b20b2c12c82f72bef0a5c710400d801a11ba7b7d35f080e099c01d85f4849f093c105820904020ae41aa93230412080415f863b0572388412785a1006200b401480511ede38b4072927927f23b947188e2b089e04fc71a8e170c1612b49334f6f841200b470d82951c420d040fa843701ae3dbc71a82d12bed3dbe1048201057236d470e85a1041608347b785cd1c6652e471596cd84d600ec9b156c9873e3892afbc07123fa46943a9819f0ea1538687b94e0aa470eac71245f581a60192289c1a10356069c70d8e17269a3862006c407088a21bc92683f3001a38ac28985f51c61533674a8e1c8f630b443d853e1a1f238a29dcc75b0ea6203c3bb841d0022057a931c0af05c65332707c0711c1d496e7109241a7be38628dfc19f22db0674724ce491c2d401e06c82d504c2)) (q (ReplayFast.packedGroup 6 0x1bc44888310c9e18242a44f17805e009ca828e1704920c9c713828d0c9a16843be87e9013e38943df8e23073e21fc71680d31c1e38849ef8e1900de48bc0fb8e1d24c6440a3dfc02f2a5e0a34068877d0c9a16841308e0f1c42541470b8249064e389c71a8db70f7e01bc1c992408f7f03446db82f900163c5c3df47e985ba0b8c7118e2101a2098470743778efa193412495051c2e00b42e191e52bfe45fc7198e231c420b9c068826d1c4e06ac1bb943506c21f04b0247e7aa0a385c0108027013e4bd40728e2724be0c9c70f47ab89ea38aa326c02f07f9092601783fd25de115c71895051c2e10cc0d6844b1c5a034c074828d08a238ac03991bd0eb62074448883122d2116471a85a10c9a38cc2e18e1f130a092c1248e2104c238744a98e228c9b103c23785110c991e861ff8e328c8f191c032466984c24734323c00504890fee3b5898486ef0fec71183771c3e146616d872686ef541470b81ab00e20a3419383770866115c22c80a51c6238d43f4923e86ef541470b832703f60fec71181ab00e20a340178021004e027c95a87ab0fce200c13d83770c121bc43238e3505be030c33480e10b7a386c719814b04ca1e821fdd5051c2e06ac038828d005e597470c85191c560fec70f83272c724ad43f3880306e24d6c21a843f0726386c7168e3102d23d1ab1cc43308ae1164a1a8e312c7238d21fdd65d1c32041c082802d1b6a17441fd96df8182094ab1cc7eb247d0fee6da965d1c32041408385d107f51466b2e8e19020e04140178db508a21464b1c8e1e8a331144b2e8e192a0a385c0d58071051a03a401781fb064e4ad43d587e7100647f41b8837705e613d48b18e310f3e146487f9486a56b1e7495a8984acbb541470b81ab01d2057ca828e17035601c4146917d014a1df621992ee8ef31df43f587af0ef21e740fd832704ea091417992a6ac7317442005333a6663892ae6c021004e027c06280d30186113c71645d18b92174434a5505813e050a146c2c3005a45fc1464727805a45fa146c2c3005e006c01080271c3e0b5416982c7059a38d47138e231c420a34393954d06a254142a48e1d0cca198c01d825d0e0a122c2d080991b6a1a542e285b51c5238cc9b194811c55541670f82cd1c420b4c713872706a20b5471a94e189165b7a393ce1f058e388c04f802705860a341698e270042030c1668e21005a448417f8386851b387c1698e270586027c146839105aa38d422a8e2b08b238a41df845b1c6200841668e21058e388c1698e2701460274074802f0036009c1a0954d06a238647d487790efe203c20e86090a9238740fb8726851b0b5471a84551c56116471483bf08b638c41668e21058e388c1698e27013a0b0c074802d0cae0a3414982a506820d4470e8e1903ee3ea43bc872780761c9a9f3c03107f9145e2d282d504ca091c3d1881d0fda145a913c02d013e1d4421d80d30b4200c4a7092271c3e0824710807105a22244418864b0c12182c9f38e2aa44f538406981f50052008c04f82d52a0a01c40398e211c560b6410184511c3a030c070825d1c36091c0a591790e76489aa82c2d50876034c0fa809f100622443ce87af049a0c9c7128e2705ba0e7c1c3834106060a5414091fd1c4153860148023035a067c0d58e311c36389c22b8f7ea96310ec22284411c5a38a4715807b10fd4fc60698db52466018c203840f1c5238cc2e183fca61310ec16b8802a5e73884038873b10764b5e2898e26a4a711142d683f086bb0b641ae51cd84c25732873c2df23993da6067815500c5019e3d1917910121cec1f8800700cd221e44381af0346389c70d96c92611221e22282d100e23da444385ad0ab1221e03882d1088a034c3ad8809080e027c4434f6981a61d6c4048407013e1684443d6f1110d340e22982511c564934400880d2bfe32ec7104cb39c4207d43d4c2d12a0909462d082510ab339fc70f42518b4210dc069809f0b5a38d422d82df0cc6438c96186090de2389c00492650186388403b81fb0f523862004c2d3009e385c0d583271c4a3da4a678e1b0726052c1ba87e70fd21da400480a4837f01c414b915e813f027c1288e28813f027c70f8cb31c2e06fc71382d32c3a38b40d98e1b01ae101c21b855921ce16b46818e34a1cf36ec12e82651c3a389496b8e329a0732cc70b809f1c3e06fc0e080bf017a16842d386671c664d843024559ac3a38b46598e170366386c0e08e310a6a38bc2ac8403094a340a659d61d1c5a10dc04f8e1f033632cc70d80d721ce12b471881c3037a389c70c93f105a60c9c037814b2311439eb0e8e2d1966386c21b80d71fe532ceb0e8e2d086e027c70f81b1036e06d470c8e311c4e034c2568cb29b8f110c7148447087e38d471583cb11a121369158e1a86bb0a9499c4251817e4b4a106d439052507160689628813f027c05e96388253170c129409f838a38d470b884d013e04a20e2c0bd22fe071404f8e16838b08041048e21041607140558e1b036206d470c835d1c4e38941a1965d1c42387471182b9052e2b82094c0bd22fe386c0da8e27036238640e2820b041252c4710409f838a033c0a5820d1c6a094410082091c3a388401d80610e761d0c3b287c1013e389c0948dc721cd027e0cd81bb013e4fc409b420d909a53840e2c0bd22fe08040e2884d25e638d20e2c0bd04ae) (q (ReplayFast.packedGroup 6 0xa340168e0f245e38840fb835127ba4f7c70e9411052a0e4c8b08e22847316842d696ee8027015471383771c62092c0098e350782116c38496db0ba501561248e292a0a385c06c8e1f051a03a4193824b002638d41e088030ea6462439f879d0ba60fac1f6864701b2387c074823900aa1c922e9d5051c2e0a34074918910061e748d180d91c3e09243be8e288027092c06c8e1f06ee38c40ad8e19049238a414680210b5a1744401918b23461e74130824d1c46004c94483f1080e38b22e8c3771c62056c2e88e1884970ddc718815b1c32092c2e8c0730f55092e2e88e2301b2387c14688030f3a092c71a82e51c4209848b1424b849238a414685ad04c2092a2e8c0d91c3e0924714828d05be0b6471a8e210b5a01c48b2898481b31c9c2e882db1c460344a828e1705ce389c0d580d88b8f056c70c82491c5213d465d8e2a8a33116c38487ac87f70084013809f018a034c061844d1c590dde01683771c3e460471383771c3e146471180d12a0a385c0d6802d04aa03648bf4377aa0a385c1bb83270fd2389a1bbc3771c46092471485d31c6a16b41fd95051c2e06b4256828d01d219342e391bc8fd30ddc71182491c52174c71a85ad07f6143404f8e25073e0e3ca50833c87f7092471495051c2e03a416c82dd1c42389c19383fb25891efe9998e268ef33ecc7138e25073e47b22e9c3771c46541470b81ad049238a4256815b1c320a34074809f05be57341e091bd0ba60c9c70d8e27074a03841c3816703d10f060ad8e19005a01c40398e21078238aa2e9c3771c460b7cae695051c2e06b41248e29095a0a34074814b231910762d6826102bd0dde06895051c2e06b41248e29095a056c70c828d005a09840af85ad0b4e38d4719837700e201cc7108e2b05ca0f0630e817105250ddea828e17051a06b471282491c5212b4074918d237a052ca0183271c360f04713415fa6e257ec1fa415b849238a4a828e17051a01bc0d283771c3e1fa4711841d01a216840ad8e31095a110c3ad880907ea004c130922e82b7056c71380270fd2388c0af8021013e03443bc87bf1c6a05641248e29005e006c3848833087a38ac92185d290671efc71a815b1c4e1c243f48e2302be027c06895051c2e0694037828d01d21d4c3bb8f170721056e3f48e2306ee387ca828e17064e056a3f4c7bf1c6a0ddc70f95051c2e069403782491c520a340748021004e027c16f95cd0ef2030c07080e51c3638b40a584371c4a25248c48e31064e5b9c71347798f7e38d4a828e17034a01bc1248e29051a10cc22a845b089e1d6c7158e311c5a20243f4441d8f7e38d4a828e17034a01bc1248e29051a388c06887790eb6202420e845508b6113c7158e311c5a1fa61df84ad080e0fba28fc6110ddd10761248e292a0a385c04f81590f7e38d4711815f083a0ddc70f83271c4e1fa471884ad01a20694146806f0ef21d6c41987530eee03a443b86f10a3d21de04f839106823ea23f4c0270042030c017801b0e12525c1c8954d29c20d6a3bcd5051c2e0ddc70f841d064e389c711815f0f7e38d40ac82491c5200bc00d8021004e027c2198443087a030c7188e2b0e12525c30e85d387225534469441d9c46057c1bb8e1f049238a4a828e170042009c04f841d086610dc061935f10ee386a20ece2302b6389c06887bf1c6a541470b81a500de0924714828d01d246f42568343a58638c20adc15f01a21efc71a83771c3e541470b81a500de0924714828d005a0d0c3a985d302b6203471083410526182430e8e2b077e10721a1c2491c52541470b8021004e027c219843701864d7c4818e1a82bf1efc71a83771c3e541470b81a5051a03a417582e51c4e38841a1877902bd1efe1bb8e1f2a0a385c0d282491c520a342d6844511163d1c71180d10f7e0c9c3f48e269e8f222c1248e2906ee387ca828e17034a03a416c82dd1c42389c1a183271ee61e6c3bb815e9117092471483771c3e16b4a828e1701d20084013809f1e8e031406980d10c9a030c7168e23064e11342248e271c4a38c4715839f2572222a7a3c2491c5211141bb8e1f0b5a541470b81a500de0a34448875b22d220243df8f471c4609840128013000a0fd409891829e8f541470b83771c3e1efc71283271c4e09247148445034a0a3403787530eee03a404f839f070e3c5e1a0815e8f7f092471484452a0a385c0d2828d00de1d6c404889122d20ddc70f85ad01d246243bed18b049a004c02f83f08c9b092471495051c2e03a40108027013e031406980c31c5a11342248e311f9238aa1bbc3770ba300b412a4377805a460471383771c6616fc2e8415b849238a4a828e1700de0694074828d237a12a471784ad1c6222443f587530eee4d541b8815b1c360e4c0ba928e8ba7092471495051c2e01bc0d280e9051a46f42548e2f095a38c444887eb0ea61ddc97d8343254e05d49aa8393251e386a2e8c2491c5238d422295051c2e0694037828d01d2146471180d12bfe1d4c710877722d90ddea82824902b2177c1bb82e90e4d0ddeabf94850ba61a3c0844107820a041c2e84249aa0a385c0178249035a4b8c7184249aa0a385c12483771c3e38941938e270efa19342d0828d005e006c0108027013e36d43f487bf1c4621fc1cf8e2d071e0e1c06986f10d6a553478b826504ba38cc70e85b70b7a1a5471a81071c32) (ReplayFast.packedGroup 6 0x14bc29884ed1c5d15262a4855887e7102c01d84330026027c9b180651c561cec22987ff1c625b8c1f94549869a38d475c809f05aa145c061806721b638a422285d28a2f0b5475c809f018210cc2a485d31c5221fc22b84511c5a38c4715840f10a6145c0d481af03f638647138e2106a250440fb8e1c8ba7102c6dd4549aa0a026a1a6ceb9013e036416f8e2d0186034c207843308b2115422d8e291c5638c49268073100e468c40491690e8a191c326936300763874a1e8e1f284e416c2e98e271c42195ca088351069a1522326c26504d6387ca1e8e1c8c8f027c75c80d91c5a115471584591c5249344048745234601cc22d8e310866103c06982df0cb6174c70f96ed00764bb22e9c013013e0994a1380691c4e5b941c785d1874a386a2e3d2971c4d0fee9588e3487db388c70e83c185b25ba21bbc2cb10050be618282950f510a3690d8e30849705cc70c42399c52387c16380d30866004c04f90071c6a115422d8e2b1c6201cc1df84071c92200c8d196e307dd06fe71a845b1c62034c21982010412387471082c51c9206fa094d3e702510766009809f09521d420aace1703561f0a074c03b0596034478a80651c3e1cec02891c9013e0b2c9f18f151c42575470f401781d207647118e331c4a005c11c8e1f04c20b1c70d80d10026027c14685a102aa38bc36886070b3638740fb824722f21cecb72962882ab38cc2de8e290b4203a40ec8e23089e389400b82391c3e09841638e1b01a2055412580691bb61d0c6e387c105f238c41c983951e9a389a146c0e903b2388c719844f1c4a005c11c8e1f04c2386c14691bb1c5e05544d9428d849618143688e2e847302b445340e9889e38cc04f80e904710926a108e1881d3076471182c71c66092471280171c3603442278013013e03a471786d108f218142a185a10b7a38c47148dc703465b8c0af40e99c6638940ec8e230492005c70d80d1089e055412580690e821e44068844f013e11e447e88fb0a5e030c1758e27034203a2124c44f013e092200bc44f013e038c00b824984c208e670f82e90b7e51ea00bc3331c5e038c068844f002e0a34710873b2392092470f82e904710cce071844f24550a362278013013e12dc1258069027e500a125c409261e38a2124c013013e45e482d91630b42485470b83271c4e0bac1d086630c124aea00bc0e3089e027c03c82e52b4a49fc02980171c2e38a444f8e2f280612a4034926f2ba638ac30e96188473027c02885bf2baa50cc3318e211c3a18249f141ef878623420ecc44f2619056e31d91068137026c70b8eb901a2388c0698e2d013e019c43f8e290816033c70d80c502b64c7471884ad1411056e0688e23019e548c70d409b819e386c0688e2301a638b404f94032a4646da033c0cf1c36034471180d31c5a026c0628013013e030416f82db05b238d470f8e210b4a099482d815b1c52102c033813f2456500a0adc0d32d8504ee0d1942a81d30e540ec40d981ca439a02ace1b0296036402a8e230f7e026c05180511c3e389405c80a91b6a0c9c81c8e1d060a0acc42c40d99d72027c06c82df24f101560a5809b0142004c04f80511c3e240c13080171c4e01a47a6874107261e44199852f00a9036670d8e2301b2387c0748e27072a00840a5809b01463dd474a8e331c3a16fc91282592bed03a670d80d91c3e10cc04f87090a5a386c0a585431c5e4b0c2e785bf1c523c6cb0d40d98296026c05080a30026027c4818e271e9a0e4c02a852f06664b0c3c885a126a5015638484330a59008617482eb1c3e240c7134013849238a40ad8e190026110c21e87ab1c61004e0ad8e192a0a385c14680e90042009c04f83771c62004c02a813b1c6a0f0422d80c301b238b49af92891c36388c0a5846081b303640f78e1a81b3092471480d91c3e101c0138021027638d41bb8e312b2a388c11c8ddb0b42541470b828d002601541fd83c1259a06ac9618e26847304ec71a80d91c3e0ddc7188021004e07bc70d959504c2388a0f7c05506ee38c41fd8013049238a4a828ff31c2d04ee1bb8e3100aa0fec009815b1c32092471495051c2e008409d8e23251238b40f78ff31c3507be02a83771c6204ec71180132a0a385c06c8e1f07f60a341248e290b5a1de209dc2491c52036470f85ad06ee38c402a83fb0026541470b828d0042009c130815f033e386c93b90071c59015600980d91c3e0ddc718815b1c32541470b828d01d213d4715807300aa04ec71a82eb1c4e06ac92b413b80aa056c70c83771c6213d4715801301b2387c1248e292a0a385c14685ad1f66499c713860b05c6388202ac0c100260ddc71895051c2e03a404b80d301a238b471187e705be0b6409d8e351c421d9c40685c68027036470f83771c620924714801301a603441fd8e2d1c4603043f382df05b238d471085ad130a3f7c2e34013849238a4a828e17095238bc06c8e1f06ee38c40ad8e190042009c009819f0356386c71385470a3238d402a92771c5a401c7119419074a526a02ac547015a03043d6837f02d207ba009c0d91c3e092471480551c4e004c16e82e305d6388c7108e3500e207ec2d682612955004e2e880d91c3e004c71280551c4e092471483771c62056c70c828d013e1d4c8d28239049608dc1308e23073e4f7c1c38e21068247f414a83028497036470f815b1c32)))) (q (q (ReplayFast.packedGroup 6 0x38a4314840b165d008e01192a51c51008e00682e11c4201c41738e2705d238d4161800901a211140118e2b2c320f1430495d107b62ebc02688911c3a1ebc9f14023801a0b8471082e91c6a182c1738e270182002406882ed006a009470e87a701d20e540118e1a806b099c015ce1d004b08049f4400d80a2002404f800d1c5a4644715802b1c52019c012402b801a38b4028809f08963ae40614025801a38b4028809f004a38c422680c3089a11e4b6c88fc804b003471680090026027c012840b0812005c7178e3500560b2c1df843d00e60344009809f1006468c01a96e307e900d616580d126de1eec39d8013013e1684a198e1d2c52026c16591c1236d009621e8073001a38b4028800901a2009400b8e350596392439487550b4200eca198e1c805706b43a840258012027c75c80c3089e38d42d182cb1c924672006c00d1c66103c004826d1661003600480251c5200ac2d085bf1c6a0b2c006803500cf099ca66403581a20d3401a8007007621bc70e88070b3608043e092730459003621b840701a21cec3a287ff103a0032015c0251c520024176809f2866387401d8267069a1d0c3e096cf04a606fca3d40258b8604a2004ce2300ce38cc00480251c3e170c73f4025804a38b4711800900a6027c125802b087610d471a8e2b05be01ec061402b84963894711800900a6027c0158e3505be49d406188a5073e554a015ce23005602ec71082cd004a38b4069824f00e2200c3ce8985049600240298013013e088c715807b01860b7405a8e268447388c01580bb1c420b340128e2d01a6093c03888030f3a261444887af0eb61fb40fd82230c160b74327827b06de389a127ce251c464be496b424b817638840fd82cd004a38b40698e2300120304219845708a211647188e2b1c6a3924111c07111221ebc17c40bb817609741f640bb804a38b40698e230012014c015809f0446499405d843308ae114422c8e1d1c6238ac71a81f700e6528c16a9169049e48ba111c0251c5a034c711800900a600ac0338e33013e388403882cd20b61e748b4824b0446030c2198457112238c4127cce32922385a111ce2100f6242c1118e2a8497388403880d305be0b7471a8e2725ae4c22111c5b70b7a18a471a860b121902ee1e08e22804b388c7c580098012009423a4023881211e42a88e2e80130094714802b013e38b40048e2b0446388403c926524be387c011804f1c2e092c7dd82d30175092e0cf81ab04a1088e714802b1c5a0024715824b049e387c1668223080a3eea127c025013e014416d8ee4849700247158e291c5a092c8f48e1e849700ac9268801234a07ec1668fbb24ea38d496b87a905ba4882004ce291c5a10dc06980250026027c03d925f1c3e00240118e21061249d416e8e351c4e4b5cb69879d1ee602d619387508047027ca6792648013009404f807b24be387c714843701a600ac05a8e3505be030c011804f1c2e088c710861d24860a4c378837d0012389a111c43701a638941cf8e2725ae0c9cb69879d130902d621b840701a600ac009809f05aa02d412e8e1d1c4a0eac1cf8e1b1c4e06841e08e2125e65b4c8d183f1000e5b9403140bbad92389a05ac0d31fa9009671480c1004a0c1421980c10026027c14a80b506120aa41598e211c3a01c40fc825d1c3e3894874839f1c36066471380cf03420b3c4488e7f23ca1ebc1278275049502d606083091b6a088a012c02b1c5236d405a8e2d004a4c4c93a84551c5649344048745069a00ec70e82b3044500962198e29005602d471680d3080e1c8c79880c11b6a38d40128e1f017638ac2298e31110e3884a4c830904471cbc71240bb886638a401580b51c5a101c0698f310e4638d40128e1f082a340c22e40b580ce00ac21980c1017602d4719809f002e4c9493c84491c6a0c147188e2b044600ec70e859b0566455c3034223852a4c941ba8e1f044638741ae8e210c162192111d4a30f2a088a1bac3bf06ea0fd440091a523ca57fc65943758026027cb714223852a528c0fb879b044646942bf86070f52455c1548e20869b101c2fa42518ba2389a04dd6e51c3500ae01592751c6a026c70f85ad1c521684861402b8136387c2d0802b26260c1471a80c10b5a02e686d8e288057019c04d8e1f05fa02e471682950b4238cc30286010afe00ac71485ad080e094471a834d1c3a0a94b64936121c6197c22a92e8869b09740fb803b0bea088c3cb87428057019c71985a10c0a026c70f80b91c5a027c1f0802b08ae0d3422c8e34869b38c4715843500e6034c1c9864105aa5284b648e270de606bc44887eb06ea08f45b7402b80a600ac06140b98b42027c00b8e350b5a38a4225887f005700ac200409b8b4239fa033c0670b4215640338eb9013e16942d38e351c520b7c95440679c4a019c04d80b92421026e0288e1f04ca014c714804f0136385c009809f1c4e0b4c0aa81ab0ba63ddc21b96e51c4a38b470d83ab236d019e033826504d64bb470f4067869a38d475c85df013e15241f98e1f0bae145c93280c31c42019c16e807120b6389c3ce92e51f7e509c71843f38a920d3471a8eb90026027c92f83f71c52456470e83f3027e026a1fbc43305b63ae4009809f10fe115c1fb8e2d1c6217e401a922721f917e616d8eb9013e21fc716840f01a617d43a18745109620742fc846f0d72) (q (ReplayFast.packedGroup 6 0x84b6e4025a84207849ef402183f249b2006c00f0006387c0028009018a02d48c14005801202b4009809f1b6a01c40378e211c3208241a8942127ba419431d8c55064a0e1a001c00f2a0a385c00480c5015a004c04f8003000a38740fb800d0e761d048e487911c4a008401a8e2324da388401283930742386c0cf8e3b22aa05d40378248804b027c0028e1d03ee002406280ad001e000c006873b22f2091401091c9006a388c9368e21048e541470b805327be53240d28e188043541470b80051c3a07dc001800d0e7645e41228e25001e0024062814b009e386c41d83a100a500360028e1d0076000ca828e170012031405780610296386c9af834d0019001600180090152004c02b80670e7600143d1879d22d22024010807100e63884b418e2a80430024a828e170296386c9af80c5100652440128e3125ca38a420392cb0699001600180092a0a385c02b814b1c364d7c033873b009a00140708e23001e38941d09403018a091c12285a1009e04c48f780211c6638a472d83fa800b002405480a7002607d40028033069a0f0c7144067801e541470b80571c4a052c70d83a1000600240628db522f2014c41d804f034a06b412291631c3238c40fa8e2127ba0d441568703173d015e0018009018a00d471180670726015c95b874280af000c00480c500c20194000805680cf00d47118003001e541470b800900a6015c0d6819f1c62386c9af80650e7645e40338e29200e3d3471a40678012000c05780a9014e004c02683c3006607d48b7824680cb0024a828e17033e386c9af81ad1c620314034840700cd015e01a8e230006541470b8009018a02bc41d880323063f6439d879d000a01a412383eb2df500d6001800f1c4a0e7c0298023aa0a385c00480e11c36067c0728e2d018a02bc41d873b004601a2001c00f2a0a385c00480c5015e09847118e2501ca03841cf8e2d1c36052c0cf80531076200c39d91a3006a001c0019189047a21bc006405380e201bc92d40358012031405780630047101c006400faa0a385c00480c5015e389c0d580231c4603940708e2d1c36052c01a8e1f064e3ddc13290391c66003c70e4035aa0a385c00480231c46038470d8e2722b23874b7c91591c3a00ec0048e7f2a0a385c0708e1b0296039471681ab018a09ac8f295ff1c66082c71085c12da61cfc9f840238046099c13080651c3a080470f402380120314a828e171c4e06ac02988030f3a1da441d878b0e7602bc0118e1f064e3ddc8c58669006a168402b834d0171008e01180b5807638741008009015a45fa011d5051c2e389c0d58009018a014c41d873b015a004c04f91832dca386c9af8e9500463872029c0090152004c03880731c4238ac02996831c39019600480ad04c23c4a029d5051c2e389c13396f71c3e0c9c47a402384ce002406280af00ca3dbc0114035aa0a385c0d58009018a004c04f8e2d26be039470d8e23239e0e549aa8e192dae38ea011ce29081e1e82007c0231076200c8c4873b0f3a000c0078063049a101cb7d402380e2254c7104021801203140af80351c5a101c9668001069900260118e290012008422b8e491c610086011800da5a638a2004c0231c520f0c0118e29220600840118e290012003470f826101a211642288e351c5601cc1fe85a100a636dc713409b833e386a029c0210012003470f82c704c20344009809f016a462a010c021013638c2010c009001a387c16380d104c2541401081551c4e008c7148053013e10e4223843f1c5a38d471582eb23210086a828e170866008c71480530012027c7df8e35013638c421c843f1c5a38ac8c880211099026e0118067a5ca38a2027c013013e04b43a840258026027c09787508047008c71680250026027c8df8e1b027e385c0d690ed1c610096009809f027e009201ac5ad0b4e005c71a4025804638b4004800d1c3e0b1c13080d1013e385c01285a1006a38d400b844f0816174c8ce84431c5638c402a854b009e171c130832718d61e7c8bc90ff0e76521c00191cc809f12a427a8e2f032e4a4201ac009001a387c70b80231c5a0b1c13080d11e2a111420e8409095a38bc718802b8a8643aa012ce170012003470f82c704c203440128e350b5a111420e898d245e462c41d800502625a1a012ce17004638b4004800d1c3e098400b844f0b4e102c4c68ddb232a38c49fa805480470f8c004800d1c3e0b1c13080d1013e401c11c8407086e38d46dd85a10046388403c82e50186013c70b8025112e20ec4018755259a1cec3ce800500d204c41224025835600ac7134023801a387c0048261058e10dc06884071b7616848038e3507c608e400980231c4e0bac012802b1c2e4c7c03b8e1903520a32015c1ad068500960068e1f03f601c421b840700120b1c13080d10026027c41d8803259a1cec3ce8069048a04c43a84023801a387c0fd8071086e0024163826101a2004c04f851310061e7405a8244801b0024068800d05d20b8471a8e21004638b401a8e29080e0dac012802b1c6500d600680c107fe00240118e2d1c6609b42078b30804b00ec13380650e861f0417b4023801a0b8471082e91c6a002406880231c6609b40128e1d2362182430596191c5500960118e3300a2004c10095e504020024136800d05c238841748e35016601440098e2b0c16013401983c30792) (ReplayFast.packedGroup 6 0x1a8c2d841f3828a07ca445c01b28e9221e31a8ebc8f6b18d43da487f9aa635521c2c52b070921de2848abe90df036c9b4485f81b624522edc0c92d6109ee0d2963c848712b42ed827b047a090c8c145db9012176c3a2823b00c1216614c964090a7011c426c3c507b5212e0658f18906706ec9f943a7874e1bba417c2e50c3a4df23a4c0cb0e91147628e882f0f151d660d787589063138c38d8556901f047408d88ae900f0b9c12b48019002072c0e88a9c90034ddc4ff47fb8d821fa6435883d10da09323f3c85d270620fc3369470847f073411f47df8a1a3a6a3e1c3610f3d1efe3ea832c8f5f0d7c46047ab8d261a2ca9c84f3221d1ea60f083ba86ef1c641bb47a7a3b607fa3d1c6b323d652ec94185aa8ce74e0c35d867328f11e8628094d28f3f0c4c460479d89c6128a081c0f70206128a3cbc71f27a602ea3cac69911911dfe22780168efb132c5e6477b9062192a3bcd1e729791d462f5823d20651d3602692b28e53593c23a85568933045c24c472784b6442a391c1a303422222381c6eb0c4e189434786ff09f11bce29584fd09f206ec34587128cd313f427c933f0d161a3ca9c871327be18a2327c64d018614acb29464d8a52195c96046478ca24d5c314863b1e75187e0b5956c8c1b15cc2bb82928bf318dcb4b45d39ab2135c51c45d18c4e1884172866689ab411c26a8cfb144613246a6437589420dd22e7c04b24d50dae1b58e371c7107c607081f08b9b08f42e3c131066108b6098822c84270a2410945b786fa16163288f3c8ab3012c2509115024515267d7814b1e89149e2cb86008a33138c36d437786ee1c3a28bc6a523c5144e1be83772a7112e610f845888bb1b84189885e88b3218c37488410f9e1072225c6350442110641e87c7083b5a3c2c244198ac219b474f8622880b237c9ce43ff82b259ea1fdc4b900a90fde7f18ff9064e3ce21f9c5032a150fc60b5839087db067c0ea43e382a2575a1eec111022a2a521e5c31119d50f262df95f087831ad4293865b0e150dde38c83b7076a5654386437580964cac1ee436b80fa38dc79a829d1ea10d76066803711e649321a8c07d053239ca1a6c3cd22050d0e17392fc85f302b498842f7833e22fa170cd8d022e044451342cd81b60242146c509213d09ee221919a84eb1ad43874251a55a1c3a127c36106de32f2126c85d0ce6160a125c60d0fbe0d12124c63b22ad0916021942c8473010c046422d8222055cac9892484471494a27420b804a17b48644209899e4e0a0fdc02d003608b20ecc6e126f506fe31d8285057d057e1be959082ab0d840e49680826719cc865401f805e007c08f412f822a0444562405180f601441748d3e825b01ec22994168253044456d40e99ec2051c78040bb8e3e4e8a05cd6431e4502d6187959a81530a8494d831c80cb1904ae840358d161a3435a804f00ca1acc34e868b006a325c27684a3264e042c4b74035993a311401a836f00ca1a2c0548857119a223425b87c72686128a054cc45006a0dbc032868b015212dc25384a302165112054c68b006a02a46224065988a00d435a869d0d1a1a2c6bb804f00ca3234189836f015202d442b8fe7111a223c3e387d5065a2d1c12f91d2816b0dbc189869d0d16143425384fb065e0564ae087d281530dbc05440658d161a3401a8c451aee1ad402784bd273a21a485f8065016a215a032c0350d161a3462286b5009e143403280b586de3272032c68b09f200d46bb84bd273a21a43e88c4500ca3b6432094fd046a5592054d39d119a21ac28687db09f60564ade40a3a1f654a2032c68b0d1a1ad401a8c450146013c2ef91d910d61f6c0328c9c81471acc09540a1865e129c42b409f8ef6057204dc36f062604c4265943680cf09ccb2f406590b60dbc0ac93a71199015e1b4917680ab11fc2838490809f4e840278c3480a70c3c80b886b2179013e73c955a806b1ad46ca40258bda162a011c1c30a59008631d82850c4d005e175941a802704847db400f81aa0dda006c9d713ce0da41b789e8800f10e4066842702ba1dfc8be880f0e9a106400380828013197c33384550c4d001606e82a72829000e0078e1f2a0a385c0018009000a456470e96f52de500160078e1f001a000c0048e2301ce0b2c16280051c6a3884714801704b25b342ef85cd1c56187cb0c400f9c4a000c1698e27058e2284711400d800600240708e230592389c1628e21059638d41638e1f0146541470b80051c52003439d96e103b212b471785191c61003600480e11c46001471480030592389c1638e1f1ede5b72002c003058a38841658e35058e431c70f4003801202a400180050ff64d7a002c003001e002407380051c5600349f04005aa0a385c220843f0009003e001800d1c520284a828e170012031405780ad013e039407094b11c5a386c71a8439086a003c0a58e311c56387c1e58e252dce389c7bb826525b238ca007c00d1c5210e421d8e311c6a173c975400daa0a385c0048437088a110c716935f000b38d402a8e308007003c0018e1f000a541470b8009018a02b48bf825722b63874133826b1c4638cc07280e10b8638b470d8e2902663fca002c00f2a0a385c002814b1c4a48ec70d4005aa0a385c006809b00120034032873b2392541470b81a51c32003c0018e1f000a008c71180c5015a004c04f80251c42))) (q (ReplayFast.packedGroup 6 0x7b46ee8adb23ba374471b8cd29bab120c39a8c351ba713fc0b896349b63256c94e48019002343a67cc95b2aaa0d6c38394388eff256c29188d90efe16da659cc0b154e56fc67c4b2f8ca257222dbc52327c90e0e1c186590e190c9e873852312b6439c39a837d2aa61c643d585290a562cbc6e58db10d2e16dc3588f3d2bb219640a1847101860314659835909ea092497486010456381c6e98de91be60c9cb288afe99674bac36f86e11b7a0a14309953b22a2139c26a8e111be2382c7068dd51c0a0b4c21b807319664ee26d8c73506fa372c597871909da371c70a8db10c7217f48728ee89b6336c48834dc79426371a032c27100c9372e36f8d20965f1cd41be8b2f0dbe1c6435a870d0ca23482597d0e70e6a1eac36f90fb0d2e1ac4aec96111f4e341468e8b2f1826283c11e81311b953e9e4ad87190bbe3c3c1be955309ce454479e85290cb2092431c8611045651445988ccd28323e9c6888aaf0396284287dc7190dbe592c69090eb8d3243a631c86eea1cf1cd4830d0612a71438e3289476a193148c38b855a9b6b36d418f50c78c761bba860c4ed27751cd63708c788a831cd42a050ad92b63c349d082811e25428e2b986510c461baca3b509f8c023c3a82dc1b1031207a2823c0e1214540e60859094a00f085472945ada0ee40942d6908c9fe71c7c8c34fef8a1a23f27efc33b07653f6619d954a9fab00ecb1b4fd38c76188a11dc31304760db41964fc98d3218f486f4f5b8d364a8a77ccf5b1df13d0e12e8f429f73447c271868b09453eb67d38fad04ba3ee27dfc63d22a13eee1878b489f670d847f78cce8f4f130c3d34097812e018a7d4c0cf01a248227c5c1a303a93e1e2a390369eef573c7b14c678942319a7bac6b30dad3dce2b98651252924ee0f0893a85131a4c789828906b53dbe025957a9ed718ec14293a906b21a1c34881c30dde1c049c3451386fa554c2894f518a5225427a6d58f06ed2c2e35086a516153d1e348868d0d261764a6294849e73188431382e505153b2e63c84651911390eb0891c526c11db691183308ae315c4100859e829b1db40a648eb9c8623aa72fce5f02f605e47654e5f800605dc72f4f35a9be36a272ac0772159390e72a817f02ee390a798ce011cc7398c797cbd31a2e3c8e2f98b629cc73494b248b6c852f0a5c7314f1b870e4b041c84a958932045c54a446d8a0e33ca042c08508d9393e03680731c9d3c6625e8d6e97c72f941798cee8e9f0bcc5f140858e9e021278bc07100da01cc73b4f158d2a3c4e245848900653b9662e8ced06c232b276ec4bd099e2d4276ccad90c5e2aea76ad3250182344a767ccbd0ba11dfe38b89690ab61dfc2ab4ebd804211549c34a698a0629a274fc4df098e28d273ac0ab015a148c1c387109cb756a46b34e499b1235f42888da09c7732e45578e37839a344271ac8af2ade387237ec545015e02ac37e852c8af718ec2bd82830c4538ce2a184709c630a14924489d8a12045c44e4c6b98d62aec2828d3c9c5f05c4084c48b021138b603c8edc9c57129c13d4a8983760d3c7f04a7b951229ec54745878ac6087c2c34e29890e43049734e278a16141c5524a178a16285a5cecb9d138e2dd41168a729c4b4244af090288af315e42118628950f04bc08b89aa8c2b1a3c30a84fe8c07180c5434e239daa000a710d3c90711387e38695950e1d387601c80cf02a2018270dc303209d3866026927c9c2f01c416288029a27039423c4a13a64e344c2628a129c1f01c40368e749bb71c64a6547858f0a061a6e3d327146e342426d8d789b771a3434885d4916718d43198bac9017087c45985e527a1104e25d91191016104a6dbc34d0bb9161e2f285869b6b1f1c41a4d8d86c2565a4bfc97f216d35dea0e87ee98fb325463e4d598ca24d5a3f3c5ed0c661f9a6aac6a10bd21af26a6c36319d534fe6b5862f1a5d20d641a87f103a24514aba853c9a0715bc34a4cfb953e0444500476d86c20c4c35287d30fe221ac8eb832d065e0e641cb95b101aa0b1c3b6414d8d4a0d841899445063e1f143e787c70fa246e443a87f12aca58548eb8399072e0b1c8a180f1029a035409b876da3421db2675c39923ce4762517d1a7145e04445634ce3995218bc6444cdb991218cc6504cbd8caa4d5a550c04d24a92a2653d8a88950f592c8454a7b950e2a841b78a7a9977031ca264cb3834e06947b54c97ac9e07a42ad4c8d8dc240ba094c12914a931ae281850b15a12f361b09614950f0d8c1b08a86975f216c0bb913e973f3b3c0a38f2e8ef31de49ce4a8d9926045c5464b83828a3d725c0c29305712dfe3528c26859f0b4c1679010959f200466d8acf039228fa56dc99d152207445544abf84b2094c17495d08e5350c43944ab5888e1ec254ed48109f12a56a2a832094472b546b38ab51b3d27a65c08b828ed758541a2827b0ed6416a4f3c36f24f5275e1b786f8930b554c89545db833a176a323c5730c8d1dfe071877e87c706741f1495383865b424a4c6a929b124562f79674921b01c4b31488b805a222a485c5092719240e130942891fb1c7cb4448fb85564522479c0e52629237e3848f8691a715ccadd42878aee0a1a468c0c72c41230e22493c0917f115492148af82ee3f4a1e0c7170781229e036960c9143037c9b448458dba211244fc2031185225e21d8b7e8b63) (q (ReplayFast.packedGroup 6 0xa545c783d71a2e34945088b031a2213740e8895d00aa2a4467b96670a06549c91b84af1d4e0b242338463035e457a703c4cb19e52c0e2418b02971f32e47038d17171e28446888e158d621c5402a8a9119ee341c28184c510a220d2706c69b09460474705cf6507b5381e5c783d71c0b138ca004dff86c20744a53879e970b2f9ca5a8b849b1b0c446c64df7916a34925c7cb8f0672371c27686071cc6422a6f9d18f2a8937c62ec95311b6f5ab41a64b8f8a462e3a669c68f0d2636da5d1c22117452e3e38b8b8f04ea1c44b2585fd25620ce4838908f20f6334c7b3814323ba463c0ee819299a7334c2568c7306c2302a572c29d15c92e3e38b833f0c0e37a41c382e705ba276459848179b9a2e3c40b80c29bd302c43d4c0bd0f51379e0dd95569563045ca5b44b9ad4e12e2553cab1097a2a9a6f2c52320c1378eaf695872885256e06e80908513256c1444de192b638b26efc95b1ca937764ad8f4c9baf256c78a4dd592b63c4a289c95b0a25374e4ad8e1e9ba3256c710480f92b6203a419c95b10651e5e4ad87968c9f256c327437792b60dda096c95b025937364ad947c9b97256caf240d992b6036200bc95b002d37264ad96a89b8b256cace4dc392b65a8a6e0c95b1df536e64ad96529b6b256cb074a2d92b628b26cdc95b2b5d35d64ad958e9a47256cad148ff92b623fa68ec95b2b2934564ad952a9a1f256c7414d0b92b6366a682c95b2161340e4ad954c99f3256caaa4cb792b64a1a65ac95b274924c64ad893098f7256ca364c7192b64fca61ac95b1efd2e764ad936c971f256c9c74b5f92b643da56dc95b25e9030e4ad80c28067256c019448592b61212556c1c907392aae6d89386952318cc67b4a0f8c5a3482506c635174127d629195f31aea13f22eed0f90bb9271e2848507154526769c985b691370724088889a9163015445849598262341a426d33f09f920064ad8eaf01b23fca3d4c95b017e5874a3e478580aa40ba337d4410cde4dea3b9c95b0d6a0f04b294755843e158c18794d7235d1cd66388c7a85270a4cb2b82e30e191ca625e8d068e07256c1bb83811e9a56bc3d446e58c023cca30fc5730ca218a230cc0df08e912c6142950700410f464ad83d52d490e0e30b835886cf571461a40558dba015469340e79f0e4eea02acdcb00aa12dc0ff80e71a225624680405586ce1c5434b90e901ce34041c180e700aa3402193cf3d0c260d6202ac3d10e6a05ac1938f6b1a0e2e8468b8cf7182a5254a2a805487a3039c68083670e6a1c5408783838dca19dc33a8aaf022e51621b3cdcb06ce0e0c35a83bd8ca23cfcae890f92cdd0e0e1de83670ade18e407383831e7d0ef61de83670c721a6437f86ee877b0d9c39a94072d3e15bc31c80e72ad60d9402686050b3d0e0e30293be86cf039c1eb436592b63c4caf4803283ff1c5c0fec5230efe1a2c39441f38a461a3c34484f90c3216da087cf1121aa185c78640e792b61cd40f98715070a200408783d503fe1ac41c188a9008e4ecc1b2852901860c9c9e281ed08e207f417680e683fb0c9c40081f3278a1cd40878047276607b41ea804d277612dc0ff81bf138e0d9c1b2850d03fa0c9c4008735021e0f540268047276607cc9e281ed277612dc0ff81bf138e0d9c00d8715070a04fc35881111b821e14669436793ea26744268a0c83fb1b9454881fd15510d9635884830d3652849b08951272a1864544869483e720049dd84ed0e6a043c193804d090620041ea81ff008e06fc9dd84b7160657cc8c78339138e37146e68de1028e2e3a087c7350dbe07cc0ff810f1a461ac41e8410f83fe1b7c5078327196e256440093bb096e1cd437286770cea19ac37193850d7e1dcc39b88691a0620a435a93791826341468e8aad026223041b381c902ae12c419884b306ca043c221823d1f521d520ffc6df141e20049dd84b7064e1cd41de81ff0e2a1ac456d8111155a15e60b58b5f1d3507fe36f8801277612dc0ff43bd8dbe20049dd84b709c607fe6828d2319f207fa0f9c95b090620049dd88a90d361cd40f986390ade0f4caa686950d624a8c27641f38e6a1a6c24188a9100215e49dd84b7064e1b94371870307b600c41de83c50786187c049939509fe148c8c7815903da13b438a86b10706094c238823103e6271c5558b8f0442044465a8d0b2a3642125c7c22114192aae1108aaa938f2e3c4e38b9d039229ca0f9cdc31b7237946f18ddf1bce375c6e4843d084e07ca426c2212d6a36e403f8a048af3256c35a85730ca21a5418b83192a9a3a0c2bc835309fd1c0e31d82850dde21343814d0387a21cd267cc6df1a2a1b94371886b10da20f479a824c87a3256c24188a90d360f4c1ea95252a9a00cc34a817107a1200625088008f0b1b9433b86e3063e1f1c41a8aa91a1633d403f81c904421e1256dc3270dca1b7c33b8cb7141e36d4687480192b6120c34d8735009620040b58e9b28a24e941e2831719f12006241804b0e6a2b6c68486b1064e20046e9895b090622a434d83c52a9a340ca81480183da1b7c5078d051a1e20042628ddc9a131ac4271877e95b7042c24183270e6a1b943718dd521f22b6c2918717160657cc1c2918f192e12dc19c8df71bfe373425690cd1a112b6e4ad8dd51152120c34d873509da012c1e2954d15b605ac74d8cf927492b6e2768dc7064e) (ReplayFast.packedGroup 6 0x15b4a5d83c32a614186690862f19ed357e36f8d5f00a935466a88d10a01f375427c5003a00655f46b050038a0256027f7c6dd0dbe36aa7f5cfeb0be6348463c827317413fae8cb8af49fbb045426b93ca9fb32cdc2858a649eff141c5314f1989a62d322f3c5e7166217a468f45e78be6179c5b44edd9dba3c62781d44b15f135ce6d5862f1a9535767bf8b4c9aa317cc5ae4b51a65e15725a2c5250ab92cb608b8a7295472d1455184c316592d1626784bd1ae617a45a84b2d9aba17a45a34aa39aa217a45a241cd953607240e68a3c94e729cc31b8aa296572cac2618b2c9cab1a4472a4ecd9e0605447e34e55840a167a202d39d10ea1fe443587db06c6101476691f89a9f142c8184a339caa28cc6a74ab98a0e2ae27eac117273d289651d84cf14493ea631995c29a57142c6954cf18dc233c27d3c5071ab53e960ed816528d1084610886249f0f585c4a8494b8906252a7bfc5010a0e2ce237ac0ab0de93df60f081929e9b1a6c24186949e332d142618b46996f3bec65b49b9898e137c4dc4c738996137c6394f15878654ba407c68f101e128a4dac50b13693c4e2eb85d508ae56b277dc04b09453ba628395768ba73c642e94ea7882a4e523a6c4830e993a760e180c29d0724dcaac4e55899612f45124e3ba3a64f548fc4e378a4213e4757841f08424fe2716c65d0cb6030a713c11b00651d3634d874c830306041ab4d1b8dba1b7c6ce4cf18dbe327a65ac51109862262553ce63154d271e4e38e2719e12a9e60a81af154e21ac3e38d17061e0c7410f8b30992b0cec8454c7d828a45aa073c0e71d35305e211862088bb11746924aff82620c4c1b78aff118125de1b790bf237225dc42b4c0f8262571a57fc7d315fe3e224bbc50d12ed2bfe28687db12ef305cb0a445d9cc611740d78c79181e2bfc4bb8d26982f05644a84aff95fe305a607c1af1a36303c4bbc36f20063f9c0ac850d12a1222638f91d488bb1174692476b84e210622c0c117212911766808c7918fa345c64a845d28161ca42f7836f06261a7c35f8977286e21ac43481150fb61f442c0876b2ac9117663e872906de1a7ca35888910d621a428687db0fa2216cb2f815909f611f422e85630aca2454a5a88652ac9325668b8c7918fa2bfe48a8afe98fb06bc693479783ca235c3cb88fc97f33fbc7f34aa78d7a47643528c16941b2a9c55246538ca61954061424f941a093c5fc4c6380760bda127ca0d049e318a506cc7d06c2325460b45dd8bba4d5a4d9c9b302622caa46ec52b26c206ec4a8458580aa120c4dd41af982a06bc5578a110b0a34443c2cd07045b072c262822c8b0b345c50683d70f0a38b45088c150d62138c88f909f0bbe2cc446e8cb50b0a3482716c1af1c5a385670a8aae996b341c1af837d18f21e7c3e987db2c2a056465a4e2d941a06bc6928aaf14225aec6f1c4cb1a0d2a46b2c870c941b1e1438c8e2107ad1e166f194011522378c0d78e2d03da345c5578d251c76344450884dd0f0a28345078b2f2c9617f47ee4e2d835e2a446f18717070a148c64b4a91835e01547168c791a2e34445088aaf0a0a0c440888a91227138b66f183d71c3f1c5c24193bb2be6148c9b24e0d81fa58d26f1ccb907ae387c38a8e2109c606bc25b80551c1a38ec6f18d109c4318ac8a84e1f9c3e13b23c2cd110a0a349473187849c3f383425b83d70d36015438b8d2528fe44dc9bd8e158a1633da706c1af155d32d624195f295532aa4285850519e92aa65548503154507f60fe871098ef02bc05f81e883fb06d41c341af87ae07f40d788b0864f011c9eb41af835e07f41be83d70d361c643778cb502be3cf49b08dd318ee18fc0b5832698ef376c1be955318ee06546fbc1631b35374e0f081db1bc234660b58358996b07f40d78fd9035e07942764c7786fa0ad41578ddb03160d625d1c71903c2076c1d095912b56030a5c7d345076d127638c83a51ba507f60fe86b107ae2e3c1eb84a109392e3e2418e0c893b07f40d783d709061ac434d8b8f093a06625c7d60b259e4cdc34d81e1171e065c5d186b10e3214a46ef8d752b563cf432c857d9eca0c6c2be4ba38d6236e4aae9394971f1ac424ec0471c15119e75c8d7484630cec05d41fd87ae120c0fe83d7035e119c8608dc709da04742388393259e32d411891dd1c1a1ad4872964b215e3df4855900f174605d40c691ab1f4a3f740ce814b0076470a233c1fd08e206bc1eb869b0e321bbc1c9817508ce047424e86b521ca47742768dc72c9642bc7be92cf196a42ac5c78ba39d3a109c5028cf3026230225c7d1ab056e3f747ea900e893b0f5c241849c970b0cec1dd449d83fa13b4706446787ae43040fec1af07ae1a6c38c86ef0c56119c5c7869d0d6a31dc08581fd096e592c24e8df7174625bc5c24c7783ca55a4905958c971f1a6c38c86ef0c7e148c2db86112729127663b8d192c3e25ba233c3d7035e1c6434d86ef171e12dc233869d0d6a31e4692964b093a042c6bb4b8f8e3207f224ecb8f2ad1119e34d87190dde18ec0f28467093a148cac685b7272a113ca408feb08492e3e15a895d86763fca233c69b2ad2022470541af9972119c68881af1a2e385450848b1aa065142233c3d71c0a06ba231c16b1d3651447a88f6b1e4106be5c783d7035e345c65c8a11174228345818d111162140c67b41af9972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4a4ddca691672141453149b58a12141c55b49b383be2d124a5c9b513291d662238758910729f42818a8090471b7436f8c5a8fbf1f7c60c850b14fd1f7e284850714f9179e7ec85091efd11b635186a5187105360a685e687ff0154a0243d18a12045ca6e4291861e59c212fc6891539053612f83ff05221ae475c85df029a2a9c2b6954107aa59941e982151a0a57bc60a414d87fe385412f87df12960ffc2ef856d2cca085414895411d720f5424283d300aa1a6c0a683d1182a32e4187948b13761f143e787c71ae61f4443a87f106d2475c59843d18d6a0f0434a91031e8d053612f87df0d72252c1ff82910ada177c75c83d32cca085414a83d1104632e4a458e530f9e1f1c43a8a13029a11b21e8c2151366220c1af83d0936701546098c0d1812302c317902c91071ae4187948b1ca61f143e787c711062cac3e888750fe2475a4a5c29104be1f7c31e83ff12de2aa41ff825f0fbe177c2b69665042a01544a58c1492df1a6c86f494ba9161f3c83086e8904701546098c0917ce18bc47147df87fe161635c8aa684bf0a442c28a9504be2c0c148848307fe1ae4553856d152a097c1e086b50bbe0a4434d8df10b0a1a548a9831b1e4a0414ac1425f9296161412f87df120e042c0b5958284bf1f7c1ff8823049e252c18786a51ca632cc763825f136516161ff8e150b09208e411829107fe1ae43ef8a9512de1ad4544869b0d6a0f0435c8aa70bbe15b46f8823504620d7c5cd84b71c3d2e6e3528cb292df0a4454a882303ca1c7c3ef896f19fe12dc898961928a125be38f8ca9096e23f4898844d08ea587407280ad12dd2a561ff82910d721f7c3528dc709da53d4a864a898676144a4a5c3ff113b378c508482387fe0a442c287df0906227438f8823096e4eeca188efb1e424d9c27f482397362aba2c2c3ff10460a442c287de913b0ffc3ef8ba10d4a0ffc554882300aa4dec55480550dd21f3ca948b2a8fbf0ffc60a448792964eea1ffc5f313720ffc2f985df113a15b4b329007161d0ffe2f989b9090e0ffc54a85f305222f245818b0f16462dbc1b487df119928362918a88890f17cc4dc8a0d07ff17cc4dc85f3161e2a541ff848703ca33fe483810b206d121e54a83ff283e17cc6f28b3f14da353c5b743ff85222a545e4869b0bda121c2ef83ff0ada51fc34d86b919521ad41e08df1046a08c41af8cb3a88e5592654c1e5120e042c0cc943b015a02ac63ac0dd12df0e4444443ff952a2f240f2947f18ae2df45fa896f0d7e042c43581930fb60ffa243c63f090e4a8c6d04bc9a83e0a4454a85f3113a15b459f8a6d0a1640c45b786b50782148c4fa8f4d15132a244b44b9b8d4a142c05a8a1e952b17cc5878b6b1abe354459f86a52bba1364a8c4a0d8be62c3c7f58b232d7a2c7a4f5d54918751cd639a941f1912271e2819404913b17b4791472981be0af22d5c40f081641d2148cf2f0ada0a442d58d011e5e15b414885df0b5615b4b328215182a4a1472945ab8bbe599410a85f31e32394c58742918522340414885f3169911b663a8be721ae27aa148c29108da1ca2148cf2f052211b4411889d182a2e842d5821b1ca5227635c889d138e142450649c7913a12f402a8cb2913b271c5cd446d85223cbc2ef846d09a617cc79785ab8bbe16ac283947f0d7e21ac43a87db0ff22c3c729950d0216560c6628bad02d63ecc644466f816e363c66e8c45179e433464e45ab979216ac36f8a508b5716ac3528c5716fa18c433747358dc21b7c65445ab8d7e21ac41087c726f618ac2d582151bdd11b62698a95042a16ac31590fd0126048444e8cfe85233cbc2ef846d0d6a0a4426988231bd2305473384d300aa217489387349ccf134c25b877f2a9d37a62698055097a271c659c85d224e32ca5cdc0550cdd0a46148821528fe3f52148cb9b08da1c6435a8f2f1d72177c2d5862b05220f04a3f946f0d7e21ac4108d450a0e3094a868523021637a440b4d45a1ce19ba148cf2f0bbe16ac88a956b0c5611b435a856d0d321ae475c80b720063d94148831b07b2569c34a804708fa0664a20849d215613bc7334b9b9e5e177c5cd4cff96fa2a148878c2497372a5410a85ab0c562e6a54ace53152a1b7c62b4b9ba1fa227462b8a850dbe435244ec6a5280a543436f811715b111b66a284d310463cbc2ef889d182a11b439ad4130e6911b62698055097a1f3c23686e8904734843188ba08e6b12f426985ab0c561bac23684d300aa12dc374885d0f9e1f8c411903d0216560c0ac8cff0e6a2e6a67fd131241655a239ac6b919fe02dcb3d8734913b351479785df09a63f7410a80551a422e8444e8aae9fbb134c02a85ab0c56271c42e8823285e2aba6a2ccc91a8a08547eacfdd1ca6279254aca951ca619f462b8b7d150a18c42848fd49a8b3cbc2ef85ab0c563fbc88585df0b5618ac7f790fb03ca3fbc664866f0d7e141c4358c251a962eb46a287db2a1a019c085903719112a567298a951509443e03f81170005442e33790fd8a12141c55d50fba00619ba87bc7c50fa2446a873c6750921439691686f6913b18c444e50d5822e4ef2866c2732d7942c649293af1e6b05149ae44878d723cd46268bd51942121c8998066a15f0f4c68250ab8dc21b7c5c44a9d8d1e148c54e85b68ffb527c3fe870aa13f366c0f383b8809301140248198a10b) (ReplayFast.packedGroup 6 0x1f4419e851b073a06cc1b492a31b55146e0298b6a88c7053435286bb10d61f1c0e8930310d21f44029851b0a420e7404d836906c2327c2318d9c8a4307440a686a50d7621ac3e386b9067a014c981851b12aa249408588690fa21f6c41e8b61167a4eec3fd85031f56292c5c48b5a8a37359404d8b4a83a3014c674409b843e522a029c05313ca026c0298c03029a2c3c5be86c110ea1fe48fd821b02a2547a04dc14d03a2026c02986c110ea1fe45428b0f155a0444133951e8137014c5dc80530a36026c31e81d100a61a64951814d0d8221ac3e386b9067a317c241888b044604fc2908bf507121fbc3bc83631705148674d94510a423c8228dcca5029a1b0443586df10a230942818c44813705340298b0f013631320e8c0531805026e2b2862d043e146a029c09b00a607440a686a50d7621ac3e3856b125a54a453b41d180a6266c0a681d10d4a1aec43587c719f615ac31e869910d21f44496839d06d22b720e8c6b9067a1a9435d886b0f8e33ec0f68cbf039207422b5c92d14d9014e029809b9336053435286bb10d61f1c4df809b2a52274a04dca01137e1a6435286bb10d21f4443587c70c7a026c9518a5706d20e76352948b0e66096cab2409b94821b7c50f862f138d014e04d814d0d4a1aec43587c700a60e72259c2f317890e769818b4d02c354a45dd405380a6058404d899b0d3218f4951814d0d4a1aec43487d110d61f1c9818e2e80a7026c02941618136053435286bb10d61f1c36f93031a7e400c9bd409b82c20e7404d86b9067a266c0a686a50d7621a43e8886b0f8e2494a94810b09662f143e180e7171512ce7df888b277605042a98fb682c31ae419e814d0d4a1aec43587c7122224940858b3116aa04c425983eb0b4205820d9d48b124a085408581b2873b026c4cd814d13ee053435286bb0d720cf443a87f910d61f1ca458925042a042c0d980b70cde15ac39a41b38c7a37cc7db81c703660e724fbc6df16ba577454f8b3e8137266c04d89f683670bb47da95ff0575026e35c833d0d32053435286bb10d61f1c5919529172e18f49518cef19a2026c0d9848322a231b42a293a093ef35fc66e86df280a140c662499b933627dc0a68a470d4a1aec43587c7125a2b5266bc88b178527de4cd8a47029a266c35c833d1afa04c4303877d1ecd266e0a68cd687bb266c1ee89f69c9f0e74176825b057657fc7d74e4d82823eda6f3c1671bce3742722c68b12d132fe2768fc69773279465f8c2e950f27449818bb8825f2a1c0978a2a99f733ec4924e2f9ade42c45154da3a6ba44249d74d7f8c5e331266bc6a52811332e6b2930314890be617c8b9c994b18bc6124a9f8a06145a4cfc509133d1df60a1918f23ba57f2029c053199506ce3be814323ba06cc766456b86c2402a259c86b0f8e21a4a45856b124905864348829096611f48618f5f0282050c0808160949735fc5258a9f02624ebc2318da2953f35fc52587c31949074654f81d115a12b769518adc95a72b4c4968a4495332a649e690a119ad387e77990ac90b3031c42c41338cd604ca0ebc0d703ad28363468a0c9be31c7c898488b805e222a6f7c06f1c9d090e221824281431aa405040f581ea57d2393c2c70e4d23feac288fe841314041044de98e363c2a6e4c0751b911e8e2fd87a282671b8c09940b58d4a02d21a8c2ed06a10d76213835c9bc70354b6a40078352001a6e1d5531b8536ee31d969c9abf036c7fb41d78346075a67fd5532bc5238e37088e2995718e496d490f8c76243a516ce4d114d160eaa98a2c8ad7010418786df0ad5159e2b3858297134cdc5c481c70aa2151c888935d19fe3a6c6554b89832605648c78bcd1f6e40dc4f74acb86c22e2254cca99134a074456549f989be27e2669c68b19a53546095908a941b1a4c50695f29a9f595c2eb4d39817e3e1a699c65b1bb9127e34a9233093e569a4fcc4c713f1212e036884a849b0534360886b107a21b4817824d19e12fce1be8a90977f07945df956881f705ac81b9559005a03eca88479ba06e4ecc0e380890a7a1434856472d8dc21b7c5f9456b821a15aa392ca3b0a0a26922b5c7d10262230419881f705a6091c3cd87250ad612043964d2d81563e92695c16b217533fe1e08717259219746e6405380a63342185c2b1061532fe7748c24996759f45aa410382060502654c143238a06cc1db44d7985e135c4f24c5b8d4a2c124cfc507133d30e661c8c4c8eff1ad43bf4c399ace291c0298d7c95731c641be827494a32b644968a508bc331342f08c5295272a4c6968ab8986730fc2828a8294d729ac2858b3a985b307c2858a82983b4d441dc4b7396e62c3a60cd48b185d304e2858ad4981331342f78b0e97ff03e4b1a4bfd9876132c4f24be796ba2f262618b54973711342278f1a97331a8c3528c3696e717a46294b45992630cc1b18bfc943726942858a1a96570c3c5fa4b03a1fa34bc2858ac48e0306ec3804ac78d261a34a498dba95871a943508c4895832dcc5cc4abd8d0e3d1a55bceb71c8a395c7c14aa78dc21b7c58e4a95899e323a4dac9b5152911b6350846c953b56647d38d38952b34ac5604a939a5a2b0a544ce5311052a0662084cf185929f618c8e2e944b2ffc5124a699762140c5e84883910614142858c1c94c7298c56385071579298e284850b1a65284e65f85090a0e)) (q (ReplayFast.packedGroup 6 0xe240498bfb1bfa3ffc745906d13e629ec5c6829b053e01fc8178c27191624940be937e96430a0c4874a7190ea1fe443587db16262c84a338b24842737d4567821290ff13ac43f936a8c6b18cc31a8b76916722cc5384d298d3e1b748ec91e310d629c4a77863315cd2fee2ef8df502992e364f98a7b17f618dc69c4aef96263c0c28b4a7195de18dc59d49c3aa5a3fe20aac9c314e22c94589815516412a3e35f886b1022478c81886e1151e2e346948c8a898f3b0c263824e8e9f1d3c5b64ced9d6e0aec06e82be816701e403a80a701665aba5a0d0a309e2187a166c2cd1b9e157a57bc44f089a1c42537ca6f168201fc57b4a7d94fa00ca3a7c74f19d93b362ef88d32c993b1e2b786390d6a19442ee4eb78cb2195c0614eb38dfe2a1a185c04506153a8e69786371775379e6f38b629d1f50e41494e678e320dfcad54e598d4a0c4c89743438ca257fcb3c83429caf2df431b8c24873b120c12f839c9c9f19447278acf257d316e3518c5a9c9f16f43034e2f8c6630926f3c633167d2b4e19e8ad29b8f18e412a8acf0ae1273657a8637167d272e4e589cc96331aec9c1886b0dc219d44108491163136761c081729aff274c31b8a1e9af319445434d65989a291c0988d7c95a713b456943cf879e1c420b6c16d021133ee82c8662967b2cf40d74c17804641aa540c6890d162a0460b4cb199f6582cb09489988aa1c2a41fc253298620fa119d0cf04661c32309c61311311bce295944e8cd31bcc3344c739b1218cc69e4ab5956a2842605c4df099631cc6058ccf1961052e0a58ea29a87388c7694c019802350a60bd347071a13ea543ca8700f236c460b803295030bac17186228ba3116c2e843438ae6194435a8f3b2146188c1a1953c8d431a843528a80913358c4386453b9856141c60f45158a76145444c4d518c661ba26a1cd430c6e2f625c8c6330c6a2e426a7c50729cd298e8328d4e9427088c061438f86aa43141c747df94c61f7c5094d4987c24ac4310436b828e0daa69cd5e717f527b666486bd10d61f6c26384df14722774b2f89ec9a6b138c747879c997b463cb0889508ce719ac3394c658ae632f4a07862697f72fec1b7836918c92fee5f4836317f534569a59171038213ea67dd55f1a723c8267ac16b0912108c27f4cf381824e22674c0ad015e199a3dfc6ab0dee1efc4474ccba136101c84b4cbfad360aea64fd67f1ad9307650f8633148d1f7e1b487de97fb1acc2764bcd839a27f25decd3d099e34ba1adc61706b52e7ea5684fa972f3f2c0a58f66971322cc5ea86371a81083615c82c10c7608325c1c6071cc613ba5adcf811eb92d2e92e8d12967b17f42d544ef89de35421c8c0ab07212cd6b13855e964f12840904b1d973e05440a58eb295e72d742328b3e95bb2c9c5998a612bce2cd2123d4a3048e0b1c8334ab79aea3072475c8eb04ba2ada55acab514812b4e26d908a959f57fc1e495d09597051c7af49b9809a0f6a26dc4db1b8d13264dc84c893ff27fc6904ab588ca287a2d3c71d1ee9136e99384da8b4b40940a78f448b47168c2d285a720f9168e80f85a320552ab680f84072045002600486228b7b43e42de8f3e950f188c312807b1b61295e8f291810771294e529825d04c23fd2529d01904ce3fa2528ca5104c23be2528ceeb028e3d2a525cffb080e3ff2521c0c7019e396251fcfe31cd60a6c8084a3788da4e0a514c0ad017a07aa50ed0a5169d270601c8037000513264e084c916ad156e226855a9433039499e45ab8b56286226dca1d09b6130451b4a1d948613246bc4a19a10e101c83d4a058bf651724ffd1a91a4d27de2328d4893df03048da49d1838649a401149c787d6104a4dec02f02e5266e24181b3078a13fa488c63323e911ee26c913f08f642da465c4d3249520fe174870c8ff7538c615462d8c5a18bc60f47e98fd21af23cdc6e10a2d19e633c84968ef31b848f14581861e160239ac83f1f411cce28191e28cdf34546f380328ad715ac26c84c71a6915ae67984c319e914865de9529169d146e35c8604873b1ad413bca0d0d2908ee29192c88367120ca52895080a7014c0d98bfc846f1a9436f91e283a328642638a048367014c6a986a5029a027e35e886b0f8e53da029c05318ae014c0a686a50d7621ac3e381b3137a027ca9489d0813f014c0d989ff137a027c4d4814d0d4a1aec43587c703a256fc51441d18d36014c0d989ff137a027c0a686a50d7621a43e8886b0f8e0e7404d836915a6294c31e92a3029a1a9435d886b0f8e1ae419e8053036627fc4de809f01362b4c31e948b042a21d43fc8acf03da393a04fc295029a1a9435d88690fa221ac3ed817503a227bc1898361179a56dcb5e823b065e450c11b827701e2027a0e8c14d0d4a1aec43487d110d61f1c0e88a291196053435286bb10e620e443487d110d61f1c492839d0136332c50e810b06d21a6431e850714a64a8c3cd8a3e83a3232c0a6839d01360d7c52283d307aa34541408582836706cc029814d0d4a1aec43587c714a106ce0d981d1029a1a9435d88750ff221a43e8886b0fb61f1c02993030a42146c543952916951486a45814d0a420e74a948aca8a432bcc7d98b1c8a37053435286bb10d61f1c492810b0366039c05b4463846e2ad20d9c6b9029a014c35286bb03a221ac3e388750ff2118c31e869910d2) (q (ReplayFast.packedGroup 6 0xea0bec33b1f69016614f805919be016414f856b17f61a9435e886b00b205f431e86b907aa32fc14f95470931016602c8c2500b205f401d81d917f61b044358869217e1f6c31e83d5197e09c41e982471a96597c64482811a6e1be41af8dc2848f18f434c910683b3016414f8d3c80b32fec360886b0fb605f431e83d5197e076414f8059110631141a582470d8221cc41c886b102211941f984290a1a3a9a1a5c271194a315c5428c15050a11ec5fa8311069625fa02ccbfb02fa076401d8295053e0e4c21584c70a060ffc28186c110e620e4435881108f611941f984310346016402f85b50751131e35c829f02fa18f41ea8cbf17f61b0443584998fb62b44b55849888572fec3608869217e21ac40887db0f8e05f431e803b0d720f5465f95ff04e20a7c23881d9052a0e4c34c86e70c5e2494a45849908565a642638d211bea0a143028c792cbe393c69344c780821b04439883908f611941f981a300be097420b8e6e88570b0403e9369220e1bd42158d211a0e349c14289d718f110ae2328ea7085512661388d8f1bea0a143028c9d2cbe393c6ca41d983b22cc426c8b0f02fa076431e829f0076126417f84c68b6b1a9435e8873107221ac3e38925048e05fc89f44c797f61a9435e8873107221ac3e38925167e11c434c8a6d16622bcc89f817f26d21cbc744449997f61a9435e829f02fa076431e82c1057601f41388499167e2fec35286bd10d620444dd824715e610c224cc86b0f8e57744928499167d0d2e0bb834a893321cc41c886b0fb629b45988b6b227e1fdc0bb937f163d076614f8b5c82fb0a7c0be8bfb03b2136460a84d91552015435285170d7a29cc4358ba10bf215aa0ecc29f03b205f45fd8c45096e1a9435e886b0f8e54a4242872682fb131c5be8bfb053e126412386a50d7621ac3e384c703b205f44ad84710b6a31ac5d68a77280a2494232847b02fe36fa24ccbfb0d4a1aec43587c7124a042c439883910d61f1c0ec84992775131e5fd81d90bba0a7c72b84c68bbb1a94a0e95288b7b1af443587c72a5254cc441867723c5131e360914d098d05f60ec829f17f616f40be85dd0e4e2ba466f47278e4e136402a8aa90a2e2dd2393cb790d4a53d478445dd88e21b0443587c7098e31ac5e78ba1175a40bc2328e1082fb0a7c0be81d9283e37d45678a530b7b0a7c23881d917f612dc360886b10e61f1c41c8499098e16d46358ba1175a119425b86b9205e0cec6fc45b5853e2f3a263c21b2a52220c69d4499896e0a7c35c941f1bea18142428e572a522e845d683f31c9e2f142888be4890b395ca948bce83b30a7c4dd8bfb08e227340ec8b5d16622c3c26c8af31c22145a0eccbfb053e273423889bb00761ae425b86c118b621cc41c8b5d16622cfc1f98af323ea40bc0ec850d16de384c58f8ab90c090a7e01d871f0f2a2feca3f84850f7a0a7c10d952906462a1408889e4890b29b42428111137d1216a3f8f09161d0fa67ff826720a10f965988b0f14da137c05a4349a12a3c241888bf48603249418f9219185d0b4e6228c9d12ee3652127cea3157612620fbc45b1e7d05f62b586371395055674f889c810b03340424109959e016e7638604807700ec6a9803b096e1214029817d09a60e246fa8bfb0d72131c19b8acf09064eec2438d1521f23d7483484a9098e33241c480530c121ae430286bd0b4221ac3ed805b04e2302c4f68a0880b7407414a90411386219201dc6b900a605f424284d307122fec664803b0d7621ac410887f0fbe2d1488b8ec28077121435c80531bea0cdc0be84d3071218142de803b08e213b483690772106101c127403b80a61ae40be8df50c0a16f456783370906121426983890e4e00b4084848720da3ffc8129077196e040c761824f001a0b4c0fb83e907ca3e747b1803b00b60c02084c0530d7205f42b787271bea18142428cc917f61aec43490bf10d61f6c56783370906134c1c486390d32128465e81550b6a0424b3c815922a209c42a98fb7001a270c1a489b082ab014c34685dd0c8219540aa472780a605f41e983d50c725a7c0198283197d05566648389094232f40aa8fb513860c240708fb700191216029817d090a134e6dd8047037d12160298a7b06870d0c763424780aa2aa4817417d80a629ec6fa8acf1d8e0c0c35c833717f605f41238fb5139a134c3358aee848f014c6fa8a7b02fa2b3c76383030d720cdc5fd8fb50d8221ac41089cd143905f60298df5159e0c0c35c83371f6a014c53d8df5159e3b1c35c8bfb139a2b7426480531bea29ec5678ec70d722fec4e68add066e05f423889bb15e637e4817417d80a605f42508bfb0d7229ec6fa8acf1d8e1b0443490bf139a0f541e983370c7215bcb4f8cbd19922c9479f8415048e084c53e4247951e45442a98fb7129505f65fd86b914f6014c6fa8acf1d8e1b0443587db0f8e0f540498303066e16847ff902502fa414474581f7090a1c9c1234b2580a60f5453d8df5159e3b1c5fd8641090a05568728154890b0f4c6fa856f2d3e1a646818213090a16d2109c31704252ba610d951689a71ae42f386bd10d61f1c4108ae923ea2b742698b4e95df179c8fa8aee95d31b9c57484d3165a40f250ec5e71a8a2872574cae90c6e2cda55dc6371a7a21dc55d4499893229da53dc0530a37146c6fa429f94ee2df449689d282fb) (ReplayFast.packedGroup 6 0xd2e19d83b48693026c31a434385d60ee2180cd0f201d0b4e10d8ff0849f1c5c385934f0ab9088e2ad855e83b337c4b1288fc83a31084881415b83a2137c7034065ac3a05ca02dcb070a062c0201dc05b02b6014c15d803b1f921a6431e91071046093a01dc05b02b600ec0ec806517f602dc39682bb19be1b04817899b10d605643ed822317d2140c5f6424f984a27ac62242238446140c611967b16ed088e621967b16f107665fd803b00b6056c35c805303b205f40298c5f17ea4a84085822283b300ec0ad805300ca1ae45fd848f199230a4073830d2071056e01d806500b62fec34c86b90c72056c0ec824f0602441c169430197f6016c0ad8c25188a317c60a8cdf0a061194a7885111875093e72b8c25188a337c5fa85031919085e38c91508427140c8fa41d9ad3e35ec109824e82b718e434c92a30c7200ec34c90df0d7201940ad805b17f6085c18081d9121d0c0601d80650c721a6486f821700b62df45fa8c5f182a279460184df08090aee6528c5683b309c457e8afb257a2c4a032cbb900b70aec01d806500a6076418086990c7a441c7f68bfb0d4a016c197c29f2bbe478a180c63d22ea05ac7b7899b07b20f1c47f42d3890618f48a8969f0e421bcc1698ced2ba10b4eb4f828303ff13b40ff42bb807601940ec805b17f61a94a0f80b7154e478c14fcb5d0a062cfa032c0651bea0a2635c8108849f0f541e98d05006612840b3958280cb2fec01d81d900b6093c35286bd10d61f6c032424fad3e05ac67a8f6f1a060a2402741ff87aa42ba0ecc1d9007607fc25b805324061e5a0ffc1d9096e07fc5fd805b0d4a00ec34c86390d7a21ac3ed969f013e01920ecc1d90c7a1a6401d92a317f61a9435d805b02ea437c3ca80531af60c3c1c4852f0d720cdc53891f71ff241b4a1b855318c63f02032cb6f00ca2c7a0ecc24f007607640298bfb0d4a1aec43587c700b61ae45b594ff03ca1f6c0c9815915ea59ec2478b1e85030cec7db424f83b22fec35286bb10d600ec02981e50f8e093ca7f82239a5a088cab4424fa9fe40da111d43b015a31d210bc3d507a65a7c1098e270cdd084e2b7821283b318e434c92a317f61a9435d886b0f8e18e401d869921be5a7c04f88750ff221a43ed821729161f44111897703b1088e1878c6d195e368c4f842178c7200ec34c8bfb0d4a1aec43587c72d3e027c3ed805b139a2c6458b80650a42141c5a141d999de3ecc5f2406591d20194b2f409fa1be05ac67a92a31ede33e414482231ba1016e02d86a517f6027c02d803b03b2085c0298bfb0d320a0431e8fbf220e266c0b5824f0d4a1aec43482d3053e352c4bb8c88853f1a9435d886b0fb6140c14f42818d4a1aec43685dd016e42aca0f8bcf28b62eb210bc03b03b2014c02d830f0d4a2fec35c871f03ca235c19d83b71fe61e5c1af82dd096e1aec2ee8fbf10d2497450c87d11b9a0cbc2868fe702fa27520ecc6b90076016c0ad93270d7200ec02d815b1bea181456786390d4a2fec34c86bb0bba21ac43488730f8e20e40ec8d7b042e441c1a1421788e20b4c860810b09421fbc19d8ecb210507665d08ec7179e2eb45f283f30a222f120adc6390d32437c0ad405b83b2085c85c803b03b21e5410b805b0d3218f4029910705020c04127c3b1057641941274301a0062fec35286bd10d61f6c14fcfed0d4a3c24a02810b03260564671885b1ae50a0631e91750f2a5ae40b5956b1ede375447f405b83b2085c85c803b03b237d45678bfb0d4a1e5435e821710d61f1c31e86990d72016c127828129fe064a140c4e5231e294c1d683a71eed016e6fa8acf00b61c82127c3b1075e3ed210bc03b0c7a1a6435c90df0502014a0eccbfb049e076485c85dc83b3093c10b81d9283e1a945fd90ab177608245e7424f807607640298bfb0d7205f412795290bba1f3c43a91d90ba5093e35c803b03b2014c0be821717f62e2c1278be5096e0dbc5fc424f842e0764855941f175a2eec2839404842f00ec0ec86a700a5078e0f28cd683b31ae46fa8acf03b20a7c35c803b049e2fec31c86a50d321bbc38c86bd10d61f1c3ed88212a520c040f18bb3042d0c065d28ba7170e2ec46b1810b10b60564ac142178d4a1af443587c72a5221cc41c87db0c12078c2818be5171614544af88e92cbe085c80d87b083c712145da850703c50a7e01d8cf502d6569cac1424f8c721a6486f824e83c747d45e8417d83ca563450c895c82b737d430283d507a615bc567969f0c72056c0be830327b20c2459081e3010e51940194281866e15bc6fa8acf0c721a641278d7b2546181488a956b06363ed448793d9208e00141848199093e52342dd9356849f37d456781d9860605f202cc11728e648f435d403b80b22fec581803b185e2a1408b947f09ae1aec43587c710420c0201dc059160600ec5fd81d91ad634fc11b41d98d4a00ec5fd81d90d7a21ac3e395bf1db1076602c803b160607645fd824e83b3076456c424f8d4a16020eccbfb046d058608b959f2b7d00ee01d8059182a2a144658c2e82b7194411d403b8d4a016401d8bfb0d321af443588730f8e1f6c410883903b22acc0b084d321720d24546815b049e445cadf8ac8849f34bc6808ac51ade2ebc6b0416180b207645598bfb0d4a1af443588210f8e42e4140824f1a8a0582140cb4d2b7e29b20ecc6390736)))) (q (q (ReplayFast.packedGroup 6 0x4ce38c86b9029a592c76686b50ca215ccaff870d1682188c3769668822f059c004803b022e04cc4dd8de7039e082416682918dc22c7a104cde713761c641be820905222c3436f82cd98b6478a148cde713760a420e7c9bb00762c2428b86e10dbe2c6c2698b60826700240b38117039e087c09996a7059a38bc22c42cd8012059c08b81cf046f087ca8b41cf807653cc11b81cf12aa33c416641cf8076073c38c863b22a10b365cc91e2846f1c641be820912aa53cc62682371b31073e24f8d88822f059c004803b022e379c0e78de5059a2a9c21885e70a2e217439a8c56859b379c38c863b07fe179c62d86b9059a148c87185fe839f379c5358b091bca1a943bc8b1a822f00ec08b81cf28fe1af4435821f0f8e474c66d9666859b478c6d986ee822f00ec00481671bca2e6435e886b022e0ffc21841178f8e26d423d8ebb022d082614292451d91059e0b3803b04122e24b3389bb2cda2b7c148c6a50fd108260b380090076073c5c482cd052208242f3966d15c21e6c56f42cd80762e240e78167052259b45708af115ce2964370850b23c10a4601d8b892cce059a109c30f06222bea0b3c03b02ce2e645b18b890b7a2f52104c69b07390766aa1858282cf00ec5c481cf02ce2c6c53586e123c61a8c5a94167807600240b3869b0e320e7401d86b90bfe00ec5ea8d41189a2b5410d807f0bba39a425b82cc839f37940044167989a2f5451985dc822f2a2c6478c99097a0162004c03b0692073c0a68009075e1b740ec85ef022e059c2908209053e084a08bc1cf03b217bc01d8349075e1b74004814d0d72045c4dd85210412084e8168b5483b300ec0e783af0d7200ec1a481cf029a045c0048d89194230241b78c051965045e75c87f7050a0bfcb2585732b923af43298d0b02de0d62004c1cf029a0d2401d86b907fe045c1d786dd001217bc6048b4d14da379c14841178c7636448ba895d0d0a135a004c349039e05341ff803b136a00241d48de70d3e05341ff8609052a17a4650847b1812359c56a83110f8a0dbc08b90bf0fa246e48a783452aca118c4f340098692073c0a68eb90bbe00ec35c87f705fa0bfcb2585730042002487c8abc839f07640e781e32cce2dba0f1c6331a9507660e7803b1b41073e0e7803b03c614840ec8213090a2cfa0ecc1cf03c60764104cc9d122a2d720f1c03b1a82082428181e3039e4764434803b078e47d2104c1d9007636220f1c1cf03b21a7c36e803b03c61484197842b041212e2197c03b0a421a7c36e87330dba4764435849912225a9c5a341e383b200ec54e8d672b6a35f20e7c1d908520d2401d816712aa073c34f86dd03c615948cf832e83c74764435883d16d6087c2c541cf872635041a091d910e620e443488290fa21a7c6c48989148e392428184dd1fce3c7c1d685150a7a20dc16b8723039e596c44888090fd60dc41878d7d1aca448c19884b50902494a0b3c63b0fee06fc8ba807501120fcc6858ebd0d2236c40b393a883b310a41a481e30e3e1ae48a8895d056a0764250956883c74764435883d0dba078c29d84050ab61264247455b969a245410f85af192114ee01d840512aa35048fa85071acd101621483490c7636448ba8685080a135e17e84c791ae38dc50944058d7225720f1c3490852078c46b8d910d0e1a0c20244b99906245459c44998a0e1262214c03b085212e426384d70a4318cc2428de6898f53cc8fa8c73183a137434f8cdb2b422b5225cc42923b221ac3e38349007612e426384d7a3ea599c4dd44c79bce026c71744b98d3e1b7401d94f323c600ec2698954893f2b5443b8d66891f2cfc48a821f0b5e321a218c483196110a61a4803b08521a6c6c889550862123cb338b3e891f599c8fa850b14d910c66a0869b1b22304c21844298076123c214812f1f9912663198850891f00ec4da869f0dba478c60e95771acd121648a8c8888f7336c72d8ad48853379c21444318d3e1b744aa91e2885731fc48a8b368853599c2f391f4880b18ec8ba87f7037e3af46e483f287ff1a6c6c84391815a0e441dc43f3850a12c41ac95b308aa37da004c63b050a4e1c862865300110f1e66d897718990d2601d8f2f06910ebe5ca8da0875328cc818439b98b22f521a4c39b00760ea41a488b307e6318436e8aed15ce2a7c56f434980760e6c1d483491802087cb36813314d211621a4c03b07360ea48ec886b0f8e0d2436e84b887530ea41e383f2875310148ec886b0f8e0ea41d78ba88753476443587c70d3e1b741d486370e6653eca458c3e87532f2c28183fe87370ea401d83f30d720cec214839a875300ec35c83a9043e0cec303900087530ea401d840598a22ba45ec43a9880a1ae41d4833b08531e5c05d8ff3096e10aa1d4c42900761ae41d4821d067658bc80043a98d360ea2215c35f119a143450c8eae8853476443587c7007610a48ec88690fa21c7c35c8b7b17520c3c5c4842b03ca0cec4e78bc10f5e0eda215d5e714e9101601d91d910d620f4202898b23b221ac3e383af0c6e47d4a94853a880b476443587c7080a10a61a49666880b2edc5d4850707ff2e248fa43f395f259b45b343c796b22cec2818d28875f54a460f43ad89b20fca1cdc8b323b221ac3e3839b089626bc52c892d15bd0ea61cd862b21bd0e9e40393c68737476443587c723ea30b450d892d29b5) (q (ReplayFast.packedGroup 6 0x19cc455826704c252ca353c1b5036e4d820a7c15312ea053c75246a39d423ac2343c2f313a519de1798a00879b0f343fe4673915612a47a18f368cdf2a5c518466da45a4dd22c0c5472bb613ea1a6c34d21b21602335cb55096712cc668461f8c3e43e47b94657a64a039499d463581824942309c1f1017a47b2301cee102a629422fcd5ff1cfe0ae22f3c2dd1e79177640395f11e79174e74384071d11174696990768b7b285452783eb147116ee22786668b6b116c3ab45b1a03e110c81345af8bf61b522c1cb6305e62f522c0c4570ab915ae67d94a08acb397c7c68e5f1ca23afa28ac515076d156e31c90de8a77120c34d804d238d148644986f8830f44a40c3451d8a0a057228ad261076913be1ad820c89bb088449740038006388c14e8eee89af088410f89ae897b45c46f944b98dd60eea25acd9313ee349224fc483173d12661418480891f1f1c3ed8430890b1744310447b890a4c9c23d4485842e1ae42bf860715a5120649b817c842f2f4c10b447b8bde15fc60494b515e9118e3458e36883b13b430143ad825a22621b8c5290cb651da11bc6b9046d0ac60e181bb1d0508de2bf833b1705085e004821508c60ac41b882170c564c9c11b86c086e3002410a82b106e21b0443587c70012085441e83ad08390ac6231857f085200241d486b90562085c159895c85630ea42bf842900121ae4158446380120854231847b075a432c34f8b7e88f718cc66490ca88c719b433d91b286e30dc445a44598062464a158c1e506764ff41588ff28883079486444318fde2e4cade435ba5aa4ff2073c0e702d633d4a28811d1a060d6a215c1bd0f5110a61158008880b59ccaff88d2878f158c2d843a98afe0ea21d6d5171c5d0ea61d685ef07522cfa1d6c0b5042a545c05a82151c5e22d21d4c0b5042a18cc1d488b486930c445954237888221aa05ac03b046e3504202803b001208dc5cc834929e602d435c83ad067207b454c8dd8875b21749c5954926f6449c6ad94f7187d0d26004803b075a0d241d7871700a61ae429190e32c950d2601d823706910eb61d6850b007608dc1e380b50dba40c43eb8d7d08520c3c1b483f2885300ec11b8c4c880b08dc01d8d7c87e742fc3e880a0816b00ec11b83ad189a35f405a8c1c878f002401d823719c10eb611b803b15a909de34d848304be09da1d3d2bd06c61daa11bc3a70bde08dc7179666874f2cfc01d83a7075317b42c243a78c660024029803b075222d41d3850b14b622042698a5d06c2265453381311cb10ea6004805315fa002452f850b0c6659b428b8ae30dc2134c58a43a78c661fa4336866b28910e7626c86330ce61f9a1b8c63317790d964cf8a17134102d626580b486932e6452383491afa1f3c265903a8693291c56a892d18990d1e2518efb2c550d1638f89b2848706b412142918e3e2d420ebc0a7213d073e16b8758839b0e4c0e6417d9de60d92099c7171ce9045e70693ba80b726f49fc4009801200ec099811700b605f41be81cf281a1ae4148839f05fe1c24382838102ea1bc41c98ef3068a036469984330bfe423c7e59087034614d428e81d6839f05f400482910e0a016c01d8133022e1c6435c8943039e196c19d8702839f00ec0048133022e016c35c817d052217fc384837f039e198c22a844f272a3abc16683a109dd0b3638c8b84852300240be837d06fe0e0402d803b0266045c38c86b9039e222c09f829105fe503416694770a520d16a298d74859b50341cf829502ea17fc4038eb91f963804800902921223d9c6cd86ef05aa067c21982a9056a41147468071007e0324923429180760024099811702fa0df41bf805b0e32250c14886b528ee14a46ba91751276021c37684f304190a4601d80090266045c02d86b9128605f41be871906be17fc403846d05220cbc6ba8f5102b20d1435e886b0fb656f458f4291801205f440386b9007604cc08b805b06fe0df416681cf12aa0d1c1488d5d1dba40ba1a3c5ff068b0cecb2a432f83c22e12166c1cf03ca16dcac685230d1613e42638e37084a5a2c17f80311701073e31d9175220e4d64340864e82fb016c01d80090266045c38c86b906960bf40be81cf0e32082413a865b0a5622f46e242098cc6596422a845b2725073e01d805b0d72002409981170e320d2c17e87190e1a1a2c388852b0a5256146e2417d80b61ae4004803b0266045c38c834b05fe05f475c8eb703b648120bec63b0e324614386405b80b600ec0048133022e1c6435c8d2d039e18fc10b86ef1d72082438482cd02f9082638c863f0dde3ae434086b906760dda0e7c03b001204cc08b805b0d72195c328820906be0df4233832f0676073a197cb0b04261af484a886b02161f6c7be8af502b2112c1a38b1a859b0cec40042098d72196438c834b060a0784902405b8076002438c86b900b618fc10b86ef0d0216dc0bec33b025637ea02dc0090e3200ec09981170d72016c1bf837d1d720cec8e2817d0e0e193c0f083bb01ba065427984f5041217fc0e78b97137d08266ac861f0dda184a0e7c5ff074d05f602d80090e32471435c833b007604cc87192c10bfe201c345902921223d9c84784f907c241ecaf084ad1b01016e35c8009007604cc08b817d0e322e241a5870d0e221ad42ff8e7f06765844701900123be53ecb288b0500b640b20b3cf1d2581) (ReplayFast.packedGroup 6 0xfe4036901f0b62102c2508de3019640a480e90110ee23f8c946817502f24454a108f8e906f1044719902488231044204902903de407a41ac1a3106a20be813902508120ca6972901e85df13d47c7429990ce22ec14a82991fc620bc808413b8e821e4439e91ad0e7637b40bf83291ef63ab4b3081d503a621647f182950a060bbc808882f240204ec810483583460684813895320391fde0718faf01561fda3f5c4f520411cb607290130596037c735803700da038c7d780c507f2407c222872d204a10247b4873b106a20ea396c3f9203e111407290130596037c735803700da038c7d780c5015620dc7f287530e7e46b439683db230638743f5854887b70134481859b07b65afc14a8f7b1dc612843b8472d80da20ec3dd8753235a00dc8098fb51fc61cb48c1483781c63ebc41ac19d033e20067c7918f1e891fde2a481510fd745c477145718ae24a023d2c16b050a1e9224cc63b05824aac04484988fd308545fd47e78d6613aa3efc6b30da51f2e5588a0702222a923deca65022226da3d4cedf04ba3bb20e6c1cd17991e967b58f0c8f471bac043968518a9061e2828111125a072c0c346798642210c3e68589104a19e23d0c6990ab51e16b168471259e0f5cb05948d27891de6067917287230e4423a47718b360f5a339c67314a51db63038f308df3113474e436b86d6000e0018d428db301c4982467198ba085c626458583c2030a242c48509f1001600281988a33544c5b2821b17ad0cb635986d880ab015469285190b0a05342ef8df5042a0cb228cc0551a4a305428c8d27035e17e601d82152a2d146602a8d250b0a015469291d910d61f1c28c8215291630522d7d20f032d146602a803b1a490fceaff95d087071ba4a7491e2865b30540aa8e5284df44ec3f7405587e6344467b80671a2e09bc693838300aa3ea4446832c87e70fcc5578c15061e0e0c508892d0f8a1f444608d0687e7341c28c8c79182a0c4c13780671a2e33dc31983831a4e01542d78d010a0e11fc3eb83f3288116be63c8aff14211466033851909c622c228ccd0700ce345c67b80551a0211fc6a784bf14210e0e033826f1a4e30541b78c790a320e0c2d78671016d0e0e1c185af955e14645d0826f1a4e30541b78c7906be019c68b8cf71c2a01fc50881111db653943da438384de349c60a836f18f20da465c835f22ae0d9c0b583828a33146460a8b3100ce345c04d87cf00aa16bc5078e150dd116be1378d27182a0da41248cb88a3309bc6938c1506be0dbc63c8d1900ce345c1378d27182a2cc404d87cb1082087c1b78c79050a3d5c690406780ce2842280c6b30b5d134e6bd84d2865b1be4683406780ce34443bc8c7904de349c60a832d0a320da465c871d0a011466187826f1a4e303c683432d982a09bc69380671a2234048968d0682af1aac1968f2710ad019e38d85191a02019c683826f1a4e305425f8115061e04c480b87710fa6055c46093af038e0d7c1db8cb88a3309bc69380671a0e1aa438d84e30a32040c60a86d70bf604c43458d1f16621e7411e876d017216942cd8ba1235617e23bcc06704de349c18887790e363054683836f11821f4c3e39017124a34040858d348ef33444188826f1a4e3054683876b86de303a033cd0700ce347c1378d27182a1aac50881310ed62e84598876d861e08f43b695288ed73054508813100ce347c1378d270d560c3c3b58331047a2cc23b5c63d00ce09bc6938c150d2e1cdc449876b13fe25249738d1121be32e23b5c2490669019e60a86b30bf615b43568df50e46341c842823514222e84690826f1a4e1aac187813106621f4c3e387db202e24b40338d01155e31e488f80b68d5b1ab431e887b0ada17ec35995311d2a0304174910323d51ab635985fb0ada1e8c1e1876b2a6109be0d78c15061e2cc45088779174254a43e287d104de1f7c68f426f84de32e43568c790d6230540d7877914221c541be870d1cce19444c28de502d634443c28aae8ef31c5434b88c884df30540d787a917421de42ef85fb1a3e2cc411e826e8ef32cc478784b70f522e843bc8d01182a1e94a948d110f9a1e8468347a98d2e1c5446481ae8ef30e4c3bc426faa520bcc1374779982a1ab463c8715035e2844a0084e31a221406683822d155e45447df8639016d1346280811509a220d43e388210ef11ab660a81af0fce17ec68f8b310e2a2844356823d062206bc3d487c50fa21ef23f3cb3106220d043588715035e1a5c60a8a110f521f143e88d070d5e2304098835f0662564411a823d0dda52ec68f47df847a1ab43dec95906611ea698187a91a011e961c98c150d6206bca94821b05e637a43e585df0bf61e948598d1e8f5f1c547df47a9a5ee3efc5d0479b842a0022125c36f04951de618f867d29d51dae74a875981824b4a2c1c58319c1135e26b8a468ba70cec5998a6f0ba51d5e4e080628e6b4074132907084c31cd4136826120651cd682e82652029041634a8207020a372a034c0cf00d11cce039843d1005163e2c78e5c8e5b035414e928d03920bd2393c71d0771073654d81cd03963362391c5fb2cc91c2e05b828e8e0f085c0294703829a429a348d3a90d220082117c04d045d1bb66db9102856f496415b90e08197032c70b45f7881617da373c03926c51a1e3b287ff095a110ca9083068cef19dc34389c48ce7))) (q (ReplayFast.packedGroup 6 0x3b4400413b9fc6001c8098fb5116d049e01b8ee302f603b439d873d0eea46b40ae80371dc605ec06581a9034e409c80e845318f630d41ed412588920d7207cc0371dc605dc81280371dc614cc81392e5203e10241f140f781aa49c2042c3c30a5e408c01b8ee3000e00e4069910308660214814840f262d021681183c321f24084034910308ae409c039952f205610cc06090c30b42034c01b8ee3007214bc00380cb1bd62a840e790f3203a206c40c873f235a01847da808501ee39aa042c0371dc60214756829526523eba07bd3ef05220c22034c42707b2011c7354043806e3b8c00381c1036e06f47a28faf1f1e05dc1f6403780d240940218007006e407c09d9023114239ac07b902102a6049a07bc037203e01a4812840900d204ec8118043114239ac01b901f0096409400388d10e761d043b28791105a0624246812501ee03e47a28f8f095209ea0c4c069204a07c429780072c4613847a284a52426409c27a8188827700dc09d41899f1e176c7d7413ba03e01a4812840302a6341a01bc03707f2408a01bc13b1cd600dc1e18069204a07c429780070312109c810807b08a24facb6280cb087210ec813902b0a4a194c2004189800e01a4812840d11a21d1440e87410f221cf48d680c703e214bc2348439087610d4813902b204213d403d82991f1e404c2ed87531f5d04ee02180cb047101a62508121008704ec735818f1f5e06347c7819d008605d40f8806907f2407c29780071bd6033c0ea878f0f221cfc0c48fe32c8e07142049013204a3d043664189a41637ac63482ab056e404c80885b1121901a609d8e6b031e3ebc0c68f8f033a05d40f8852f000e408c06b81d50f262074034901f086e2ab42374069827639ac0c78faf031a3e3c0ce81f10a5e001c0ba902301ae07543c7873f0196062403496471fc648c4980830b263627620c4c3c3204610341f7413b83e205d4297813b1f5e06248118325155a10341e183efa04a1284ad34325818e001c46883250e82409c3c88f8a831306247c7813b1f5e031c0f881750a5e001c0658deb07de409425085430d9a409c0d183f907ae075480f857f0b2e18e42ce878f08ea40a40a693c71092113c2d185f687df01dc06381750a5e001c06583f9203e1024468873d0e8246b43c881d50a660684813901d089a20cc56d83dba02221648094189827601f40ac8194827705d40f8818903ba07947c783db000e069409d854b0aa2409c8128e2b0ece1ddcb1d413b818e01b481183ef076210dc21a813b203d0fbe81180c7000e1d1c39d93ff11a2408487c8aac8763069400387650eea20ec8bd93fb05860db41a0838720390d760658474826f2344063931880231ffc3b283ef002204da192c0d7000e234439e8741235a1e449ff85db0e590b66065800f059240ac5af901c851f0c3c87b892483e30a3c0f884d520490a3e27381f1800e11c481184a1204a103450581f1203e0f0c23890230942409429892e3204d07c6250902508e2408c201805483df10e429896c482a712942549027243e3d12093c409024d051e20484a9024f5a3446840078a923ebc3c285491f5e001c99a902281e30fe480f407f8726034c0378deb00fe0c94997901d2026401416490112a2a27647da859b11f501fe02380cb24623f8ca1d93d7055e404c7da96072021001e00385491f5e46ac771814702a5001e73585491f5e001c0d88f8f03de3d142d281471dc6128407881b5203a01fc0588753019a04840ba81db200a411c808400783de169403f81ef1e8a39ac06685491f5e032c6f581471dc6012c985901d024e07a40f8905b02ea151c2a98f8f0dde409c0788439000e40148109011078a185c16c82a919f20a3a093c5491f5e01fc0f78f45028e3b8c98584a100960d7405d812686bb01fc2a48faf076207bc7a28deb0196051c771930b203a06ac73580cd03d605d40c486ef1f1e03c41ae90270872001c80290212022185c16c82a90e150d76066806d01964b9480f8437200a404416c8de1025a40ac81082d70f324ffa0f7c54925323eba03fc5491f5e1e142a48faf00fe054e94c8f4480ff01fc0ba8e6b006e404c06685491f5e051c771804b03123e3c0d281532052276420785f50e7a46b4946885901023f8c80882952419054e2508e6b02a6404c03681ef154240ac7f18fb52c11054e735845f203e2ab40a985cf0c020f142d0835d2041054e8098e6b0b36165c7f18fb505822b9203fc07f204a16940a98ee301ee58d203fc07f058b017c02a407f8a923ebc0659291204e10e417d9029202639ac036845f00fe2ab40f7902b05960b1444b884b052a3f8c2cd822a80ff00dc06685f514c21d0c3a287c1103a11ac03f846e85f7103c02a407f8a5e01fc0f6839305f51e1681285a502a6484c7714753887610e48158d1d204d15260e381511dc647742a442c583520b12396c7eb1f1d032e065805487b7484c7a242c5835a20020bcd18f1f1d04ee87c902081975bac55680c51bd6039406f80e3202639ac7d7806d006e1cb481587f7019607140318cbb1fc620d4208890329f204ec80f83db0b36227c8d6860720221e141629021087a1d4a09dc72d2056039480980df1cd61fdc0658cbb03de240a065c7f70e5a40ac0718faf01be39ac072901308be031439d873d0e7e46b402a88350822409409d8ee3106e) (q (ReplayFast.packedGroup 6 0x31e2328c24814b18640ca409983860fc204bcf1b01031a2c263407f9996103c2059092804315bc0108225044e5a84211803280fb09f41bc835880f708f40024077842a580201bc5690c8600da03ad18f2c2204da034c22b00d22f5419f807480d301dc03484dd00f6545c5be407b80d259b403bc06904560e6c19b8c0900ea17bca5a89bf099632ca03ac3030b060b4c5b1406986061d3c1158519067e3fc2031c5230b6e0bac4b4404784260c7a021c2570d6a524a01bc63104e60c4c125402b8dd62e3c25c4011a006478a003cce720e1001600883c3220654bc86180051f5e4a640088457204e0fe481180d3205610cc2d080371dc600e403d902100e6001c7a281ad008600ac80982cb039e23dc8c1901d0de227647da89ef26e6166c02691128087034c815807b204201cc808946105a21deca48402ba056004422b902701a616840028faf00f64084039802b039e4072015c0c1264500460028faf25323d1480f807b204200dc7718007007200ac00880432ba5004601580371dc600e40088f4501d601ec810901f077e10f40028faf00e6001c5568409204a0ccc8158047204e06b4183872b0ece1dbc0fa880d1012106c1fa860928c219148c680d1018e404c73582a72a85011e00290ed1f5d00ae0088f45203e00147d784ad0952409c812802b21da2ab2015c0371dc600e403d9021203e10f4003802b2046034c91a80628087201440490ff0e8a025ca8e40119e8a010c811901f002239ac03d9021000e011c0a39024808f001499a8fae80233d14021902300f6408480f843d000a3ebc01b8ee3000e37ac450818b1f1e069402390130072034400893352049004620484a900c6004439d4047808e3d04996404380f640840028faf084e39ac023886f10be05d47c780d3034a00dc77180eb008605743b34043834a117c01b8ee301d601ec810901f087a00147d78073000e0c1c81381b7155a00e4031807f07621cea002c0070196010c0d18005204601f406b85351cd64da40ba81d50f1e02040218005204601d4286807b20420f0c9ca806880eb010c00290230a6a035c03d9021087e068c039853f00ee020478a902b059601d48094081800a2ab439f80052046035c01b8ee3000e4e6203bc0050086408c29a80d700f6408440d90f280eb001403e8e6b008e0b4406640058086068c01b8ee3000e01d40028f45014a56c43b490ff0f1e1d0403b82c30132074c1c980811c39029625680f0800b02947c781c7000a01de03d902100ea010c21f81a300e6001c3bc852f08e1001607f81b900ee00dc06582c30186113c81582cb05ae0b44809901d20220014a1040a5819e00dc771807500f64084021843f034601cc0038e35115e45f43ba80a50f160b0c0e9839301030bc4992901280eb00dc771817502fe2284735404380f640848138043087a0ca2021c081205603e48128411010240ac03a901d034203e4812902700f6408403980371dc6032c01c80cf1ed2049439e874105920b3c8d687912026378406480431cd614e4153920b204503260d080371dc6001c0bf807d1ef603dc0e9829520260e4c479408180ea40740d080f9204a01ec8108073006e3b8c16b80811cd600f4064812501f220ba092d15d1ed1020603a901d05ae03e4812902701960204811844d08e902060d0807b204201cc00380cb01ae14e48b9817526d101d609280f9204a01d420480f080eb033c01b8ee30072409c0e180cb024a1134638901101f240947b4873d235a01d4735817f0102216414a901305ba4ce203ac73b23921cfc06781c301961134638901106be01ec03a920b16be1be456d82952056518416190130db209e49f1819d10c1049607c9025006e3b8c00390230a7200e4b6240f9a04e4b9407c8aad204e00ae065802a81f3409c065802b000e00dc77190270072033c031873b0eea1d9439f807b20424b9480f843d00e601f47358047024a3d14075819f026a20ec07c81bd03863e3c80e836d253d0496813807d1cd6011c972901f000e00dc7718039019e018c39d873f038203e40ce817881f301d403d9021087a01cc065883b05860b64061901308b640ac36c80cda846404203ec0371dc605fc03e408d93b226fa03dc0371dc6001c03d8e6b21f2407c092902300fa03340bf817b1f5e3e3c55687570e764d347a28687031d01ee02380cb28760f1403d83d910a63efc04690230892153c239408d8196011c04683c507b2123401b8ee3007205d487c901f000e101c06980630e7a1d7c0a9811880f701ec0bb902680f713c4229813b01f239ac03d8037019637aca1d8047078a557c9b484a30326431c1ef812d036e15347ac8eb70a5903e60bb902705de049c7d780371dc605fc076819d01f21e340aec77702b9049e812807b000e43e480f840911a204ec0938f8e8277105409d818f89ea409a0bbc4150277409481080371dc600e4003812503de408a09bcbdd09f5021614e826905961d2203ec0371dc6054c81180371dc600f40038085204a04dc1e2817711a2221439e875f02321234978829500fa032c09d9415147d05de20190f9203d04de0428007006e3b8c01e9023204a4084213840d026d021681180cd006e3b8c01e800702ee408421393ff026e1d2c556840f0ec20f0c8148119091a02141fe84e5031317ec1eb4177a1f22ab402a415381d6) (ReplayFast.packedGroup 6 0x29b45aa8e9b15fe2c7a0b7cb5506d205bc5ae84c50a22303c33e882a82df0da41c986f116aa04c40b78179163e05dc28685251f120c346954179a97a45043e1417782de0e4c37893a102d63a6c34990bb06ae0774158416f96aa0da41c98a6d28c652fc3f887f30a1a208443687d5022642f43cf8b4d16da2c7c27189510e3605bc64b415d89c623f46f8844d03ca05ac052413792c2311a099c8070009049e38c9537077206dc71641238ae24212069c6ef06ce05ac9d98ef506b1025e09686470b69008601084d281232f8c5b7408d8cee26fa031c6330be2087c704809a80b7000c241871f1be2079471b8b350721001e5ff93c48007001c03186b504ee000c02d4063800e018c11d865d0a461c5c8718275078223644fa81bb102d018e29180fd000e319c3bf405b89d61dfa001c0071a1206240018f32800f001c001c0030669001e02d80070a465634031856b0dca18e4980406595ae178c56a405b80b657c4032405b8c0a001cac690c90a46016c05584eb2c5a4e5202dc00306720194003958d00b6432446c80d909d632f47db808c80cb148c38b8711000616dc34595f327be1a24a508091067213e41f08807019a36940298fd300ca01a2048c0650a4652842fe40658a46000c38b87110b6e1a2caf993df09f2001cac680632ba23c82031c5230892113c4ce405b8a46001cac680fd00b6018c090806512a1018e02d806309060482031c06303e6016c50680910d2e1ac434a40918e2e0244031852300b6001cac6824511b20e1406c8e31000603f4093811f07aa01a2048c5230006018c0f98717294216dc388868b2be64f7cae88fd300d1018e02d80072b1a02442db844f00c50246ac685230d1613e400f93f880c7018c33185b680b7001cac680030a461c5c02d868b0d021ac49bc84f9089246140488097026611d204bc0072b1a148c34584f908921c5c382963f0411024600187170c720206863806880b71c5c00380630a461c3c001824f021e4b7c2db80072b1a113c23a4051a1321252003c00700062364291871700b64d844b487110d1613e4af9918f0362020475b80512b96592c04885ff23bd02460298c5c8103016c29189690d1613e41f09361000e000c07183391679016e003805b0006020405680af01b64b7c0488d0907ad024629180910b6e1a2c34484f9012e4e1c7904097800601a2048c0030cc638c40344081836a000c46c85230102005c1758455070e3c440f44081836a001c02d80030a4616dc345868909f257cc9ef80810182024404b8fd30572116421240978a46000ca5080688103148c2db868b2be6000c46c87170102030a02dc00311b2016c31a8c3480b70384291871712d21c4434582df09f2115402d40078006148c38b800701c21e5498a83ce800f000c2918717000e13f427c81b10d161c3c12880630b6e4f7c0b592e918ee198a048c18b05f1001e29180070e2e1c4400185b70d1657cc9ef95d11e4202060608c7702d607f2003c6990e2e1154003851f0cc5016e46c85231bbe005c72295f2800f1c5c3ca80630d1657cc8c7852320b219641f082e905d636f438b8ec90006014c6d286990e2e1bbc19c80070e9e3ed47aa8b10800f014c2cc8ee5000d000e46c85230e2e3794048800303ca077c69181e7109a030c4b487110cb21a2caf995db005e1092001c1230a46379438b958d0102000c0b38711070205cc016805b27ba5744b054003810256340488de50a461c5c06980ab0006438c02d89f48007020404b90c9000613ac13b87051fbd000e291958d01a602046f2807502ba1a64055884d015a024433186111b7a097c06f8097141a048c3588d0926c21a5409083a30bba122c27b8fb72ad6372c09b8fb52d8e000a0aec5230102379406980ab109a02b404886630c223d6c1eb40d38a46024423393611fbe025eac6812305be4ce2040d58d0a461c5c04b888912d21c4416f80e50101025e04890c911b20dfc38b85230702156440b40918a46379438b80c1015e02fc048958d08922bdc22780971099024638b8371017e02bc06081230a4637940f2884d0122112422a84512aba0eb42ab87110d1616041d083a5005a530c79580b501a5048e2918de50e2e1e540bb812302f213e40ae80bf0892108422a81732b1a1c44016801b10be0e94a878e5d0571057629187171bca05dc091817909f223640bd90c70d021c3c03185b70c9e348c30e82ff2b1a037c924412382ee148c6f288d91d5e05940ae837f031e366c7f981230d620cea091c52302462364757817702ca05741bf87171bca063c40b8d9b1fe652240f2833b0e2e1a5c68484ee8247110446c85231d5e05dc0b2815d06fe1c5c6f2818f102e366c7f9948903ca24dc342868b09063644376835b09d6048c12782b90da20074531418f88c62e6a0bdc5230e2e37940bb817909f2109401781732bb602ac1a28773156d05e6345848b1b3a1c3a0bbc5230e2e57cc27e81670d0a122422a90c70849057638b888915ee366a0a9c52908aa4e520a3c215007504ee7b29500826f265c47589ae826b17ec3ef412789d6432202dc05b267d049624193ac81ff1f2c17083eb134503e6026859e81ef39a412e8e7081e347cc1f640d786f60ee2069cfb50ba5034682b905f0dce3bda066c5a31c49032e28c900080b3142402c40c983ce077c73383c10185))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3c025811f0d8e0c6c7a6414f823e1c742939150823f001c38e86d30d66045e02a847100cd016e02d81168237075c35985c30da5040ea7d84d70396220202dc4830096016c0fe9611000e011c38e8efb0946047c4cd84ff0492114c7958103068e4b4c33981351b8d040e12484ff0d2e0e7c397861124723cf45cf405b89e63bec9b384a2800f053c02d8007029e254402d804b029e07f408180470e3a046c1d083ab22ae057409a87950c724bacaaf819d0ce63cac91481e91f7106767b88357090d046e02d814f0e3a157c1118b3508ea02b40f880df02360ffc7e488df068e1a2c3698601033a57fcb5b41f18e3a053c2af822308ea02b40fe810300b64b4c59a804702ba04d412b86731e5648a40f88fb882bb053c02d8483068d016e0a7815d00b5053e38e814f03ca37c411182450c3255a2122d32b2b4d053e0a781432532584405580bf1b59053e38e814f047704d41eb414f829e4bac86e93b0829f011c0fe814f152608ec02f8cfd1f76304211dca9305c201544f18a27061e12eca6e414f8096048402381fd048a117c450814f00aa0d941f585eb2ad6092c2098255047a1d444d08ee71cda1dc4455817f07563ec20a7c04b048a048402386970d460eac2aa814f03d238f411d414f8096048412286a303ce011c0a7933b04ad092e20989da848b012c02381fd0e3a55ac12a805500ce0fac3b888ab07562cd207bc0f704d60994730423b84c23b8430180fe8473238c4f84213815a4872104c79f091e1f4a0fec0471a0e017c51a414f8d460eac0a741f58c6631320f9c2591ee2201c1aa41f18b3618020f7d6930222045453f41e98b3218020efc59d04550756283821f0c6619e20a7c14f14a50266001809880cf430c255404b83de012c0ea871d0b4e43c40ef8c4d1876165c03390c303d21e5c4b7812112ad07a62d390c303d1077e0ef804a83df012c0ea80470b0e087ca6a41e988e225e20ebc3fd21b600c4b6f404b8096169c6c5871d21e2169c300859b03ae36045ed8b6900aa130410d8ffe83af1c743ca871d21e2169c300404b8e3a1b5c345879703ae012c7e4834680971c7436b868b03ae43c43ce87970096047c01696330206169c12a80471f6a07a450c855e83d34ca46298bdb04360fda0ebc5a71ad21e5c2d38d8118a62b5c2848fbb149907560ea81d70b4e293408a8d6883af075c0efc71d0b4e011c11e800503bb201c73f83b483af07540e7c1cf185d075638e86d70d1657aa0e7c11513c9071610f8a4683731fbc4f841ad85be179a0d4cccd008d055e187913d06d2534412d8156834f474c64e41a186fa2fcc6ed870d015a374c0f5418f8d4a449c436948b0fd21af20c4c5630136087c2f2893c82c31ab40b0417b822a1ef2089cfb5008d029626b91d2808f2c3c023817b14d901de089804780ee011c58f8de7139a57746bd8b6a80ef2c3c052810b124a1f14414801f16ba01dc0c08715008e2c7c14f95790cea1b7c5b5810f16aa143489189be83032c3c5b680d3803e02940858b5d1792241a03bcb0f16de1b7403b8de7014a042c00f829f2af101de5b786dd003e0a7c052810b00ee27340c04077808e2c7c6bd8b6b2bba18f45b786dd003e0a7c052810b22721c0c43187d710ba0c345b6884f217e449c6a3832300ee2da2023cb0f003e0294085804716ba2c8c6c689be808f2c3c4df801f16ba0d04052810b008e1f3c43a90d716da1c74370829f031e3884abc40a58352069c0c480a50d3606845b6871d035a0df406941ad96aa2c3c0d480a5031206845b689bf003e2d740d3871d061e1a6c5b78c0f06be034a0d0c1a9161e068480380088353007c05281a70af206220bdc01f02f62d720c4c01f16ba06244df4113964626fc0898a6c834f007c5ae8b55137e069c536822d161d069e00f8b5d167e069c5b680a52776015423289bf08e22d5458f83110d36244c5878cbd1bfe1dac0988f6111f22c8c5b786cf0da21b247948f791eca2e8c20587fd1ed9069e58f81a1003e0a7c3708b0f280a394c0a38de68343007c5f3418f961e007c801818f169905ee0bd89be833b1a1466941798d4a55ca010d69f004105de1e4857082df141c24b411b8e3e046a0b0c56d0e4504ee7798300823b14240b0411b8156075a089c1110225007e0018b6f003e2c8c587816f137d007e00f8b6d033a2d3434d90df042e2d8c2ce803a803f007c27180a5833a2d3200fcb55003e26fc489819d169a02947dc8f0f02162dbc0ae8b0f061e2c7c023836f1d81029647e961103ca1a8c2419301023a046c3cb86c711fa37c4226869703ca1c7c2cb8527166a029409d8931069e1c9a00fc9bf02f205dc0858121161e24943e287d1061e2d54460835f003e000c0038b6f00960dbc67c8b1e833b2cfc28389bf161e063e1878b4916a90606abc8b0e822705e45368393031e044c5a68e0516de1f245874113831e29b40e48113163e3ad40018b6e8227044c3f88180822729b4410811316a9060653681c907320d7c5aa850902262d24413830d0f1206020c7cb5d031329b4587817b845a2d520bcc3e516d905de5878a6d16aa24b43e6882502264f145a6416f96aa05bc5a681771e9e223c3ea8131275d05be5aa816f08fe12fc415416f82ee14340b781c914da071c1b483930de22d540988075126e0cd47ae8bc3071105de286816f0392) (ReplayFast.packedGroup 6 0x239c26888a2803f000c08888c4802f00d44a7801f002e1b740378071009e14140c187810f1246e49da896b1aa2251c0108988809f0004477401f802e18ec4c88697006a007c97f894c803f005c31d86dd1322000400f8021260225944c0863311da142c039806d10f9007e4a38363000223bc44d88ce802f005c4c7801f12d62644027800100e601c4477850b0c1e1e544c4404f8e36260a00fc00101de1b7400f88ef03061e24374401f8c5e25aa00bc035129d00064c88035003e00040b580fb016e33d434b806b002e1ac438a86ef0c2a1ee4801811f1e99005e00080fb016e253c035804f2006260c4908017132625ac36e863710c5005e039806d1026264c49c896b06d21aac31b87391d2e2112000c00100de01c400b8993129e251c88086a912f5005e0008983132614444bd400181f601ac03780710d621c54000955d021e036c9b094a1027a3e6496f80171f0a229c037807111863e5c29a8982827b187411940db821e000407d806f00e204f4453815d031a3e1406d914702590636038806f1f2601bc03883031f220e544a7415d800203ec087813d114e3dbc96f808e827b1c5435886970466187479e84f12c61043e00084f526c241640dd838680031c5435880fb0d2e05d404a800100e601c4087815d036e06340c581bb0dde1ee4801848d090612f4b18920b1ea63bc409e8fbc836f057407d87150d621a5c037807300e23e54119963105c606dc10887b90906400a0dbc07300de01c47ca80fb0e2a1a5c0db415d81f61c5434b806f00e601c479e815d1f2a06de86886ee82bb3cf49b080fb021e1c5434b8175012a00040398071031a062c0de86ef0f7243448018ef11f7a123425e920b1ea604f6824853718f9043e38a86b10d2e01cc03680711cee37bc119810f26c23cf427990d10c363ce2087c7150d6201b403980711cee08cc6f78697224258c410784f31d3247fc1e6813d1d220c0c71f84ad1d0212cc48240fb81f6043c0b587a51bde0654a4d8f20821f1a5c087900302ba1c5408d415d81f601bc0368071129e0574723939b1c96264c1b18946821f03ec087815d032a25440db849e821f120c34b86b10e2a23748638e8f114e3c5c27a825081f71a5c07d810f0e2a1bbc86387b91336400a087c0fb1306253c4b5899300aa119408783691271043e0df8087011201bc03980711f463e5c7cf82ab054e0b8c0878e1f08a6070c6e0410f821e0e3424c41bf918611dc2e540fb81f61c540aec98300de01c40b5894f1326251c9da836312f61f8c290410f8a0601bc039806d00e2253c4c9898f128e18bc9da842d102a1f8207dc18b0d2e1e5437782af10a611c403980711f7a41243dc85371305007e037807300e2007c980810f055e05747ca81f101f50576566955f02ba46ac9e281e882bb1c6cb45855c821f2b340368071021e229c78b93eb1c1e13d473d918f1c7212b44bd410f80da01cc0879301055a39941548e8104ce011a087cacd021e557c566815d106207a20aed3f9091213ea087c16b159a1c6c27b84f5021e4d04b0c855c821f1e740f440fb8e36062cb0182230c31007e07d93010f72007c0e59301021e26242bf88b0821f18e4ab0401fa6021ee446781bf021e007c0ae41bf8a0e06fa0aec91902ba042c9e2401f928e01bc03891350436007a07dc4e326021ee407d810f0a0e22e40dfc11502ba24fa087c06f00e224744a091350436240207dd30109c603ec2a393010e36000c0b5810f1e223c3431f93eb117e3bd451640fb81f624740b581bf2ab225c431c888a81f70d043dc806d00e2141c48d88b901f6045431c87b512cd00d601a8991000e07c627181e9a6021ee40e5c9730a0e25aa0dfc06f00da01c411087b5226a042c81b894081f703ec49f415da7563c1a01ac0351321046e3dc86ee81df141428188e4806b1c7434b86ef13061ee4281896a804b15fc35c82170e0e08dc34d811b08f6431cb0592cf033a11742f680250a060e72012c57f0d72085c383847b046e1a6c86392cf2c16067422e85ed023618cc077863b2a7e327435e886b10ea20f43ed87f9004a085401a8cd928ce310201ac11b0afe1ae410b870708f608dc34d83a9218e120c967960b033a11742f6953f0d7a21ac41e94710ac200d4755411b82362eb411b869b0e0e085c2bf86b9218e582c967819d02ba11720cec19d10a6372c0df419d850a18ec25886910e0218920aec23709061ae40ae84ed1df505761d482170afe1c1caa88d3d09b24b3cb05863b1a1e36c431086270c8209c40ae8cb5078e06740e58c852d7a30820e5c2370d361c1c863863b042e1ae46ac8720833b331c3288cc282bb330464096bd1835053e35c8068826b15ec024c49900921202027c48319ea05ac027811f9ede340a08dc2170d720a542bf806881a303448314117a42e0b02063c6e923c61f3ca4585e080971284255400780961c7411d80068147278452489cf0dba028a02dca4d0bca291a003c04b000e011c0fe871d09aa11c402d8d61022e015455a89df018e28f208bd0031d26207c3e8805f181a3434357830f0b99016e38e81fd008e001c02584d500b6015402f805508e22ad452680c7847a0fac81a811b2139016e02d85df18a6001c025900303fa015461780c7138d016e00381168097053c38e805b026a22c402d814f0e3a04d4b59880f2c16)) (q (ReplayFast.packedGroup 6 0xcec6788011049a400c25080b880af0124295852900ae045c38c863b26b2461475b8d750e19045e0a3842880af051c02b863b0851021e27a819302164f3a02bc0490e3207840a3805707721c2437786830c4213d449d842880af0bfc2144049828e015c0b1816702de10a40f080ab1de618ec6cd8087022e01220b7c1671de61c646ba8db90e221a2c3798eb682cf10849c9864c82c7085c0a3871900ae438c561815d0006058c05a94f3042a059c5c4874d018d059e38c815d00ae02d410a81470006085ca7990e315861ae431d9151018e31cc0a984cf0ff6327ca8b40c79a76031c3708a951939058e01a8057016a1a240ae814707021c140b38f1d1fa6058a0b3c71900ae1c143348147016a0854001821729e6185c8a88a2502b334ec0a9ce5303ea307a02bc05702b2059a02bc15d028e085c0a681530d161a740aa86bb10d61f6c38c84f9194256f41af80571e41054e0ae8171042e051c00187190e1e4b041af816f02a63bcc0c0415399e20534001837102a6400c0aa8955146d06061af821702ba051c6ba81e118aa042c6538ca082df053405a94f302de0854a8b862d189505c60ae8147042e000c38c816702b22eac31f9151230a400c387835f02df33c437487e3029a145cade8bee82cf13ec0b384fd09121154212416383f605ca008c6b917324304008415d86fa554c35c833b006a0dda0a3c03b0e321a642ce86ee827b1ae464a413b98ce393209cc66119fd04dea03813a81b74b9c7a7844706d20c3c3fc87cf0e6e0e5c1cc948b223603540d180da824717ec3598de8823f048c2b683f30ba9046e35894c082230dac56f8a5915d608b4576410f8812015207dc0f92419029605289f081eb089c01d40018002090a007c001001d03be000918281cb000407a40db8002225206bc00108c102a60008138813b00043ad40958002200a00ac0010029008e22d8709004501de674865f0b76113cb168ece80e7087c31981d50cf619f42c492af02dd01c6271800680df515c52a406d9ce60d4414d8ff080d7276402340578a525a4438840358d620cec02b80030e321ad40ee83b7076a03843588681048e1bbc182925d05be00d42ce8008806b369401a887b0b321004066403580d6001409b8da5006a295426283d3030213a4892406b9b4a10042cb80cc80b30d2418e405780ae1c6435a81dd076e1ac42ff964b2532477a02bc0030e321ad40ee80050d621a04346805717c21bbc3158059042e01ac61b8bef0dc2552460f40599b4a313c588880b17ed015e00187190d6a077400283b5076e1ac402c8da5026e313c5888c3d0bca087c02b91510bfe59148004059800603840e387190d6a085c0358c37161231245418c330f4e130c2f480590a1a30ac388895102a60b7c6ef406b9b0e2d6411e8c3e80af30c45108f49064500d661e807b16ad007e1bd816301ae064c0ca942506b1005e00b8cad1d36007a00bc017006a3abc38f81e50772039457b8474806b36bc47e8eaf03ca13ac01a8199032a042c0ac8ca706de317201ad68b2729007e6b68a2103ca007c65687ef18ba1f148dc80031d0656e46d7401f83ca05ac741401786be360c0f28c5d04122952005d00311c5000600588f50002034c005c0171326000400f803510d624e406d8d55131a15cc005888d0fe24b9c02b8641270e248200bc0db003e000401a886b1aaa26340058b2f1242005c49c400b928e01c400f8939199e1f7489380010fb200d443586a50d7a1f4cadb8263012a002c04e806b27ee5254963406b80e2000400f8939199e1f740c7803510d61a9435e87d90fa656dc1318908806b1f6c783894700de007c000803510221ecc06d839300d601cc036807100ee00ec05a8989110e246c319842f0a0605ac67a8e9b123e3dbc6818e79000634aa03bc7c70f660854a45892901de245a037c0db0f8e00d400f80010c760e4c03587a522a202d410a804d063a0c349d4938102e21c045554035806a258c01a807700de1f6c3c180db003e0e4c0368f07121624fc3d288e480ef02a403b891b042a1ecc00f80010d7201b403882a105e60602054c9890f6601b40388887123501de01d8000806b0004054803500ee00ec4c440778f8e1ecc10a80ef2916245a01ac7db00ee085401a407781b6007c1c98001007602d43d28076806b1f6c3e3878301b6522c7838035126a35ec49140ef80da01c4b6040a990221f6c3d9801f000201b4038863301520ea44958ccf128203bc48e82a3043a2402077c0db003e0e4c3d240db8002007c1c98052803f000400f804728fe1af4027c5f300a9007e4a7801f009d02a6039806d0c664eda03bcf071289013e00082171311007e43587c7003d00d6037806d11b6242c495401f927200040a3948a800300d44a7801f0002248200fc01f006a01da00fc21b05e6013c03680710542007c0e480171159007e3db87f523f5005e187806d00e20bcc10d80a88003000400f85050f72264400b87150d2e1bba00fc0170006036c000806f00da03bc3e68787003e3cb40c240ef803e249200bc0db0002005c07d80ef130d03ee036818711a9036e00b80db132503be00b800113224c043dc850b12d9036e001893313221c5400086970a0a046a000c0171322000447880030e2a23b406d915101de1ee206dc0350002238400b88f1000623b44c887150d62) (q (ReplayFast.packedGroup 6 0x3e0078029075e0272014c053013a593401486b5018e18ec3a680b4818f02742ef8053080a593204ed517042a02d2007cf2f001e0da402986a50d7a0e2c7f388750ff20e5c16584470c12518c0d180d50c961fb404e400f81960ea41b485a100a61a9435c964b01a6160c56a86bd07163f9c80d823d0c7621c4434864919424e4442390bf0fa20a140d181c9001e249c19584190ed2031a065c5a10d4a1ae4b25924e818f0c5418385b2814b014c3d280b481431bc44f4805319420d240348bd50c760282034c6b900d102866268ce100a6502c34f86091b2e15cc05280c725c209bcb5e87dd0fc61f6c3ea88930fe255940bc86f7229e02841cc82c7029203ac22380d6818f182413886230c8240fc7e187be814b1a7ca638e3b0fb2534422381f90f61025eaff967680ff01fc34c86970ed9021e203805480d30a54034407f8d2e0cea024cd4d038e0d8c218403189ce001a014c03500fe000c04380490052146c10a8031012e327472980a514f1025e0018087005200c428d82151ca60c445b992068063146c10a80d080531ae4001856f005218e4b4f8699010e400c04b92e9051237d407c83c5042a340c236869508fa04ac35f886b104212445948030812f021c14286390ade1ae428d860501f5021e014807f077a00d203fc0030092400c1d48a2500fd01260248079005200d400886b900d2021c00886b900d2042401a40878c7215bc34c8df501f23954655920d297101e601a80110f49012604b8003046e038c5cc80cb006a18ec03c8003046e004407180290d7e21ac3e380490846021cb3980c7042a0afc04483de818f08dc8018153018d021e31d89370c3a09fc1418713150e0e1c0dd81b50321012601a863b1de6004427e84f902ca1a3c12886211d6e012404393ce80f3000c11b80e31732289435f886b0f8e21cc41c90030a1a044429e81c700f24f3c0858c55012d021e10a810b0f4501e60718003046e28945cc86bf10e620e4801850d10d6044429e81c70a5214ac01a8079010e514c75b407980f203d40614111993a31cc75d4087800608dc0718b99144a1afc439883910d61f1c2868035200614f40e380970c76021c312409781c6025a07ac2371732289435f886b200609fc5c48ebb1941038e014800301c600ec10a86b90256000c801806e81c700d4b4f856f0d321e5407a803b044a12046eb86ff0636574479f84f51e4a16ba068caa30d421af443587c7034e133c8e98c928197000c11b8a248193273c3188a44812f00440a7407f8d72288a037ce531cae34ea01ac01100a500c6a8b8c2e8053000c0188035046e359c018803500521a7435f886b0f8e00ec10a8c18806b00c411b8029006a11fc037803b200e30ea037c47f1af900d6801802900621a7435f886b10421242018c6b11ada00c435886b51b4a00a4801869d18ba360c187847f00de00d46d486df0ad219fc412849326f2434a01ac6b118ba011c35a8da51b8e01ec19b837d006901be3588d8300de32b2018c0310d62367a018c0310d622db435886b51b4a01fc04b847f031218cc69840978d62360a03fc7550dc60622018c6b118b900a6358812a80331ac400c9539000e144c2a383ab06fa3cf40af86a70d2e025c8768dd30f564a4451492d32abe0314021871900521ac400391512a72144cb0886d106fa0d043788393034216842ec94bb0aea06bc31f85cf137201fc14a8ccd15e6034416482f50f761f941b981ab295d00a600386b10a261b44463401980623ccc00c8029008e166c35885dd1d7212747da40318052001c00c86b1012e1c641d083ab0da23cf454885dd05ca357c0d486b10d2e16742ca8031275a0af4102869480631ac43d7853a8053006404b86b1000e1a5c96783d72c16126c2be40278c02165c8ab40198d4e1ac40038697012e1c64733801929424d8432d940d07422e742338f330a02079c0f080e30b7e009c96783d7164e3d94b0589b90526126c09f820d1f6a0442013c047156a542482740199cce00648bf80271aae4b3a013ce67003245fc0188697008613cc00380970a8e1c641e481b30235006600386b1012e045c79e95910032127409380270da21ac434b86ed0bb252ec06540278d62001c34b80970e3214047b280c880331ac434b80290032009c454831b2661045e38c811706e2119a08bc7190742140400387090d621a5c04b80af03c21bb49ed80cb8aea03262a384e70366582caed40978e32032c35a8e670ae6438c328870d06fa025c05780c90d2e045c37693da822f191c2788042812f1ad438c86510e1a0e841be949d21c615cc73380971bb9032606586b50e32194438683a1293a032400884ed08e212d426d908280db39cc03682971cf9032e08b814702b2058cb2580110e323804863822b0195058e0a381170bfd056619d8147828e1ac400381171d7257c424e81590da206a40aec4591371056608b86e4828f3cf408b83a10dc9045e34c871921d100f601e819f082d029643b8bea80b321ac3e3805880af0b7c1a14011828e0044001821702aa02d410a94f302b101268e98e5317dd004645e80490a5614a435c87190022366c16681e100ad004635c871900220cbc00888bd009214a435c871900af35d41a54011917a004499480350939004635c81470092015c0aa815d029a1b0443587c7014a2eac00182172c22) (ReplayFast.packedGroup 6 0xf5c09f801500e2398c303833b172e2952040c5b90b82004203fcdf5199a2a441cf830280f33b84023407782f65b1a032c06500a901d603f91c680df01fc705404380fe010a035c07f069901a603f820c80cf01fc563406380fe041a02fc07f2cd5016603f828a80a701fcb34404f80fe5762025c07f1e49012603f9570808301fc498403b80fe1cba01ac07f21bd00ce03f9152805301fca49402580fe081a010c07f0ddd004603f8694801f1abc2e3400982aa0024007821528fe394c0e793ca801301fc00480250022156c03f86b9067a00240128639001e166c01986ee8023002402a804b0022137c26c85f913bd004602a8009001e00440258025042a1b0443587c71ca6474c0108bf4802300440078215264e2a24007821500dd009603f8053001e0024012800f0d720cec00880090b3611c40a6803500aa421c206800f042a0534360886b0f8e394c85a882311060aec8f140118012004400786b900aa00ec01487a108e2166c19d8cab21f216aa014c03b0012004400786b9005211c419e805507a6166c0208203195657442d58455220501061ea8228805300ec0048011001e0f54114807f0012003c2cd86b9067a18e4b4f820304020c0c01495d113b2414c3208003013e19b41c580908077002400886392d3e003c35c8225067607fc3d08f5b121e0a94aff859b00d5004600780090d72014c0a68011009e055419d84ed0b36422a008c07f0012003c0a6803500a6085466486bd10d61f1c8e9801117ea02dc012c59d21bd00460a685f90011003e01d800987ae005400780550bda016402091d910d621a443a87c7217e1f44004863302b60044717400980aa003c2f68059008247644358015004a0024024836923b221a43e8886b0f8e112c9d7892513920514675404988962dda004c02500aa003c2f680590082476443487d1217e21ac3ed87c710ea002400a83a902b6004445a8049042a02945f44011a75e249479a8010804b015400785ed00b201048ec886b107a21a485f8875001200541d4802500a618249f680f30b1619ec033805f01b618ecb3383a715f5017e2f691d910d6017cb28844b018e2dc202fc5ed23b221d443490bf01b5016603f86b90012014c00780250e2e0202020c07f0012014c00783a9004a019c1c486b9067a005429780550bda35c4360807510d61f1c02094830e6241c47ae805905e6443486389d480b3071c7ae817525160bdc01c81b88083078cb33866c802b003c01280550bda0ea40048053000601641eb806713f2017c35d8c07198e280c637886b10d2335418786331aee018c1e5883d0fa2230409885671f560104086821906da0cc4287801480bf01fc35c8055001e17b41d4802507ae0024001805300ce0e2419e805913f201a4863910d20e2003402f922c80d32e44a76820a80cf22a40738e9b116215148a840598d3e1a94603400f80123384626805900121ae402986a500ce003c9cb86bf2d7a21a413887d12b6e08d430f833d0839003e034800900b2003c650807917a901a6004806880cf000c02cc009029e002402c800f18990166626800900a61e9402c80090142368202cccc90012014c35e886b10d221d485f87f900b24e440e387a5072e0bb4033848f1945019e42b838b0a1a190409a405998720024029863b22a20d7c4f49381062e0c640ce4011920e394c020830f0ff21b749ae8e2906d22334a1b80db178e446c22382cb034616a412080d5012a039442a40098852002410b86b9272e398c30384ed0279002603f80591b22053435c801123b221ac3e380090216019c338400980fe079438f819925aa0022033c79b2641004610b80111b41016602c82170022346c0a680b5042a545c6258c2d0c5a0e0a02cc07f1b21012e2f98046806700cc31c806725265744092804b00b215bc6a4805500ee16aa033c639024a012c02c856f01f2343c24240598ade18e407c80591d6605f202cc07f1bea18e494982070df65742025c07f0c7204942b78d49019637d410a80f9005a445402584f909f604dc65b8105096e1a7403386fb157e03346d280590d7d019e03f8639024a15bc02584f91bea13ec08280cb0d6d012e04b856f0c723524033804a812f10840fb406780aa1c5c068404b8ade18e409291151a92015404b868d01a6012c2a28066812f01fc88a856f0c72049479284a31c6615bc31c8d4901f500ce04b969f0ade18e407c95411baa00cc01780d725c6074427c404b80aa14b40e0804b02d9035e31c969f0ade03e404b95411baa00cc88a840501f6034e23880d30a9e03f425140339af200cc0be83c301ae015204bc07f1bea15bc31c80f92d3e049407183d3080a025c79580f5006632ac9068e55050e53f41c785c50e3e042623880fb8b56015207acdf50c7231940718405012e53f432a842100aa032c87c908501ea463c8e580fb02121c842a785aa82131c7c5fe40fba7764d0402a80fb0e3e11c425540fb80aa0c0cab189d9099103d602a895101a603d425585450dfa1eb43908305076503d6540871f13a1038e02a856f0c7203e409293bf25a2356427c80d78b56034e03f90e11f9d025e31c8177012d032e31c93010ade01540658d4901a311c42d540cb8c721acc08f40c790ea1fe443587db297a47e4b659054813b0d842a0404f8c7a25ba014c04f008d003e00783a919c1)))) (q (q (ReplayFast.packedGroup 6 0x1564ab5809914ae01e2012c0871dfd008e0188019811e009400380230da21b2424d804100e21c7400c80c114524b4c02b80330bad0066047802b000e008c012802702c2582c0a086c90936005c36884a10052006402380c701a2291a015c08f000e008c012802702c2582c0a086c90936005c8ab86d100d20a542508071072600dc014801903520ad401e4019811e001c01186d1004a1b240208071220a00ac00c9348807b2c740238ab51f5a03dc3d4803d1ef100de04780070046009401381610d92126c00b86d1008201c417e8a29006606a2013c08f00e2009c109808f0046001c3688025004e0fe4072822b1d721b2424d80290bae013c06c81a8804f023c0138025000e008c36886c9093601040388037220a28a40158029269100de0478027004a001c01186d10d9201040388047093600dc01dd0f925ca4e5201bc08f157a039407380110456040c2b982c5006e034407c40378e4a03240514027811e009400380230da21b2424d8e670086013484288d3035218fc01d4025811e001c01186d10d92126c038871d004a029401b804d004e2d2c0d44027811e001c24d80230d92009401b804d0e3a02943688027035101360268074804f023c01b80070936008c364871d004a029436883ab007606b402381df00fe009a01bc08f000e126c01186c90e3a009405286d10492091c0ae8047199a0e7c17e8a90804b023c0038023004a1c7436890c30f2a092432f8047058a01bc0444025806e48e404780070936008c364803701621b4405e82570049013e047807108ed00de0478071006e11c404780070046455c0ef81f30286430c36886c90942126c0208071009e39041cf80e7008e031c031810300b603e2031c3d307aa37d4a9281d8809f023c8ab81df03e6023c01180070da206a201bc08f0046001c36886c9093622940278037004b06a479580251b6900de0478023000e1b2424d86d1028601a40278041012612840388e410076011c013859d0b2218e40638011006e2ad47f08564804f023c00380230da2430c07386c90936013c0208093094201c41158103016603dc0bf806501f1008e0478063011e028401180268143023ca2e809fa18603ea044d199146a293404290a880df034c0714069811e018e03884708067023c38e803314ad011687c92eb272901060479157011e001c250849b00e2027c05086c9015a010431e856d0c7242140729583016e004401980630635010604780ad000e0284364809f0942126cb0592cf008218ec2b9958300222af418d90f9078654bc1a986288083023c003960b093602843648017015a029c04f863f00d201040608029035101060478007093602843648017015a029c04f84a1266e4b4c55e80410112066415c827d008901a6967806f01120ae4034875914c502b6047800701421b2424d809f009e029c056859d035102b6047800701421b2424d809f009e029c00b81a8814f023c050800709420eac04c40a1811e027ca2e90c300e2042204fc08f0046149a04cc3270331023e01a80a080bf04b4029c0bd2295008e0388471004500ae88292d2804700ac011800700e2126c02981eb252206c427d4053800e126c02992e521f213e2029c007094217ec03886d10056126c0298197231e4b3c117805f01d2023a02fd18f156a021c5658efe80a7214cb4a402b800e126c01185fb0da201c438e86b3076e0eec8ab805300560acc002960b0276011c55a897c8047001c25080070da201c438e8023015e02ac05680a70a2a01141db40238e3a017c00386d1195201c435980af0bf6126c969805300460d3c0088577045e044c17f80e10169017e3598071000e1b442fd960b015e4b4c05580ad014e04fc0118173008a315405a4023815e4b4c24d895109fe008c02f85731e41023e02381c51ff901ae06a80da80cf13fcac584fa808b076c2c24035858a011a00ecf63021e3d7a004c009013e04ba004c10b006a005438f81e52ad2157406f88fd01de023c92c801d00121b4450c8a57035100260048035821607940c995690e3e00d405680dd013254da01ac10b03ca064c01a8045231e0a04050404583ca55a438f80ef01e6079446b8b5f002a55a438f839f0da21b2402281a9100e014c17380670d1e01ac8e84045808a023a01ac10b01e607940c980150e3e02ec1dc918f060a0b6c16f803504621b443648f1302d64bac2798169008e03d408280c701fa034c52641058b2608aa07ec6d10a8603e42c884d681f34034043900881eb027c008956b063503ce3cb8007067503be1dd802101ba0ad4015409f81de042c04f95691fe602ec00a916681df01c419d40e781ce3f4406a8fda81cf021c17d8fd6813f01c404f403793e2269c4cb89ad133200dc4d440e58d6652ec8f5856d157a05dc37595350021038e0688d9681a7034c02340db810e421a06bc4eb0fce1b5202ac3e700a9017602e805481ab102c02a40d38bd60152068c5f100a9032e2068054810b0fac02a401f83b6007a01fc03f0109031e7d68b1d02a209ac0a540b5845601541ba8fb709ae292a059c22b1f5a1ea408182651da10296019883e802f009411740098012005a050c00914a9027e0048128812f2f6c1798ce4812b50fc0594091819e03ba00acfc9002a01c41eb4015802a0cec7f982b50069005646b81e50e3e0e4c5df81950856) (q (ReplayFast.packedGroup 6 0x5c004800d02423aa477f8025001e150c2a888a11e0a3edc7628a43095a110c2de801513ba02a4147400d945e07bc1b480608013001c00b803d008e002400680d7003207cc03889d8801b010c00380170b2e0f5a004c04702ea007400385510a86000c018852f07f200247db800d1eba41bc77e90691f82017407584ad01e221e200ec047000e005c007801d00fa0f5a00ed0c3000600c41628087001a41a200cc007002e00f406b809e80131564003c009003e00cc86e80230052001cb088047003a0064010802b09520102010c01f000e152cb0880b9004600a401990dd00e64132003c023005200cc010802b0082021400380468083008c03a402b821e4142010c023003e00a401990dd004201d48264021803e00cc86e907920ee00f4010868b094e3d7c8c784fa803f00cc00f40238066008c01e802b0082008a019c035004200f4004402b8f2a1802011c471003f014400740098012032c238800e80130024034801f008e53e470c83e8803f01bc033800f010e174200cd4f91c7a0fa2004c04d0012422437a805300da00ac8468047008a410c00f801900664204011860b1b55007e026800921121bd4029802b00da423402380452086007c0199081009e055c3058c56809f008c022c25929f100ce02686f508a6017c60b40238c4a18a437586890041007e00490890046003c00f80450065008e0268fce801301340048d810046369a004c0d321160024023804d0792013ca7c40098a1a01ec83b85ad0012201ca544009809a002203dc50d009a075c86d80632952011c03d8c5e80db014c9e14051810e430c0659076807f00fc0368051209500fe03680511ff241c4839803f1d09001e003809680ff001c09c407d811e001c0914079800e4c1a03ac0070cd501ce003808c80e3001c32b406f800e18d2035c00723e101a6196808e80cf001c76a40658a02023a031c00719e5018600383dc80b7390c0474057800e2b02006c0070019014600389f2809f001cafc404da1de023a025c00717bd011600384cc80874c0404740418db6023a01ec71b011d00ee362808e806f1b0c04740358d66023a019c007198900c600383888057001c1844029800e0c0a013c6d5011d008636b808e803f001c66e4019800e33ba00bc4e3011d00560038cd0801f003c84180152186023c007908321ea0cb4023810f20ea0f0c2e18005137225f200ac10f20e9003e00b8015001d005e2738015811e001c00a804520ea138c24680191e0212dc01a80170d9600e400f81c7293607b48a38175004e021451e89fd00423e6c07681190eba1d943ba80291ec206948bd93fb0a3a0272014c0071be607b2013c00703da05d48a3949b1e0200e42468035146200847cd80ed02321d743b2827b1be63d82010c175038e12346fc8035231e062c6ef8f611d12031401080eb0c56046425787610a061d2c041401f811e001c00a804520ea138c01a8fc5003e05d433780850399007e0478fc500320054022907509c600d400f8193011e00d42718015008a41d47e2801f0032123401380cf1e0200e400b86cb231e3d84010859701d6067c04c88530232413c83f87610ec61ccc3c7874103a60bc403040279f8a3c0401a8e8902fe066400fc0070cde02144d34017802a011400b4015802a00ec00bc06b20e90056047800709361acc2718019096e00d42fd8047002a005c04a8ffd12fa099c10f8005209e27ec51d91f10c2618d416d823f018631544d240198942023c00c932b003e1acc36a871b09cd007e1fe907500d600666338375011e1b142c6804a802b001c0468e1a801f001c00a904f001e0c0a00ac04704da099c84387711ff9003e047871b0f2a0f5a005c007066900260428d84800f002c047800f0e3a1e540478015000e12dc004830f07a1002600c8009025e009c0234015808e002416289aa801f023c0048047000e12dc00c812f0016003c53b821b00a211fc564400f811e011c00384b707a20a34187821b16f9002e00c802b008d0026047800b002a0024003400b8052011c00c800b14562794520800f148e087c039810b146a0fec41387cf2a52474c4e9801f13e1003e00580192006011c00789d31afe00cc10d8238801f023c38e87948017023c0148019008e1c7400588270f9e003c617811500e61fbc6268bf50f2a00ca007c08f008e002c41387cf2a52006438e800f26061e545dd400f808e002c1878029006204540ea800f1af900c6023800b104e1f3c00c809b1acd002e005801907ad002e047871d0f2a006480180330062002c5dd811528be2f12019c08f0e3a43ac05b40318032324c08a945f1935002e023821b005218dc00c800a805300648018d2f143e0454014945f1a6d00a66128a1f003234bc08a911c803f023c38e8021002a05ac00f8193032e1a4c157948e801f209c3e78321103e1f4412e800e803f023cac2871d004218ec0b5801f00fa24ec27f8067083e030a00ac015003204bc02382c5006207f423f80150032048401490c31dfe02144d3811d13c500c600c802b858a28aa014c08f008e281401482c5148d00a60478019002a04bc0908047140a087c96e8ed6804f30940398c4c804714446c54015811e00540f28022802b023c00c8007004e00542734027811e1c741db83bb22ce001c2ac8198801300240f286d12602023c00c80070e3a) (ReplayFast.packedGroup 3 0x2403f8037238a02fc080819b25324774129866700920012004c00102820404017802d0286066c05f80bd253247148ee805b231e009c01a82530cce10041ab8005800a033402b90731dfa41a47e08735088a0b5401c81510121000e689872908f100060238001058a11c455a800e8003000401e8065000e005c1eb4001a186001c00b8009000207bc170800d000603fc83480150265000e003801700120484001801316b6012c03c4015847a01da000c007002e0024090800d1dfa000c02580791d8a018c86d8eff1d5200947db800f019e16f42a188a11e0a270425680151b0227741478055000100368618003000e))) (q (ReplayFast.packedGroup 2 0x2401b8011000a15cc332956700020504017801b005a050c05e800700b6002403f8101238a02fc5ee803700220014306918f23ba4a643be856d0ae61994006803d0dd6172400180fa801b00bc00d8001005a02f403f80ab17ba48e4045805903f62fc401f400580020504017801b005a050c05e800700b6) (q (ReplayFast.packedGroup 1 0x2f40168101000600140408252800b00040a181410006001c0008bdd020200ec008806b0b1e044a001c001028200bc0a180bf020202f4003805b17ba) (ReplayFast.packedGroup 0 0x1600045ee81430282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36068 : (runProg 6 (evenMask 217) (s36068,get4 s36068 0) p36068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h102 h107 h109 h110 h120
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7529 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5438 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6562 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z268,Z3876,(R Z7755 u28 28),Z268⟩,⟨Z1054,(R Z4959 u91 91),Z1054,Z1054⟩,⟨(R u57 Z2097 57),(R (R Z5533 u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2949 121),Z6986,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4151 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5091 u84 84) u91 91) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2360 62),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3246,(R Z7132 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z675 u30 30),Z4651,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1589,(R Z5221 u91 91),Z1589,Z1589⟩,⟨Z2564,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2564,Z2564⟩,⟨Z3451,Z7293,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨(R u26 Z882 26),(R (R Z4859 u76 76) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u109 Z1911 109),(R (R Z5459 u91 91) u102 102),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2766 u125 125),Z6889,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u76 76),Z7825,(R u7 Z315 7)⟩,⟨(R Z1097 u30 30),Z4990,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u98 Z2177 98),(R (R Z5574 u56 56) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4243 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5114 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u109 Z2429 109),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3315 u120 120),Z7189,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1638,Z1638⟩,⟨Z2613,(R (R Z5861 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3505,Z7378,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R Z7643 u28 28),(R u1 Z43 1)⟩,⟨Z932,(R (R (R Z4886 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨(R u7 Z1993 7),(R Z5489 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4016 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5015,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2247,(R (R Z5599 u102 102) u107 107),Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7068,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4383,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,(R (R Z5146 u84 84) u102 102),Z1447,Z1447⟩,⟨(R Z2480 u64 64),(R (R (R Z5740 u56 56) u102 102) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3355,Z7213,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4766 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1680 u34 34),(R Z5279 u107 107),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2648,Z6103,Z2648,Z2648⟩,⟨Z3550,(R Z7444 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3837,Z7723,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u4 Z976 4),(R (R Z4909 u84 84) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2031,(R Z5508 u91 91),Z2031,Z2031⟩,⟨(R Z2873 u120 120),Z6946,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4071,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5059 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2264,(R (R Z5640 u56 56) u120 120),Z2264,Z2264⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7096,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,(R Z4510 u100 100),Z626,Z626⟩,⟨Z1554,(R Z5179 u84 84),Z1554,Z1554⟩,⟨Z2507,(R (R Z5771 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3415,(R Z7252 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z798,(R (R Z4807 u76 76) u91 91),Z798,Z798⟩,⟨(R (R (R u98 Z1764 98) u100 100) u102 102),Z5309,(R (R (R u98 Z1764 98) u100 100) u102 102),(R (R (R u98 Z1764 98) u100 100) u102 102)⟩,⟨Z2668,(R Z6363 u28 28),Z2668,Z2668⟩,⟨Z3595,Z7490,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7550,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2719,Z6638,Z2719,Z2719⟩⟩,⟨⟨Z290,Z3880,(R Z7763 u28 28),Z290⟩,⟨Z1067,Z4966,Z1067,Z1067⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2955 121),(R Z6996 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4167 u84 84),Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5096 u84 84) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),(R (R Z5678 u100 100) u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3257,Z7140,Z3257,Z3257⟩⟩,⟨⟨Z679,(R (R Z4683 u56 56) u120 120),Z679,Z679⟩,⟨(R Z1601 u91 91),Z5231,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2585 u34 34) u58 58),(R (R Z5840 u56 56) u120 120),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3458,Z7298,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7595 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4864 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u34 34),(R (R Z5464 u91 91) u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3980 u76 76) u84 84),Z7832,(R u71 Z319 71)⟩,⟨Z1106,(R Z4995 u100 100),Z1106,Z1106⟩,⟨Z2198,(R (R Z5581 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u57 Z3030 57),(R Z7043 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R (R Z4327 u91 91) u102 102),Z493,Z493⟩,⟨Z1361,(R (R Z5128 u84 84) u100 100),Z1361,Z1361⟩,⟨(R u109 Z2441 109),(R Z5710 u102 102),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3322,Z7197,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R Z4747 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,(R Z5262 u102 102),Z1642,Z1642⟩,⟨Z2626,(R (R Z5869 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3519,Z7404,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,Z7673,(R u65 Z69 65)⟩,⟨(R Z941 u3 3),(R Z4893 u76 76),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2007 71),(R Z5494 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,(R Z6922 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),(R Z4030 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2251,Z5613,Z2251,Z2251⟩,⟨Z3107,Z7075,Z3107,Z3107⟩⟩,⟨⟨Z550,(R Z4422 u100 100),Z550,Z550⟩,⟨(R Z1471 u30 30),(R Z5152 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2488,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2488,Z2488⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨Z770,(R (R Z4773 u76 76) u102 102),Z770,Z770⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5284 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2655,Z6179,Z2655,Z2655⟩,⟨Z3566,(R Z7450 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3858,(R Z7734 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨Z983,(R Z4914 u84 84),Z983,Z983⟩,⟨Z2052,Z5515,Z2052,Z2052⟩,⟨Z2877,Z6957,Z2877,Z2877⟩⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,⟨(R u71 Z1174 71),(R Z5063 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5647 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7102,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1560,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R (R Z5780 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),(R Z4813 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1770,(R (R Z5420 u91 91) u102 102),Z1770,Z1770⟩,⟨Z2675,Z6395,Z2675,Z2675⟩,⟨Z3610,Z7497,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R Z7568 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1838 4),(R (R Z5449 u91 91) u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2748,Z6675,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u102 102),Z3885,(R Z7768 u28 28),(R Z297 u102 102)⟩,⟨Z1074,(R Z4979 u100 100),Z1074,Z1074⟩,⟨(R (R Z2157 u34 34) u58 58),Z5547,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u121 Z2962 121),Z7016,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5100 u84 84) u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2407,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2407,Z2407⟩,⟨(R Z3261 u125 125),Z7156,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4723 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1605 u91 91),(R Z5236 u102 102),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u98 Z2592 98),Z5849,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3472,Z7332,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7614,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z4869 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1950 u34 34),(R Z5471 u91 91),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u62 Z2781 62),Z6898,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3996 u76 76),Z7845,(R u71 Z324 71)⟩,⟨Z1114,(R Z5000 u100 100),Z1114,Z1114⟩,⟨Z2212,(R (R Z5589 u100 100) u107 107),Z2212,Z2212⟩,⟨(R u121 Z3045 121),Z7049,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z503,(R Z4342 u91 91),Z503,Z503⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2459,(R Z5715 u102 102),Z2459,Z2459⟩,⟨Z3328,Z7201,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4754 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R Z5267 u102 102),Z1652,Z1652⟩,⟨Z2634,Z5939,Z2634,Z2634⟩,⟨Z3525,Z7416,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4898 u56 56) u76 76) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R Z5498 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2862,Z6927,Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4042 u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2255,Z2255⟩,⟨Z3117,Z7082,Z3117,Z3117⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4478 u100 100) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z5158 u84 84) u107 107),Z1487,Z1487⟩,⟨Z2498,(R Z5756 u107 107),Z2498,Z2498⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨Z777,(R Z4780 u76 76),Z777,Z777⟩,⟨(R u65 Z1704 65),Z5297,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6219,Z2659,Z2659⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R Z7739 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4920 u84 84),Z1023,Z1023⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5522 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2941 57),Z6969,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1187,(R Z5068 u84 84),Z1187,Z1187⟩,⟨(R u109 Z2332 109),(R (R Z5653 u100 100) u102 102),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z644 109),Z4567,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1574,(R Z5208 u91 91),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z5796 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3433,Z7275,Z3433,Z3433⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1788 u3 3),(R Z5426 u91 91),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2682,Z6435,Z2682,Z2682⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7584,(R u65 Z20 65)⟩,⟨(R u26 Z873 26),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1893 u45 45),(R (R Z5454 u91 91) u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2757,Z6885,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),(R Z3915 u91 91),Z7787,(R u7 Z305 7)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z5553 u107 107),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7024,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4199,Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5105 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2418,(R Z5696 u100 100),Z2418,Z2418⟩,⟨(R u126 Z3294 126),Z7166,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4736 u76 76) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5246,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2599,(R (R Z5857 u56 56) u120 120),Z2599,Z2599⟩,⟨Z3498,Z7340,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,Z7627,(R u4 (R u1 Z37 1) 4)⟩,⟨Z921,(R (R Z4875 u76 76) u107 107),Z921,Z921⟩,⟨(R u7 Z1986 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),Z6905,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4007 u76 76) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R Z5007 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2243,Z2243⟩,⟨Z3071,(R Z7058 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5141 u84 84) u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2472,(R Z5732 u102 102),Z2472,Z2472⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u94 94),Z5273,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2643,Z6047,Z2643,Z2643⟩,⟨Z3533,Z7421,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3825,Z7714,(R u4 Z157 4)⟩,⟨(R Z969 u91 91),(R Z4904 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),(R Z5504 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2866,(R Z6936 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z344 7),(R Z4052 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,Z5633,Z2259,Z2259⟩,⟨Z3121,Z7088,Z3121,Z3121⟩⟩,⟨⟨Z599,(R Z4499 u100 100),Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5172 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2502 u110 110),(R Z5760 u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3388,Z7243,Z3388,Z3388⟩⟩,⟨⟨Z783,(R (R Z4800 u76 76) u91 91),Z783,Z783⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),Z5302,(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨Z2663,(R Z6311 u28 28),Z2663,Z2663⟩,⟨Z3589,Z7479,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R Z7751 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z4952 u91 91),Z1047,Z1047⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5529 u56 56) u100 100) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2945 57),Z6978,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u56 56),(R Z5072 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5663 u100 100) u107 107),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R Z3234 u64 64),Z7124,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4610 u56 56) u107 107) u120 120),Z654,Z654⟩,⟨Z1581,(R Z5215 u91 91),Z1581,Z1581⟩,⟨(R u121 Z2550 121),(R Z5800 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3445,Z7285,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4829 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5431 u91 91) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2691 u56 56),(R Z6551 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3619,(R Z7522 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7532,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4837 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1823,Z1823⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6563 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z269,Z3877,(R Z7759 u28 28),Z269⟩,⟨Z1056,(R Z4960 u91 91),Z1056,Z1056⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5535 u102 102),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2951 121),Z6988,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4154 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5092 u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),(R (R Z5673 u100 100) u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3247,(R Z7133 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4663 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1594,Z5222,Z1594,Z1594⟩,⟨(R (R Z2581 u34 34) u58 58),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3452,Z7294,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7592 u28 28),(R u65 Z26 65)⟩,⟨Z887,(R Z4861 u76 76),Z887,Z887⟩,⟨(R u109 Z1914 109),(R (R Z5460 u91 91) u102 102),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2767 u125 125),Z6890,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3975 u76 76),Z7827,(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R (R Z4991 u100 100) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2185 u110 110),Z5576,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3021 57),Z7039,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4315 u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2430 109),(R Z5703 u100 100),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3318,(R Z7192 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4742 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R Z5256 u100 100),Z1639,Z1639⟩,⟨Z2619,Z5865,Z2619,Z2619⟩,⟨Z3506,Z7383,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z7648 u28 28),(R u65 Z66 65)⟩,⟨Z935,(R Z4887 u76 76),Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5490 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6918,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R Z4022 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨Z2248,(R Z5603 u102 102),Z2248,Z2248⟩,⟨Z3103,Z7069,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4384,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1461,(R (R Z5147 u84 84) u102 102),Z1461,Z1461⟩,⟨Z2485,(R Z5742 u102 102),Z2485,Z2485⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4767 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5281 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2649,Z6115,Z2649,Z2649⟩,⟨Z3551,(R Z7446 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3839,Z7725,(R u4 (R Z163 u3 3) 4)⟩,⟨Z977,(R (R Z4910 u84 84) u102 102),Z977,Z977⟩,⟨Z2032,(R Z5509 u100 100),Z2032,Z2032⟩,⟨(R Z2874 u120 120),(R Z6949 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4076 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5060 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,Z5642,Z2280,Z2280⟩,⟨(R u62 Z3181 62),(R Z7097 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z628,(R Z4515 u102 102),Z628,Z628⟩,⟨Z1557,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3417,(R Z7253 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z799,(R (R Z4808 u76 76) u91 91),Z799,Z799⟩,⟨Z1765,(R (R Z5310 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2669,Z6375,Z2669,Z2669⟩,⟨Z3596,(R Z7491 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,Z7557,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4842 u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2735,Z6639,Z2735,Z2735⟩⟩,⟨⟨Z294,Z3881,(R Z7764 u28 28),Z294⟩,⟨Z1070,Z4973,Z1070,Z1070⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5541 u102 102),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2956 121),(R Z6997 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4172 u84 84),Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5097 u84 84) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z5687 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3258 u125 125),Z7153,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z680,(R (R Z4698 u56 56) u120 120),Z680,Z680⟩,⟨(R Z1602 u91 91),(R (R Z5232 u56 56) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2586 u34 34) u58 58),(R (R Z5844 u56 56) u120 120),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1946 u34 34),(R Z5467 u91 91),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2772,Z6895,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3990 u76 76) u91 91),Z7838,(R u71 Z320 71)⟩,⟨Z1108,(R Z4996 u100 100),Z1108,Z1108⟩,⟨Z2204,Z5583,Z2204,Z2204⟩,⟨(R u57 Z3031 57),Z7044,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,(R Z4331 u91 91),Z496,Z496⟩,⟨(R Z1362 u28 28),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u109 Z2443 109),(R Z5711 u102 102),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3323,Z7198,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5264 u102 102),Z1649,Z1649⟩,⟨Z2629,(R (R Z5870 u56 56) u120 120),Z2629,Z2629⟩,⟨Z3521,Z7407,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3799,(R Z7688 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z942 u3 3),(R Z4894 u76 76),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2010 71),(R Z5495 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2848 u56 56),Z6923,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4036 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,(R (R Z5614 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3114,Z7077,Z3114,Z3114⟩⟩,⟨⟨(R u4 Z551 4),Z4442,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u30 30),(R Z5153 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2489,(R (R (R Z5751 u56 56) u102 102) u120 120),Z2489,Z2489⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4775 u76 76) u107 107),Z771,Z771⟩,⟨(R u65 Z1698 65),Z5292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6183,Z2656,Z2656⟩,⟨Z3568,(R Z7451 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R Z7736 u28 28),Z194⟩,⟨(R u4 Z986 4),(R Z4915 u84 84),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2053 u56 56),Z5516,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2938 57),(R Z6961 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4088 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5648,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3201 126),Z7103,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1563,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1563,Z1563⟩,⟨(R u57 Z2524 57),(R (R Z5783 u56 56) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4814 u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1773,(R Z5421 u91 91),Z1773,Z1773⟩,⟨Z2676,(R Z6410 u28 28),Z2676,Z2676⟩,⟨Z3611,Z7499,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4847 u76 76) u100 100),Z859,Z859⟩,⟨(R Z1839 u34 34),(R (R Z5450 u91 91) u100 100),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2749,Z6683,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u102 102),Z3886,Z7777,(R Z298 u102 102)⟩,⟨Z1075,(R Z4980 u102 102),Z1075,Z1075⟩,⟨(R Z2159 u58 58),(R (R Z5548 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2963 121),Z7017,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R (R Z4180 u56 56) u84 84) u120 120),Z453,Z453⟩,⟨(R u57 Z1248 57),(R (R Z5101 u84 84) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2408,(R Z5691 u100 100),Z2408,Z2408⟩,⟨(R Z3263 u125 125),Z7163,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4727 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨Z2593,(R (R Z5850 u56 56) u120 120),Z2593,Z2593⟩,⟨Z3475,Z7334,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z7616,(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4870 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z5472 u91 91),Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z6899,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1115,(R Z5002 u102 102),Z1115,Z1115⟩,⟨Z2213,(R Z5591 u100 100),Z2213,Z2213⟩,⟨(R u121 Z3046 121),Z7051,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z506,(R Z4343 u91 91),Z506,Z506⟩,⟨(R Z1366 u28 28),(R (R Z5136 u84 84) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2461,(R Z5716 u102 102),Z2461,Z2461⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1653 u94 94),(R Z5268 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2637,Z5947,Z2637,Z2637⟩,⟨Z3528,Z7418,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R Z7695 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4900 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z6931,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4046 u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1146 7),Z5043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z5623 u107 107),Z2256,Z2256⟩,⟨Z3118,Z7083,Z3118,Z3118⟩⟩,⟨⟨(R u4 Z561 4),(R Z4486 u100 100),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1490,(R (R Z5159 u84 84) u107 107),Z1490,Z1490⟩,⟨Z2499,(R Z5757 u107 107),Z2499,Z2499⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z779,(R (R (R Z4781 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨(R u98 Z1746 98),Z5299,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2660,Z6227,Z2660,Z2660⟩,⟨Z3574,Z7470,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7740 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z4925 u100 100),Z1032,Z1032⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5523 u100 100) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2942 57),(R Z6972 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4130 u84 84) u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1193,(R Z5069 u84 84),Z1193,Z1193⟩,⟨(R u109 Z2334 109),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3231,Z7119,Z3231,Z3231⟩⟩,⟨⟨Z646,(R (R Z4579 u56 56) u120 120),Z646,Z646⟩,⟨Z1577,(R Z5209 u91 91),Z1577,Z1577⟩,⟨(R u121 Z2544 121),(R Z5797 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3439,Z7276,Z3439,Z3439⟩⟩,⟨⟨(R Z810 u76 76),(R Z4825 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1790 u3 3),(R Z5427 u91 91),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2686,Z6443,Z2686,Z2686⟩,⟨Z3616,Z7515,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7586,(R u65 Z21 65)⟩,⟨(R u26 Z875 26),(R (R Z4853 u76 76) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1894,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1894,Z1894⟩,⟨Z2758,Z6886,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R Z3927 u100 100),Z7789,(R u7 Z306 7)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R u98 Z2164 98),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7027,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4211 u102 102),Z473,Z473⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5109 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2423 u45 45),(R Z5697 u100 100),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u126 Z3302 126),Z7168,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R Z4738 u76 76),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5248 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u98 Z2602 98),Z5858,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R Z7633 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R Z4883 u76 76),Z922,Z922⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z6906,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4010 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5009 u56 56) u102 102) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2244,(R Z5596 u100 100),Z2244,Z2244⟩,⟨(R (R Z3092 u58 58) u64 64),Z7059,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4374 u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5142 u84 84) u102 102),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2475 u64 64),(R Z5734 u102 102),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3351,Z7208,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4761 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1658 u94 94),(R (R Z5274 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2644,Z6074,Z2644,Z2644⟩,⟨Z3545,Z7427,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3830,Z7715,(R u4 Z159 4)⟩,⟨Z971,(R (R Z4906 u84 84) u91 91),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5505 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,Z6937,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z362 71),(R Z4063 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2260,Z5634,Z2260,Z2260⟩,⟨Z3123,Z7090,Z3123,Z3123⟩⟩,⟨⟨Z620,(R (R (R Z4502 u56 56) u100 100) u120 120),Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5174 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2503 u110 110),Z5768,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3390,Z7244,Z3390,Z3390⟩⟩,⟨⟨Z787,(R (R Z4803 u76 76) u91 91),Z787,Z787⟩,⟨(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R Z5304 u56 56) u120 120),(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R (R u98 Z1761 98) u100 100) u102 102)⟩,⟨Z2664,Z6322,Z2664,Z2664⟩,⟨Z3591,Z7481,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R Z7752 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z4953 u91 91),Z1049,Z1049⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5530 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2946 57),Z6979,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4142 u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u56 56),(R (R Z5088 u84 84) u91 91),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5665 u100 100),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3242,Z7126,Z3242,Z3242⟩⟩,⟨⟨Z657,(R (R (R Z4611 u56 56) u107 107) u120 120),Z657,Z657⟩,⟨Z1582,(R Z5216 u91 91),Z1582,Z1582⟩,⟨(R u121 Z2551 121),(R Z5803 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3446,Z7287,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4832 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),(R (R Z5432 u91 91) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2694,(R Z6554 u28 28),Z2694,Z2694⟩,⟨Z3620,(R Z7524 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7547,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z5441 u91 91),Z1824,Z1824⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6587,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z270,Z3878,(R Z7760 u28 28),Z270⟩,⟨Z1058,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1058,Z1058⟩,⟨(R u121 Z2117 121),(R Z5537 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),(R Z6992 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4155 u84 84) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R (R Z5676 u100 100) u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3255,(R Z7134 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z677 u30 30),Z4666,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1595,(R Z5223 u100 100),Z1595,Z1595⟩,⟨(R Z2582 u58 58),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R Z7593 u28 28),(R u65 Z27 65)⟩,⟨Z897,(R Z4862 u76 76),Z897,Z897⟩,⟨(R Z1920 u102 102),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2769 u125 125),(R Z6891 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z3976 u76 76),Z7828,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1103,(R Z4992 u100 100),Z1103,Z1103⟩,⟨Z2194,Z5577,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z7040,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4316 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1355,(R Z5126 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2431 109),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5258 u102 102),Z1640,Z1640⟩,⟨Z2620,(R (R Z5866 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3512,Z7393,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7650 u28 28),(R u65 Z67 65)⟩,⟨(R Z938 u3 3),(R Z4890 u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1996 7),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,Z6919,Z2838,Z2838⟩⟩,⟨⟨Z334,(R Z4023 u76 76),Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2249,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2249,Z2249⟩,⟨Z3105,(R Z7072 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z547,Z4399,Z547,Z547⟩,⟨(R Z1469 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2486,Z2486⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z754,(R Z4771 u76 76),Z754,Z754⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2651,(R Z6131 u28 28),Z2651,Z2651⟩,⟨Z3563,(R Z7448 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3840,Z7727,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z980 4),(R Z4911 u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2041,(R Z5510 u102 102),Z2041,Z2041⟩,⟨(R Z2875 u120 120),Z6953,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4079 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5644 u56 56) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u62 Z3182 62),Z7098,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4527 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1558,(R Z5181 u84 84),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z5775,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z800,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z800,Z800⟩,⟨Z1767,(R (R Z5311 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2670,Z6379,Z2670,Z2670⟩,⟨Z3606,Z7494,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z7559,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4843 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1836 4),(R (R Z5447 u91 91) u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2741,Z6659,Z2741,Z2741⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z7765 u28 28),(R Z295 u102 102)⟩,⟨Z1072,(R (R Z4976 u56 56) u120 120),Z1072,Z1072⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z6999 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4176 u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1235,(R (R Z5098 u84 84) u91 91),Z1235,Z1235⟩,⟨Z2401,(R Z5688 u100 100),Z2401,Z2401⟩,⟨(R Z3259 u125 125),Z7154,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z683,(R (R Z4699 u56 56) u120 120),Z683,Z683⟩,⟨Z1603,Z5234,Z1603,Z1603⟩,⟨(R u98 Z2589 98),Z5845,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3470,Z7302,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7598,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,(R Z5468 u91 91),Z1948,Z1948⟩,⟨(R u62 Z2777 62),Z6896,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3991 u76 76) u91 91),Z7843,(R u71 Z321 71)⟩,⟨Z1109,(R Z4998 u100 100),Z1109,Z1109⟩,⟨Z2207,(R (R Z5584 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z7046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R Z4332 u91 91),Z499,Z499⟩,⟨(R Z1363 u28 28),(R (R Z5131 u84 84) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2452 u107 107),(R Z5712 u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3325,Z7199,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R Z4750 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1650,Z1650⟩,⟨Z2632,Z5871,Z2632,Z2632⟩,⟨Z3522,Z7409,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3801,(R Z7690 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z943 u3 3),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2012 71),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),Z6925,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z5616,Z2253,Z2253⟩,⟨Z3115,Z7078,Z3115,Z3115⟩⟩,⟨⟨Z553,Z4443,Z553,Z553⟩,⟨Z1484,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1484,Z1484⟩,⟨Z2490,(R Z5754 u107 107),Z2490,Z2490⟩,⟨Z3376,Z7224,Z3376,Z3376⟩⟩,⟨⟨Z774,(R Z4777 u76 76),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z6195 u28 28),Z2657,Z2657⟩,⟨Z3569,(R Z7452 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R Z7737 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u4 Z989 4),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2054 u56 56),(R (R Z5518 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2939 57),Z6964,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4095,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5066 u84 84),Z1182,Z1182⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5650 u56 56) u120 120),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3204 126),Z7105,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4551 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1564,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3428,Z7273,Z3428,Z3428⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4817 u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1779,(R Z5424 u91 91),Z1779,Z1779⟩,⟨Z2680,(R Z6411 u28 28),Z2680,Z2680⟩,⟨Z3613,(R Z7502 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3677,Z7581,(R (R u1 Z18 1) u3 3)⟩,⟨Z864,(R (R Z4848 u76 76) u100 100),Z864,Z864⟩,⟨Z1871,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1871,Z1871⟩,⟨Z2751,Z6695,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z302 7),(R Z3895 u76 76),Z7778,(R u7 Z302 7)⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨(R (R Z2160 u34 34) u58 58),Z5550,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7018,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4182 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u57 Z1251 57),(R Z5102 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2409,(R Z5694 u100 100),Z2409,Z2409⟩,⟨(R u126 Z3291 126),Z7164,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4733 u76 76) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1614,Z5243,Z1614,Z1614⟩,⟨(R u98 Z2596 98),(R (R Z5851 u56 56) u120 120),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3489,Z7337,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7623,Z35⟩,⟨Z917,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z5474 u91 91) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z6900,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4002 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,(R Z5005 u102 102),Z1118,Z1118⟩,⟨Z2214,(R Z5592 u100 100),Z2214,Z2214⟩,⟨(R u121 Z3055 121),Z7054,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4347 u91 91),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5137 u84 84) u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2463,(R (R Z5718 u102 102) u107 107),Z2463,Z2463⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u94 94),Z5270,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2640,Z6030,Z2640,Z2640⟩,⟨Z3530,Z7419,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,Z7698,(R u4 Z155 4)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R Z5502 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,Z6932,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z342 7),(R Z4047 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z5624 u107 107),Z2257,Z2257⟩,⟨Z3119,Z7084,Z3119,Z3119⟩⟩,⟨⟨(R u4 Z564 4),(R Z4490 u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2500,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2500,Z2500⟩,⟨Z3385,(R Z7238 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z780,(R Z4783 u76 76),Z780,Z780⟩,⟨(R u98 Z1758 98),(R (R Z5300 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2661,Z6279,Z2661,Z2661⟩,⟨Z3575,Z7471,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z4931,Z1044,Z1044⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5525 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2943 57),Z6975,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4131 u84 84) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1203,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2336 109),(R (R Z5656 u100 100) u102 102),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3232 u64 64),Z7121,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z652,(R Z4594 u107 107),Z652,Z652⟩,⟨Z1578,(R (R Z5210 u91 91) u100 100),Z1578,Z1578⟩,⟨(R u121 Z2547 121),(R Z5798 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3441,Z7283,Z3441,Z3441⟩⟩,⟨⟨Z811,(R (R Z4826 u76 76) u100 100),Z811,Z811⟩,⟨(R Z1791 u3 3),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2689 u56 56),(R Z6542 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3617,Z7518,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4855 u76 76) u102 102),Z877,Z877⟩,⟨(R Z1897 u45 45),(R (R Z5457 u91 91) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2761,Z6887,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),(R Z3939 u107 107),Z7823,(R u7 Z309 7)⟩,⟨Z1088,Z4987,Z1088,Z1088⟩,⟨Z2166,(R (R Z5569 u56 56) u120 120),Z2166,Z2166⟩,⟨Z3018,Z7032,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4215,Z484,Z484⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5111 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u45 45),(R Z5698 u100 100),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u126 Z3303 126),Z7170,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4739 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5249 u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z5859,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7636,(R u1 Z40 1)⟩,⟨Z926,(R Z4884 u76 76),Z926,Z926⟩,⟨(R u7 Z1990 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6910,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4012 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R Z5011 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2245,(R Z5597 u100 100),Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7061,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4376 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5144 u84 84) u102 102),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2477 u64 64),(R (R (R Z5735 u56 56) u102 102) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4764 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5276,Z1659,Z1659⟩,⟨Z2645,Z6075,Z2645,Z2645⟩,⟨Z3546,Z7428,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3833,Z7716,(R u4 Z160 4)⟩,⟨(R u4 Z973 4),(R Z4907 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2024,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2024,Z2024⟩,⟨Z2869,Z6939,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),(R Z4064 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5055 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,(R (R Z5635 u56 56) u120 120),Z2261,Z2261⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7091,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1499 u125 125),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2504 u110 110),Z5769,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z788,(R (R (R Z4804 u76 76) u91 91) u107 107),Z788,Z788⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5307 u56 56) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2665,Z6335,Z2665,Z2665⟩,⟨Z3593,Z7484,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z247,Z3874,(R Z7753 u28 28),Z247⟩,⟨Z1051,(R (R Z4955 u91 91) u102 102),Z1051,Z1051⟩,⟨Z2083,(R Z5531 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4144 u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5089 u84 84) u91 91),Z1210,Z1210⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5667 u100 100),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3243,(R Z7128 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z659,(R Z4614 u107 107),Z659,Z659⟩,⟨Z1583,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1583,Z1583⟩,⟨Z2556,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2556,Z2556⟩,⟨Z3447,Z7288,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),(R Z4833 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5433 u91 91),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6555 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3627,(R Z7526 u28 28),Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7548,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4839 u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1825 4),(R Z5442 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6595,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z287,Z3879,(R Z7761 u28 28),Z287⟩,⟨Z1062,(R Z4965 u91 91),Z1062,Z1062⟩,⟨(R u121 Z2119 121),(R Z5538 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),(R Z6994 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R (R Z5095 u84 84) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2365 62),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3256,Z7138,Z3256,Z3256⟩⟩,⟨⟨(R Z678 u30 30),Z4671,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1600 u91 91),(R Z5224 u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2584 u34 34) u58 58),Z5838,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3456,(R Z7297 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7594 u28 28),(R u65 Z28 65)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨Z1928,(R (R Z5463 u91 91) u102 102),Z1928,Z1928⟩,⟨(R Z2770 u125 125),Z6892,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3978 u76 76) u84 84),Z7830,(R u71 Z318 71)⟩,⟨Z1105,(R (R Z4993 u100 100) u107 107),Z1105,Z1105⟩,⟨Z2196,Z5580,Z2196,Z2196⟩,⟨(R u57 Z3029 57),Z7041,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4322 u91 91) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1358,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1358,Z1358⟩,⟨Z2435,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2435,Z2435⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R Z4746 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,(R Z5261 u102 102),Z1641,Z1641⟩,⟨Z2623,(R (R Z5867 u56 56) u120 120),Z2623,Z2623⟩,⟨Z3517,Z7398,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3789,Z7668,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z940 u3 3),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1997 7),(R Z5492 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z6920,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4024 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1135 7),Z5020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,(R Z5607 u102 102),Z2250,Z2250⟩,⟨Z3106,Z7073,Z3106,Z3106⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4411 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1470 u30 30),(R Z5150 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2487,(R Z5748 u102 102),Z2487,Z2487⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4772 u76 76) u100 100),Z758,Z758⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5283 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2652,Z6151,Z2652,Z2652⟩,⟨Z3564,(R Z7449 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3854,Z7729,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u4 Z982 4),(R (R Z4912 u84 84) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2045,Z5511,Z2045,Z2045⟩,⟨(R Z2876 u120 120),Z6955,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z386 u68 68),Z4083,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),(R (R Z5062 u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5646,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3191 62),Z7100,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z631,(R Z4531 u102 102),Z631,Z631⟩,⟨Z1559,(R Z5182 u84 84),Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R (R Z5776 u56 56) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3424,(R Z7255 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z804,(R (R Z4812 u76 76) u91 91),Z804,Z804⟩,⟨Z1768,(R (R Z5419 u91 91) u100 100),Z1768,Z1768⟩,⟨Z2674,Z6383,Z2674,Z2674⟩,⟨Z3609,Z7496,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,Z7562,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4845 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R (R Z5448 u91 91) u100 100),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2744,Z6674,Z2744,Z2744⟩⟩,⟨⟨(R Z296 u102 102),Z3883,(R Z7766 u28 28),(R Z296 u102 102)⟩,⟨Z1073,Z4978,Z1073,Z1073⟩,⟨Z2149,Z5545,Z2149,Z2149⟩,⟨(R u121 Z2961 121),Z7002,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z451,(R (R (R Z4178 u56 56) u84 84) u120 120),Z451,Z451⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2406,(R Z5689 u100 100),Z2406,Z2406⟩,⟨(R Z3260 u125 125),Z7155,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z689,(R (R Z4711 u56 56) u120 120),Z689,Z689⟩,⟨(R Z1604 u91 91),(R Z5235 u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2590,(R (R Z5847 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3471,(R Z7322 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7613,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4867 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1949 u34 34),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u62 Z2780 62),Z6897,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3992 u76 76) u91 91),Z7844,(R u71 Z322 71)⟩,⟨Z1112,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1112,Z1112⟩,⟨Z2209,(R (R Z5585 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u57 Z3034 57),Z7048,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z500,(R (R Z4336 u91 91) u107 107),Z500,Z500⟩,⟨(R Z1364 u28 28),(R (R Z5134 u84 84) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2454,Z2454⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4751 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z5266 u102 102),Z1651,Z1651⟩,⟨Z2633,(R (R Z5872 u56 56) u120 120),Z2633,Z2633⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7692 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,(R Z4897 u76 76),Z956,Z956⟩,⟨(R u71 Z2013 71),(R Z5497 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z6926,Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1143 7),Z5038,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z5618 u107 107),Z2254,Z2254⟩,⟨Z3116,Z7080,Z3116,Z3116⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4459 u56 56) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R Z5156 u84 84),Z1485,Z1485⟩,⟨Z2497,(R Z5755 u107 107),Z2497,Z2497⟩,⟨Z3380,Z7225,Z3380,Z3380⟩⟩,⟨⟨Z776,(R Z4778 u76 76),Z776,Z776⟩,⟨(R u65 Z1701 65),(R (R Z5295 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6206,Z2658,Z2658⟩,⟨Z3570,Z7454,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R Z7738 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),(R Z4919 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2055 u56 56),Z5520,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),Z6966,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4111 u56 56) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1184,(R Z5067 u84 84),Z1184,Z1184⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5651 u56 56) u120 120),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7107,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4556 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1566,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1566,Z1566⟩,⟨(R u121 Z2538 121),(R (R Z5787 u56 56) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3430,Z7274,Z3430,Z3430⟩⟩,⟨⟨Z808,(R Z4822 u76 76),Z808,Z808⟩,⟨(R Z1787 u3 3),(R Z5425 u91 91),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2681,Z6422,Z2681,Z2681⟩,⟨Z3614,Z7508,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7583,(R u65 Z19 65)⟩,⟨(R u26 Z866 26),(R (R Z4849 u76 76) u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1883,(R (R Z5453 u91 91) u100 100),Z1883,Z1883⟩,⟨Z2755,Z6884,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),(R Z3903 u84 84),Z7780,(R u7 Z304 7)⟩,⟨Z1077,(R Z4982 u107 107),Z1077,Z1077⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z5552 u107 107),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7020,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4195 u91 91),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 Z1279 121),(R (R Z5104 u84 84) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2411,Z2411⟩,⟨(R u126 Z3293 126),Z7165,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4734 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5244 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2598 98),(R (R Z5854 u56 56) u120 120),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3495,Z7338,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,Z7625,(R u4 (R u1 Z36 1) 4)⟩,⟨Z919,(R (R Z4874 u76 76) u107 107),Z919,Z919⟩,⟨(R u7 Z1984 7),(R (R Z5475 u91 91) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z6903,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4006 u76 76) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,(R Z5006 u102 102),Z1121,Z1121⟩,⟨Z2242,(R Z5594 u100 100),Z2242,Z2242⟩,⟨(R (R Z3069 u91 91) u107 107),Z7055,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5138 u84 84) u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2469,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2469,Z2469⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4758 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u94 94),Z5271,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2642,Z6031,Z2642,Z2642⟩,⟨Z3531,Z7420,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3824,Z7713,(R u4 Z156 4)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2865,Z6933,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z343 7),(R Z4048 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z5632,Z2258,Z2258⟩,⟨Z3120,(R Z7085 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z569 u28 28),(R Z4494 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5163 u84 84) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2501 u110 110),(R Z5759 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3386,Z7241,Z3386,Z3386⟩⟩,⟨⟨Z782,(R (R Z4799 u76 76) u91 91),Z782,Z782⟩,⟨(R (R (R u98 Z1759 98) u100 100) u102 102),Z5301,(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R (R u98 Z1759 98) u100 100) u102 102)⟩,⟨Z2662,Z6295,Z2662,Z2662⟩,⟨Z3579,Z7472,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7750 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z4934 u56 56) u120 120),Z1046,Z1046⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5526 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z2944 57),Z6976,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4136 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),(R Z5071 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2339 109),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3233 u64 64),Z7123,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z653,(R Z4596 u107 107),Z653,Z653⟩,⟨Z1579,(R (R Z5211 u91 91) u102 102),Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3443,Z7284,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z4828 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5429 u91 91),Z1803,Z1803⟩,⟨Z2690,(R Z6543 u28 28),Z2690,Z2690⟩,⟨Z3618,Z7520,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z879 26),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u109 Z1908 109),(R (R Z5458 u91 91) u102 102),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2764,Z6888,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z3947,Z7824,(R u7 Z314 7)⟩,⟨Z1095,(R (R Z4988 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u98 Z2171 98),Z5573,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3019 57),Z7037,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4227,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u45 45),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u126 Z3306 126),Z7181,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4740 u76 76) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R Z5251 u100 100),Z1637,Z1637⟩,⟨Z2608,(R (R Z5860 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3503,Z7365,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7639,(R u1 Z41 1)⟩,⟨Z928,(R Z4885 u76 76),Z928,Z928⟩,⟨(R u7 Z1992 7),(R Z5488 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u102 102) u120 120),Z6911,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4014 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2246,(R Z5598 u102 102),Z2246,Z2246⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7063,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4379 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2479 u64 64),(R Z5739 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3353,Z7211,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5278 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6083,Z2646,Z2646⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3835,Z7718,(R u4 Z161 4)⟩,⟨Z974,(R Z4908 u84 84),Z974,Z974⟩,⟨Z2030,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2030,Z2030⟩,⟨(R Z2872 u120 120),Z6941,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2262,Z5636,Z2262,Z2262⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7093,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4506 u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,(R Z5176 u84 84),Z1553,Z1553⟩,⟨(R Z2506 u110 110),Z5770,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z794,(R (R Z4806 u76 76) u91 91),Z794,Z794⟩,⟨(R (R u98 Z1763 98) u102 102),Z5308,(R (R u98 Z1763 98) u102 102),(R (R u98 Z1763 98) u102 102)⟩,⟨Z2666,Z6351,Z2666,Z2666⟩,⟨Z3594,Z7486,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7754 u28 28),Z267⟩,⟨Z1053,(R Z4956 u91 91),Z1053,Z1053⟩,⟨(R u57 Z2086 57),(R Z5532 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6985,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4146 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1222,Z1222⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5668 u100 100),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3245,(R Z7130 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z663,(R Z4620 u107 107),Z663,Z663⟩,⟨Z1588,(R Z5220 u91 91),Z1588,Z1588⟩,⟨Z2560,(R Z5807 u107 107),Z2560,Z2560⟩,⟨Z3449,Z7290,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z827 1),(R Z4834 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5437 u91 91),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6559 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3642,(R Z7527 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36068 ok36068)
