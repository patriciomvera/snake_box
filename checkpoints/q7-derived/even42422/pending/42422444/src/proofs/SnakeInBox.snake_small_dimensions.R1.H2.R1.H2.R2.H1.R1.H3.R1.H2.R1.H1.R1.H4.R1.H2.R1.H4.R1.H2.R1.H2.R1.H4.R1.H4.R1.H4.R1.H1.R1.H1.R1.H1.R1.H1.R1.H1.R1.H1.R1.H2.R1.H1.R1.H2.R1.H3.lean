import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 828759099599880230) (lf 57349)) (node (lf 1026915284114751620) (lf 918828887084204072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077577) (lf 8412724206189379584058) (lf 15638077577) (lf 15638077577)) (node (lf 13503584176538181550126) (lf 6493929530858903093260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 11543085067) (lf 1044957171689521246) (lf 1269899)) (node (lf 97318390243469) (lf 1117015860944044072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791060496) (lf 123159530176596) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1007723) (lf 6272568606372032331796) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 14227767307) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 94566456573996) (lf 16644571321) (lf 16644571321)) (node (lf 14161633435) (lf 1071984262515638376) (lf 14161633435) (lf 14161633435)) (node (lf 3473693) (lf 693636808134836246) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875817996) (lf 1008892084880834588) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119024) (lf 12482723894) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132901) (lf 8781388844198808289288) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162443) (lf 936849887898239002) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 136348770959367) (lf 8560145025396877279270) (lf 1204359)) (node (lf 1035923583015338118) (lf 136347495333928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 126452897726516) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 954857684640104492) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 123153758814294) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 738671705165398036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670533) (lf 1035951068658057312) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 1116994970222805044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701855) (lf 666607513789169672) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 7674584207470803320854) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 7822257242551085383708) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1008922871206674486) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 7010555456314998652936) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 972874282441244704) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 882806693846089776) (lf 4630618117)) (node (lf 58827831894059) (lf 102263037575208) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 136352327729216) (lf 130306155323533) (lf 130306155323533)) (node (lf 958517) (lf 828753600296828940) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 123151745204235) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 837764095804915756) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1035951068054077536) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 6494001592850987663380) (lf 3178761) (lf 3178761))) (node (node (lf 1543675913) (lf 1138794) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956087) (lf 112158642372660) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 6493929528659879837704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 7231916392896497319958) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777233) (lf 8265060165114212745244) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377247941) (lf 1035953265466703926) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 7969885227341442498568) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 828753601907441700) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 116557292929064) (lf 1071961177267748926) (lf 319495)) (node (lf 59926672416781) (lf 116554004594728) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 125358016593996) (lf 7449862223) (lf 7449862223)) (node (lf 16645021926) (lf 936849886958714892) (lf 16645021926) (lf 16645021926))) (node (node (lf 2214731785) (lf 1116994971498381370) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1026915279752052780) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 136347898544234) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 936849887495585812) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 10469310492) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 15033172020) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 101164196823048) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7969903249436533407766) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 15637995717) (lf 9150449853951027707962) (lf 15637995717) (lf 15637995717)) (node (lf 7315742797) (lf 6493920523659648335884) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 972878685588357156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 8560081975002093977638) (lf 155659)) (node (lf 56627600613411) (lf 1035922479140667432) (lf 56627600613411) (lf 56627600613411)) (node (lf 1044949476048404616) (lf 125356808634426) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040706222) (lf 8191029985643268849676) (lf 16040706222) (lf 16040706222))) (node (node (lf 42333143932933) (lf 9060139060) (lf 8191246185913173721150) (lf 42333143932933)) (node (lf 130303739076749) (lf 1117018059967332392) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 9150611997831264501844) (lf 15101206733) (lf 15101206733)) (node (lf 893021) (lf 7305586274501646270484) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 125353386082390) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 116553870131252) (lf 16644571321) (lf 16644571321)) (node (lf 14094516378) (lf 630578716770140168) (lf 14094516378) (lf 14094516378)) (node (lf 3211553) (lf 747680004065984534) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 1116978477548339228) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 1008911876090232886) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 7010510420318724866056) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 972867685371379744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 8560226090190170095654) (lf 1335435)) (node (lf 26940786663433) (lf 116553870131240) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 12885606464) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007267) (lf 792710503452639244) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 1138740) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369477) (lf 15435874390) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303889002688) (lf 101165002129428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 116558232961156) (lf 15301640199) (lf 116558232961156) (lf 116558232961156)) (node (lf 855786745484361882) (lf 1008911876090232884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 828743704423596040) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 6494001593950499291158) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 8486340029205837201436) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 116556688949302) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 8781442887394336833544) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 108863999754272) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 1035913685531148316) (lf 972878686393663536) (lf 10000343173)) (node (lf 102816082665643) (lf 1008911876090232872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062962225558880396) (lf 8412670172889455689804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 9060565046) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 8412580083304722071596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070629994644) (lf 1117015861346893920) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 8560036929110215540756) (lf 3293449) (lf 3293449))) (node (node (lf 5972877321) (lf 16644137080) (lf 5972877321) (lf 5972877321)) (node (lf 69823216672815) (lf 1035944469373550644) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 7969669054559328321544) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408183) (lf 855785094336987158) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820304) (lf 954848888681562140) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 15435874358) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 7969903241739952013320) (lf 15638257893) (lf 15638257893)) (node (lf 3424615) (lf 7969741127546529169444) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 126453166161960) (lf 999907981276201030) (lf 1368199)) (node (lf 11068532859376786292748) (lf 14227767336) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040730831) (lf 13691076684) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 7453376395475658784780) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 1035933476472012864) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 8412724198492798189612) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 1071957876316946452) (lf 3277079) (lf 3277079))) (node (node (lf 12550643867) (lf 7822194192156302082076) (lf 12550643867) (lf 12550643867)) (node (lf 175926222913568) (lf 125352782102580) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139264581) (lf 972852292208558088) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522881) (lf 738675003700281370) (lf 3522881) (lf 3522881))) (node (node (lf 55528088969251) (lf 1026906484061798428) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027382921) (lf 9150503897146556252218) (lf 14027382921) (lf 14027382921)) (node (lf 7315497005) (lf 7305577262904345001996) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 7969849213937586257956) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 891813892429758502) (lf 548899)) (node (lf 88858040197222780681601030) (lf 94566456066088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 12483117114) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 6125012663782550487052) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 116557292929076) (lf 8781695118660283990078) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 8456585256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 14227947604) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 6051225691885624573972) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 7114244107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 442420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 6493884492663606050824) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 972859988789952534) (lf 3211559) (lf 3211559))) (node (node (lf 103364630364308) (lf 918820090991263772) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624729795) (lf 1116998268757737526) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 8191102041038283653128) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 972868784883023904) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 85765531074571) (lf 828759099868315690) (lf 1597603)) (node (lf 57727649128485) (lf 8456159272) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 123158187999296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 972854491231813644) (lf 2023603) (lf 2023603))) (node (node (lf 385031) (lf 102263909990454) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 918828887084285996) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 16643981398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227907) (lf 1071938082556870676) (lf 3227907) (lf 3227907))) (node (node (lf 5838725143) (lf 125353386295396) (lf 5838725143) (lf 5838725143)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 7969660047360073564168) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 7674593214670058078230) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 7822284264148849655836) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 704566) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 972878683709308936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440993) (lf 122058139484192) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 8191327243009885143088) (lf 11074117765)) (node (lf 837765199746654346) (lf 105561572507688) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 1026932871938097228) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 8191120057635816423436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 136348502523958) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 112161729380396) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 125352782151780) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301))) (node (node (lf 5972959241) (lf 774704900767809564) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405487) (lf 123151745466420) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589619408) (lf 693629111553441800) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 8456585270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030211084331) (lf 8560289124092278980616) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309929) (lf 8560054952304818077732) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740061023700435124228) (lf 327691) (lf 999910180299456586) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 126450683002920) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1117004866230616140) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 7969903243938975268876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14026940557) (lf 112155958018059) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1008900882987483180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 101165002874900) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 8560181044298291658772) (lf 3162395) (lf 3162395))) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744825) (lf 136347495776308) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930430971941) (lf 6272631650169745866760) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227973) (lf 855768595756744730) (lf 3227973) (lf 3227973))) (node (node (lf 55528894308389) (lf 10469851164) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335813) (lf 954865382698156090) (lf 14564335813) (lf 14564335813)) (node (lf 130307430383788) (lf 8191020978444014092300) (lf 130307430383788) (lf 130307430383788)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 999900283486847014) (lf 1204357)) (node (lf 95668720124038) (lf 116553870114856) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893214411) (lf 1116994970625966138) (lf 13893214411) (lf 13893214411)) (node (lf 1007715) (lf 7305604284502109274124) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 5771788299) (lf 8781695125257353756746) (lf 112711552868493)) (node (lf 3288719403) (lf 94561624293420) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 1026943867054456918) (lf 5839151171) (lf 5839151171)) (node (lf 140753864851644) (lf 828747003763834900) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 5704491029) (lf 136348502523990) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276715) (lf 102260353220660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7969624018563054534664) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 6272631657866327261206) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 1026906483658768412) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1026932871938015286) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 7010528434717234380808) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 101166881308704) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 972878685991010346) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 1026922976333217832) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 1026926276613275712) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 7969732107153134878732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187979) (lf 9060401206) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 11543167020) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 125359358771296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3449251) (lf 7305649324896429572116) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 15436177510) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 1008918473160097844) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 675614713043927048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326257) (lf 828755799991205910) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 8486367050803601473564) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 1035951066443415606) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 7305766411889671651336) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 999907975236206624) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 9060122664) (lf 909831590682116158) (lf 13221798021)) (node (lf 26941055131661) (lf 112157300195368) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7969786150348663422988) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 102263641784378) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 954857686116761644) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215052822) (lf 136354877866086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323008520) (lf 85767678656540) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105565935583390) (lf 136347495612468) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 7969687068957837836296) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7969849206241004863510) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 1035913683047989276) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 7822284280641524072506) (lf 15503843527) (lf 15503843527)) (node (lf 109412288167125515646877738) (lf 666609712812425228) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 8560081973902582349860) (lf 3457387) (lf 3457387)))) (node (node (node (lf 221195) (lf 954857688331354156) (lf 1044949475108126800) (lf 221195)) (node (lf 130303739125925) (lf 8456421416) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 14227783764) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445854497302812229816) (lf 5682272796012252938260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 936845489248239752) (lf 116557561380948) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578646) (lf 1026915281496997932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007636) (lf 1071946879120293924) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 8191327227616722354196) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 864776894657495068) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 954865381221548086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678058756990325784612) (lf 7674584199774221926408) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227975) (lf 7305676349792728727578) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 94561490010152) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564237449) (lf 1026922976333447226) (lf 14564237449) (lf 14564237449)) (node (lf 69826438324303) (lf 675616912067182604) (lf 69826438324303) (lf 69826438324303)) (node (lf 3449251) (lf 8560289139485441769508) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7010555472807673069606) (lf 90117)) (node (lf 125355869642884) (lf 954857684640038952) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638143113) (lf 123157785346106) (lf 15638143113) (lf 15638143113)) (node (lf 16040902862) (lf 828744804203675660) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 11543863340) (lf 1071978769453793374) (lf 1400971)) (node (lf 130304007577765) (lf 123153758814248) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 1008922873220038740) (lf 14027448525) (lf 14027448525)) (node (lf 1007675) (lf 6493929535256949604372) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 14228217940) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 136350985551916) (lf 16644571321) (lf 16644571321)) (node (lf 14899888330) (lf 5460866824533992112136) (lf 14899888330) (lf 14899888330)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1026906483658752028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620096901296) (lf 1116994970222805046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474179749) (lf 6272640657369000624136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 747687700647411744) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 85771235426332) (lf 8781505954281794551846) (lf 1335431)) (node (lf 26940786663461) (lf 8456142888) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 116561118134336) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 738667307118886924) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 425991) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 94563771777068) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 1035953265466703958) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 747678904554356756) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771907383428) (lf 15033171975) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221082) (lf 102263037575220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 6051198663690790535176) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 837755298369716252) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 1026937269984591926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108608413863) (lf 7305703361494888349704) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 1044931877552914464) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 85771235803164) (lf 891813893100847152) (lf 2483200005)) (node (lf 58827831861283) (lf 918839882200645672) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697860) (lf 12885934144) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 7453232280287582666764) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 125353386082358) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 102266124582956) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098997070630109380) (lf 15033253984) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 5972877333) (lf 136348770959466) (lf 5972877333) (lf 5972877333)) (node (lf 69823350956063) (lf 116554004594740) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345490649) (lf 828744803935240200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506485) (lf 7305703369191469744150) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 8412634117704157593628) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 15301640246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059760168) (lf 8191246156226359771144) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3539301) (lf 7010510435711887654948) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 9060401192) (lf 972885284000301124) (lf 581639)) (node (lf 59926403915789) (lf 1008922871206674472) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 9150611993433217990732) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1044936278015803404) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 102263642112058) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 94565114232876) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 16644030584) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 972878684514615316) (lf 3326223) (lf 3326223))) (node (node (lf 10671595675) (lf 1116978477548240924) (lf 10671595675) (lf 10671595675)) (node (lf 35738356162593) (lf 123153758814260) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 855758700152094728) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 8191327228716233981974) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 8412634134196832010298) (lf 13356277897) (lf 13356277897)) (node (lf 7315742765) (lf 828743704692031500) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 999900283352629284) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3441021) (lf 8781442903887011250214) (lf 286731)) (node (lf 56628003282983) (lf 94565113888808) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874094915720) (lf 1026922978078392378) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407076245678) (lf 8559964867118130970636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 9328574516) (lf 8560181067388035842110) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 125352782102568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432081) (lf 1026937271729553492) (lf 14027432081) (lf 14027432081)) (node (lf 1711434936395595868) (lf 7674521155976508391444) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013723795) (lf 125351037157387) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 5771804724) (lf 1531963) (lf 1531963)) (node (lf 122059885199514) (lf 6051162634893771505672) (lf 122059885199514) (lf 122059885199514)) (node (lf 3277089) (lf 792716001010778134) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 85770363109404) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 1026926274868150326) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 7305658325498614562824) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490125) (lf 1044925280483049504) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 85770967089180) (lf 8191327237512327004198) (lf 1597579)) (node (lf 57727649128487) (lf 125351036895272) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 8412724209487914467392) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 101164465258508) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 136348502523956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 1117019159478976598) (lf 51132995625029) (lf 51132995625029)) (node (lf 3162371) (lf 855765297221861396) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747780) (lf 15301927012) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559227) (lf 1026926274868150324) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 7010429355525432049672) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 123151745466422) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 855785093397463048) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 111063023042592) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 85769020735499) (lf 999900284157935664) (lf 11074084997)) (node (lf 102815948431523) (lf 1026926274868150312) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027648652) (lf 8486457149184428113996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523817079) (lf 7305676342096147333132) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 1105974) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587207) (lf 126459138850916) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326217) (lf 6494019607249497178132) (lf 3326217) (lf 3326217))) (node (node (lf 2214764553) (lf 1106046) (lf 2214764553) (lf 2214764553)) (node (lf 69823216672799) (lf 14227767348) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062288) (lf 8191029983444245594120) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424567) (lf 891813891356016662) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1117019159478976566) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 8560226073697495678984) (lf 16712016103) (lf 16712016103)) (node (lf 3457383) (lf 8191102056431446442020) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 9329000488) (lf 1044943977549987910) (lf 1630343)) (node (lf 11068532857727317475340) (lf 116556688949288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1117004865827848268) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988130267224) (lf 7969885229540465754124) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 1008900881645305900) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510288981) (lf 666609718919331852) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 7969849205141493235732) (lf 3408153) (lf 3408153))) (node (node (lf 102815008776339) (lf 8412490002516081475612) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691421881) (lf 15435874356) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139264549) (lf 999873890375434248) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 747682203089240090) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 125354795368476) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143175) (lf 8265096210403906191418) (lf 15638143175) (lf 15638143175)) (node (lf 15906676941) (lf 7453151215494289850380) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 8781532974780047196196) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 3624304680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 102263037968442) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 116553870114827) (lf 8781695121958818873412) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 16643981352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 6125012668180596998164) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 9329000534) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 136347495350324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 7010393326728413020168) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 999881586956828694) (lf 3227943) (lf 3227943))) (node (node (lf 103364630364300) (lf 954848888547098652) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161600707) (lf 954875276826345526) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 8560036922513145774088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 1044926379994693664) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 85771235541020) (lf 7969786166841337839658) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 864793387331960872) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 9150593972437638709312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 6125057699778824273932) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 116557292929078) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1008900880973873196) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 1032278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3318163) (lf 6125057704176870785044) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 126453166194790) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 105561572507700) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 8191020976244990836744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 7969741119849947774998) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 864776896133988380) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 136347495612470) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 999900281473581064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 127555697704992) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 8781695110963702595632) (lf 13221601413)) (node (lf 837765199679471754) (lf 954875276826345512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 13690912844) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 8560054939110678544396) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 136348770959414) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 136354743648356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7010555462912068419604) (lf 3260685) (lf 3260685))) (node (node (lf 1261056276323024916) (lf 85765396955164) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691405471) (lf 125351037157428) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 6493947543058389352456) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1044936278686892054) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 16643981366) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 8781695088973470040072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 828759099465662500) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79174032212100) (lf 1138728) (lf 1071967774337515594) (lf 79174032212100)) (node (lf 130304007577771) (lf 7114244136) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1026937269984608340) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 8560199054298754662412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456905) (lf 13690830859) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1026915280154820652) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 134702523662358) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 7674755343157132083220) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 774704906270769180) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 8456585268) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 6493992579054663139336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 972862187813208090) (lf 3342661) (lf 3342661))) (node (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077637) (lf 116560715481146) (lf 15638077637) (lf 15638077637)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 8781587017975575740452) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1044936279760633894) (lf 1335429)) (node (lf 1035923583015338118) (lf 5771788328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 7822338327135587500096) (lf 13758980291) (lf 13758980291)) (node (lf 1007699) (lf 7453178237092054122508) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049477) (lf 9328836660) (lf 8781695128555888640080) (lf 95118293049477)) (node (lf 3288719399) (lf 837764092583641132) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 1035951066443415638) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 7010456383720266088468) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704687637) (lf 9060728918) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276699) (lf 1008908577555300404) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 8559919828922833928200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 6493992586751244533782) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 10469425180) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 112157300195382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7305676339897124077576) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 882802288551657504) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 7969903260431649685546) (lf 4630585349)) (node (lf 1400875) (lf 102261695397928) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 126456722931776) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 8560027917512914272268) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 5771804683) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1116987273641377836) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 9150612004428334268512) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 7969732111551181389844) (lf 3514795) (lf 3514795))) (node (node (lf 10134634630) (lf 1117019160754192486) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956091) (lf 1026932871938015284) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517664) (lf 6051207670890045292552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375413) (lf 7969759134248457289750) (lf 3375413) (lf 3375413))) (node (node (lf 2214830097) (lf 105563585773596) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 15033172022) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 7453340364479616499720) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 972888576092618784) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 9328558120) (lf 972881985465417790) (lf 1105927)) (node (lf 24741897609229) (lf 13690830888) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 123158993305676) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 8560081960708442816524) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 102263910219834) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 116559775957036) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 15436071014) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 882806691967041556) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1008892084880736284) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 8456421428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 738665108095631368) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 8191210135125922136086) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 8265006138411358617658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176132714901618730) (lf 6051198665889813790732) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539307) (lf 8781442902787499622436) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 94567328825388) (lf 999917876880851032) (lf 352267)) (node (lf 103915460059277) (lf 1026943867054456872) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502292496) (lf 116556688965716) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9187586568371679461560) (lf 675621310113693716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1204243) (lf 1035944471588290644) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 126455380754476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005387) (lf 134702523793446) (lf 14967005387) (lf 14967005387)) (node (lf 3326235) (lf 8560262109091584475156) (lf 3326235) (lf 3326235))) (node (node (lf 51129237069845) (lf 918820090991247388) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445602264933595545776) (lf 1008908577555300406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076771388835266596) (lf 7969732104954111623176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 94561624227880) (lf 125355869642914) (lf 125355869642914)) (node (lf 15637979273) (lf 12482953274) (lf 15637979273) (lf 15637979273)) (node (lf 69826438324271) (lf 6051207673089068548108) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473785) (lf 8781650068370359042084) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 7305703377987562766374) (lf 286725)) (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 1044953874766020804) (lf 9150593969139103825978) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040902830) (lf 7305586270103599759372) (lf 16040902830) (lf 16040902830))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 1071984267011932264) (lf 1663115)) (node (lf 130304007577741) (lf 125351439925288) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 1026937270387376212) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 828744804740546580) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 116557293273172) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 11543756844) (lf 2031801) (lf 2031801)) (node (lf 14899888282) (lf 5534653800828964536328) (lf 14899888282) (lf 14899888282)) (node (lf 3522845) (lf 7969687076654419230742) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 1035913683047710748) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 102263037575222) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 6494001586253917896712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244363) (lf 792723697592205344) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 774704906874748956) (lf 7969885243834116915238) (lf 1597575)) (node (lf 22542605918217) (lf 102258474139688) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 954868682575216704) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 747674506507845644) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 1105972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1008900880973856812) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 15301640278) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 765693303332274196) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 15033491552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844155546) (lf 918839882200645684) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393488019486) (lf 6124985639985762959368) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244331) (lf 8560027923010472411158) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 8264979100320919928860) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 1035944469373550646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 7969786148149640167432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 104465953177632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 1008892084880637963) (lf 909828291610361904) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 954868679756480552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1116998269160849472) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 8191102043237306908684) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 126452897726518) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 9150422824656682041388) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070630109332) (lf 136354475212896) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))) (node (node (lf 2214780937) (lf 16644104312) (lf 2214780937) (lf 2214780937)) (node (lf 69823216705591) (lf 1008922871206674484) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490641) (lf 7010438362724686807048) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 7674638250666331865110) (lf 3522869) (lf 3522869))) (node (node (lf 6509830161) (lf 112160655638556) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 1117018059967332406) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361843598311464) (lf 8560181037701221892104) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 123154362794024) (lf 1044942878038360132) (lf 1122439)) (node (lf 11068262641749675245580) (lf 1026937269984591912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 1026932873683042380) (lf 14027448519) (lf 14027448519)) (node (lf 13872496543863466164312) (lf 7453340366678639755276) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957257) (lf 918839882200645639) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 11543429164) (lf 12550824099) (lf 12550824099)) (node (lf 6510288983) (lf 134702523547656) (lf 6510288983) (lf 6510288983)) (node (lf 3211543) (lf 999900282278887444) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 85770363011100) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 15301640244) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 891787497707929608) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473729) (lf 8560262110191096102934) (lf 3473729) (lf 3473729))) (node (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335815) (lf 918836585679126586) (lf 14564335815) (lf 14564335815)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 1044936279626416164) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 855785095410728998) (lf 548875)) (node (lf 56628540153895) (lf 11543085096) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044953874766020744) (lf 126456320278586) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407076245678) (lf 8781325796003048243212) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 80999653353768227677749252) (lf 102258474123275) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 15435874344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 126458065109076) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105589) (lf 7969669061156398088212) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 126452897726550) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 123151745204276) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 6124949611188743929864) (lf 6510321749) (lf 6510321749)) (node (lf 3293473) (lf 101165136347158) (lf 3293473) (lf 3293473))) (node (node (lf 103914386137229) (lf 837755296490635292) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 1035933474257109046) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7674593206973476683784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539277) (lf 792724797103849504) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335443) (lf 85765396856843) (lf 8560289140584953397286) (lf 1335443)) (node (lf 57727112241161) (lf 442408) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 8486511185782886891584) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023651) (lf 855760899175350284) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 9060728884) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 94566456131628) (lf 11879702699) (lf 11879702699)) (node (lf 51132995624981) (lf 126452293746774) (lf 51132995624981) (lf 51132995624981)) (node (lf 3187075) (lf 972858889278324756) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 15301640203) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1035933474257109044) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 7305577260705321746440) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 7231871356900223533078) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 837755301054070812) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 125351037157430) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 114361557975072) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 85771235967004) (lf 1044936280431722544) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 105560230330408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 442379) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 8412634126500250615852) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 15301689444) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 828755799856988180) (lf 3178765) (lf 3178765))) (node (node (lf 5972959253) (lf 1032203) (lf 5972959253) (lf 5972959253)) (node (lf 96111964126363120197550110) (lf 1117009263874179124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668568) (lf 8559964864919107715080) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522871) (lf 936849887629803542) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 126452293746742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 8191327221019652587528) (lf 16712016101) (lf 16712016101)) (node (lf 3506535) (lf 8560036937906308562980) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1122313) (lf 327687) (lf 1071965575314260038) (lf 1122313)) (node (lf 11068532859376786243596) (lf 123151745466408) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 136353133035596) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 8191246158425383026700) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9731940489) (lf 1116998268757737479) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 123156845821996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120901717) (lf 675621316220600340) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 7969876226739257507860) (lf 3490073) (lf 3490073))) (node (node (lf 12550660251) (lf 774704904928591900) (lf 12550660251) (lf 12550660251)) (node (lf 106115691421873) (lf 126452293746740) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 1044909887320227848) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 765696601867157530) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 1026906485403975708) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564253833) (lf 8412670162993851039802) (lf 14564253833) (lf 14564253833)) (node (lf 15906676909) (lf 7674512144379207122956) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 7969885242734605287460) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 936849888703545382) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 105557411659816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 136351925076026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 828747003226963980) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 116557561364532) (lf 8560289158177139441734) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1032232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 14228111444) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 6272586620770541846548) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 1106006) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 8456159284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 7305541231908302716936) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 1044917583901622294) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 85767678771228) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 112155958018102) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 8781397851398063046664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293521) (lf 101166478606368) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 8560081977201117233194) (lf 1089541)) (node (lf 57727649128457) (lf 954865381221548072) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 1008911878103760960) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 116553870131211) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1026915279751790636) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 136347898544214) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326211) (lf 6493992585651732906004) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 954875276826345524) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 8559955857719852957704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 8191102048734865047574) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 8265006121918684200988) (lf 12819095703) (lf 12819095703)) (node (lf 14295867589) (lf 8456421430) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266164902) (lf 1044936277747367944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 130854232637472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 85770967695388) (lf 882809992917844030) (lf 11074183301)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1117004865827684428) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 828759097855049740) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 9060728886) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 918828890439909420) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511432038939215151126) (lf 15301853284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 7969786154746709934100) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275651919880) (lf 864776894657396764) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 864796144299262110) (lf 126450683002932) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 7010456377123196321800) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 1071957876451164182) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 954848891365916700) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1032246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609034) (lf 5534689831825006821388) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 7305703376888051138596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 9060728872) (lf 972891881070067792) (lf 1138699)) (node (lf 103915460059301) (lf 704552) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1035944469373567060) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360920) (lf 8781650055176219508748) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14026940553) (lf 112159246762060) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 125355869110316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 765696606900404250) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 7969903248337021779988) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 85765531271196) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171377) (lf 16643981364) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280644) (lf 828752500516749320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 828753601236353050) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366537) (lf 954865384040333370) (lf 14027366537) (lf 14027366537)) (node (lf 69826438324327) (lf 8781316788803793485836) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 8191327236412815376420) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1071957877524906022) (lf 1597573)) (node (lf 126455045701766) (lf 123151745187880) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198019) (lf 112163071557696) (lf 13893198019) (lf 13893198019)) (node (lf 1007667) (lf 7969687071156861091852) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 123154362794036) (lf 8560289168072744091736) (lf 112710479093893)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 15033172054) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529118) (lf 7969687075554907602964) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801187861) (lf 9329164374) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1026922976333217844) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 5534689829625983565832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 828752501456273430) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 85770363125788) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 13690830902) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 7969759126551875895304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 891809487940616224) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 8781695107665167712298) (lf 1409392645)) (node (lf 58826892337187) (lf 12482723880) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323589) (lf 1035933475868033088) (lf 130306155323589) (lf 130306155323589)) (node (lf 958565) (lf 8781388846397831544844) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 9328836662) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 94566456148012) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1026943868799320160) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 8191093040436098662420) (lf 3547567) (lf 3547567))) (node (node (lf 10604437638) (lf 126452897923174) (lf 10604437638) (lf 10604437638)) (node (lf 35738356211759) (lf 13690830900) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600452128) (lf 6124994647185017716744) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391797) (lf 8781415873493153955862) (lf 3391797) (lf 3391797))) (node (node (lf 4362346525) (lf 864776898818342940) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 1117015860944044086) (lf 14295801989) (lf 14295801989)) (node (lf 57731273498665) (lf 7969849198544423469064) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 999917870841004064) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 9060139048) (lf 999903583229689918) (lf 73735)) (node (lf 26941055082509) (lf 1117004865827602472) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1008918475173527628) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 8781442889593360089100) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 12482723851) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 954857687458938924) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 16643981418) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 891813891221798932) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 1026906483658653724) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105565935485086) (lf 1026943867054456884) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 747672307484590088) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 8191237156723686408214) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 1116978477548617756) (lf 12013854883) (lf 12013854883)) (node (lf 14027382981) (lf 8412580091001303466042) (lf 14027382981) (lf 14027382981)) (node (lf 1941613) (lf 6124985642184786214924) (lf 1941613) (lf 1941613)) (node (lf 3162479) (lf 855785095276511268) (lf 3162479) (lf 3162479)))) (node (node (node (lf 614411) (lf 1035922481624170540) (lf 1044953873154637912) (lf 614411)) (node (lf 130303739125901) (lf 123152416636968) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010252525584) (lf 8412724220483030745172) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9445854496202495295672) (lf 6051207677487115059220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1543675923) (lf 116557561544788) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 11543593004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967005339) (lf 134704671424600) (lf 14967005339) (lf 14967005339)) (node (lf 3391773) (lf 8781623037976501747732) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 954848888547082268) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151800) (lf 1026922976333217846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304034852) (lf 8191093033839028895752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293511) (lf 7969759136447480545306) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143185) (lf 1116994970223034426) (lf 15638143185) (lf 15638143185)) (node (lf 13503516619794991923246) (lf 6124994649384040972300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 8781695104366632828964) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 7969786164642314584102) (lf 548869)) (node (lf 30239321546787) (lf 1026915279751708712) (lf 30239321546787) (lf 30239321546787)) (node (lf 972891882010476680) (lf 1008908579568877626) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 94567329153068) (lf 7969885257028256448574) (lf 1155085)) (node (lf 103915460010125) (lf 15301640232) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 125358553464916) (lf 15101206735) (lf 15101206735)) (node (lf 1007709) (lf 7010438369321756573716) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 123154362794070) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1116987274044571692) (lf 16644571321) (lf 16644571321)) (node (lf 14899822746) (lf 5682227753418909384712) (lf 14899822746) (lf 14899822746)) (node (lf 3178785) (lf 738672804677025814) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 10469408796) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 954868679756480566) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 828753600028393480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342667) (lf 101166075904032) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 774704900767711243) (lf 8191246172719034187814) (lf 1204363)) (node (lf 57727112241189) (lf 105557411676200) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1026926274868330560) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 765688905285763084) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 425995) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1026915279751774252) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 125352782102614) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 792714901499150356) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558702747794) (lf 15033171979) (lf 116558702747794) (lf 116558702747794)) (node (lf 846779546229620890) (lf 105558888153140) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357932668928030) (lf 6493920521460625080328) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309867) (lf 8781388851895389683734) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 8412553052910864777244) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 14227767350) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 8560081958509419560968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 107764488110112) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 936849889374634032) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 105558888153128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 8265096220299510841420) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 8560036924712169029644) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 126453166161974) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 837764097147093036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 15033417824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 8191102047635353419796) (lf 3260681) (lf 3260681))) (node (node (lf 5972959255) (lf 16643981323) (lf 5972959255) (lf 5972959255)) (node (lf 69823216705567) (lf 1026937269984591924) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 7305586267904576503816) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 7969786155846221561878) (lf 3359031) (lf 3359031))) (node (node (lf 6510092321) (lf 918820094346887196) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 125352782102582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 8781541966586139164680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 7674593222366639472676) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 125353654517800) (lf 972886383511928902) (lf 1237127)) (node (lf 11068532859376786292772) (lf 116555346772008) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 126457528238156) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583272) (lf 8781532961585907662860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 105562176667712) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1116987273641639980) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 666609718516678668) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 1044936278552674324) (lf 3227927) (lf 3227927))) (node (node (lf 10537361555) (lf 774704901304713244) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 1117018059967332404) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 936823494652723208) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 8560289131788860375062) (lf 3506497) (lf 3506497))) (node (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 15638077639) (lf 112162668904506) (lf 15638077639) (lf 15638077639)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 1071957877390688292) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 882806693175001126) (lf 286739)) (node (lf 56628540203047) (lf 1116987273641295912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874766004360) (lf 1035930177333149754) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 958563) (lf 6051225687487578062860) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 105557411659787) (lf 8191327250706466537534) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 868392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206673) (lf 1035944470984310868) (lf 15101206673) (lf 15101206673)) (node (lf 2105581) (lf 8559964871516177481748) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 126453166162006) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 125351036895284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321741) (lf 6272523563778688778248) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 855766396733489174) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 864776894657511452) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 12885426230) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041038983332) (lf 7969741112153366380552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 101166210138144) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 85771235524636) (lf 8781650069469870669862) (lf 1597587)) (node (lf 26940786647049) (lf 136347495350312) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 1008911876761583680) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 909804095509102604) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 102263641554998) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 837764092583657516) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 868438) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 1044916484389994516) (lf 3195139) (lf 3195139))) (node (node (lf 5838659603) (lf 15301959780) (lf 5838659603) (lf 5838659603)) (node (lf 12685107357) (lf 12885426228) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7305658333195195957270) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 7527136358968959959068) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 7114244150) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 936849886690279432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 118759604551712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 1071957878195994672) (lf 10000375941)) (node (lf 783720904639398026) (lf 12885426216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 954875279644983372) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7969759128750899150860) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 1138742) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 918828889097732140) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149))) (node (node (lf 5972860937) (lf 136348502573176) (lf 5972860937) (lf 5972860937)) (node (lf 96114251522628260181950494) (lf 116556688949300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140752589668560) (lf 8781325793804024987656) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 972878684648833046) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 868406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093924) (lf 8781623031379431981064) (lf 136355080093924) (lf 136355080093924)) (node (lf 3228009) (lf 7969759141945038684196) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2751537157) (lf 1105960) (lf 972888582535184458) (lf 2751537157)) (node (lf 97318390292645) (lf 125351037157416) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 13691240524) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 8781541968785162420236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 1116998270033264704) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 9150593961442522431532) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120967257) (lf 134702523645972) (lf 8120967257) (lf 8120967257)) (node (lf 3522841) (lf 7969885233938512265236) (lf 3522841) (lf 3522841))) (node (node (lf 12550627475) (lf 94568469331996) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 868404) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971973) (lf 6125057697579801018376) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195205) (lf 101165404782618) (lf 3195205) (lf 3195205))) (node (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 15637995657) (lf 8486457139288823463994) (lf 15637995657) (lf 15637995657)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301)) (node (lf 3506547) (lf 8781541981979301953572) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 972878685722574886) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 112155286732840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 12483280954) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 7010456379322219577356) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 9060401204) (lf 8781650087062056714310) (lf 112710479126669)) (node (lf 1433647) (lf 136347898544168) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 1117009264277127252) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 6493947549655459119124) (lf 1941693) (lf 1941693))) (node (node (lf 3557007381) (lf 704523) (lf 3557007381) (lf 3557007381)) (node (lf 105016045559979) (lf 864793387331960884) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 7453115184498247565320) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863))) (node (node (lf 103364630315148) (lf 1008892084880850972) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 1008918473160097846) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 6494019600652427411464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 909820588183601184) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 855785095679164458) (lf 872488965)) (node (lf 10920940888539839889416) (lf 102260353220648) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 125357211287616) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7453223273088327909388) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 116557561364534) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 94565113970732) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 8486529217773582450784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3350935) (lf 828752501322055700) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 15435874315) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 112155958018100) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 5682272789415183171592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 6494019608349008805910) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 8412580074508629049372) (lf 14966579351) (lf 14966579351)) (node (lf 15369609413) (lf 1026943867054456886) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 1071957875511640072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 972881979022753824) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 85770362912779) (lf 891817192172601406) (lf 13221666949)) (node (lf 26941055131685) (lf 1026932871938015272) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7453277316283856453644) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 954865384912748602) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 8412670155297269645356) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 15435907174) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326221) (lf 8560081965106489327636) (lf 3326221) (lf 3326221))) (node (node (lf 1261056276323024904) (lf 954848888546983964) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105565935583406) (lf 704564) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181475939) (lf 7305604282303086018568) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7305766419586253045782) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 1026906483659030556) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 136347898544182) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609002) (lf 5682263784414951669772) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 7969786163542802956324) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 9329164328) (lf 999913478834339920) (lf 106507)) (node (lf 95119232770189) (lf 136347495612456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 116555346788436) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 8781695091172493295628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14027202705) (lf 116557292945492) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 16443179040) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 7969930269934786052116) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 837755296490618908) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 1032244) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 7305649318299359805448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 7231889373497756303386) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 1116978477951549468) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143173) (lf 1008908577555529786) (lf 15638143173) (lf 15638143173)) (node (lf 61030076833839) (lf 5682272791614206427148) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424633) (lf 8781623046772594769956) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 9060139019) (lf 7305766428382346068006) (lf 1138823)) (node (lf 126455515504774) (lf 426024) (lf 126455515504774) (lf 126455515504774)) (node (lf 927853687049044106) (lf 9150503900445091135552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 8559982881516640485388) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 125353654517812) (lf 8781695136252470034526) (lf 112711552835717)) (node (lf 7449485359) (lf 918828887084269612) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1117015860944044118) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 8781343814799604269076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670547) (lf 1026943869403299936) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 12482723892) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701903) (lf 5682263782215928414216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 7453223278585886048278) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 7084387479601361141788) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 112158642372662) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 828759097586614280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 936845484885409824) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 855785096081817648) (lf 2483134469)) (node (lf 58827831877675) (lf 1116994970222805032) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 12885770304) (lf 114912724033677) (lf 114912724033677)) (node (lf 958549) (lf 6494001588452941152268) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 123154362794038) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412553061706957799468) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 126458870415456) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 8560027921910960783380) (lf 3383707) (lf 3383707))) (node (node (lf 2214780949) (lf 868363) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211743) (lf 1117004865827602484) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944727638820388896) (lf 6272568599774962565128) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424565) (lf 828759098526138390) (lf 3424565) (lf 3424565))) (node (node (lf 6509830173) (lf 7822338307344378200092) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 123153758814262) (lf 15369543813) (lf 15369543813)) (node (lf 66527500754985) (lf 7453376393276635529224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 6494001601647080685604) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 105562176487464) (lf 1044939579503476798) (lf 188423)) (node (lf 59926672416805) (lf 112158642372648) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1026932872340865100) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 855785093665898508) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 12483387450) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1008900880974135340) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1032298) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 909828289731313684) (lf 3260687) (lf 3260687))) (node (node (lf 10404224882845061103626) (lf 1035913683047612444) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015844126878) (lf 1035951066443415604) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789603) (lf 792708304429383688) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 8191246163922941165590) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 85770363387932) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 8486367067296275890234) (lf 14564253893) (lf 14564253893)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821)) (node (lf 3244399) (lf 891813892295540772) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1155211) (lf 94567328989228) (lf 1071975470918910040) (lf 1155211)) (node (lf 103915728511141) (lf 15033172008) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513262256791076880) (lf 8486511196778003169364) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1040507) (lf 6124994653782087483412) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (node (lf 1573049) (lf 1116987273641803820) (lf 1573049) (lf 1573049)) (node (lf 14966939803) (lf 118759604838488) (lf 14966939803) (lf 14966939803)) (node (lf 3440925) (lf 8560289130689348747284) (lf 3440925) (lf 3440925))) (node (node (lf 85837127537679366701088780) (lf 85767678754844) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151792) (lf 1035930175722176566) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 8560027915313891016712) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 8781415875692177211418) (lf 3342663) (lf 3342663))) (node (node (lf 125355399856260) (lf 864785690750451752) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335753) (lf 102263037804602) (lf 14564335753) (lf 14564335753)) (node (lf 13503584176538449985582) (lf 6272568601973985820684) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539321) (lf 828755801064947750) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p30388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1c0c7130fe21d621bcc3810d220de23c3c75d0f0d1bc640086f0a41f01dc06e825d007e0232906c29301de0b62905c02f078d48260f890baa40f0af48a8520583a607f2901c04b21c9480615c860c8dbf11c42db40b78dbe02da8a5c04700ca452a8ffc0f723fb119c06a40738046006c039470f8e1e02424cfc98d0682267a890c2b106bd1b6605b91210db147ee3ba86c0a3f31bcc3bb51f78716474a8fac2a1227d47ce07b91eea3e31ddc3c1c8030f0547be04182ad01a947b602e80b70db220043608071000a47328f5c0ef23cd47a65468a8f0bea2a528f3c069055e03528f0c1a500f247828f2c0c101a60b5a8f1c475057a18228f0c0ff23bf0bcc8ac51dd81820b628edc05d079d47662378608a3af0ae430446e38dc602da8eac0bd019e0b5a8e9c5d3082d474636c80b6a39f02dc36c88010d8201c28e6d14104251fae40487eb0c49472e19d8a24a3931e3c23d4bff82662ffa8e3c30d0699471606880cf0c11470e3628732a383164430651bf86c60b3289ac0cf019244d28dec53508fd46ee158917ca29f004c05b914f0d5d1c9e3d48726a37304048d951b78a6a114c86351b58f1e11fa8d9c067036e04e23b8c7f10ee146c60ea82908277019c09d477f8eba1dfa8d7c36f05b11c3e38780b6a35b07540fc46db8db602da863c0b708fe431c36c51ab8cc60c128d4c101026d09161868244a31b01a48c6519f819e467a8d3c07b0489462e31d918aa34b0b141b451a386760d928d0c8170ea320243a8519f817a0b62871c0650092438a8cbc0ef232d46763cb875d0dad466e077828105a5459e03f80ef0502459a8ccc7f70ec5465e14082d684330abc10c51958cce464e34587f51012201a38ec7e70e39464605e80c922b9463e033810102751aee35d879ea31b0abc89a47b18f6214ea8c5c64b0ccd461e8c381f8a3130b041bf51878502065a3fbc7f90fed1b8637080b690371e943da881a8f3720243cd475f8c820b84176474f86ca1d7c3a746a18caa146c350518585c20baa8c1c2e3068a0c428c0c4690c11204e40a8813224945fe23480d4a2fb06c41af46b781da1ada8bdc2bf0c1145ce3209172826f019c0da8136a2e70b848b9472190021c828bcc1d10b36085a8bbc7f10e2545d60da813c8d8b1fc4362413d80ce04f28acc05f016e456409a517385d6443c1885171902a1d3a8b7c64105d6448c33346cf90061b3a8b6d13b059142fe312868b217e1fa28b5c6bf0d4145a631d86bf2249459e02880a2a2c31c44391c8030e45455e03091608e2f066c0bb80b7011e1c3e36c88010d991ade03f804701451ace3bf80b70d6e1b8a356c70f0e2e1ab435986c10efa455a36ec6dd016d455e8ab8070a2cb02dc1e786dd0ef31fc43bc51638e2e1ea43be516183a2084a8afc38b09a60f52398c08d058e1b3c4018730a2bb0124039515b810a118c06a46e78fe21b9a8acc6e70fe21b7239bc6b30e6d455e00383cea2ab07c455451538576454603482188def1f8437b5149a2921c3a379c8030de51dd64008774a29f200c36d514d86be0ac41c1514b81da01ca38ac101026d1ba637487e10e29452640086c08407020c10151478d661c5a8a2c8170fab20243ea5143856203bc16b51418e2e02dc35986e084070adc12841fb83f6006c101513f83a2084289ec2c7227702dc39788010db144e605e80bf06bd44de03482bb226b074c10c513380d20aec0e9821aa263192c34f912fa15e1992858c01d006207e235fc8130d7e2016402868a86b3192c858435786b2033c1ab474d8c8e0ed426146bd8d7a1d32887d10f0e9d44b60ee81df0c7144ae1068f328d771aec3fe51298c8e1a62893c511037e14ea04bc097089544963259112a20f441c3a751238fea1cf6404873c8d731fdc35c876306c94486356878f08f9447e069852ca23b434c019475f8d7e1d7a88dc6570d4144660e38366a22f1d7c3a3c8150e8d44563cd88090f5d444e33f86a08e7f1cfc1b386b90ec54446409910f902a1cea886c2ed21ab1a2c86a873e8cd318ec334510b82660be2884c2df041a0bda3f6c7ed0c491e763fc879c8ddb1aec3765107902a1fca882c6b90e960be2881c7990f4720543d1510186460c94172824ea1ff1bfc87ec7f90e7d43ee016802f0ac943e60f182b9049d43de04b8192a1eb1974272813309a918a631490c0a1e70adc12650f1856a093a877c5eb0782110a876c5390f631fdc3fc87b0a1d7191426150e98cae0d0417b41d783ae075419350e786460c9c04181d5056e093a13ac1d504ea0932872c06521c703cc03950e1820a048a33ec6a30cf9437e091802d03fd4376164870f10021cba86dc32d064d436619886988ef71dec3f086e8a1af031c06680328f7b1a2c3de90d58ff2202a869c1d703b218e2868c06b0cea197c1ed50cf88ea0352866c65f0cf5432e03280728f4f20043d350c98c8619f2863c8010f1d4316159860a8a8b151434c50c3866a1a62860c3330d3142fe40a8804a17b076c12650bb8c76199c2bb90b98fea1eee40487baa16f1a2c39587e7101942d62f78698a167121c24780d4a163199c34f90af8fe642b640a8812a15718ec32784e70cd142a68548c8109be3272854c4e309d231e2853c63b0ca219a2852c49f094200ca851c5e3151d428634182e306720c3a110c1db056a0882332c63b0cc9) (ReplayFast.packedGroup 6 0x4b6e3198586a5b312743a652d7856e0d7296ac49d09854b4e27992c4a5a311d430552cf81e21242966c6410fdd4b2e07880a6a59319d43168588a58f0b7c3a282eaa58b127426252c38bbe4a02960c79b0f7615d430f84b0a57f127426352bd86760c4a95dc0a102d2065295cc3bb09914ade3538548a56b0b7c1a082f8a5671fbc3ec85d8a5630f042c652af8ea643f43af52a989be4aa425952ad82d21412875c3bb21d54aae2af8032a5531e7c3fe8668a54f1e7425952a58c9619a21adc2b706b54a8e23e83a525431dbc3c8529f8fea19a294ec64524314a6e2af855d006506062888180a53312742815297865a1a6294ad19906cd4a4e08e8182a5231cb4135528f89be49fa946c7d90fdd4a2e34586110cd14a2640282e122e20c52943d1930cc94a161708314a5070754127528180fa01ec93e527fa32619a20c0c07900ee070c0c0527d8aae17628bec2b7063a45f293dc7890e0149e6030877d0ef2451c36e800b042549de03e845b0f6949d600c81f8a4e7014c05252718d9e1dda937c3cf23f601c23bdc05f09a611643bd8134a4db0a741b1834ca4d719140ff52698076038c11a8070a4cf0a741b186e10e260d32932c4690c0d498e2f78448a4c3164c2fe525f85620b5a92ec583078e0fdc262525b81be01042158090a4b302f416b525788ce14b22d4c36f06b916962d285a90c7149568a5818ea2934524109428f850a0a3a929c0f705b1494622987b48fdb1fb4927c02d024549361ba8698a4971e5c23f5249a22e0d92923c137248b0064865524386a60352920c2b1037247fa91fc1b9219d48f629b847aa4770e1c1e65239842648de00883cea46b11d4912523388e20f6a867c2bf219d48c6170830e84030154091812b005a0eec100522fa30a443c187522d8856023a739c0f5219539a673485971ce548ae175873d0ec20d92143c289050e1a62914d17110090dc61b88698a1bb0a6c2ca90dd0425489e2698134a44b0afc30541d783ae07e2911c38d07b548861858354a43f1b14038521d8096432a90dc59723ef0e1c1e751e188ca0f6a147c441014d0a2e14786970515476e3de857a8c530edc2f586290b0d474e078843f014d47460d387b4a39b115423e51bf857e0d728dec2f723071d1c39d51798092432a8b9c80b0f6614e28b5c29b0446458a8b4c101232204e28b1c0dd007e0974398515fa2c60f3a398c0770e611c3e03b870ea2bb01848e651318cfe45aa38bc0db0e2d446e075847c8d5b018c356434f80c20d3a122c07b0489437e22991bca1a30a748df481580fa474a408c07d23ed203e15391e0901b018c8bc445988b2457a404c67f22d10d6633f8358900f190c868480380aa437a400c45123b51fe634191728fe31a0c8c147ed80aa07e23f3c67f22611f9633f911a80e3017403845db8d02176a2ecc6810bb1175e34085d68bab1a042ea45798c7a15e22bdc63d0af508460308210812301dc048424780f6091a0aec07902b9057e03c815e87a3018c1e843cf80c60f3a046c0770119105603e8414879b018c1e643d580c60f521e9c06307a5085e030821684270184109421580c2085209ac05f0269104e03e8412811f01dc047409380ee024a177c64105dd0bb632082ec85e3190417844b58c7e12d225cc63f097112de31f84b6896718fc25942eb8c820baa20bc07d082d199e31d86668d3b19fc34e430f8d060c3a18ac68306290c4e341831286231a0c188466b8c7619aa258c63f09611a7e33f869e8afb18f42be45758c7a15d22bbc63d0aed1f8e033915c8fc31fe43f647c98ff21f223a5c7f90e951f7640488068dfb202437e46b18fe21ac23e7c7f10f9d1ed640091d08d572004355478190021f723b5c8010f011da63b587688eaf1dac3ab47458ed61d12396c76b0e591c7e3b5871e8e0b1dac38246ef8ed61bba3d9c7b50f651e963da87a48f3f1ed43cf478b8f6a1e2a381c7b50e051f663f387d88f971f9c3e547898fce1e223dfc7e70f7d1ad640a86b48fa720543e947c5902a1f123aec75d0fc91eae3ae87aa8f2f1d743cb47738eba1dca3d4c7a90fc51f463d487d08e171f8438546af90061aba3b7c8030edd1a2e408868a9017203c3454807900e1a2a3f7c80d0d151fa6405868a8c4b1fbc31246b58fd21892009c6b500251ac635880128d5f1abc00946ab8d56004a0d2c30d034a0a8c1a651f580c247d210cc0690431461632091848d4319fc35050f9810643e2878c08321e143ce04190f28cfb190c33e50cd8c864332870c05521c109d60418274815701fc05540a780fe029a2c4c6450b11107e042841e843b01a410e421b80d2086a10fc069043d094e0418252849b020c126424f8106093a128c08304a142f604190bc8ceb190c33a44c58c8e1312052c07f0149028e03f80a2815301fc054413980ce04e22c3c6450b0d163e322858e8b1719142c5458d8c8a1632264c6470991130e32384c2898f191c26346778c8619da33dc6430cf519e6321867882e302040b8422180d2088290cc5eb0d31485e2ae839a8e2b019c38a52158d521a62909c7410e571f9c39552118bde0cc4146503b829a40ea8e3c29d01ce0d8c16350b58d4e0cc485a513f817e182a3adc5ef08851d6614e82ca87b701ac1ed46e78dce1d62389c7a90eb50e061538061034a471c1c0913e869f0a9c0d2830d227e)) (q (ReplayFast.packedGroup 6 0x6c8a8526d833e49b29b1c29b22b91ab63568212a6c3445c1b3535f8c6618dc0f2535d865a0c8a9adc1cd26b30aa41095357898604a290fd21f0f251e1620983a30ee21e127d1cfa304523e4a9aac27305ad44fe060913ea6a744b48a85351865e1a629a7c3990c714d361508216a697015c1e384c108194d260c3812aa60f0f1402a858ca417071c94a866aa3c3193c3288bb091231fbc3ec85d48ad318f439d87450d6a1ffc2b48664907320e408b811b139920e64c18119168d20ae448882b023620e2448c119022e224275cceb91d76134473e514986561a6286cc6a721b140de20591e1081d3ce631082ee9d9b155c2ba4e498c2a185c9a049418c961992489c69711fb064c0c8804f014d237e2ad8ecc919f17a404587898fde1e24219489b866a17bc0508290910f0eb41df803290ff0064905487d86820d9a43dc053015521e624990be909b190444d4607818a00a48a882f9018e02140418607119e21cc49c8941041a3ffc80985d32039210e32f883d8d4a19da18ad14900e1049646f82f9119e04943538835062a20f443d884d0cf2210c43f484d9052021404084f310f2125472493449087031c06280c30cbe21f4306835f110e17d41a29060907b0be441a8f6d107a210c426823f010604cc79c483d85f23db441e9037047e021404089131066141c28488fd0a32124c9a2483d866e20bc41a883ca06f0314061808306be40da885c51502324d1a18ac31512913b362e4858683c7143431f82e3068a078a092c315024a2522755c1ef0af9392628c8506910702140408506824b20d4092483d804e005c091883c90cf04cc7a8482f818a07f60149150824b0be44198e4911061a9433b8027002e00a42e681fd024a20bc4338eb69c93031c0618085010218bc296850a9c5b4c1c29d4315919e20cc44182f9106a214c7168903047e178c171807f004e005c0418515062a39240bc81251d9938b647e883510a61a0c28a86510c7638b43ee87f509da19a2752c4890aa118963128e998f3e12c274ac51324fd09a616082689d033aa474c81771bc539e63fa873d0ebd385e176889f8e8a1ffc334483d907a385c186889e9c4f01fc0418291051617b49974cf589e2130a47cc57711b71efc3a048d785be045c17648bd85be0bb245bd0fd230922c675081771bb50d6631d834506b1227e03f808119ea385a44dd0d5230922563fa873d2309219e44a81ed03e6219a44ac85b03de227a445c5570aed0be617c8304907b020c74a883d02ee05e4752483d9d2a01fc0418ddf02ea389a17cc2f9106b0ccc9144833810a020478042f985f2009c00b812309ea4b1217cc82f05f222c4419888b116e0b8417687430f3e14549a388bc905f20bc08c8117112920be417811b10790be6042808105f2226c28a8835105e0b8c17685090a0e1cec24988430a321e8c32e813309c2135217cc027002e048c7b680830102235c44a82e305da1cec3a388f90cba04cc74082f89137009c00b8123018a00a48a880b921963db40418081113620d4417882305c60bb439d87430e8e1e7c46d8e791a3a04cc4214e7985c605140a88e8105f2185425948db9d46348473d82f304523aac1b78ea69137009c00b81231eda226c03f80811cf204cc46d4e87837e3ab273cce791baa05dc73d4e819d020c3473c491d8cba442a44dc027002e048c06280b921963db406180850102141c284851909260d7c17193451136247417683450e863a1c695879f029212ca9a3c49509c212ca9a2c5150cba04cc270811909aa440c25953438a1e1fa29a0c4b3267f0bb499ec7450f4148a603f808103253c0624e85089bef005c01481f899eb33d41798e791e0205f46fb4f6d8186009c09c4cf580fe02047b58e9302fa384218ac6830106020418a8cf524513a5603f80830102384c7b6817d1d294cee06280b905b14cbe00b802903fd441694685d69c5b25042f1888283c71a0c0f14e1780fe020470b932f1d5605e47164f71a20a206270bce171ee14ce699b82f89d371d1474d53378d7a1ffa99ac2e122194cce8c182f88fc31f8440c5331818a02e416b52a7a54e1fa274dc7ff0ccd385e74d817d1c2d4cbe0ba81771bc938c60bc8e30a65b0abc992532b80a6029a131c6410e7a1f7413182f083c7178c11f880522e20c3a0f0c1e103c618e2994c63903c60c9a993c07b05321b82992c1d304354c8e965833501494c8629691f1817a124220bc45707160f548f88416a63f03dc248531d8b360f4a98dc23520354c660d8831d02e14c5e329869ea62b0ab416b5313855a09bc0ea824c9027204c3f95311a172199a987c5570af54c3621284231bcd0bf66f781491ba9004e3c3801285eb0bd430b82fc9c0b166c702530b80aa04a2984c5ad04354c1e3d9880aa60b020c15b80d481fb03f407f8dd6888311042485303839e096c8d35301818202fc30452ff8532073c12b8246a5fb117c2c983cea5f706bc084c10902710d6e0d8831d06b54be618e90f2a4f7145c045843324f6060a97bc5d7066e08ec19052f5850a0b6e07780a685ab0b6c05f82d4a5e743f43b152f18142065a977cb7525db287c2e08b64a5cb4b941c152eb88ea4312974c79925cf42b434e52e5a4821542971c5550aed4b8624a84dd09651f163e287b8a5bf1a9434c412b820605c2093c12b0032049a96ec3b50991) (ReplayFast.packedGroup 6 0xd546dc4d2d84464d8a695ce9b1179227e44f875e9a131fd439e88bc9a0f155c2ef8576926b156c2c449219b4e364a38bc0790e2d24363c187108b6b1cf417845b18b6a18b42d848e9833a3752465c64b0d3922762f780a1089521961c5841290c30ccc181485f8fea1eb639e82ea896b07c48c242d39cf219aa065c0cb1a42340c0bb8d1e8197032c68481791aa1032e0be81751a0d02ee0f985e70af9016e02d889d017619cc2e588cb00d2019c06588e710be23a4099820d1e55032e034806701964dfc0e38133272a3caa065c06900ce3e3c7868133271d02ee44e84f501960b4c05d8141028a227426d87ad08ee01ac0328021002a10241ce8865096a04a49bc8860896b125425a89078f361ebc415486580420054094937910c920ae286853a85a702ec0658141028a227426d87ad08ee01ac032890709ea102447b839d0a1a14ec88a84b884ff0044002926e819702ec064805b113a033403380cb0a5a3c4a065c06900ce008400a814b09ea04a47478e7f045a34ca05dc05b01762274065806900ce01940108015121a353469e8d3909ea04a46998d1d0456089c4158d411a760b4c13f919b032d243602d88cb0266239c483936b272123ee19793828d871dbc361485d8bce3aaa105c06700ca425a02dc89d09ea016c10585cb126a21ba42cd09d10c1082e44e805b0ce6082c034806700420054795814102523b0a105c06900ca361a02dc89d0042005427a81290416016c42c806900ce217473f814b1e1121760a2814126f1216603480650042005409480671a4a34f409f8d5c80b7227427a86a500d601943d6847708120e7447d820b0ce2216402d822b0416089c0108015025201ac032802310ba24346938d2d1a460dbc2cb81ff1a564dc417988c4921b217409f80cd019201942968d6a90bb008400a812900ce01940118d1d1a8234ec4158375230d016e033806500b6353242cc021002a04a4033822d00b63a3c0a58f148417219442e886310b2218202dc021002a04a403580650416016c77881411b89082e03480651d9205046c9405ba6ee008400a812900ca008c02d937103fe082c69a881f827e35b2105c141044a3afa02dc45126ee008400a812900ca016c9c793a7026604c4097881f1166231408d820b04120f2c69a80e500de453a47dc89d09b619dc324865f26d64e2476388fb0b2e420247dc8c511f62484486850d092a04cc7e3539383fe37362f68698913b1eb423b806b00ca10342e6886f1b9a227400a802303fe4e841129396a71b046c25c4dcd913a01949b58dcc92571254258489d913a21ba484c06900ce22fe0a481511e11227644e87ad08ee01ac03288bf081a19bc84a48bf8d4a19d49c988be913b1eb423b806b00ca0054011889d081a24ac2e681ff271a242244ec89d09ca225a495c47700d6019420685cd12554e360f880bb01960b640338065271a35cc0a48f1aa71b01ac0338065045234ec9c68d76a4570b7c915500589a23c5a7e2cfc5045e401249ac8cb041a24d29d3c889041a22829d2c223044a36929d1c8db05d5470e8e182c8a72f019c032891f9e4635ec0a28f889213005401181ff27424e5c48484e510ca22740f8891ea74301a403380651b1e4e7e79981451f214e76034806700ca4e7469e814f1cfd4e7603480650292050c692539780d2019c0329396917f17344848015004607fc034806709ca22fc432889d123e04cc0f88f169213005401181ff00d2019c0328863112e24240f893979ade052478b53938b964e5c9c7509d91f6083445947ada6d61eb40348067002a008c48a8d4b27263d8c8159377045a089484e8ff50b9a07fa9c9c7ad122a4e4c6a5806702a23c4a9cdc65f2733172c33a539789ca4e5645f8921041a21929c9c7ad122a05246a5c06b00ce01946e68d4b09a2370a9c8c065038e35aa9c7c90d11720834431538d89a224529b5c0cd019214b284ac067212a4dac0a481511e194dae84a80671e9e05147d75095a12a019c03292e79b62051c6a15097a0ee425c694806700ca427e09f8d42a12f019c83b909580ca358283bd077028a052c74250779d5205047865027842e1ba409a4f67828a3ec2699c865038e217a3d6c0c9019a14b483b8067204e1eb49c688c510ce24323d6c0c9019a14b483b902709ea3b1c03280671a66352c7b3822d0ce20324066852d20ee13d426d886310ca21843d6885990b240be286936a9a6719c406480cd0a5a41dc81384f509b601940108015205e1eb409481331a6623dc08d8896a05f3b1c0a08021002a4ddc094822d1dfd3b1e034806700ca008400a8d911e6a05040948ec6a04f0334065806b00d216443059095205a409c2c9902ea12b427c84a8595212d427e2cb859b213d41de33983fd20ed1eb60358069117e22cc45c88d5118a143432a85b50a7217cc97387aca71b0334065806b00d2197c9c5c6090b694e260359068a70f0d043f28365270b1da440e4da78446369a978c33525e14e0e0b48190a7031cf4176537f920e071c473537d9aba08ac6af537b845a08d47c6537980d201947578ea3045a3482881ced71a4e08b47604fc789aa440c2584d799f8e08b46bc537790c604cc42e5375845208947e953738bda163a6e5c2251b954dc6035806926df156c2d9536d8452410a9b5c49526d2440c87a536982364b829b3d0cb26cb))) (q (q (ReplayFast.packedGroup 6 0x192ca38549ba7e6491aa12c495284a22f2a4cc1f310bf217c85354978f3e4eb2a4ad33f2759524e09987a10dde054aa48c1f3291f0b7c17553bb865e4eea9a7c397269d3aae755868aa91b0cac96f548b89be13a464c54878bbe521aa44c5590bea1752963d2c70d152bce3a282ee959f2bcc2f385e5159d2bce57985e918bd521e2f185e11599311e0b485b70f1718bc282443190161e2c21849cb89d2270608e942a937f270462389bf0a1e272a623c5110a2e311a4e0c5130a1a14544e0548580a2029260dcc1b0a2e26c2a41c7c10f861d143cf947f05dd50ae724942aa90313a4340863f24fd508e1a09422a8ff188c25b547d81e202922b2c3990ac951ee45e9123a2461992758c1e705d53a7e74f8eb102ee37d2a3cc4a502de1412a3bc1f125c551d6231841ea8e71d0c3a2879f0d16186c25b54718c8249fa483c51b120e491aa37c51b1c5951b61c8846b083d51ae2fa9316a8d31014026840c8f7b1ef42bb485f85be217a448c6810aae177c4485467886a4b52a32c65f0b6d518e3af82ed05be2df2a30d40f0cd1517e0df89b6a8bb03441ae545b86624b7aa2cc1030245515e19c9294a8ab0d0494a544f876a513aa29c94b28a3249428d8914a89f048c26353c78c9e4f1aa26c2ad04a5512e0ad9284a89300bc00e8128a88f044c176544585be0bbaa21c11b05d9510632186a30d3150fe2718c72a4fb177c93e4a918b822a42a1ec477113950ee32b83410d3d50e6089815b032950de0b08192a8431a042ac864d0fd65082887d10f246150d634193358c824cd2a19c79f0f8150c63af912323154fbe9f78818a85f0edc46f542d89be2d5a0e0c1c10db150ae33494298fea4f3e39e879b279d509e31184b2a683136c9a05425a67a12caa11c73f11794f9e33f93e6a8431fd4333541f8b8e156ca0d541d8386061284bc5c7212d506e32f85aea8331f5c87e82f0a82f1cec17554158bea32faa09c5f5191950462fa8b6aa81f16d43fa540d866e3542a05d0cb081150262ab92098b824822954c4952551501e2ef8c2aa80b00740ff54038c4e1a6296fc64325bd5006942910f23094ffe4098668a7fb15642fa85daa7f70cec5fd53f98a3614ea2a4c48909ee1522954c11d25514fde1db858ca553193c95443b98772112a9fac74505d9342668490a6a7e71e843a288bca52b4a5485353f183ee163276cced91dd21a6c77253ef8fee462a9f6c9f3023a324a9f5d0fd05d94fa631d863f16994f9e3ee87f523154f962cb912e8ff30cec3fc53e38cfe1f743fa8940a7c31fd433253df89724f7699e82f0a56718f495953db83b60ad412953d9838631029ebc1d503fd4f562ef8c86a5671a042ef92b2a7a73ab477b85351df14f465b585f516ed4f3e259862305d94a263419288a567155c95953cd8cfe192c93f53cba32619aa9e4c64b0ca22c5267ec30119f92dce33f868116e54f1e271927ea6f72d942ef8b6e919f145c467520b89de482a92ec05924b91cc606e87308d6711743594fa3a6f63e8a9e2c0eb05994c862339320a4f717a493d477b83561dea930c45f24c1437611590dca6ef115488d50f98c6a43e2867c07f219d427601f909ca6d314349b45367855e4d9a9a2c1a702bd11060788440a63b117c98e522d81be48b2991c49526894aee19792ba848b0a8c12250df81d2437a868c0e721a1204622b8810901b0a94406445980c61162987c1dd0439466e2279376807b00f48cd53098bbe4c3a970c2bd26114a461a087e4a37f06e48df52478a1a4b8285ec0f126450a3e078828e909703cc9234275856e09d2423c2b52179209e03b807b1096209c9488846a7834a049e080a6a787107c24e838f098d4f0600d801d049e034c20f53bf8b3609fa9dec1690a0d4eee0b485050c6e0c9a9dcc07900f64a129d9c68f27654a0605f80c1049e00c420f426b927e229c32092810d02177444087ef00ee01ec395826b03da21c2946d0ff05d94a0634085dd0bda24b49469280a76f1aec85553b582260bc29d9c4f10a914ec60b49382a75f074c8a85291a50207cc94887daa75b046c9a353ab855e087a9d4c5bd03de179c38dc23725c61eec38d53a7805a00640ff50f986460ca419690f8a743074c10e53978c6a16ca9cac38707a102a607880a88d5b11bc900427f84fe1ab29a6c1d126993dce7188ccd0bca31a2718c5e10bbe318270ece1d1c623dca9c8c32704de439a867c06501da433a9c4c53708fd4e0e24e8504a6ff06cc09545638ac600ca897c64b225e1a729bbc3890846104a9b8c35f06ba49361958326a1e3076c8784fc59f8a08a492652a1808a15cc1d246058c0a4a844b381f112d54a860f681ef130518164a8895d03e6254a301c60301a61812863c29d01d6431a3b7c42b0082037c2288387254248ec3bb87790ede1e4c1d184eb08f54a86215804101be138427283a3254211ea359c07900c613340d386b324751b461c384510856010492d870f0da204c43bc83cca6d717942ba53598b364d62937c69d215e19a2696c1cd1a5909d618b82748a8f151c34c4e1d82fa05d470e524d844a3f528cdc17d01b6023a8c3c58722af18cc263509d84ba024284bc55b0b0d3f1e3fd866a9e270ddc9264ec7847e4282755c74505e139e632786689b8b199c89182ec9b4f07448ae4d9385424c0a6b5c2a122ad3546409918a9a67) (ReplayFast.packedGroup 6 0x4134114901aab4b4294019811f09894a263209288ab47416c82483631f5d568680093751b3d2f6602b8128970f2f641a28b86ab3f0d0419d8b82ab3b1d2c40c4105820a041c31c551f8c96547a483c11b120d565eacb9001045a367a44ac8952315566e04a8192ab3312942824cad8cce462c6565597845608d46c34e958c76137c74a53ef83720d72465d3ef1195490e1a89242a9a707cca69559588e21032ac9c5c11419564626d92d9220313b42738c78891b54a4197848d0c8e440435386990be254a4246910109e254a4323832f0d4e1a642a8843d25a9563e2069469219553d60f994f4ab1b08ecac6558982d21422880c48d0c8e0cbcac4958f0be21a6488095910919563eac79591865e05a49d8950725ad563e31b874cab1b10442ec558b817e02f41ae5589891a13c4a945189866e4622ac3c1331e9d561628c9290a1730ac41ae448da1721232880d5290d4e18dc1978169255a14242958529010a107c0c99101003a02fc05354a183e65282aafcb0303e62dd2a83c32f02c2541aa8fc6550cae2eca9ccc65f0d4613dc9cc4ea58d4613dc752448daa3e55e2242c48d090a0352a5cd4b921554f3631d94ff279a2f1aa79c2df29e653fa9e3c63b278d42e60b490b8a9e7136c262811322192a0ea7985768ac715842b145698ca215a240dc5c11505135632a81332522206c26a54b98fea1fcc3fe879b0f461eccaaf53ff8aae177ca5c53a38c964ffa7e3cfc70aed48562868b4a887710ec90a5309a7464c22ac1c39d0991222e2ef888aab03170454a54b98b8252e2abfc35d057e0aec2d84aff8bce177c57f557ba33a11ea7e3c7bf1f8d28a62e08a288c4b03ac14f916c8ad318f416f86b50c4a15a43f982eb0ae6199294fc651253d540e0ad9502a1730b9cabd488b8cca42e444547a58f4a43d2abec22502a9547e197802d2a3d5056a0a8cc6a8870b7ca2154a983e652a2abdc32f2acd55e6197957782d2559aa54d4a9155953dea7b85e30bbe2bd2888d2912222523aabac5570bad55be0f8956ea6534ca4a725529aa5205a419792ad0a12541ca9755738a1a2b6aa94c49d2a5155c6a2387eaaadf523c46d888aaadb07cc9d1888aa75308349d45119a23255ae97982ecaad31cf43755487841a167a7b0c4b728663b32780c1691e012b3ea438ace9deb3d8477a4fbba86615f27b0cf61027e3eea99fc11b267d559e0c88193009e04a29efc11b27bd559615e9352aac719a4857869eaac3043409d555fa68e135409f853aaabb18ec9e6552982d20cbca94555b80a60652aacc8870b0d555ea978508a5af0c9c96b8322a92b046ca4a55298c6e1294a72801b2a515556287850d1669554e060852caaa31f7440b869ca2030d748804ce18cfe1a04670554f88da107aaa6c51318b5552e34087dcaa93143c626554785be4432aa2c68f0b1d52ce27694b2aa87156c2c5528f8c9e4a3aaa0c1c706d154fe34094fe97372e6c2f485e1156d2e6e5cd85e3156143b68768668a4ff4a2c3a282eb0c3a185c93f553d9922178c56d4c8389de320aa9dc2df0ca20bdaa94c1292a5154e61628364aa0f030ca8355378102007ca925535aa360c82a99c51b205d54c63258cacaa5f11b4296552d89861a3c96d552b89de2d82a93d527143d54a61978190aa4f16fc5b553cb8c764f2aa92c323064a020ca8d552389ca2b9aa90c08101060c92a8fc16529c95476060932aaa370b941738032a21b1904886528b8ffe4a2aa8cc3c12a2f0e3c20f531799be178c5824c6998d217842f18ad0a5ef15642fa92f7262d545666e85e31605544ea8985e10bc62b4aa89caff0bd231aaa88c5c70cf5543e2f18ab8a88f124c3119446aa1b18bc25d8674aa1707b417555098bc62bb2a83c0cf03724402a17c5eb285d541632285eb26a144be28d84e3225d511ea2384c6aa07044c0c8550183da523aa7fc65128e153f63b08368a9e3070ca788184920f137448354fb8a36449aa7cc25d05e131a663485e915f953de66685e715f94fae9f586110c3a385aa7ad18b0f5b42ec3fa86210f5953ce30b93a2a81f503c33554f18c821bfc38290fd0d16187417654ef91b64b8a963c5e7258d53b64f485e712d953ae1a086a0a9d307cc0f88a04a847045c0de9422a58f07cc96354e783e607c450754e5864e0c8c15b824ea7d718ec9f554e385be385aa70c63b24fd32b6326864f19594a1e31d9286a51b0b7c08b928d030525962e08964a9bf42e433254dd822622f29f5d4710fd2185c9f554db83da29eaa6cd49f2611535e2ef85e312d553561ce8113098d534e47c82f0a9a3534459c851713015346287851112f5260e59d85171305533e24e94cd80b2015426352c78c824b1a8a2c5f52912451498b54cb8c6216caa64c6410fb91ae635c8666a98f43b44a054c58baa4514465522b868248aa988c5df26223b32a5ed489228a52f2a61c5e70fb93a6674c87c093ff07cc0f889fea98318c48a885b6a96f1d14a5b54bf8c9a51c2a5ec5f50ca61a7294fc2df0fd64a7aa5dc3a1258152e60f790baa96f185c17554b589be3282a59c11b285552c62748bb6a95f07b4532536781e64d9aa56d33f097152ae16f860505d552a60f88a10a94f146c34e54a58a1a265aa51c2df0cb61ad25afc4e916bd4aae2c7858907864aaaa50c1f1140550fea1f8c7ca93f236c178549d8cfe)) (q (ReplayFast.packedGroup 6 0x232632b8f710fc923161c5845700c601f40d186e30f0e104a461c05d239d22e6896821c9157108c95048a587b600c410e488988ba48ea43ac45109a248ea431c0f500ca06e48fe483f81060ad406a45998356489a2a9ce0b1a0a08b46fe4441828a3c8a066c75f01934cf4923406b82264afa012c0251149016e1dd85ed11bd009601288d900b6245403591ab00b501ae26d89251cf21fcc8568663019a0324296806b088213e4099849d1b8501ae26d8925019a032429688d50c9e01ac034851b24de41a480c85f327ca23142db855b0aa6232446185df241228b2220c0690a36238c350405b91b2166448c805b0042005427a812880b7166448c889711b2016c08d84f511ed016e2cc8919112e246c012892500d2110402d8ec3107a172c9c7405b8b32236448c88750ce6016c431444191720b7c47388892231016e17f805b124a033403293790a6a06fc0a28d2f107e0ccc96f8441032d21d62cc891911b201a40338e7f1d0a19ccafe88628b3324942cc8875115516664a288d9004a2494035806900ce1904468865d05be04cc4a7805b0a3613d4482849502364da47428ced1d1239fc3cc86730d6a154c2cc85b31279253e4688133019a0324296892500ce253c1828f5091a32344492960900b5251646c892500420054094894509ea253a4a2c05b1289352e32a8f710d41252e8a3821691ff019c0328f1091b323644a548f582d218dc19148e3ab56406246cc0cd019214b4a2889151a96019c46c8f63028a3ef246cc4e5124922be28787dc841f083c2cf488991ce0d0445c48679ea23d9c6d94855a0c2166c82b478b82d2082e1978322804b249410584ef019a0324296945311122494105862f11fe009448d90ab0fea1ff439e87b3224e215495688e30d061d7c08988f4804b082c47f94530c9219a49d187f50e7a00941058663019a0324296945300ce1e2c1a288d9060a219a3c5c0c90f1600840b88f5f115d009606680c90a5a18bc281802500420054956944f083d3d7e06680c90a5a22243178025002a008c3af8113098e0ed4ad848ffa8a6249410588ff122a192424a850d29711e2e06680c90a5a1e2a79ac11d117924c6170831091eb131c1da83bb11ea24c428785e5278d370e2718e790ffa1bb43fa879b0e7a4da44828dc30226045c2638855076a0eec95688f51262238c28785e50d064f1a6e1c1530ebe06fc47192ad10a922b617182f69113249444b80cd019201ac03380650a5a22b428d888911433d7c6e181451f7122264928897115a146c06680c90a5a082c271806900ce228479a889702662222450c06b00d24f9445095ff0b7216c42f9926eabff22243318813060a56aa9f2c59b27c956ae03382f31ea1082e492820b1156225c43ac05b0a3622b2105d5ff128a2494010801500b621d43388129041521d6b04865f00d2008400a887511ee4e3c09484eb02363b1243ac06900ce146cb0595ab127a44ac43a55ff924a01ac0348067128a016c32f960909ea245428d960b127a21d410695ff1e65582e03580690a36134c267893d10ea0834812494f929e146c48c56099172146c46a56078ea20c3a40fc141103d581634182e10d69580e39e868305c2511c35a56019b0e166c6d655fd80ce0194afe8e8eabff133479755fd845a3472afdc7f50f3624aaafcc5ed22ae1632afbc3bb25a94f1614f93c4abaf028493155758bbe55d2a7ec6a70a9d3b362ef8ecca56317ac95850cf8372433a84ec0dd213953e62f695d6982719fc60946d180be1b42933c19f24cd457e2cd915f26b1098ea7c82618d0a098413194fca9f31f743f4876121fa53e41b454c38c7a530aafac2d1059e035299fd3ad05c24cfaaf9c4f10a9957c61248324abdf045c70b556baad656eaaf6ccdd0bc231b2af5cee31b6205047a7481390262502af4c07f010a1122af3c081010a1422af2c33906c9578e3178631022154de19780c3018a0d74a9b55e181da029aaefc55d0766161aaeec333032d576e2f095d98a1e4f1aaebc55f03ea1622aeac1970326040c98555bdab7a3112ae9c51b22e5548e11f8266a13f548c5775077a0ee358484f8d28ab9b0b84ae655d18782112aae7c25706c9304e34186811825571634d8fdca067020404183269f9f1a440cb4e59810a5712727c1b9064538e671c90331cb2096c7eb4e399c72095c12e8e4e9c7338e412c8fceab9b0cec18855cb86722c52accc1672b3157261568250ab8f14b4283522d808248b293ac02d24e957161c78032a7c718ec9f14f119e223ab469881451d193c46ae18d4902963c42ae1c13f028235a2590cb211555091e2e982468e7f1cfc17555c19b6241241149016a7d319049f455bf8576086a95ac657256956f660c833917ad56ee19d8366ab73106c22155b7a0b641ec34d907eab6b12940b395b12b67553c28455b18a06141420f816721ad56bea4791832569567e0b18504a673192c99c92a49723567c5c84c05980a146c5fe55a18bd209b28e5c1c7234928ce5188a4106722942513ca332396289a9bad5a11aea4dd47e055ad83da46125b8c10d0c712c86590823f16e1474e02991d2a84318eca1055a1ab5a5682519c341068a28caab1c64b2ac549be325926e97232f841a28b90a343405c7f082251b610c4e19d911323420c4aad6c22f0446361aad5c90509ba246aad4cdb52b4f) (ReplayFast.packedGroup 6 0x537ea6f8eccac1f1a247b2c5c11ec95836288850d1399582e1969609049654d2b04c03302de5492affc4190a52140aafec5ef059e57d42428419088d4fc62f683c527e157ce14995e181de0292a7ac0a1065a05a40c954e98a221f72a6dd2030705521e2f287aca6ff4dfc5a3542b84920c8274dc6511d36523a925d24b0d954fee50e8b5d03de2a929dfd4e929b62ba29c2c62105d54dfe0f78aa0a41f179c90752738eda0e9a21fc7750ed903c6205840d01e210fc93949d393a6046c4c4493d927a32f299bc5c1194903c607880ed081944ee075913aa63307c444a53158cb6521a981c51522194b9e32390c2a58314249bf8502a41f07cc3d6517ba5824f827e6cfcd0b6d458e12590daa013013c0554fcd85764d4a7b2c1f10f593d3e2f685889e770f042614e4f868a19442df88ad266e462a6bfc1b31c9d22b610688ac92433cec4908d7e9e773cec11482251fb13cee7e6822f2011359e07180e701d6359a782c53503913ab634b81929d3b00c4014802300360cbca9a4e938c96179ca7a4e15808e57826e4c051259527f655f8a9b03e227f26c1c05709850c3e1a282e3061d2f7e02a90e1024605bc19144bb88ea45ea0fecbdf03fa12ea6a7c5eb0b1d34c608181070a092f7e0be84ba971b05f40ba8e108737106c1cd4b67987a2f7c1a28b8c951b117c9df40d981b201c2510c19f01d21b8a507c2b904a51d3e85083390e9d20a64148fe5209a088c80d4829905208c4113900090533f4c1158fc089af188c26b47eda70a21f2398c63f0a2a1f72390c6a309e619d2386cc2927f632ca363c6c71bb91c266f78e9d02ee3ab2363ce9302ee3a8a260cde71bba37a422f81cd070e457a25dce2b02ea38520fec1791edd02ce0fe80b3152510f65448a2103e6283a100c1ed03de2d9a0fec1fd04022a1a163c2c7161e07b455a42c783e207bc54c42018b762a320fec5bf0b82332a059ccd30b7a3362046c1fd01a900fe1148e4680031a9c1b0852f0c8e021c06d942b097634c426085510a9a3c14412820106663bc434c84ff0002110401f836f1b4a483c8b186d3045e08c438581c9033a57ca01fc0db285634c42608f050976080432386a706661a642a680871de213fc0008441007e154421e83610a5e0dfc1dd83f3016617c412a808d0da61c2c0e4819f033a3512059c1450d8d000635383330b0a00041bf828303f5000641286a70aa2153423380db06c214bc1b791371b4a0b1c12a827900020724059819d22f61c2401b81510e6208a479947099a7e34f40e88d4f21ba57ca000c27904aa369406d87090d9e00040468299053600dc6c142c78b0a10f42f840018e1a1cdc38486cf0e0e369406d807704aa0234163800100de0fcc1ee8dc9028e34f41158d4c840350ac69884c11e0a12ec1b0852f0c8e080412a90d90bda1c8440184408e6b072438587348e43036c01f808d0d9a1b4c390870b03920664059819f0336067469b810302560c2c98187ed02a23cec18e8f588fdb351498c8d3e840350ac69884c11e0a1fb41008440904b4b9c0a881451e9d1fb63538d31098215441f9852f06c2036ca1584bb1a62130435385510a9a3c143f6803f104a096c07b8829028a051c98a8d9c90531b1c98a8d3e8d8f0d840a88f651e9e08cc1b780711eb21b1c0cf95fc904b036c4128829011a4904369870b0392067c0ce8d4502a23d623f6cf050d4e34c42608551097650ac1b0852f1b4a1fb4100844122c608bc11895f387e63532100c2011a611fb606d942b1a621304782805709760d84297819d03921c24367920f0fda11026d2cda502a205147a34da59b4a3502220d5f302a211028b1c0db241e458c36980b32bfb1c2c0e44da5828e3692af9cd7b028e34ea6e4cd491b8237240ce84570f6952e608281229e0b1a9c69884c123721532778c333032509360f0824c9a6350ac3538d31029a13c42a8854d1de23c4277fc02d027534c635394b90d4e50ac69895f3028a150477881511d1934c6af985411de234c468ec1471a393bc62a081b7098a128409c4d599dfe134c77844bb8976130402b81732856516402b817702e6048c0808d379ab205440a38d369ab335640a28f04897712ec68fc4f1098912eea15817d02ee1a9c25d854d09fa347c0a88e9cabf7118ca8b55b18822140a188c2e3062156be554875f158556ae0d98170ab4f06dc09e54b989e21542a29c07b00f2384a89dc29f22764f12a28c13f1bc550ae353942aa89f0fd42a8542b87ea0fe42a847738ee61b5a4f1c04b03fe07e42f685869373278c0e389b8a7cb1a8c2a853818ab6171c2c4537983b60ad48a8533da75e012c05f90caa59f197c950c21f019e04f294fc0490251489e235839107b547f693c83cf239f0034008915ca23308cc6924fb9856647748624f718bc617f27b3c38f2a9d14e623084550a713d7e15e821e9e7b046c9c04e8986561414284846d071e490ca924a8389da1454a7047ad8f5a184c54147ad8f5a199a705c11d1b871454a1546bb8d7639e2697c641253d3416227847c99db044c262469d8c9a17d434e494f8c66141428483992a9d1f863f09112928b3cf412d8e0c927b30041a28bb6924b4294261491b8c76145c9f3491980b2396248ac437259d241626f95fb2549239e03695972b4d238e32b95ae91b3166c2ca906a91ab2a3c468c5e114b5)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c2e185c524c218047b8911b08fe143ca618805102e1f4c96186dd06861484892451d853e03ac39c82c90b261144031800d0a3a0f4c3be87790fa21ea43c986dd0b8a18047b8911b08fe0d0c290850f10111476006829f01d61ce4164859308a2018c67387cf0f261f7c36e911b08fe18047b8850f0a3a19541a191308f9f0e1c6f38011000e0a7c0758739059209542c986c522ee1f3c03882130b86340c6ee8567009a48146ed82570f0343c46ef47398b260a7c07584510e661cbc39c87790f021e5c97e83d30c02446c23f83850716146c2108deb1c3b553c6f84dc7a5f6375a6e1c1990279212e4258df31b7f089c9018dda90970fbc6f483fb1bce01ec15480610b36117c1c38dd91096379420083cf1b7e37b26ddd2af12611cd68e38363033e1cd26cdd53925e6542a607c5e70bca2b525e6c4ed287d07f60fe8e8096cf2d9c607833917992f765e38c390672302a5c5cd9b17160d145ee4d9b86820cec5be4b7f96ce0d0419d8b7e9b333ebc6b081491e192e465c895bc97b72e241a28bda9b2f05240a781511cf534461968d109b2b365412d82571c0136566fd82591e3525a66ca89690236259a6cac11702322a826c9cd931de6109c6f64d938856108c6f54d8581ca487c6824d7588a24e226b9c01b014935be02c83c69aaf108c68285d3082b1e443c184149a0b108c6824d55855208b48f64cfd8c8633f26a9c47307b5344e6898fe5203608946da4d139a2608b41138d749a273f041198d869a23436c0d88320939f273c08d8984807f00fc6898d1104563432689c22d046a38fa01fce5b007e346a687d5972b5130967d1937d1ad92fd608d811913152dee4aa895b9f0608b46ad49558466089c6ae494386760d045bd49339266071c0df8954926729240de895a925f212406a485ba206216c69a82291d912486087817090b7216c1158d24865324844998329125e248449983291ae524ee5d48bf50672309249cca1513fe292a499c921046208cc1138d84925f08ac6b748ef8666049a473c11d28fe4432470c5150a2e312a469c3dd0b0d231e2b590be918b193c74a48b18a1e1a049e348a98a2651c2448c49509be12ca43bc11d2605007e00f88a890e7429c88390a08e133874384485387764b6c67a401f803e20cc03f8027002e02040948903031e13b408d8dc310a521ae27892b88fdb1fb4948486980fe020c34786910525216e11682351d81007e00f8849818e030c04280812b8d007e00f80c7005625249cc83da905f0cac81948238c7a2242410c5ef21851bde31886350b5d10ce0458432824b0cc419581248c1b3e940a28f488c0f1974099933281130b84ab5401f8112007c4a4424391623a42046ce231ed205e4750401f803e090c17f401f803e030c06380b9018a023412185b9018a02e416c88e710e5090e2dc824305f2210c3034243803e030c06380b9018a16e4046807f004e005c04180290102365c19593710c6243e441e836f0c1a48a4091824303f20ca4435887710d2216c41185f5022e3a7a194c22d046a08cc7df424380fe005c041802905161bdc0ff424182f23892044c5b9271602249988089118e020c04085b90482181c6b890db06de366c318883d1275090699d8089918e0224120824306511bde03f80830bda4932194c0c50186181c1aa42438482022441780c7018a030c03f808106ba48946cd832b126636544349229045621246888d5302ee357a120c089018a00a42dc9151018a030c041808121f24dc205bcd0f016e342c12b8d10816f096412d8d72811320bc042807f00ea020c04085b9272e231c49c882111a6250c4778329125e3db44708d57067235546cc8d131b7636846a282410486037422b838b034603fc46280b7229e1bdc044815c925f03140418081064a24bc34b94ca865323bc46980c5010600a4040893b0436364c47083290c6e579a6c9cd570672165c6c44939905e231c6c989391b370314063860d0052086cab78dc69b27031c0628609283d355e04180811b36364c6ab556f8b2e3652a65d3af12694e5e03f80831b2e04942f6833105214e2e05c801f0186031c062808d0c1216c2926c32d052143e63189396925f16c40418081065243e4a65490f9bb615cc6f3482f905e231e05c8017219520be417892f0186009c00b80291b2a165c463813910d207fc4878133044e34ea8fcc3452261365606280c70c160314014821b1b2a164c49c490f8b2e243a417c82f129145863bc83ce9b7f1dfc510482f8b72197c06380c5105e4e2a6dcc0c7018614b26cbc083010234526b8c08301020cb41924d1586560c9222cc45923f24d12687cd0f1ae209746cb492f925e34544a44d93861a36e268ac081010a031c06185b90cbe345433b86a32b8d34ce16c828a9a2b197c2c880c5010600a404085b922a216cc31a8d15249a0be268ac0c5005245446c580171b7e020c6cd82271a2a45846b54d158106366c0e880811aae01fc68a80c50186096c6c98245061634ca497d56f125e16f44394dc79b8e16546c5556f90d2031400b80290436362c1138dbf83fe35da499c0831b3602146df8dc70ba6250ca0f8932a55717ac95553f58bd6161a8abc3c122ae4ac25f5c6810bc2145c3ee49a58bbe55ba30bcecd26221f0c30b93f493432fac4d2850d13412fae288851517d5308661085111361) (ReplayFast.packedGroup 6 0xf4c98e85910c1637d21e8c0e11bda11443008ddd00c2066418c8def1bb203a41e884d31be206e40d98de51bae0a9c03c86dd0ef205144afcd030e33100c1fc8df32436379a1e8c0e11bda376407484510c02377403081990e3237940d88dd700f20f444af86dd0ef20f4a4afc6011bba034415482a11bea475c6ef43d19bb2051468183191bde18041e88ddc8e3303846f68dd908a203a40a28d03063237bc3008ddd054e002c1e8c5970e710c660a38dd881c318046ee80e11a06354c6f983d11bc236fc6ec895f1bde0c640a38dd486330f446f080e11a061c646a98df30c0237740da92031bca376c15381cd0632084a4afc0e107fe340a38cc7190efe354c6f980e11a0618046ee83ff07d20fd46f78de91bce165c9ca84cd09a2369c6f843d19aa637cc0708d031bb218046ee819904560a6c07383ff07d20fd46f78de91bce165c1c391fd12be117438c8df10efe06dc1e884d11ba90c662cb83189b4f06dc6ea4d5381c2100468140e181c237cc1fe82fc81c3354c0708dd89aa7369c3008ddd045a06646a98de90b2e47f473dc2a71bca06d43d44e3f83c2094a6d3c7df1be211746f48d5387ca0bf24afc0b50c0237742cb845d042a37c40db81b91baa0bcc6f247df836e1ea2359d2271bd5180635980cf0c011ace0679151017a006c8658dd91c7e37520ddc0bd019e0bf468190cb003606ec8a88ddc837737bc17e8d031bb2051c6ea81af1bae01e40c780bd2196012c6ed804d03320a9c0e686b31be6243c11387df22ba06ec4ae954312bd1f7e17e8d03017a37bc8658dd9028e37540d78dd7054e1acc6f9801d01a216442cb83db1bd11ace0a88d0307f6379c1f784011bd237b407486b28007000c17ecdef02a23762001cdd9019e05146ea80030c023772001c2fd000637cc0a28dd507d637a4070819900ba06d46f282ab035e375c03c86dd0ef2354c1fb87df079d354e2cd83eb1bd1000e6ec8151000637ba17ec4611aa637c40db82fc8007354c06780031bba16b43008dd49aa7117c22a8de907ca37b2001c22d055206646ec80e1000521d613782d681cb039446147a99baa16b60a28dd883b7432c681402983b6377c018802900460a946fa87a9247e37c42698de90b5a354a3d4c2991cf637823aec46d1be1180677f91508bfb01141c3845100c61e4c3bc887524760f3c6ea84cd0b2237c411081b71bbe01ec0e786b101f604e22a0c2f323ea1c643bf84d127290ad61f68dee81fb164407e8ded056a377c1578de1057a37d402f8297264e1ea430080d3019e1a6c6f8852d0a82369c6ec40fd856a377c03d82af1bc20af46fa805f052e03ac22a86e30db61d7437985fd0c02174c34d8deb1be213fc6eb80fd001f0c340af400b8352017c17980090dba45648bb800f042d0026004800b204d0b2612b82c89d0305146ea4b718272042c5b84e7b9bb203cc71fc1451a05389691a8df49c47134c2e14e1d88aa37b26e3cdd91b870fb46d3c1471bdd35561f48dec99d7019407980d499cf01ec15186dc951b0a6c1508de123e6377a166c3cf0b2e37ca0d3c1ab034e0b32431c0390f9d01ce0e98ddb03be01ca404cddf1bb6378414582571011077e0ef81db1bbe079c0798de10516095c1f783e31be6162c48788098462281a3efc3871bcd1f4e2018dee8f9f0394038478181d611fa39cc4031be51b669d78dda8a3b0e2c1c48de907c6379a1a1c07b1b4d0c560ce819b059b371c6ea42758a4210046f982a908be166c31286d90fbe180439980f500ca0b048fe82cd03320d0c6f2851d062a37c48af846707164c1413a8dea8c4b08ac1148df31a0610c42008dec8863166c22f80eb059637cc3128d03080637bc6ec8d750f261de41e783d3071610c42668deb0bff17fc6f846d98b36117c3bc9177079e00449ac462581d60aa41148a8c84eb37846ef82a104ea340c0718a8c886b10d4afd42759bc2377c15081d10b36084c8bb87330e3210046f982751bca43446ec42758efe166c22f82751be20ffc6f784cd07a5148e07381a104a109d613a85ff1bb109d62cb822b00f6117c13a852181ce376228ec29b0456165418a82130e321e5c3bf846104a21804290852308fe0f4c6f6831987d237a218ac5950456007c14d80610396002c00281d11bbe0adc127825304aa0c741648dd70e661b140388d03062a37c423081a704e90c5615b88631bda115428e862484a31654115827500f601e40058ddf1bae437418e82b704aa094213ac29b00c24574696916d039607446ed82551bbe09d497c90f306325392001c5951aaa000c00583148bff066c27f8dd68b8704e46ea451d8346370c6ea4431871637ac1c38de7000e00341c282cb1be60a7c075845100c61b8c37086d90f2e1d74393842108fe10c42fe85ff0b22166c6ee851d1be213ec92e8ddb25fe08846ef451d81d611fc14f85310d3637bc6f283f90576340c99288c3045e376a218c50f07160e1c6738ceb0bc210c2165c29f01d6114403187390a3a4f1411582311bba376c89b8dd91bca067c16592fd070a00341c590c70db237ac29a84211c390b2e39c851d278a08c46ed8dd90456377489b8de5033e03ac14f82cb04aa114403187790dba01ec3c0451d8a3a08ac1188ddd1bb644dc6ec83631bc9147639c8593053e03ac228806319ce33ac164851d079e1df43bc87d10f52)) (q (ReplayFast.packedGroup 6 0x14840588dd5057637940d480fc8347003c6eb86091bd213fc4088dea80230084013800301ae09fc06a84671bd9002601680091bba454c6f280091bba0c5c6f08521016237540d5802d043a03f48a840098162375400482f304de3792004c0111bc218246f481a31bea166c12280b11baa06ac269803901f61dec004915884df00446f086091bd2068c6fa859b048a000c2d48de2848b18246f480b11baa03ec15682b11bbe379417985ad0b31068e0088de10566057c0d18dd882bf003c6eb802d00f6057c6ef41a3802237841598297016237540d586091bd2134c01c80fb22b20514a2882f31a0609bc6f24011816237540d586091bd2017c01c85210422340c6ec80111bea068c37181470efe069638c8dee834700b403d8ddf0346283a008c521016237540d586091bd2134c01c859b0c4a00420d1c00f1bae18246f480b11baa03ec185831d1bca0bcc2cc86e724d9057e0b78252802349e48e783d4801f003c6f28027048a37840af8021000614840d180111bea056c017801923ae069205ac7391a05003e1228de1001e37740588dd505e602d2122c0111bea02c46ea802700060acc14b8415034700446fa80b11baa068c03c86091bd2017c01c844d08de11d43718deb1be21dfc1c584d3079906961af951b26e102d60af8521005a06943b88727016a377a0d2c6091bd202c46ea8021004e000c226845101aa37b407a824482bf00446fa800f1bba02c46ea81a3007203ec15f82b91bca377c18681a502bd00460078ddd016237540d186091bd200e42cd845f002211646f08521059a1ea468182f30df2379222cc0110c1237a40078ddd016237540d180fb055a0ac46ef8de5061a0bcc40687110de6057a008c6091bd2003c6ee859b0162375407d8021004e000c00880d704fe14843bd80d51bda3784179846708c637946f18df11bd60dbc9108458802318246f4845f001e37742cd80b11baa068c03c805f00721b8437191470efe1ea43ef8de10c4a4d64008813307a91f7e0588dd5001e37743d48de305e637943048de908be068c01c807900be1b6c37980fb00060dbc1aa830b02bd1ea63048de908be02c46ea81a3007201e402f86e30efe1b848a3800f1bba166c3c3d237042d1dee3048de90162375407d8021004e000c06b827f01aa37b423384631be21dec6f5400f801e0446016821c801f00b48a98de5022237cc2d0800e8e4f02c46ea807900be1c9a3b8c0b11baa01e402f830d0e4f499c6ec400f8c1237a46fa845f016237540d1807900be00e407d83171bc214849bc86db1bbe1bcc0074111816218240ad85b902220af40574111abc61bdc2d7863302211be615882b71bc2377c290822906851bd60588dc71ba91ba61f48e1c842302c43d440718162375401080270006490407b8de523ce0bcc6ee400580e2001410846b3833a3762304c0b11baa371c12245ad8dd24d3220acceb04890c5e15780ae848b16b468141a58df21c4c39386f522ee0744179824504220b140d241db8452076a166c43104ea37b2150c003045608b46f08ceb1a050a5e01080270006035c13f80d508d237b2127c25326ba093a05ac30b04a502c6001813c80730a5c0169151007102be016915080730a5c6ee82a91bea18246ee82a71bca0a5c001835f055237d42378deb08e637a41c584751be2008420a8ded0542377c14d8de1054e379405a80b1015e03ec0178019004e0c2ca8d831d062e375c9a286f50df61de43c3919b1bce4e446ed81cd0d6200e468183fb059910561548df5000611a454642b588aa11dc6f58d93056a174c1c484148c0306848db45fd88aa0aac36e43d188be166c1e743199bd20c642c885930b3637cc6ee8403265a37bc6ed85fd21bd0c666f4838708a20f3c3bc879321bd0bf66f38de9070e1144031808504fe000c23683191bea376417e806501e633ac8f391ef056237746ef8de50b36067c8b08ce685fb0bf46ec43199bb2000c23682b319d60bf668181452b4e375215ac27f08ee37ac6c9844f08f509be15f824781e646ba0ddc2b322fd0666152824681c3000c14b829f19d63782001c0e11bda06642298df100061f7c6814003800637a415a80e11bda06642298df1036e0c646ea41999bb2066468181bb1bca06d41378dd4837706646818dd9000637a41378dd507da06dc0dd8df084df000c6e18de8833337640cc80791bae06bc740419981c237b413f826f0c0237740cc82fd1be608b473d91ec85fb000c6f483eb05f909fe0748dd884df16440018de901c237b41e88d031bb20fbc1f183ed1be6379c6f7853704fe000c6f4922701c237b43008ddd00c206640678deb1b260e2423d87930f1e1dc43da88ab05420a6c6ed8ddf1bc20754137824e87a30f443008e7b1bb90f462c882fd000637a43008ddd03320fac1ef8df31bce08b401d88c304ff01f4359400381c237b43008ddd00c2066406880cf08a20f446ea81b5035e06dc6f28dd71be23764153807901d21b743bc8da71a06354c2668def000637d48e0827f079e08b41c38df307ee379a001cda70006340a6a9c6011bba0f446ea81b51bca0a9c0cc81af1bae01e40708ded1bb203a403084510dba1de406880cf1aa5369e0708ded08a20f446ea81af1bae01e40cc86011bba01846ec80e9036a379415386dd0ef206dc6f880d1019e1c646f784cd1aa7) (ReplayFast.packedGroup 6 0x7c6ec80650006003c0568de0801f377437a800b1bea02bc6f9801f00ca000c03080d508d2003c6f64061815e37cc11586f51bd2165c0058df51bb20ae415f8ddf1bca01846b540b58dea37a40058df5015e37cc00f8dd900ca000c056c009056602b46f680d51bd609fc2288475071637c41e785350ef21e4c23d930d00e70134865407180163d7c6fa4061a2ee1ccc868400b815e37cc00f8065000a002c2c885950b2637746f482211bbe0fa46f6827f08aa01846ed804b03a600cc1c2838d0722379c6ab8dea80c302bc6f9800b0b2637a42ca8ddd0b22018405f81df043501860578df3001616442c98de907d237b422a827f0b2a37741108ddf054a007c6ec800307c60fb46f38def0a6e11fc15a879508d61cdc8f38de104620b22005c0af1be6002c0308ded07ea01c46ee80731bb6089c260407380c237b40058de908be0fd46f38387079e1df48a380711bba0aa405a80f504ea37840398ddf1ad6212c6f18dd505e637941588246816b03d40578df3042a4d3411582271bbe37846ed8073855a21d2038c0710442377c0578df327564e846f0828b1bb608c412b8a0880e3002c6f4845f015e01846f683f51bce0e1c1e7877900c617cc6ec8005000616c403881391baa46349bc9137033a37846ef8de50a42339a038c5f3015e002c2d880611bda0fd4aa19379015e37cc0308ded07ea243c6ed800b1bd2117c6f38387079e1ddc39180f5003e000c6ef8809039e479c15784631bd60b5c12a819880c301c46f7800b1bd202bc6f982cb1bc209fc6ec83f91bce00e418c87791be21e4c17e806080e301cc49b800b1bd202bc6f9827f08be018c00f8dd91aea1e4c3cb8779079e0f4c1c584cd1bd637c4038846d01c21b8a039c00b1bd202bc6f982cb1bc203cc13f845f0be6007c6ec80030b62479c0398de707f237bc6ba87930ef20f3c1e9838b099a1d746f54073801637a42f980af0b6237cc00f80030596378407991e704fe376401c83190ef237c43c9846d00c334146f5400b80160f6400584651bda37642388df10a6a32fc1f6854a801702bc6f9801f00ca001400580611bc208ac1188ddd1bb6012c0e98033071a0e544f14061801602bc6f9801f01c23764032800301e647bc67591e71bbe0ac46ee807b03a2212c6f280611baa067c1f482f31bda085c13f91770bf9002e0578df3003e000c0058ddd00e6378407991e680e7002c6ee80731bb2454c6f2819f06c60fa46f684551bda21c4436913a801702bc6f9801f01c237640058df1034203f46f281111bc2148405a90d08223002c6f88dd9034211840578df3003e0384032800301e647bc6ef834304fe355207ec461015e37cc00f8dd90006148c6f082b119d5002e6ec8315015e37cc00f80e11bb2002c6f08521016a43446f286e904a102d603080af1be6007c03280050e661cbc8bb927704264d6c6f581cb1bb60e440258032801702bc6f9801f01c2019400180f323de33ac6ef82b11bca02d4179800a816b35ac388878301fa04441a780b482230d846b587110e46074419d824481fb0e0405acdd709fe37ac22d851d102902c614d84510b2e1e043c9877922ee48e2057cdd9016237540a387d2815b11bc1598cea80e337640d085fe80df37640028535236637c201cc45123ed00466ec845108ea37c429a8780801f37a46ee829b00c609fc2268005000610c46fa846f08ea37ac6f8807d0716069c36e87791c460f32005c0b11ba9002607b81ba800b18246f4800f1bae001422e8457022237c2002cdd9000a057c0048df1002202bc6ee86091bd202c46ea805f007206740a286dd1a06051c3bc81a4800b00140578ddd001237c40078dd70162375401c80fb09fe37ac03e806f001637d415f8de50352477a005c06f001e375c0048df109fe37ac00280af1bba18246f480b11baa00e42cd800b082e37942e982b71bbd01be0698005001237c40588dd501f602b413f85211bda378403882b3055a04d46fa8ddf0dca1e0c0d14005815e37740048df10c1237a4002827f0a4200446f68de101a601c415982ad1bea377c2cd934d121a068a002c0b11baa1acc0578ddd0c1237a40028de500de0ac415b82bf1bc2377c6fa807b03a2166c312936280df076c0588dd5015e37740378de3000a37943048de909a237bc0048df1001e375c02f803900061b6c39180fd0412081c05a8de106de0d6c1aa8ddf061609168d3825505a902d6114822b016908260578ddd001e375c0588dd500be00e4016834322ba377c0e6831d25f20d6c6ed931304aa0d8489e8de081fb16442cd8e2480df00246f880fd048a37d40af847523820a5a002c6091bd202c46ea84d11bde02bc6ee805f00720bcc07e815f0dba1b6c3bc86c522ee0a5c2cb83cb1be601bc002826e80df02bc6ee86091bd202c46ea805f01f60824357806f12bd0a5e0588dd50072017c36e91770ef202bc6ee86090f0e37a2137c4031a0509160578ddd0c1237a40588dd500be00e42cd81db0dba1de48bb878683b700246f8800f03b6375a07ec0091be2003c6eb80fd03b701f4088c4ff1bd503f607e8de1017e02bc6ee80b11baa017c01c80190dba45dc0888df50572377c0ed91f4822318246f480390b36189410a40fd815e37743048de90162375402f803905660ab46fa8ddf0b3601ec8a0934c815f02bc08882af1bc2))) (q (q (ReplayFast.packedGroup 6 0x340e64885e1189927b67f090490446405a4b2c96513d92a3606f8a8c99d7156498a4ce99376045c5974ce7917a31ee39d854d215a5612617c5e116792fd65fa89d5022e2d3a610cc110bc22f9a5eec5df0b852e2e5f385e518112706a7c955891a70f9c469499f933e26f64e089bd068a263a546c425089e1c3a4e9c9d30232045c5a64a09ab962c8a4e7c50f0a2e27924e0c33b067226724daceaf1a4208d475349b19d5e207c78a49ab8a2a047499a495f9842145428689b492b732542868cc6811306f4044495587fe112a2d0c5a125492456a038c2e921f2fcc4d5811d163d243666f85df19a923a65e185df179d0a9e09f8f4885470a9c1518ffe918733149ec89f28ff3079c3fc48ad82ea56ea455c9eb16ca321c4e08cd291132e2c5ee4137821604da43ac3450d4121c61a287e490db547c32e8bd68bfb17942fe45238ca6148a432c0e91ae9212e32a94a6907f178ca91482b8b824c623c3c02d0f0d12362b3848c904b13c496c481b8a2a4a4a40ac2292635115e22b886490271a9c2a6481188a248ea406c07f23d5036601b80d89013118c48a47ef88de475a3efc4cd11111dce034883e805700ac3b945498d4615223e9c07728a51f3e31f928e8f63190493f47a98c764a2a3cac63f28e51e1e00c95b48ef7178cab647778286570a3b9c0172a6d1dc628a89ca8ebb0caca92473980aa4472399c123024e015c96a436d86da0dcc34c42b985724a0a397c5eb09121c9e1db84428e470aec10f42b38cd61fd43dd87f70c764faca6a82b28e33143c1d084e922f51c4619c86248df354a42f793508deb0cdc48e42078266081a379c80522e20c42374c65b1159086e10d932d0abe1622373c51b23f11b9609986ae8dbb1ec473c46db881e488c20646d98b96210a359c4f525b11abe1a282e31a9516be2ad936f23c616ba313c1c709d620aa312c2e312390436080810d09891866353833325ca06ea306c5ef25cd182627895f68bff156c95845fd8a2652ea2e1c63b27cd16b696a8435253104c62f79296825f04c4097914e8b5719146e645a989ce561a2d3c51502324edc44845a1a33256ea2ccc1331c0515de66c85f519b915d63068daa8a833ed47aa81451b6d148e2ac85f50b3d14860d0819f102509b60458517216e09b228ec1ed03de2d92260c4ed18f50bae1758d951bfd12c628b90d488fb04cc17d41538266054a235d379043e0aec1904469a93e4b8a22cc35720b511367c78f2b028a361a218c1172a8d105e31f92a6882b445c17b43d98ca20f5631d919487a707c41c043cf88a211f21e5c04107461dcc04743818c821fbc34587bf0e8a0e021cac5e703e61eec39e8381a70a15da0abc05f00ba055a1aac4ef25490d3e08d8ad686331744b0342bf857e06e418c81b9057e05a41af4343828a051c68c43199de20d7218bc117023626c218ac5a11ebd0bf61db8d4e85d7021c6ca8f1904ba3cda16bc9cf0232045c5a442cd8d4e4522165c0d123e10b260c9804f03210ad602a805103290ace3f486190ae90a961d08f608543480491283208537013ca3e4297809e02920a9c11702a655a445e427f8a56567a13ac627216909be274928684a309441378d5f044a3e32137c22f04463572128cf851ab608a47c14247a536162a122c7bb0e7a3ce42bb4217842e09144ad82470a6a35e2123cfcb045a35f2122c9550466089c6c885351b19085e10b8f8b1ff214d47f84217842e09141128f930a6a40b2122cd6d0a6a374210bcdcb205108561d0936a8427186485d42118c2a184428a92a684130cd40c842078cd6054c37687fc83bf00bc00e812283b7076c08c811b130d076e4e88117169500a60148e5b1c76095c72941d193e6045c5ba41cf8d1e1a5c1bd41cbabd6072c742814f1a85072e0a481431a5106ee353833306f906a64128d98834f127432592c5098e136c1ce94de834b0b7caf741a3a4260baa0ccc5ed0b19057e31790ea826b4354a8040af865e02ba088c34505c604cc273933881fb08fc18740e18b8229b205ac4950742144c25840afa55a02bcac440b185be3cf43fa90aa815f35fca9740ad903632f2038c1b90a5901be2f7952880c3049c83b404d86660dfa014c029206a096c7ec402984ba09647e8401181d24942007c4392655003601d87ce801700ec6c24005a6f24634149400380060844681400380c216440068003016a3782001c00d00c2164437a8de9001637d40578df3003e01940028003001e37b423483f501aa379c15e82b9057e37746ef8de507fe08ac6f785410b85003e00680610b221bd46f4800b1bea02bc6f9801f00ca000c228800f057a035423780111bd61e4c1c59160801b02bc6f980bf01e637840378ddd001a08c436c400d80c2002c6fa806f1bba16ac2d3800319d200345b88dd4801b01bc6ee80f31bc203d46f686f51bd2114406b80610b22018c6ec8065000a067403887810f261e543c787790e6e0f3c01c83d321a200341c58de71bca1ed46f5804d00523962038c0f51bda03046ec80030a5e14d42968df080df1bd46f480af1be603d46f6845101e6378406b80c1017e01842c8801f1bb20a8414d806f0161018637a8de9015e37cc00f8dd900e237742cb8061017e030406b80f301ea0a846f08ded01620a6c228806f80de23a48fe40618dea37a40578df300e237742cb800b1bea) (ReplayFast.packedGroup 6 0x29842718a6281c3522c26f84e901c130e68a58408984f291c2e08c2694a329442e08c3894f3329c2e08a78a14b14b40d98508a1433d340a28daea12b0a346df82909b07360c262500b8a2652ca6f1c739098d13066f184c0913f1454a594211823208422b5c4e721561fd43f9873d0c76227c805856aa1235664ab3456ba30a15acb024f0b98f22d5c7858bfaa11f13bc2738c9c84db17a4136508d8a2a4aa2843c5290a0657fca7e841d28e940d6287850d189133fe67f9470a06719fc3408cd0a053321c8169029197140b6b06851513c140a633184e91155409e19a8fb78142064a785c4ed1e153d6609982e3068a3d6448e4311868a42b48b883110fc9352e0998d4a9eb31d24464875106231464188815b27053716353804c902704746e24619906a18644094eff9dfe35426decf591b7a05147db50238c8e4302805c49319d9054e0df84e502a53fe60998f529e0f34c43994d5b8992065c02992f4888311046ad8f8902923c1a6adc4411ab53fc692f837c8ef70b843bd4fd99e7e3c741178d429fa34b2c2a84fcb860a3c527dfc8bd1f47044c9784f93873a3e46a238d2e9f1b0ce40e393610c490d0e19a83429f1748341464f85a5f606426f5d60f07a5005600a8dea9baf00546eb4739802a1ce23aec0150eb9270600a89c08c33005430c4247802a091a2b1c0150ac53e0e00a915a9233005448c4009802a00227b8c0152bf93db600a960a9ed30054b044f61802a4a6a497c015125d249600a89249eb70054a9a4f57802a57d2744c0151d11396600a8e589e7700549214f39802a5692242c01509093a6600a951a9cf30054a924e53802a4aaa443c015110d38e600a91ee9b9b00549824d6d802a47fa06ac01501a9359600a90b2806700540194d59802a429247fd3dd275923de0de836891eb04c424648979ab23a3a437c36504760b0444d47198bde516a30ac51307421c6430986151d324daa42cc5fd27c114fea1e853e8aa707c42aa82df2946505a1a1c5ef01420a4a10ac331070502d6055887b009e131a034c32f11ea5622033c2e70245019610a94330169009600a93bb255a092c6e6402389a626f2010c4d11ac9005672980150046009447b93e507e64b5200ac0231ca623dc0108015025201949ce806709c2172c42c4067804a23dc9cc938e80cb005401081291ca623fa011ce531cf223dc3528021002a19d432f80230252216479c8897271e046c71c402391ee394c73c86a50cea18bc012802300d2019c0328021002a130c2628123066651049f2886f065235b414780010686154a79cce5300ce01940108015094e13840948f109ca7394c47b40239cf223dc35280229c0b38146fe43a3870e0e8a103c4e7040d3cde16f81131b89105e24a84169e531464a064f19a0ce405c2cd907e9e2b1a9c19983829e17046c44f4eff8a32204a760c30506f1008e00a80231d8207e247bc8f700491c9e2f587269d8339e41988015004649ac9c94e7b8c8a17b486c49099d82349c1128eb491ef0c1484a84f11cf522ce089907690b3216447b8909116538e6034939d1d892426034806702663ccc034806700ca04cc4848d3c9b4b09446d28151028e11041118d3c85d7089479440b7816e38e40a482ea9de71c84279862f098935b6034806516f72dec7c58d6d044a3e4a73cc2ff1cf13abe80582251b513a9e07f815c9d3f0b7ca4a4e95a122408c2cb908c9d230ce4ae790a09bab37547ad46dd89c61b726a9c2df1aa53a0619a80a10bde0a52495c3350bda510238cc5e50e311aee26f86bb0a2a24aa73cc06700ca008400a8e79212a13c40124e7b80ce019401080151cf304a483b4e259c4a3f7a72dc65f0cf1394e27b80249c973f7c7e08e258b363f9a495c4df1255388e1178d8e9c3b37547ac4e1b80ae556a126c639063e0932707c6350c6218dc2d995650ded37e62f583c1230d37d61db93f49be717341dd84f52a5a19d26f8c5cd2a8a173433a8def8c5a162a6f6c62f09ea43aa6f5c647020a12fc39c4de9a3060bea6f3c55f03a61622121d3bf27f5023604682428d6f1d6c35b408d811a05f40ba8e0e874b10ac0208387007210fc1d24de580ee01f470d4de389be32526f0cb05058a310a6efc32d064137761628b028123113c212847b233a02426edc07b00ee01f47264dd989e213226ebd0a5098d37566ea84d3099e421a6ead08909a2423a06ecdd51e1603746fc4dd581ce036c700445f80c6117c8b24dd18f6a49ca300c0e90c01373625284a30065372e4f885e11389371e82184d11e7d11fe1c783b7083d115622a847e9b87012c0ff4dbf80a207fa044c1d1182a31045ba808919c5306633f8683183113768548cc5196213746494da7997232946ccc51b19a936560a48f909b27190428a811d1d553646a0a8cc2939f273c4e2851118b511be237841e937b2044938925a935b01e48e8431b83620c6c49040e381c608d48e19268933f267c4de89ac8af315540f885789b1b0cac1904d85a14e42bca1d4d7da952288c6bcc1ef03e22ab246cd08511b2406a3cac79505d915de2bb8ce29aeb01ec03b8e4a999f13342678f5695ff2bfc57b85e3199d35ae2f385e515a1357e0f884b50b7a53ba6abd299083e077c9e144a18942048a2bcc5bd0af1355679d86332561105620a83669aa719446e24d19a2461d7a682c5c91269)) (q (ReplayFast.packedGroup 6 0x10d4319816f0a111aee8b095310d7629142df89ef2292364c64646bb99fe217c5c945af815a16e433180b329f208748b08301003e1bdc1ce83bf075a0fd47b686bb0b5e36ac116900c8def02b4a938663016617b48b085b90b1e079c37b8c130b5e16fc4f788e1121d1bde2dc8663015a02cca7c85ed0b0e157400f858f03ee0cb47b446bb933e1c3435d856f97e624ec19d8b8688b3314c2f08cae815b198c18080ad0c8e016c97784590bde12248f086a9252e0d5c52092d909b60ffc7d286691b5624cc3fa85c104661cf44b24459815a016c0568663060216e42b784f10dee0d5c5208459135e0f741f4946d1bb2415482c829b1006397c8618fdd084e15cc52b49af891e26bc1fa8dab02a23e924d7c4f11bb245e420546f7890e123c37b83dd120b127467a456fa11e2e5a071c5c114fd02b63318255120a1224a1786a9215226bc548856f2152198c1808357148202b422c956305820fc41ff829f01c526be24584830dee0f9467e8130920b198c18085b9174a123c2438b5f0ab617b47a7858711a6079c1ce83f10dee0d5c48289af1726271c1a0905b09ce38c463c49059826478448290d509da243c5a54905a3c2340c62589051e152d7e5be8b6716bd1bde2dc862b1836471437b4c1b865a007c2dc957f285603525d2c5b918ea26fc854918116be2e86a7c855b0bda454446985b0972f3dcc8f08a91171b273ca704b7fa532118c6ab4b7d9c62313428b89d096cf139c6298b57201631e25afd1e11ee62a44a7048ab8cc64dec45585718ae2177c42f8bce964f3cd45dd4b19a44e30e2071d03f20aa038c6d540239f623eb47158fa71f52008c7864a79876a112a528cb5f0b762d742748b4692cb4614a478b7c92bf320c27494b4922b05b4284416b865a00bc00c8f5b1cf209240b580d48adf478407086690fea25948578a791c161cc435d856f16d102b652080e1015a4e8c8f086690ffe1da44af836514a2309c28d8914939b2dfc5b3462b8c56383a37bc6f70b624de4688445994821162363cb6f164e2c645518ec7161509063638b8d04823daa4e1c6830d0228ea4d0c9c31399257e5d0895f2bca2682536d03521be315a4e6cc49139907e653681f896bf2d7c5a44b45977213a45d24b3995aa143c57849d5aaaa2d142898b38932326442888517172d271e60d89d50a26271a60dc5150a2e313a4d7cc1b0a2a144c4d74ba19c2e2e842888992815b02b44b249c38a2a144c4e14c0ba8da4d2a467c3a1119d2946070955c9483222460585c114a2290419c8a30a3bf01540194c0b944e170444440ad94a202b485781c309d22904a2b91de948329042e08c0aa05b535ca764bf789ce2fda4c8c9910a1e265a5e8c67f0d022f425c9d02d1726145c4c9502d8a2a144c4c84c7dac1a40b463e479585be04741d08794a23702a488d51df946217045e34a918cfe1a045489032945328a45d14a638782298a8ebc15b2519474628a811d295912b62568d089397323465f913d139627ba8e7c5ef22510d7e077835f1b89471e5ce91c3abb22ec28e0d1e129c146de6098c69163e2f9c28794fea35f2dbc5548b1f01fa2dda8cec1ed10bd4666a948cc318622eec5768873180546560938002a30f1944a7f94e30d0204744f84e318a2a144c4e24e178a2a5292439c23f10e522a616f86510d02382c70b89eb02264bc46308e31115134be32882df023613b470b4b29917a4ad409f9454895b12b46974b259652143c59251838d061a04560517f866a16aa8bdc1031d5945de1d893f4921f18ec3f4884d21fa243c178508daa4e31fc2df8ca9191a42344f7516d94d216fc6465107985e2dba538ca450b7e441a529d16114c2294c3d887a90ed20d941188a69151e1a04a5f87cf14e126e649985bf1371459652785bf187545868af85bf11a9457e66b85e118cd457617e8df910a6079c089908f28c1298e2dc85eb1bf2353c08f8a628d7f143c35f884aa2b71a9c8605159a2b2552464051598a1a55328a4c67f0d02337a526c551091e45e2523d4890a3256c22d7ca4522910dc6aa185af07e20dc249ac10717b10dc649a868f2a8615441b8854e948b29a426f8a74948729345218a4521f6291a8a4d149143d16be49a868f2a8615442a683dd0b5d452652d8a9514d2144ca4e514794fe29a43b88960a283162c31984c298ff450463f49c18bda270263fcc7f14d1450685185bf227b32342868cbea14729fc2868a689bc7428c5064c9b99ae178c57d4c7f94fe287c4e5896098eb02fc06984909897337c2f08c6e86e30f7c2d7436b86d60dc2536c019078a44f4531c5b92bbe191400f85870c6618b46f14a5581821b6a529ca551896143428785bf14a529565318a550a2616fc62c4a6194da29842718a6294db13a426f8c9b0b7e29b2531cc7f0b7e298a530cc750b7e29824dcc1bd137144f600f85b90b1e162489dc3c51ec144766d88ee302963eba87dc6811189041687d810498e7139c2768c72a23721ec70a840ea20f13b42738c74989714342878c4aa2070eac79c50f98a1e5382879c51b21d9312628b8c48a1d74e0c23690d0a1bf144c63e50dd8666058c16480a71de1435660994e0a1a312749604a558a1a144c52a50c7817a554a861cdab04663f7285bc647093a18e2859c3bd081e012426450af94d6170464540e181c242bc2e0943ea15f) (q (ReplayFast.packedGroup 6 0x2c4433491c70fea1fcc1da9603170253d4a9447a982d23eda071c93b0ad602b484780e326f63dcca7b8fa31a11038e35d80e3076a15ac847893b121e4bb2071d1490ad6194484794e11276038c28787a881c724ec2b580e2927715ac05686bb14c624ec5dd8bcf173a2ec434095da927702b435d83bb0ad6423c53185b912762dbc5b08b57167a1a0461795d89277342442f811303ce131c319858a91632dbc5b08b5711622cf22b5c6bb015a13c441291e1127625745888bc3176215ac5c0849d25aa4ec4ac483ab2a9d25ee0b492d692bb1aec278893b021a198c2b483050b5124ee30486ba90f342a444f850d10f1227e31d90a71a5e1fd45b7937b2a9502c60588b2e912324fc961892c90f334bc5b047cfa7a22dba058c0b118511aee33186bb05fa294469792ee85b70a0416d46bba3c21aeca1791010cd21fd43f9873d0e8e1f3c5d38a6918f22d2ca47813305be089c17d47cf8f9e34bc429d00b17391f3e5b78b57185e43ec59e46bba2da1aec69795268f53296c2e08c608ad34cdc53a410d821a04ea22cd17506f910c62768ba685fb321c2e08a6881c7038c65c40ad8862549c21882fd015a198c2dc92ef0ab6116432284f110d6057c85994b888b310c433192ef285e25ec5b78b4b285e30bc34087ce886310c422c82fd104a13c48f095f714a21a1c344887888630bf422c84f1015a198c2dc84310166214c43583bb2766077c919840488630bf48f085b908b213c405690b3229215a4528843125b23dca2b4c4f10c8e21ac2ad815f297110c621894e088b311648b68b670d7604745388d0888b315a4a178b7d0f5211644e880b113b511662b4942f0f5211646488d030d02076caa344598ad2198c18287a905be049c0ed8f3519e21d0c3cf889108b11ea65d3889f13351dc63a2950088b321dca1784588ad315a452882df0d121a1c5af85c112c21454534456994a21dc42e08a8f14d21a042ab856914e91dc664389eb023a3cd43a1879f112232922b4c4df092a15a22b8cbc3190e02c465244178bde112c221809f0132106479d8f6c85fb02b431d87a90ae2105c3b882fd16de1a046179193162254ac85342fd815a1ea42b8841705fa1dc61dd85b9285e17ac8778b1908950bf63d48571082e0eec2dc877105fa233e26d92d485fb0eec42f82fd03ce17742c747718d761ea42b8841700b631a41dd85b92a86079c07087b0882f1ea42b88771082e2d843d48b6f185e2c4432894811695105e3d485710ee2105a2a3cbbb09d22e9a20bd0a9211a1ea42b8863b23c2105c42f866903ce1fd468285dd0a8e1f7220bcba713362e745e78bb1023a178434084168f531bdc4e789af076a478449d88cf16c206944f245718cc64bbc52089650ae2294417ed4ff0f521a043a281f991ae27c2070c4db2bed02b6070895d076e16e49fa855f05fa17ac05681f901c22574244877092bb03844dc895c92f7271c4be851312f5271e28a8517166925765be80e112ba26e61dd849d16fe33d49904999823a22424aec0ad229231a431d880b12ba26645a587cf8f9e2d5a4cccc690c764524345874529fe26644e884df13b5266679a8adb2a0229124aec79f16222e9c4cd811d11222ec2473c95d0a2e295a463cb990a2e2662070c66301c2298407080ad152253dc23b8489076a231c4678965135e24ec4738b60935f136c96c48e7a93224ec57648cf9776271c49d48c7a3c218ec47388c716ee2d845ab952b2ba5231e31d868b0e8a233c16f948f288e231a473c63b17762f545d889c72ba5233e45593cc81c32a4405694f708ee233c24480e0919f2df431d88cf11ce2aa459e8b65135e2d2a473c63b0d161d14405879f05be523c5af81f30ae625bc4738ada919f2f0c31d8ab91452266c4678b9c90f321e45298c60935f233c4c340ad937226bc73d80ac971b0cc42d54b6792c216fc4f746bb8d7628b25afcc8710ee27aa4dcc9af137212243318a61a5de47845488f7314a221e463089eb14c2145c218487985be18ec2e08a8f12c2296c2ab851710f1298663093cd14a7145c4f54a5197861704516473382061cca218c4e70862276a43cc87929e526fe2738bb0937326bc2448b5e935f26e42f685b923c226bc1dd805b0b1e549c0f3908f0cd21fd439e89bf276a37e24dfd1e1229245848478b8c935f26e43b889b90b7231d48c08ba12a4e26fc85489af0b7e451a4d7cb6b22be26ba4dcc9b9148322ac2e08a7f1397138c53a49c79776138c5d849b981c211dc8f08965172e0ed454889b916c22d5c5bb893b21e526e61da85c10ae2470449d8a7e935f335ca9f8bc892cb32e46528b6513d6054c5e1493b8a22266c4c3890fa57e044c68448e189de330a455c4ef19711dc6a17908c81c3038437bc6f713a2144464046f78a1a14544f240e181c222ac2a394e10ca228a45888bbb0ee2266a2ddc64f0ca22eb22a3c681179e32448c38b6e815b198c2dc80ad2a62151c2f784890b7602cc8ae95268b7716e42dd82fd2a4e29840f38c7f10be1aee2df8bc88b7754c454886f70d7629444e585bb20511bde89e85bb18f91aee45594e08a8f02b430186630b72151c0599165060253e42f6821d10a631d44dc92531f6a3e3c7cc85af845647a22a3c0ad0cc6007c2dc80b322ca549c180864529f217b42d7833706ae294c19685470d76079c2c78589110e) (ReplayFast.packedGroup 6 0x194433287fd0dda055c3ff876906d24a5419f833d0fea1bf42d384a70ace0eec1fe840307d63e9c7d68d671ac23ea401d8451070e37422d3c927030221422b8c0b1015a1aea0d2c0ad007202c40d286510cca1fd439e860903b622f45a589870b4e2d5a108c21103b622f20d2c663060e194433287f50e7a313c2b68faf1f66194433287f50e7a313c2b387ff0ed206941fb83fd08060fac2f08fa71f5a35847d4836900760e1c0758451254515b60de89ba834b194433287f50e7a1a042b688bd034a076a2b6c9870bfa2d820d2c68100b60eec0d285590ca218ec52544d78ca2523c35c82232a750bd61628ae4816302c42b68039015a194433287f30f461d1c85687f50e7a15c43e78b770ab64a446c285190be62d5c1a087110266135c58f82f5079208146234571a8862ca2058c0b10adb21cc2d4856d0cc60c1c01c80ad0ca219943f990ad0fea1cf42b8887905aa2aa416284f1209121e602d87ce90e716a401c80ad0ca219943fa873d0ae2287a2fbd48f117a079c08985f68b5315b401c80ad0ca219943ff87690fea1cf434085a910e62d840e39457234a2c7c55494f5185e1b1c59e4873815a194433287f50e7a523c45e81e70226455c2fb9529233226048db45f7877657e22d4c68114fe287ca4788bd03ce044c8ab88d10d8e296a2b6c0390ada02b432886650fea1cf45978571917a044c435456d949e00e405686510cca1fd439e8b2f2a022b2c2b68c39117a523c1e0811303ce57e22b6cb2f186200e405686510cca1fd439e868129fe22f4a47850f0226079c8ab8c1c807315b401c80ad0ca219943fa873d13d6235c5b2456d8ada02b401c86510cca1fd439e87bb1a0e2a742ef868104232d2c108898689571e1cabb4039807212ac2b84039807212ac3318307127512ae05686510cca1fd43dd8d070bbe12ac0f78f650ada19943fa87d5155229845a5456d815a198c18380390ca219943fa87bb1d9a1cf434088a90ad912ae0568a4314d212ac50f4207892633d20b5c293289a0a5201cc663015a0c1c2d480390ca219943fa873d040e049c62785f702d620e475445f7824e177c7b285f703b63aa2103c0ad0b521aec4b28663060e00e432886650fea1eec2ef8d071d9a3d941ce8206807324cc7d98faf0b9e100c1fe83f707d616446b08fad1f4e3ea400691fb00711aee32886650fea1cf462745a9934a227c44586bb29ee21cc7b285a88d7721e435d8b4b27aa3d92445c89f134a02b432886650fe61d1c3fa87510f76222ca94887317d6341c9ff871113f9222e05686510cca1ffc3b487f30e8e1fd439e888b197232945b281c702660b7ca47836904460bea445c0ad0cca1fd43ea85df1eca222c4584a6190b2222c59e489f94c2428c44f8a6894c302b45438a4394c2287a4d2c0ad0ca219943fa87bb0e7a290c4d28c369473048408f8f6090e702b432886650ffe1da4a948873157e28e48e58c00964b08a481f4a9d83e212ac46b8956840f194433287ff0ed2198c18385f71f663ebc20182071ac117f628893ca840f17dc103897f143608bc47b420780d6081a2d4c651015a19943fa85fd0cc613e42d445fd8bbe17f45a145a98cc60c1c2d48c2b25f6463c92a4a4b8e7a0b7cab84a439486292c56495011655290e68389ff93fe24e40f78a9c934b02b432886650fea1f543fb86810bbe222c1ea8b25184e26945214c8397022f245ea833b28d531fe5c08ba702360b4a63ec853174d317e0ad8208989f2cbc67488bc96532d2c5948c949893178ca9e944315511f3e3e7943b16ed30e62f08c1c8957177c85387f30d02194416f84ab28e121ce439833924162ba2445c5df11152cde2f08b9c9117222c2ab94df14c7079c1ce8a628d8f143c1ec45fd8faa1d44056888b0aae537c2fe81e7073a2cdc531848d0d8d02c60588c22985716a48c7911c984f177c340863b14c22c943f449818672482a2fbc1bd1301083e2ac85f7041d306e6ac824b26bd2fae056848d14c21b1a4ddc9bb038e27920d2c1a513dd26de0d289f08adb2d5c42f839d0ada3e420b5c9b7037a517c6154027804e05aa441c64117d5009644180248c2b13a430a4ba58662566a22ac0eb08a921b6327886c842718441094b1981d22c62548c0e915212e865c98e52972f1a9c2a84935897e24d23c3c02f0f0d2e4e2ae917696ff01e46f2412f80be04ba131c64104c52d9e340910496bf579c74447e18cfe1f82152c5e5054909be286826e8da3037c3684827a05a209a10dc2af0435084e3428212834b19440d240118342004239ac0e70e692cd632094a29633114491e4a9183423c12426c68310992a0e6b88f6c94e354847ad4a6386865634aeb49e186722b024dbc9b7038e27824c0c1c71301298633587f50e7a1eec34085571f263b32520d5831d9928a6328947a93d3434420f80d1025643aa35ac4dd20f916c650785b0878f015c1e344ab8c76155c98884ab0d69271e5dd850d174d26e6645850d197925f65d1850d176d135e09984d71239257611590488ae315c45b2493b978622a4652490f89e223a61828618915313c408685a88d77333464388a916c9084631d8211150519a64eb851718a10f5e4f4851718bd0e6e2b083d70752128c1cd456b817a4372071c68f0d220a32056c63b015a1aec2b5893b01c62eec5e788e9178613bc340855723c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f2a63ec6512246540263bcfe11b6208bc8244c67917a0bb4a138ba698cb2cdc2f082df2bde271262dcbbb18060c4466348ad96de2d2c5b08b110d0222b2628cfdd201a088c81f4c4f83da3a6a624cb7d0b85311e554896f11ae2ae24b2c965052e02fc1294c39981a305c19e8c109563543c5e7485993620d645f944ed89da21624d0c5e50bce2ac222dd18b0fe6192c33f845b159e0f5222dc45b13420c444634a079ad6281a61ac64b0cfe462c1ea87f5140e530c2f28a0098571394a7d4a07940e17a452b4c279a2643944144c2589ce32ca60ed57315d92fde5fb8a9290e721cc547495587f22552607c08300fe02e40628d32980f17ac9fb4adf95be427a4aac69722962552148d14b24060a42054c0a90aa130067e28d8b0446368a5fbcddd1881004e1c5801308ad2fae0998ba697c74de47994bdba756013216dc05105b5298653093ca975f2f2c1068bae968b2d145434a6194c20f525e5cc670bca332a5d7cb7917852ea62778bf6974735942a84b878f321d1c17d4b798bca2e725a2c5e514b52d0e5a18bb30cb22f2a5a1c65b0cba32aa594c5e70bd2314256fc4ef09ce2b7a56cc4e714dd269e202840b08c6269a242cbc302663292223c485088d2b2e66e85df19a52afe4b8851115dd2a76aca86da950b01c4ad14a7d8c7a476a539c39d19e9299e64484eb1975101e1de92be85370a5c14d80c1080d298e65c85e518b51ad627c86b49483303c52046138c261ef2530c64d0ca22d1252ccba30a262e62525cbe70a262fca521c50d1801279e601850d17e526760e381bd13cd147e29c851f24dd250e4ce894317b5290663285e915f106d697d92d7036a0c8a2d8d3db0b6128ee941888a829305240a881471a8905266b181491e1d09fe13f80d491170c841ae832103620c9a40fc88b103e34d2505c3f30aa1053e0a78daa93ef4becad3938293c3034ca2e49bf936214346c849b1992a504c64845438b2a164c80f43d987b2150a4d3c0f5092126964b68cd2933b301c61a8339177d260633f955092db17946364965abe60a3249dcb8706760d045bc4933972215d247dc13319611ef631e87bc91ef15f497183a118cd101e1ed840691a3555c28248b19b6a3ecc0a28f52915b194413748a9855e4d4a065c08b2b41023604680ca913f247c112939e911726c40a581451d1d21e669182231a4921ce2ef8a86903f207c6a64241981233545e181111949023604682250481204e28b94c28fd744cc996837a8f9f1a9472d47898b36373a3c2c7850b2a165c8364785a022164c80e471da0f241942158e62843308648a9837e8ddb1bb49d28d7b04523f5a376d0071c463f2235dc4670a991ae66128001007d187e66481bf13ed0ac61c1837d22420ac492c43c5878a048495f45fd89ce329a22dcbe30a2e269a058c49d01620e3c28442ad9d020d0c1568e3e871349f4aba838908b61e122fbd5cd115a1d7a2f9cba90a2a26722d4d227088515c634085708b430e743c44571966e4f2a2a1d4b1174514fe4b6811d15b1135e1248d648787187c25b430f86b21744187433f8aae4c445318d06867b15642fa931486070b7c40942b38a1e0f52153c3c3006508e62f18aa8840f32e42fe89ea83f3145c1ec41a587824afa0a1c887033102c624e95b3270500e601c80b10286139c5d74143807213b427380b10ca2136c056866318ee043433387f50e7a136c1818b6f117a044c0a184c903960fec7a940b1807202c44df40e18ca21a041ea40b18162440401c40b18072038401c84e7015a136c0d28651015a02c45a99311073a4b52058c65105be02c465241a589de139c32886670fea1cf43dd84db2a56326445e8113148102c633387f50d0218ec2ab93110fd60e74103403980722f3c0588039015a194433287f50e7a07e45b740b1834a02c405686510cca1ffc3b487f30e8e1fd43a8873d00722dbc11c948f015a0a9c26b950113c10a9e5058e91147508e605686510cca1fd439e803916de084645e811311f5069601c8b6f015a194433287f50e7a00e4a218c91015a194433287f50e7a17dc05686510cca1fd439e80b10fe61d1c01c81a509ae00ec1a08cd0834b02b432886650fea1cf47df8663060e00e4a2181a51ee62a1452c849d0566143c53988a914f90696642803b14cd055e2f583b12b7102c601c8c3e807707c4a474039807600e45c78b11015a28b455c866b0ffe1da43fd871d058a46940f682390296503a01dc0ad016200ec01c8b110cd61ffc3b487fd0dda266c51681bd11ee045ca07822f02b100ee01c80ad00762c4419a8c7f0f5231f201dc03b016200e40ab8b11007602b4058866b0fe642b43fa873d007206945ce94f51702320c8c281e70bfd0696210803b0bda0cd40588039015a19ac3fa873d0cc60c1c5ea849d22521e1c13f8139034a2e041ab875f0b420cec15341a5893a4ec478085290a8654642614157815a19ac3fe87b302ae1a242f08bbb173a071c1e0853e82af2c44056866b0fea1cf4340863b0fba055c5ce94f507822e04035875e82af143c5dd403b815a00e45168b1100762f0a058c039171d00ee2ab85df03e23f1a01cc0b1015a194433287f50e7a1a040d280391892084201cc0390ae2069416a8663060e13c482488a905ea29d201cc571016200e40568663060e15b47d784f90cc615b41838faf1f66) (ReplayFast.packedGroup 6 0x714097845f09b10c46109918b0fea1eec59e831116de241476643118c9613b45a542b397160c445e1421381c22d92104c2130c260f520fcc87b20124afa054c0e1015207e4ac08cd483f319fc05d81f90b820824260866325de4b1c52842098b82198c9778a5114b64b1c289851705fa243c4b041f983f2082445584312aba0acc2878a5685674a94218955d0fea143c39e89528413281c2f48b2916762e6462b84e3233907e633f8663159e4bbc0fc890f0412299452b88c514dd08260f68a5118e6217a0fcc66325de19fc0fc8a2b11ce2b64a7f41f98c7629444f58c610962540205dd59315e902a605480e10c7607e405d8a0714da19fc8c587f5041219fc5028a010d8e27ea05dc0e1015207e405d8a411af20acc9078b768567084c59c8381155902ee07080a9017607e422d8e93167a192c0fc918b0fea1cf42f38e930cfe0acc33f8b0d0c2a2d44088856b16351856a6894c288b7038405481f923161fd439e85e70cfe116c6f58a9e88b7038405481f923161fd439e85e70c9619fc159845a8ad712742b5816911a1116e12187ad154907e60fc8a0b14d907e64b3918b0fea1cf40fc8953159907e68c587f50e7a192c33f81f90bd20acc1218b5d291e2eda218c24316ba217c5db41f995d2143c53d40bb8152038405d8a0714da19fc8c581f90fea116c1ca8a17143a185450c40bb8152038405d89670862246c37a8c5d173e253c5a046f58742185442e8b63177e1dc43e1443195e22b5430a8adc8177038405489a123161fd439e8a3923161fd439e89a115ea10c44a940a98152038405d8a6d0cc6243c40940bb8dea29ac5088a8b14be28c451183a113aa236c05d46f5940e19fc8c587f503f2116c7498a1e88b728044fc8a030a2653220fcca5714ca144c61a40a98dea116c353866312d60c144878d7901c229040fc84f1015238d4907895083f3084c4b98abd03f22b524b5c45b01c2259e5b48bc7189e2be237ac45b01c2335458286f510ba246c1d0920f1681246e9078b4e8deb1efc3fd8667241e4f2222dca590cc6243c37a918b0fea1eec070845b10ba24161ce890488b7191c22d46f58cc6243c8c587f50e7a038437a85e712cd1bd68c587f30e8e1a9c3318aa7156a2b3416f8acf12360ccc1828ae10dea0df248dc91b12d52966070918b0fea1eec5418a591d2621745a583a1167929668c587f50e7a254c2f485c312a6144c52c9501168d2a0e8c587f50e7a2a0c2f38f650b862a842898a9e95072b5c566851314f72b3c2e142099d26082450e4a6d94222a2c9078a22941729ec52b850f1869254e59d9501173125464c5808b1681204e503918b0fea1cf433f8a0b12a20e5450b881312a525464a889f911ae27ea4b3cf650b86259c28b8a9e9473179c2e1445b88b6282c2ee82cc9417462c3fa873d0b86231c4c188d7295527565088a8b2922288a4d0ca6d2c1e27522f3c5e71342179401d8a9e81bf07b47e9409181be024235dc6bb0aa125960278964938713c45d149918c6628e426348af8b1a0fec2c4411d823a372a42cc5091ece1412429cebf1dae08bc69a421187ee282a104c8af142d0386104866301c2084401c8571121e2f445ce91c31775172628785c28ae32cdc5e743718b920dc2108c209174e214c588420990b2038401c82110ae2304c05686510412257e26088d507a921660708211041202b43288c692a52270c1ea84c194fe143c52d44318bd2170a108c0e10422136c01c91ab0c31084632282110bda26da1afc30520ed084621880ad0ca219943fa80e100721cf41048a1f0422537424e856b098e0d7caee4431815a194433280e100720ccc4c887f50ea246bc63487510e7a22f4089819102b610c43f8928519be08fc5824431982e292c2e1435fa65602fc1af43c5833228e4afc4209898210c432880ad0412136c79b92c48413130441980e1078a1e1c7b08859086202b44af8199016205a432886650fe6316c1048c6f06222f9a104c6510cca1fd43a8850f0411257e32886650fee31f4a94918318d218ec576934315a1216607080391092130626085ed01c2194405686670ff61f2c4e780390ae22a0c056895f1a0a216461c84e91c9e32fa541c43101c213044e780390ae2456405686510cce1fd43a882099826194469594ff022608240ad8c210fe2312a4e7c5ed0c8a26de86c8038898310c405684c1136e42a463e49b7898226dc6348651015a460c137cadb04de2bb2260c431015a273ca808c7d0e8a1ffc8c584c0939f00e44db80ad1586273c58284db068a3bfa4e7c9b7230631a42188ad115b6144ca7f49b781c200e44c8c3330955253e2748c7c886310c44a7952b167a1944218894f16de30bc5b7868121f22d824a7c0e100722126331890e8ae31e1c4248169129e06641df83ad110e00945418e99049606e41a89370886302b45b78c2f0d02194459e8b4b0a260f52181c11d1c9250a433240e18ae202b45be80e1174e2c444cd811d23c210c433287f50e7a1e6c63340e18ae22df405683031922340c07043038ca202b418186670fea1cf46e58f35220d0c0e181857116fa02b42e18b76860715c45be8991015a0c0a4c8c99113e10c0e3288302932302b407048cf95b63cd44b745718776233c30480ad136e26442b88bce936f194463f89b70d0231944e793ca98ff53445b78681185e)) (q (ReplayFast.packedGroup 6 0xa242a24963824e3aa24afc13b027a006405e90ca85d70bac4af8963044630042688d3c92c735dc2688d3a92bf3f14117822920091dde7888d9712be1ddc0a68d3892bf365c68e8d2092a72b6c1628c2291cf239c7a18f451c021dbc7a0494f9fea4144111902a91cf051c4a742eb91ce134478d82eb1a8105260a48dbc92a3333c6ea494f9f3e38a47cd876f1f3924a66d286ec92370a0c16a4905944e28ca17aca7505ea30a247fc0d323b923d69bc93ab0515239e6008fd48dbf35646eb83f9098911d623a86de91b7404422e901891972a1c1628af490bb21d442e8cf4915b0eec4c8858682d717b40b5489b844256fc190487ba9f200cc0fb8ba090eb17b42af81f50b19217631993f11ab121261e083c4905714544cc4813877633d23d1c55916cd1dee20d877a8f2b44ec4c8477f8c7e19045a5477b894656e492b85028ee32a0454b8963185629da3b5c81d0d41061687f81848e9b040c0194713998a143464946f5a48e445461546e7a42a2d82370cc310a1a308a36ec2c515511b1e363915514191b1e0f781f3143d19ae33f946e8c2b2bbc0df89708c271a3c34b83828c1b048470d84c68bcf33242868c96880f048420345b5998a143c63645b19b060ee2290c49d11a1138e664850f18e112f62b389fe894350445b7443f887e0e8a22dc24b1d390ee6881892487131d3425092dc85d31cf43a8857c855b04a401c41c581420cd497886130325027604e83b882cb05941934129815a04a20d3d14d06f904a60e28129104a071409483b502f604a40e281a70cc6138c3fa889d2bae118c20892f10226028477888350faa0ab40b08f5711363a0411d81e724fa16d45b742ad913a4bc4aeb946707fe12f40508ef125f6047c41a864705620f9430682ad0cc222c41bb889b1d0207542d842ad855a434c39c82e9269d069e33181a70d4e04a40bd8647038a23d42f341a782f6123409484e30fea1fcc3dd90ad034e0e24766839d257d0e265b7839515d62b045718ab710ea116a0d3c1c509c61fd43ea873d0f76478409484a70842044c33586151a0e3b340228521034e22f45568b23047e0e22290c7f50e7a1484ad7466b8cc62ea44708adf0ef654aa30acb6f072a3464560461382062f6228fc4190889138e8c5866b0cce1944271426f8b821ce2094c17b038a09bc0508ef102d205ec0e2826f014217bc9788ef102060cccaea8129003605aa158c3f707fa2272137c2b10ace53dc0bd952918264784456920f04dd111e0dc81b121210ac60bd81c505620ade28f80a11de206cc2f788351ee213fc44d8dc5056e111a158c17b0d4e0ccc331848d0561179e35385c986660ac618282b08a3f1224a7e41c580d6079c28f806b03ce07149e490bb0aae2dba2e0c031280915f63af9503126115ae14395d487e70fcc1fe84c2834f069c58a453f83f601aa271cbbf09c62ed229dc9870a2a2d2a276d08b0b3640820bdc039015a05ec5bb8bd51d3607c454a445ba41e2c02104cbcf0a7e28a20d3d20f157905ee8c587f50ad614ec10485ef0bbe1cf422d817b09da191c166857d17ba14445b094dd034d15f62be8bba89db462c2b587f50bbe19fc31e84ed0dee1f72276c17b0a7608242f784ed059905ee22d856b0a76462c10485df0fea1d4439e87f30cfe170c398851102f6316c32390b482f72fcc5a58ba70fe205ec3af445b8ad6177c22d89868afb14442e1456b96de462c3fa873d179e00ec54745538ed6472229dc53b23161fd439e8c468a77192c7498b6f27fe287a290d18b0fea1d4474991af162113b63318305024e076c677420989da17041048a5a89db13b425581e70a3f3a6c25581e716f21eb2276c209167913661b08038841302b426c85170bca12ac0f3820889b302b44c384ab03ce521a25bc96502d512c61d084b6895701ac01c44858a2e17943ca445f8cfe1fa2218c4f107b31a9c10892d4873f046c47f420f8cb6083a1c0cded1be50d3632a86e686231a5c6ad42618d120982185c6410aa50a9628982a485673c1c962424587b24f2a0e2c5e5167904be9078a0c81530b7c1708a2480d702b4054806b025e07147b28a94838b179463740a980d6038466a406b80d604bc07080a908be07142e4838114b50716097806b01520c44601882b14fd02a60708c610152143c1cf806b23161fcc07082b30b8502a618880e1197101ae188812f01c23dcc05481c50c9619fc03585572412257a035d18b0fea1eec54781f10afa09141ce806a838b0d84630830b23161ff43d987f30f461d1c3258cb9125a24a46d3850f09de3544465851f0a7643b41558521038a2884370877f0e260d3416f8ca5090a43d417d84d909320f42188c31110920e7e8c587f50f7619fc09780a9095612c41cf8430896329a441581f11a0e2fc2255c0e11ee631842e18513190d09fe41a908704fd02a60548311066212aa1cfc513073d117e2f28381168910c652d882b03e2341c5f24311825e03847b9831108623d9452d445b8c962584a0489f088633d942e1851712c10c466308a5306210e7e2f294c8870320ac5f343118c9619fc7b983d4842745f4756412f825e2dda0f4cd7f0a5904be070866325de084c1888b6f167a462c3fa87bb1d9a341c02287d525861ff43d987f30f4642b4325839f16c2287c28781e909de2d5c28f884b0a361b742fa85fb0a42) (ReplayFast.packedGroup 6 0x23c7c7405f801a1bdc80a80d700be404407c8e411f1e024c807842b00820f3c3c887830d9e023a049c3f901260032047c0d7011e115c3a740f9801a03b4049cf8f0dce361a02fc6f7202a0f7c80783eb2036017c72080ed01de361c687900124d21b2400587d12026489c2c880ad0b89017e06083df201e1bdc80a80d70856017c80080f31b0e024c8e6901d218a403c37b90150856003406b8cfb0b4a13ec809844f08f614bc86340939f1e1e4436787a90c95017e37b808705820fb407c400d8dee405480c800d0a6a3e3a006d01900be40440068e411f1e01dc03186f7202a18040d586f7202a114c3f88d8701e6400414e8299201a3ffc29287910f061b3c04990130716109420940938dee405406b80bf053e42747e081d52506283c12a831d0f56024a14fc4210856403c1c7846e8357407445b807700c61bdc80a845301ae0a7c22a878f0f6a26b40d586e0801b017c8089019001a4064809807d1f1e03bc80080630dee40541508fff05321802150c0ef01da1bdc80a80bf05420ae413b92828573361c9ba88631f810a8637b901508a6035c925400d81de400437b901508a6035c00686c10d961dd43cb82a108f611541c2842108de4072006c0ef20021bdc80a8453001a1e02150c6f7202a03bc8008455203a03b46c388010b2244fa006c0ed00c61bdc80a845301ae1e4c3c787790dc603bc80080ed1b0e1bdc80a80c1053e0a6480e8fff001a107c9408031070a09ec50788010b220a82006c0ef20020a647ff829f203a03b46c386f7001a405202fc6f7202a4064229805f0a1a404c1c8887b1c8203b40778d8720020a7c14c8525203a3ffc3c9846f0d8a003604c84390572403c9ba800c90f7406437b901508a621ec36b87970a4a22de80080f30b7d21ee80c805f0a1a404c1c880b9102a361c07990011f1e0a7c14c901d1ffe11bc210909d007a3f047618d3103aa477a40acf8f0fe31ea40a58ec28f5705dc7ba47a980da02f43f8450d8dee405422980bd0f521e4c3c886c50f061b3c3d5900101de03cc7208f8f084a00f428647f18e2a11323d5c6f7202a0a7480687ab1c82466c80783e10fe20f8c6c347f1902a03623d5c0ed1b0e3e3c0a5844d23523b0a3d4c6f7202a035c23d84251c8203bc3c0900080bf1bdc80a901908a6017c72080ed01de40042928d8700ba1bdc80a845301ae1e3c371c9ad0fe21132292c6f70f02405202fc6f7202a406422980d700ee1ea4795805f03561ed4371878f0f5611ec215900f0a4a133c1ef90168f531ea47c7483f935a1fc697d8f748f5301dc37b90152032114c3d4801100ba257c6c347a98dee405406b878f08f610ac80783df202e0f8c0a88d868e9f404c394c17709fe3dd2389c7151e551bde07a85bf9b0e3e3c05e85be8dcf11340a591b91d851436286844c8dc33dd497d8f2a8c9700f476145e79f1e361c2dfc44d0296143638a8ec28a03379c90341a3938e179c280864b047e068c3a782c52145140637b85e704aa54a44f341a38dc245640d181290a1a50bc280450da1461bdc2f382552a52279c4ad81a30bce143465f85bf23161fd439e95ad0dcd14364ad89bf034614348b6912f18f1068e37381a30e261bdc32283330d4a48648ac41a38a021c4c2f381f304aa1bdca9489e705c2192c11f81a3066e48ba0d1c6f703460b044cc41a385c2179c0f981a3107d1a7641f88b70e51192e648850d198518a635285cd0c51179e34e86f722b230740b58a230c9626e409485e68c97288c34e864b02521c4a325c69d0dee456460e816b14460ccc43d897d015a192c5e686650fea1d443f887a914862fb23f8c3330fe2056c7db4a23983a456438c869c832b065411d944a90f732242868cba90930ce4437469d983a1bdc8ac94f50d3a45623fcc1b724ad1a7637b83350dc2279c34e850d198e1fe45b0469d866a2d2c3fc8c948a03321c2868cb885631a24523869c838b3afc69a82251d91004e031807d002505ae0b5887b0b06575c0fb833525e23edc081850105624d5a0b5ca2310920cd47db80a1038a21d40b4816a90f721ec511c085144521ee5c9833510f64bc40818fb694470edcaeb493184961232437d2f102261d7c39d873d22e21d8443792308ff30cec05087f90ec21cf43a8875f287224c23fcd1a305823edc740815b0ff10616288811711ae06fc0c243c385de520c3a1857b0f3e0f0a3a9c2e301fa0d143a9874b123928863e182df15e515ae2b581fa943b20e415689d28ca7196c3298bd685d70bac376495192a238722a4c4f70a92122454e4a198036493a15fd0cf057d10f65e981291785080621e8a190402539c5554a199512080457b41b98372373250bc65f2a212846125952894171a2ca5b83d48fcb443c3af46578cae0bdcace87e4940f0d146a54907838e241a502c2df041a37a4a8046e9868a1ba2465c8cb186d280e3b487450eae17da0fac1f703ea00ca500cdab201a08b482f49ff9b82133c6a349f9a04a133c79749198c72434c087891893ab0d145de49bb937608d41169002937736841158d8893431a3c2254939832e064c081929e897b12f449c8b2b03da2b224ccc6a5009915b64dd81bf0ada30c24b9c6910d1e0b548cf8e39052525c62e38f4e92d72b5ca578b4692cf02b432583d492cb07bc51745458d4e4a72144c6411d55014602890bd1b92))) (q (q (ReplayFast.packedGroup 6 0x139428d84399a96188c26a42dd86820d8453a81330872111451e832f087e146429588c905ba25ea222d5bb222e1c4221fc43906c20cbc9568169276218dc96b8447064510e653a896110fa1fb43b087630a321e6c3fb910b215629a454984f30d461532212c5c72a85104e31d8a0a87a32ee4660834118590f3e8ea813c87171f1419e43859bc22a521a5cc8103460e7a1a4c6a512850c665b7831906923b3458e434996de052418c8ecd161e0d145b443198f7242b45b08b7716ae1284425428f972e456c1478dc4862f338c19d8c4086134b4c279873286070c5c4bc42fd97fa04cc5c142ed815a3362100c20115750b8e24e8505257e533ca2c42bfa2ea0dfa15cc2271a190ac671d8e47044a346a151c55d0b190a86ae28fe2853f17a43f4429d964a36aa14cc78511b109d61128e2484df0b1c50989fb03e628aa126cd7d15162be40f68b6884733cec6c6420192ca2f120f1c51506050726196829501c6027c125803283831aa497341ada31e3e120d5c9d32329067e08c811716110676588820d143d06565b786810222441c05680fd16962cf42898177a3c20f52088c0fd169650b405681770bd6108432280fd1146229c0888195130e14ec01c82cd16c22ddc5888b5712821ff43d987f3215a1a8428d912f27f20d241a594c70a7207020cdc32b04920d4419241958bd619140b5952922b600e2088cb6f02ee17ac32280fd16962c7c5888039022205ac8ad8aa916ee078c5b04111963e2c4417180ad16de03f429d8b7712824f8c1a287f506321f9a07ecb770cfe03f459e811116c2143c883896682fb02b4988411196ee2c4407e817701c2191c331803916ae04441668581015a27dc09983051ea504465ab8b1102222c7a07ec17702fa03f45bb417d832a2dbc2f5864702fa26dc11c4195930e2d5c5b084ef015a193c33287fd0f6630ac5bb417d96ee05f45b089af254a55743fa87f30faa42b424e817b16ca17ac1e092bf16de0ac45b5855b0bfe4c1c8708123216e49d413a803882fb261c28884ef2ab9055e23b815681fb20940b58aa9015a462c3fa875116de54a458f80fd162105de1568b6482eb013c081818702450576106800682b30cd40508195068504de1e8859b12961df209acdb70452413a097d6011b6d043e3208134820f36546ae408fa5f6569c04740df943607bc55140bb83f602ec57a8b650612037a05dc0bb021e1b1c0838aa91d362ae2083c10f017604bc36381fb05aa04dc59786dd020d04de08780bb241d04be0978a1e8177043c0fd80bb25de0c0452880df2932139c2b440df85aa232c06f8a86821f0b545fb81fb0402041e1848fd281ff542466140a981520bb207cceb71da208bc69440e981d203e46e9822f1ff903e611a82311b0103a68298da904663f6a014c01f00fe020c99880291109039634b868f1fe2184a06bc64d0ca5025e5c88fa48127424c73b84272131023eab0850480cf0bf4649405f90220104215843e80bb1adc2224007800e3e3a01ec1270246041c2614037a65e09ba006c6eb02b1001e003800d1b0e00dc795813f22f23b0a01bd2fb001a361c00380371d86053480b924507f2403c7ba8ec302ea46cc80c83ff07da405446d80e90a6a024c8a58e40806f00346c380070fc50036036814b1d86463c2264007801a001c31b8505017a00dc72080ed0bcd00de45b8007007a05cc08780bd02e20c7c7ff807b06364034151800d203206b41608259006e361c7c7817d00be3b0a01bc6f7202a003480c8453000e18d4318863701ae33ec036805d006e0394546870f26ea404c2158919201d00f67c7803d1c821bdc80a800d2032114c00380d70a6a019c80681371e56024c807844d028e023a049c42b2af648b2033c00d20321bdc80a8007017a019c5488363200203cc226810b0271019e006901903421bdc80a853508a61c1c3d385270d364c0480e403d8dee4054006901908a6001c06b80ed01de361c8008f8f00ba00f409b900d06c60a74548883f0e0d00f6076844c801b16fc01e8f8f000e02f40768e41001a05dc0be8f751d86248402fc04900cd0036006900f0dee40540768e41007a001c7c7805f245a1b343788093026e0c6c7958ea71ee9024e0799001007a001c7c786350c6202f467d900d06f20d8c4d98b711e5604cc4c7403d801a403c0038f8f00be1bdc80a80d702e600f47ba85bf01e603b48008e411d5a0104215922d012e1b4c36b870b0f2e4ddc80e82bf201a0de41b1829d11ca072438b853708a2405c1f69010807b16fc0b9800d201e3e3c37b901501ae03cc07690011c8210ac916803d0daa1b5c39b879726ee407415f900d06c61d62006c8151b0e0034047c3f9202d017e0cf819d201a04dc795403d800e18d43188637017e33ec12a8259049a3ffa006cf8f017a051c09e8f2a800f3e3c0038d8700be054480b400780be405c00686f7202a035c0768e411f1e14dc003900f085600f43949013089e154c8cd403d81da390437b9015000e403c215805f202e3e3c29b80d7245a1b5c3cb8480800f001c1f19010800f03b47208f8f00be405c00686f7202a001c212901309fe3dd40bb819b007a057407d80ff23663caa01ec6fb0f2e2192003c6f7202a11447c780ed1c82017c80b800d017a2c643c987910ef21e0c367803d1d86023c00383cd09a21c4a047c0ed1c82) (ReplayFast.packedGroup 6 0x3a8475d81471cf90f0e28981f10bca0e841e143d78dda0534292437b9792332c6468bcb03e2046c51088f682bf057c1bd85cb19510dee0af86a50cea197c65440df846e037c5a9423783e20f5a105c72317b5057e5ab837b02be17341c5415f86f62d5c35286750c5e18c4324815f22962b945d88cb3046e083450281a5025a0cdc1a28bfb0416061c3bb415f89ce057c0c792fb0eed057e273833324521a9433a862d0c6218bc1bd859102be14e49d591d523ca1b6c07b8e3903ca14ec25885b109dd14ee2c8837b23ca1a9436d8b5706664c7c94e838b996653dc1c5453986521c8c4cc44efa89240dc1e38bd922f616220afc1fb24ea057c98544e786f657748bc90e301ea26645cb95292271084e14a8213051505060f88ba7189a196c16f820d02810be6a9082f8846f044c08d85488283179497187b90f861d1c38f874505f608dc0a0944486f72d5c1bd85dd0bda32cc1c5cbb1194a32bc2de81f107164b8a1bdc33325bd03e62e08d6f206d02be05786a5219203e42e68b6481f303e405784ef0f9e1a9433c8b110266015c0ae837b27424b3c78e83310d8d03e65ab80af8af213bc27386a50cf218c431780570a7203e41068bb11dc6130c5d381270c32158c99f80af170103e62bc86a50cf218bc26187cf09ce015c29c80f90d4a23bc29d40f981f23b1229cc0570af213bc27386a50cf218bc3e785390c32130c09380f902ba2ec42708ba681f308749d0821f2756006c05f90cb01f114e602b8539176213945dd45798af213bc27386a50f9e43241fd8057041a001c1bd821d27424eac199801b005a048c07c45798af21a9486485cd178515e61ce84ef09ce015c2bc81f1293d13be35290c90b9a13ba2b1c4c3034513be02b87cf179213bc2b181f109ce51143a087bf0d4a43242dc84ef03e2341c3e78cd68ad318bc9ab45638f9e332a2a9c3a11f761152277c7cf16d5139e3e784ef16d6139c27787cf023632322a4c4c518f114ee003837b8e464eac1bd44ef89de1f3c02b8539841a001c29ac72327560de2277c4e7174e046c58844e78d4a19e43178cec89bf2d948178bc2889b0cec5c043d783da2b820bdd08f184a136c880817b089a079c056866323161fd439e886b022605f6178839482f705ec2738ca482f705ec2738cae82f7177c340817b02ef02b40bb417bab22440426d817b015a4b1424e92d5022621640b482ad02fa0eec2738bf928622d4a0bec3bb0bf905ee26d80ad02f6193c26f92d525b20e741dd83d702fa260c25581e71d36231a1ebc4ab03ce02b45b783d70d121eb226fc17b09be32540bd853516fa137c64884ef18e650bc64644ef89de122434484db0bea156401c92b718e614643978411298914d63448a451eca06520bdc4db02f6276c28a8c7882f74b5496c83bb02f619a2277c1a309b602b427792c525aa044c5b0839d11c20eec30b88aa8a4f1d7c6014087a2e6136c0cb84c9010e1682292c90910f208bc1148eb28553031c2b18474826f0aa409b450d858a2bb2280c8e71f423d1c09f8ed4820f041c78444d585be44441a093870446195a1e0c68b14fa1d149c241a585be46f445e4055a272432a01ec3c1034a355402a803c898302b4333444f8aaa00ec0f885bd11f100f601e84c8889b355407044478bca143c1e944458c5a37d202bca2d00ae11144b040a9889a015e02b80a911a9015e5168a1f088e044c02b80a90982113caa34457945a2a4c1aac057088e044c50f8a7f13963422054c4470226287c1aa8a3d145a02a439d874708ae0d1454a44578c4a29d21aac4470226287c02b8a7f06aa293c54a8a2d117a1cec85694eb14e90d5654a805700de0cbc96f8a9314fe0d543fa873d088e044c26a8a1e888f015c22b8501088e149424e8f01255a14347b34525a57e115a286d2bb2a51111650f8057088a29fa223ca1f00ae111c53f444d949e113450f4501947a29d402b8a7f143e0b8454a8a071459115e5168057034629a422b8a1e89ab22f451643498d460d2211cc82f047112c69cc854889030c54280447ba74223d2237c3bb10b9115628984b085bb145c16e443f8ab625c2219d53116850e560ca8b74811302244f9433f80da227a184c67f0d7d0b762f48432821b2f345334057952a015c52782dd1459015e02b8a1f067e13c45344057821a23a402b410d821a13cc534833f143d043653a8057172e287c19f8a6907b21c84779862f0226048454a84c3021a123c0b48b5e821b287c51682df147a02a41a2860680af287c21f810d0226049c51688bd0e761d1c16f8a75123a0cdc27981df25aa0c2454a8057068a1d7451e433f867e2a4c2378ea514b50cfe53a833f12c220ac3d087451e6a28b219fc4a7148a478453a8455089e1a9c1998a8f015a19943fa87bb0faa231452d929d150e0e5419f8a0c88df144c516845785be525453a445590e639ec6f1444f8cfe2a52226c961152a508c516444792c228b4222c15314e9097e288825d04be53c221fc9611526287c08b8a2d015a354a086ca2d12c2287c53a86a711ae1d0c3cf910b14d213cc08684c9289e1dda16eca7505ba29a421f929110321d2c09992b5143d0b7653a82dd092a138426a42dd887e146416e81bd12c20d041b08a750266023cacc82ff1e9255e41ab443f8a320b740de896114ea4ec47ac8a3c85bb29d41a082dd14fe)) (q (ReplayFast.packedGroup 6 0xbac1ba836f1e260be41c982971eae09cc0d983250882052408b8107044a35a40108d38822f015c08b8d37044a0ac41868524856334fc0a38d9c852f02bc1b7837525aa049c0c98169052e110402b802d058e093408b814903be08341a284e117dd0a5e02b802d08820b1c0838133044a34e2147c6a505620e4a11cc6a50aa2123c9cc803d0472082c6b9821c847302bc00b84ef07121a9401682f3007a015c32182eb1e260a142f84001802e13bc1ec83890d4a1544247802d015e0bcc9cc803d00ae190c33a90370c5e08e426283bd05620bac000836f051e0a5a158c20b14320872000cb7b00020ac415c8d0b045a38ca15cc233057108e635282f3007a02361e38776802f13bc1ec83890d4a153428c8551091e1aec01682f3273200f402b806d2296293490e90cb08023bccaee8017003219d4317863100ba553c284848f2b5606cc26b823880bb2b3c04682c7069e017430244ef8d4a154424784ef289e168690e8df089df1a9473d838105e613bc93a8579a6161dda277c03d0d4a15442478e7b0b9a0f649cc9037265619d4316838105e61ddc277812687b31a942a8848f003a432c17983d9075651243bb453b844e44621ecc01d0d4a154424790cb0712102c1c983d928910e4e35282f30eed0e26352855105e60e241f483dd005e00741c993570eed0e269cc86a508fe0f6c24392b68537087c06988a481e304cc0ed80b79d06088c73f408d9d72067c16b8839041a0e2202ed32326fd00f6752803d00ba03c4199853a80bb00f48a5802d0536569c05b8b6109ca1c6402b86a50af2017405e81b3243a01cc865870900364e6c6f88975043a2614046912a80bb0a6c01e857924ae431c296807308da01722bcc03d0a93452caee403d8536569c3bb85490c5200f409345498d4a190c2bc86f90a9115e696c81268a9302dc5b0829b2b4e15e214dc0b716c21a94321808f0a920a6c37c86290af31c6405b802d0af22a6c54c86e5155915e638c81fb005a02dc02b8441058e09340f781330d5e2c7214dc549011e0acc14d4549811e02dc5b08549056603c401684e5075a146c5fa8e87131515268a58333032e14ee96c844487af4e6c10543ad9df23d8c09f8fbc8717076c75c434f83e21814163932312d502de75280b685e7569c2a640b78d4a1c6417980b703f50bce352939b0e320d3c1c592d907ae0eb405793ab06de00b402b854923aa04f42588ebb1fd23f2479182f3033d0eb6352939b0e320d3c1c592d9005a12c41d643d78bd6173496443ad80ae00b429d81ed12d23b5411882231df63b142e683d70759152630282c702a64efa29dc1db1d75142e9bc93ab051912c627084e519010d3e1c592f100ae4b6431486a5005a0e2c32186f9066606b4258834f03f6046c64084e517d63c8a1a7c1ed03e20d3a258c1fb075a3aec75c8e7d099e3af4238847f07260e44852447f88e248cc2e5880687174b6409386290c861a941c5846911de1114016805702261be41d6918f088111a635286431041111609383cfa29624e21d6c1ed03e24efc4fe80cd15ad0e2e093930b104249d2101c1ed03e22bd20efc133067e35220d2c1a302a63a7c640415f9c0e3d1c0f3916b17c60a2a046c133025a09bc48f8f8922f204fc04640a3840657244cc408d83f63a3475d813304dd020e0458184805b015c01686a5273500b6654815f0146020c01681df03ce01b47b98bb1041a0e24652402d99520234089808301462d5c0168b95175a1794029c1f10b7a11a2016cb57011a044c04186a50cb6083401690e307160cc41bf8337034900b6106815f011a286410e8053010600b40838117822e363c0a38d3c822f22fc19f408d82be014c041802d011a27645aa8ca3022e07c4258408d811a2d5a1c4c5bd0e3502360af8053010600b4046811713b50236258823703e211ec5d6820d1d463b140a38e7e805b45d497d918f0276257c0168019005e08743ae808d134625fc4ca89d913ae277c10681f1068a3f0a041c6a50b9a19d431680831e9e162434b8389027a475415f43898d4a173433a808302be37c41d683bf0c5e0e0409380a30eee432ca2782518182431c20f85028107057c1c081270146014c0418b5713b6314c08b800301162b92041c6a50b9a19d431685ed0b0e0e04317815f024e020c3bb92fb027a569c068847f0a15020e2f683310c5a257c148920301060dfc4e0917d2bc5028e35280a3016f173422286748147057c051880303f64e9c19885ef02761ddc02593d70521028e051806d0e3202dc1c58ca881e3049c0248388816f2c2c5aa8aa327522d4a051c71901460f3c96c853a8147014c05180b7231e094205bc0531252028e110821d2742087c9d5847b003600b405f813b219602dc572405382be1a948a580f100a6088410e93a1043e4eac00d80bf014a484405140f18b9a19d4078862d1bea446c2f68f4f11a62954a424053a296057c02981df90064e9c09d877680a7452c0af805303be14ec96e804f071114ee0af829b824e1dda0efc13b027a006405e87190145014e0af86a500a604ec14d8019066202aa029d14b02be077c02995e11251077e8a5815f03be1dda14dc13b057e0064af041df83be0a6a292cc0d041a2e020cec19d16d514062f28bc287af088498787231b19067e0cf8993023625d2128c3d704a1139e28082230963) (q (ReplayFast.packedGroup 6 0x3e603b84cf09a613dc73540f19c8a39d42cd8e6c803313dc9f280f11d4a123c27b86a30a9a244c00c8103030e03e4024840107ea15a433a40f989fe01f403b8e711c5e054468b401989ee123c4898697032e385496580190d4615340d981390eed03c67529399126e13dc351807d00ee01eca20832f27ca153407c8189031606cc084877708020fa427f8e4d27b603c207cc6a309ee1534197939901f2063470a92cb003246cc3bb40f9926e01e403b807b1c262dfc42386ad1c2238842cd85951c320f9c70f406f80de251c07bc4f7000102c63219441104209ac480851311e502be195854480df251c352864300de129c0d1826b218202bc0588857105a2104a998830816301e403b81bf023205fc37f879d248e22640c288ba815f01e403b8b6111824a34422406f924e02bc19586a50c8602c40379128816301dc0d18893116a09ac0c290c1107501be13588a70a22143c479871900de02c2078c07d00ee39a472140b78a22143c41b40af816e01e403d892710a2237449f8511114e4a242f185e1015e220205bc6a50c860ccc34c892711ba09ac453850f277223cc3aa85eb0fb22242058c5eb104d02be38c88f28147149c5b040979eae02468d88294811b0d5c04b406580663a648b1405d8d8e2bd202cd04320ae0d8c7d4405584ea04ba028c45b2a51013656595ed02d6545201eccef0d3100d6a8f886d196900b6573812915c10006352939b000100560e98dbe800301348a5805121c6577402680af00a203cc865801d005a015c000801509620154039836f21c64d9c901895f229601b401e86a500b20eb401a83e90802041c08b40358d4a02bc0168057007a000400a804d00da452c4af84b100a20dbc901936721c603cc03980552196007402c803500ba489c1ed8ef523ca09540ed80031dee4f4c048405d8d4a02bc0168057007a000400a804d00da452c4af84b100a20dbc901936721c603cc03980552196007402c808d28d1016628c847f26424bac02e82111dfa09540018e8d1dee3bb47778eeb05561b42028c02d00020054258804d12be452c01e80570d4a01948bc90cb00e6487400d801d043a014423f932100b208442738ec480b3013403291790a91014602686a501621a940168057007a0004026895f002a12c403280732196006c10e921d129e45e402a8051014605cc8a5836128d208e42dc80590a3609340af813317a9028e1f484010cea269c0514051929e257c05b83e9080208e402880f1033d02de4af914b0162253c11c82111dde134c05b40b187de489c33a80a38c5e140a032c02d0002013400a84b1229603d4863913f00ca57740ed8efd27a63642046c2110b724f4c02c4065824e566494f405580e61682026c04d0b9a005402a8b4b16ca01545b5802d00aa000400a84b1007a01342dc855500ca2cf202ac02d00ae00f40008015009a16e40d1808d014615540588495275a01543cc8685166a2de2058c01500ae00f402685b9011a0504051c015190e00b402b803d0002005402685b900b2366426f408d80ae00f400a804d0b720dea02ccb611902298c24a8059196e31640f8811b0aa5016653181a30cb201545db93ad05be04cc1068b8680ab068ca3b94970f81013600a8001007a015c05786a5009a015407c832906ea0164046931f08ca102c43f8bd90eed023635280af007a000400a804d00aa015c07c832906ea0164206840f071a0232026c6a5000200f40268055852e087c63a840c809b00f400080a300aa015c026832880ab479402a40a38bda516a02cc001007a1a9409e82bf01a2015698f86da809b005493a813b0af10056352939b002a02c402684c3099204841999229124a1a94105935f0002284400a80b1009a130c2648121066648a449286a504164d7c81180a304e609f4109837e809b013435283d701610136352939b015e01341fd866f0b720e7400a80b1005a0ccc0d68001007a015c352864307c20bac811836f0afe48a41888121126a0eac1dc81e114e21104301831903e2052449e84e503be0cfc6e08d8f0f122f02026c01501620ccc35286752a1a18c4316865f280613146c18059229601cc87183ab01720134756820b1e72015418e81e480b3015c05880150d4a19d432f950d098a047c6c183ab00b214e405886a52a1a360c1998675280618b43188015000200f415880f7245212448f28f3904e6079202cc0b10d4a0ccc33a94030cbe18b4318801500ae1b6c20680d30182435c14b81e526aa0ca200ac0b106661a9400a8059098616142c194030ce9016600a80b10d4a18bc33a85812045005696a80af265e17040fd80b106661a94321805903fe0764128866f002a0a1c0cb42518d4a170401e939b00025434262825105664c8454e42b3a53216b460542518d4a170401e950d0002094490e40b181620aca158d39b27550a5e14d865f0b4619d2147c243037e181211cc94f1e46134c7f640b1893a08e401e80b1098508e627e8d8328b21312108c19f05ae08340998f331e5e3cb46fe876f1e61045e093838a820f076c028c897044e3b1426689f880433cec191401783b6216a000c6a505e613bc00b8001274e15e4352854d0aa213bc00081fb28b60a0c9cc93a10c8600f4028801700ae4b5421886b88003005c27783890d4a153401686bb015e0bcc9cc80570c8600041088239051e) (ReplayFast.packedGroup 6 0x4f2c00987250bc6469c2ed426b8cc60e54705899a845708ac02b41b180e206c4282426585be0d0439f42519b36015a122c32f286d04c601e8130840702743d741afa2960a52080c59705d902461ca820300ad00f634a8647007a0f3c32183050122094201ec647024e1a5434686430d260404182803c8203191c0ed409199ca33dc34a868d0c8e1a4c122814b035e00f4080809084a333dc1288ce4848b091467942518d2a1a34349814b028a00f438a8cf2848b33940a28cf6847333342fa8cd4844f17bc050841b07521122108c1190de9082e1a087491239039e3ee868b102e039a104c2a11fcd079616a8fd283bf441c8c28c2083b3217c5cd87b083870c2c342844e802f049c0008673002e015a07fc0ff09d254f20d5c395035607b410441bd834602b4a7b8244836702b44f5819503c6321a06dc5bb032a036ca3141ab8bc6233ca8741a18cc60e5442f8ab0833f02b4a07418b92a232a40abc18b1d29039ea1d929108c20d0416f87690e8a1af41b28367291e43a407381a102ad062e2a184ec830b0ecc1514181893e485a0bfc1fb0955057e2f595d08033104c308861d22dd004600c801082b300648a74157803234b20a4c0190d55050600c86b0825331ac569823f17d104861d081f10bca0f0c31086230af650cc22a4117a742142a086c9e100e104262e683b727ea18b433d410789e6000206dc7450ffe130204ec11b279d0246ab3812680e70e441cc85b680d723ec21e406782060cc48a5805700ce536c90e9203267a012c34786a70172001c048806b00e61b7c27c84dd12ba1ad2039d21d218e02e422283bb115a0b8a035d14b00ce480c19894db0d1e02446e1406780ae452c081833104aa0424168810700e6432c00d801d0092019c2f7819700d64afc4e981ab1dce3adc76d80db25de07c4a3a8c63084e3b7a033d14b02120b44865804900e6041c02b8103013a0ffc086811725de046c2648066822f3ecc0a6907c821b040c7738eb719de3b8c97781f121b21324086409da296042416890cb0092006c039810700ae040c12a809d01b73b9c7548eb71db6000c77080b3044e15cc92d80db0856164400383a50dae3b743cb92e1239a3ba204ed14b02120b44865804900e6041c02b8103022e29e404e8a1c822f040c03581171fca1c7459f81f118c5045e081806b25de046c95f8c9282130cc43098294820f0b44901807326e5040e19886a51086040c1c193ab05a2001c083895f2406432c0248057044e3e1c78e813f1d6d041e02b884302060cc4352838308b2041c9d58007045a350c65481331791041e9d580070b2a015c11686031b6d040e19886a508b23d4c1c18fb305a2040c8658049027e3b9a081c3310d4a116445840c99a1e015a05bc0c905e102c660380e0815342042cb906880fb068c426407b8226056203ccb3f1312022c5554025a832175200cc01909b2009203bc1f108ad009600c802500df4784260402591d6009400c8129125900963fa873d0dfa006445388cd004a2204a808354804b006403c8077291e22f40f3811301c205ac8ab88511036240200cc06f11d6006401288808033006403780a8803300640f688a680330b1400c807700f609940de872b0eca469203ac1ed00ad0096012894c803300644284025927e0094037807500fa01e403d888d257a223a03ec075004a4ee446e4075804a01f403d87550fb24b0c9fe8937114e2374496894700f201ec2f6938103ce5002012c075004a24fc19680b111e6251c05b801900fa01ec4288517256616ac49640b78d46249a058c019016e19fc058885100fa01ec0c087010e0a1f6408140b18bc223ca03ac06f11d5009603788eb128e0cb42f7944100ea1294251802480eb01d40588947065a17bca2082e702de35fc46840b180ea14644a3832d0bde510405881a3004a106c1d789150ef502c600c807d00f62144493893f0b4e00940e1870525661edc49681570a7901d64a3832d0bde5104a3c8503083600964a3801900ea01f403d8851124e24fc2d385110e024acc3ec892d27fa07d40584019928e01bc00c802481e3046c640402581e20094a9441038bb2183c34540f180f201ec078894d11d623741898655122d03c6493894d0a36245a012c025066a040c0c940b1887e24da012c927129a23ac03c807b01e2040c050894d11e6025404d807500fa00943c3893f0a3201942f094bd094624dc28485cb0161040e493807900f605a4475894d01e3237495e833b122e1d5c3b540b1a8da20241c7940a803301bc03c807d00f6006419a944101e209f40818f7b030e3b3c7cb903b066a1a8c05841038c861a8c410946d066a510413e892b00f201ec3c3810309f613fc7b3852b02723c0c7bc807b00f23ddc9cc84f719ea24dc3018f7d1efe13444d88593121623c448884af09520a92081c6a309ee1532078c6430d46208403b807b01e21f4c6ed946d1aea13fc72892fb1bfe134c48b40f1866a1a8c07880b189e602c2078c6a30a9a01dc03e80f116fe0cd4a2082791c6e09cc72b82550d460d6c7328b7f036601dc03e852f02e6040c7218e2f0d76154439a8773045e03d468b41038a5e05cc03e807704461cd471740f1866a03c40c940f9a8ea128c28240f182d2190c351882127b613fc3f792fb0a9e118ca368077083e0e64a32893701e2245c07c8e051c19))))) (q (q (q (ReplayFast.packedGroup 6 0x54c40d180ad022230441ea93171c9e2f3a088c1a3022101be070803900de0142088c5e314c103fe563833d155d01be0568cad0fea304c31d81a30e7a01ba070d5310072068c02880ad01fe04440b580e103ce04742b88e9b220d0446056803900a232b43fa873d015e54c40d1817d01c2079c088811c82fb02b401c8cad0fea1cf40578421002702b40ca801309d2089a07fc039015a015c65687f50e7a198ca9481a3015a18ec0be87dd01fe06ac0d0417d8e7a19fc0cf411d815a0f5400c8b72815f2e9c0568cad0ff61f2c4d88057192233ac646406f81c2079c0ef87dc807301bc08e817d00a217ac33180390d4e05142e4406f82fa00b4057811d262e015c31d817f00de1fd439e87dd033f18743408b012a162dca0bfc0ad02fe1fd433386510be505fe343931713ea1cc464a417d80a203840f380af015a06540bd91e10cca1fd439e948f17a902be057803881fb02b46348c48815f0474056918b0fea1cf40288057032a03f417881e703da12ac05795ae81fb03f4028811310d6076a08ec9cf00a10446331817d023a0e5207ec0fd01ba00e207ec11102e601440b580fc82230654056805101c2079c44a918b0fee19fc31d806903ae2f9c525829f158503f602880ad23161fd439e80570bd600e40c4811112de54044cd4069805a01441dd805101c2079c24e84c3098e136c089819f01f90146028806902fd0146028817b055a06ca034c25f055a3334028806900720ab44f580ad23161fd40f08c6111062d92034c24f00a20ab44f580ad23161ff43d9817b1b4e449a028c25f007202b4331805101ba14fc244830529fa3ca40dd4051855a00e481980510a7e00b40de4051855a333415680ad04be462c3f990ad0ff61f2c01c80570cc610f4129833d1812332c02883371b4e4492028c16903361e2c03480511a2a18dc31887ef22a24ab403990272a9d097e1568cd484a70ab48c587f3215a2f0c6d38870849f0ab465c41d782d20cbc15a81d6834303fc0d0424192a60d94611417f805a05fa113cb2713c9037606e80f71f95037616882cf066603741428193106a058c13f8d6509fa53f2107d2491239081e103826329e1046608c910b09c2524a103c68904c2507437f870321fa1d9c178825f06d1078e320880483c317bc06e41cd90b608d411891371a4506c619a95d480f746143af81e700f500f601e856a834f00f4454418d807a0daa0c4c03d22b505d601e873882bf00f437c4151807a0db20a2c03d0599050601e8fcc826f00f4410411f807a4ca2082c03d252d040601e8f1281bb00f486c40db807a44b206cc03d26a5028e01e81e0811b00f434c406b807a18e202ac2892a8e09ba016c6b3005900de32e847c805b00dca17806b29ee015496c84f109b602ec0468ce119a618f40168cc5014614444f940a3a986338c65880978f5e30ac4f9402d805a185455f8aef0cd62c1a046c037285e01ac96c84f100aa136c15680ad206653dc103406b80aa00dc1cd92d909e20ed495f88330bde01ac19891cf011a105c50c848b09060f941fe81051e76009c5ef81c905260b3c7ab862b02da093a046c037285e0ed495f808d055a044c06d408d876a4b6427880550bde01ac24e92bf21a2106404b81b1011e0cc48e7808d1d82187c1bb91910aea27cc60a81bf13a9025e0958520811b0c141da92bf00aa434420c803725b213c40478f0d05fa023450c8175270614847b78071019e3e94129830d1f2902362f7942f076a29e40a080d907fa22c46b0823310063e1a035c03d00720c1c35488c3252e023202ac03d25b213c41da8055113a025c354882080ab4b6401b942f09e254a408092d909e254a401b942f023e01ac6718055180901ae08f92d909e2028c0b183b5257e05d409b852d031254a40b98037285e023c2538421028a1a3c4d0814104f20f94450806b01ba38247ae83870795051618281a6826f120c28f411f841e00da051d2d909e254a41da92bf006e50bc047849d2706142423680710202028c34b8861031a0ccc0a08932814700f424e85090326028c21d4101855a0902051d529182a0156671843d198a1b946584037a5b200dc1fe805502be173a02ac3b5257e05d401e93830a3200dc1da92bf25b213c41fe840304e61064027841b07d616e408984db011e127418286610c0614b403888b90a82033c2bb8cad00721fd43fe875d06f21cf43d98e3f23aa465c0519127068601545b582d313510156003860300aa47a201bc49d076a4afc01b914b020a10249138100820b12741da92bf086e04060ba8508806f4b6404783b5060a00dc2f5815f023e078c0a093a1000e22c40808dad1f5205147a54037a5b20c14278808f076a4afc05990651ea600f4059849d0cc209d43018105117241ac8428299006e001c1c38ca91fca07340998136823f0ed46aa83fd1a9d028683d8db302a23ec204bc0a1066217bc1da95e909064afc11384070326047c0b18097006509e61bb8ef125f6219a13ac49d244e4a6423890a484e71c9c2e7420fa85e02ea0f1c3b507ca16a206cc3b51f4e129c2108a791c560ffc1f280411ac23ea41d186c301b1050653c844907fe519a08ad4a112d5004ea9886650ff61f2c3fa87d50cc60e548a481e313e2266c4f789f5109e0b7c74d8d530ab2083c2fa85232842010c08a84ad0b3a0d640e684970282) (ReplayFast.packedGroup 6 0x59628484112565055e19793ef064901ce0ab802b04ea01341978169027e16ac28c86a90a5614a41648193012a03541248165064e0c9403286370c6212ec15d8509082201cc19e94bd049d055e19780dd02d204fc2d58db902ae11b428486370946129419181f500ca0dcc04d821282af04fc06e816903362e946dc832f01aa008479d82450c6e18d417382e5064a0b2413b85091cb2066209fc169065e4ef4acc8505010a18cc1cb85ed00ca07d470d858c82570cbc0b486370c5e54a48738370820f0ab4437839481f350d40ec408b8d4e2e34029c05303c202cc19e801301960bf4045405380260c1c02b833d0196014c1ca408b8aaa022a048c3db244600bc00e824680f301e414b832b02d204ac0c9407980f209d2045c0e129a60e5203cc1730656032c03c8545060a07ec0488eb7005a049a03cc173011601e4045827f01161a040b981bd028a177406586a7020e0c1407c815b25f6060c382813f03f2166415a413f837a4fa434541078a32569c0b98305056a4c8c099827903f2380a045c173037a05142ee832b01961a9c320830501fa22f416f873b0e8e022c28c803506fa0cdc083408b819603f40b981bd0d4e022c0b981bd23ae03e628380f90a9d022e1858641117a43f409f808b2a8e19fc130413f88be0902083d131123a08e2065c1070196076a095c3330d4e0c14072410782260ccc0c895dd01ee4bec8a5835e81cb0e0c04680ef050a0392065c1070226032caee8f15037603748a14107820e0c12065c10703a101de7a6813f1f5900fe1de83bb002601dc0ab812b00260fd41f883ab07ba00fc065834d073a06f4127867f068e0e52065c2c500ae093c00f85b9066a3ce406e82ad06020e5403b80fd0c56238c915911105f206d4269823513fd00fe02b802d053e0fd4009812b08ee0e748e980e103de00fc14b82b3017500fe2dc82dd01161e3439680cb058208d401f92051a150d36009802d05e504ae01683bb07e20c1c19f849d098a044c1a6812b02d2072e0ec9435072904ae24e83f1098a00b40e583bd07560b2c1a68113053e007c1a7812b1d320cb421a81e90a050d3624e834c869f0a5c23b839d01c249ec0ad834d886a14220e5c46308ce072c25f850283970fd406883f1027a0c140e543478c7a0f021a1c01303e20e5217cc5b905ae0d5c86181d31401055e0ab83bb01650b86272851b068210e20abc2f907760b841ee85b907ea00b41f882cb18ea0004932835d0686332c61b8cd50682087c0ab434380020b2c63a835d00ae494c10f85bd1376336c1a08c3a85f30fc41dd82e105f22d9402b85bd16d50be62dc80b31de6044c08386a305f230dc6738cd485f3041c1a182f918750d0e2dc8ef302261a8c45e8c7b19b60be62de805685c30eec5e480570b7a2f0a163c64129d1008619580208567041c48742a18cb644220f5c4a703d506061d98180824b049417c4165865e0592143c6830de507062f681c083d706f40c481a283af143c13941bd83ae00b40de41d7853e145c14b41bd82fa145414b41a19a4608b4759419585c20b7c0eb40778ace01dc977416585ce05920acc19504d606f41a681a0810f1cf43a8807a8087155c2ef8681058e094c150828705620acc32a850f0a360c24a1a82e1109a44c42fd85f90226010c85f81eb068e021c24d849908f20562009c01319a5025e00980968253004c0944079802601e201ac01300690c5e00983168403004c100433f802616d2014c01300510cf60098cd88653004c590431d8026138a18cc0130ee10c4e009955e8623004c9f6430f80262672185c0132a250c1e00989a485fb004c57f42f3802625b2178c01318310bb60098bf68113004c04442eb8026274a0e8c01303a10b8e009857685af004c5c842d380263382168c0132a290b360098948858f004c47642c5802632c215fc01317650ae60098c9e856b004c5ac42b380262f82158c01318650ab60098c408557004c56942a580262cfa151c01318a90a860098c1e853f004c6364297802627ca143c013166109fe0098b1284f3004c5a6427580263372139c013150109ae0098a9684c7004c577426180262c1a12fc0131989094e0098c44849f004c6714241802631c211cc0131969089e0098be883bf004c56241d9802630520ebc013170506f60098a3e8367004c52e41ab80262b9a0d0c01314ed067e0098aaa832b004c517417f802627720bec013192505ee0098e7b159505de00995ec823b046ca1a411180261234a828cd281ff57c406a404d8026013207ec01317a503860098b02816317ac1d882a2815f08e466540ad98c2143c65c406f8ade0902034c20d17a901469bc821d0e463a7201ccafb058a30ea00ccc09068a2f0a009c0690cc60e540288039002601bc2f68d0503ce068c05680191d3615c45d3854702d609aa037c051002600e4037855b016205ec0f3942f034607645b7406f80de00e4057952900a2004ca1780fc80df4c5c01c868100dd02be3408039034602b405785c323161fd43a885e315860c3ca8740af8072068c05691e1262e0f52037c1a302ed004e01c81a3015a038460980af0026326c530401380de108401c8051015a004a057c06f0842038401c8051015a015c07f801382d602bc65687f50e7a004a07fc0ad195a1fec3f987cb0e8e044457e80ff15721ba458241119826)) (q (ReplayFast.packedGroup 6 0x1824296405f894e13c41fe852d02723fcc7fd8f2709a6017a014c02b005a0c2c02983bb067a09d430182e30ab2340404880930052162c7fe86331322131c0de900916ce038412d8e76812700ac01690b10166414c8f282db083e024c14f40b3a12600ac01680b3083e426404f80930846372484d409f813e00aa059c02b005a034c06080d1250640f40598dc91f06024c73b8259055502ce90e8408812300ac1dd82e30c06424c19e82750ab200b406b83c928da167484c87cd0f66024485883db08ca426c211829e812300ac1dd82e30c0600a48a0858b012213c41f6899123ca03a418c4053849e19fc02980b3072a004c015825f00ae111c04fc02d053d01ee067911e80e719549749346809b3ac4010402b849e01cc03d802b01aa097c0d1817d0c7e013433f880b0f3e0b14175924680f70e540ec817d00f60a5c341804d135501ee0ec868301aa068c039817d0c7e013434587450eae027c03d8394813f035404f801303b2068c02683950626213204fc04d02fa18fc03981d901aa068c0b58683072a1a2c3a2809e81ab01cc06a80f9072a05f42f5814503b207ac99f82c481ab01cc07c86a702fa03540ec813100f1035607781bd01aa0b12077c013072a1a9c06582b706660444070831303b209d411f869d23121f92039c0ef04aa05f414f8513009a093c33f8395025601cc08e81d882570e54026815081df05f414f8513009a093c33f80ef01c103e61ca80f9037a013418882750d02066a083c33b0cfe1a2c3a287570af900ae015800e81f301341ca864101f2003c01582750d0205f415680fd049e0a7c16282df0a261f7410540f982fa0b5c1ca819501f20ab412880e081f30b5c0ec8395009a190407e8107053e144ca1a811318be0a1a06ad33f072902c661482bf109205fa026c0b1058a01340be825f01fa0e54175949a816309d42f182c501c201340bd829702c2076412783170caa02c434f85d102560e52058c2ad102e207439e87510ed217dc1ca40a5812a013407c409f81c256b402b409786660232032d09503a6038a010c161012e0d4c196816d064a09d4068823b017a008417286350c6e009c03281bd0a1210440a192b30025025e0b0832d012e0b3c1a88249013e0a3204bc161012e02943538305042902960b086a71eae14a4243854e813f0c140e7409780ca05841ca80970c6218d4052809f049e05dc058863701b205940da8141032603520dac1770c6a18c431b8f57034e05940c9c641037a140c28c8475037505960098275037a10448ec946d0b6e0b8c41140ff81fe1422052c0a5032606e40bb40a5803a025c31b8065049e06e40a080d5014a10740da828a8283058498082750c6a18c431b8065065a05dc058801302ca038c1bf831b0a121414208946d0a3252f40a0833c82cb18dc03281bd04760c7c0b24193803a058404b8395049e0b9c318863700ca3d5c20e8641037a140c28c8193037710cc17189808373025c31b8161065a17bc04f841b0a12140c18f828d1ada0ea43ad409f826217bc1738637065a3a640e4809f1eae0a4c20c81b5863e14220a8c1bd01fa0bacaa340b18c6a0b941738142812f05841ca8065037a0cb4127867f04ea0a5c12f8097002617b40588177259a0b1c3ec881725ee341419e40b18bda0cb405885ab013205447ab8d8d26ba1064125827102de0a9c9314099865a0a540e4809902de129406a84190a11025e16280650cfe0e5414b82750bbe0b1c04b4161872a01940b0419baa8e03f20ccc1bd052e0ab4103825e82f339847c081791dc1064e06980d9055106463b4954083130a94113833f2869060e32080e1053e145c18582d3051209b406582ec82c30ab41278297284603f2095c2eb0fc9047e25a826a81ff553c28240ef81fa015c0878394818f0a241ca4085810a0252062c0bd02c2244a042c08500560312042c1890109031603285f1001d030e14484af068d02e624e93830a12130c294951680571a3c0328110801f05a400780b901860314063802b031224ba007c065065e003c31986350c5a047a007c09501fe0cbc032800f277a142431b819306460c9c87381b901de03b425d806521e2062405d818900ca04ac17182ed08ae3abc7ed400f812a03fc0c4832f00ca003c282950703260b24082832702ae3a6405f841b014d041619793c121ee106c6e68e78801f025407f8065065e18dc251832721ce539420f893121ee004c0c9800f0b1903fe0c4832f01a214a4282863725ad02560329528810b019405d407381c201960b4832f0326021406e802b065e026c04a80650a5201cc29580fe80e7021406e802b0136019404a807280cb566428284a300c901ce04280dd00e653d41838529037206441274085a9ea01cc00982750aae05a4127863d2a3e066419b8085277a142428c84930fc20e5416f80fc810b066419b8169020a066c5d2807300260bcc13a824f08220214a3691d9228a3cec19e841d08da060cacc862f0c6601949b285b683330414039801305e609d40b4824f065e0c8c31b85090a0a060c2088519297a0cf2082c169065e1aa408281b503320c920dac07300260bcc0b4824f065e06440ccc27d0325064619b827502d20cbc19386370c6218d42848505082251b40ab91bf228a0aec2db833c8307066c19785090a0a51b48ec954f08da00c42b094c103d1) (ReplayFast.packedGroup 6 0x13c4e48957006e081442d404f801e22f43a1879f0e761d1c16f8045024e000426d8e49096612544ac89a310b6081417b834513bd01364c98975131a265c0668994808b003c27a80008087003c10f80d90c66506a020c00f0d4a036c10c403f8ada258a014c00f005200fc02780430efe068c2dc80350b7a010402285dd0d1e1a5c2f690c90cee452416a84db0c6218b4026868b1052202c2c5876908d61e7c1ce938d00dd011600785b9005200fc02780350b7a010402181a300a618b433d805b0b1e0e741df83f9008a309c11882330436367a02dc1a3009b079c02640538b12161c0f3839d008901369d0804d02ba2ec2022c0531846011463c405389d64f7a006c11b013a0032027c5b9007e068c014802b0082010c0f8804d185232cc5d881c704c901360228c23188654cc5c74045873e32541708ba680872d5c5978b7705c22c42020cc87194a30dc5b2890719a900fe00780290b7200fc01a84f5219900fe00785bd070200b466a8da7194a30dc5b28c61015a19fc17084e5038e19042808e2c806b336c61d8ca905c22f22015c00f0cbe19dc34790cd0ab6425c1ef85b30902506a014cb611862331c64e8bbb05be0d04099820f0462238a012cf552106133c83f4023889a2e3a010c4d11951007e6d58fdd045e40fa00ec8890b7a2412009c00f000215b4011400f8056004c007801d059a11ba00ec01f003a004c01581c1001d007e00e801f001f0104026800f00420e54070829700ea060a010c00f00560074009839501c2093c33f83bb257e044c1878198801f00840158013093a579c01481670f2a003c34b83bb0b19003e014816302b601340078395061600d401f8113004a029201fc02b257e065ca8e8013005654642969298806b00ac24e8813002500a602680210056004c24e95e7270603fc0c2868f0d2e23f405f80bd1386431a007c02b093a0074007832f012a4ec40b480c50c1a14a428489131d5a041405f8156804342c4010402580b60112010c02b002600841dd92be804300ac24e94cd03ce013400995e70616007408980210b0a246c17f82ed235a0b4c07f9041206205a40c3812906523954216828880430134015800f05e2079c00e8113093a004c18582ff05da0b541dd8813115a41040c483f3208e10a4014401f82c20222009c04f010a0e5400f8053006a004c0438817003a05cc16b80b110de094c35082b0802700d40298395060e004c1a18020802700d4009802b072a013c31e803f010a007400f833504ea010c183805304d60094083405ba86a36ec19d831c807f004c15185e5003a00d4029804f003e0cd41ca80130c7a30a411c82a30572143c0834035849e00fc029804f003e0cd41ca8085003a00d416b911305d2205a01fc02b093a00ac02983950026347c67a8113073a1d7c3a087bf007e3b3413a403f805633d42788519007e152a029c04f010a0762027c01d003e058402681bd060e01041ca829703b2004c31e82f10d161fa487e8a03023d0136016802a80830074156401f81760076015801d0d4e007c1958041239e037424e84f11a3e360c05c816f0245010600e8079003f09d400f80e1049e0b140ec875301f9007e015849d003a032c1ca8e7b04ea004c015805703e229cca6c401d808200ac24e802d003a0c2c13a8395032a013c08984c7073a0eec0099309040207cc0ef81ab04c61b94130401d805612740268113098e0e74016801d00b60c1c0098275067e155c1ca864100820bc400f8a7c809f0654178833f22190136015802d067e00ac00e8041005a016c18381ca808b300c2878226803f07c400f4041805600b40bb82d300820e543208095037a1a2c3a280fd05be0b340268394808302540de824f00ae0e5407080fd0cfe0b44087402583ae06ca010c33f1099007e0ac8272803b007c0158053003a022c2f6833d05c60094aef802b077609d42ac802d02ee0b4c1e480d70b720fac2ce80210f8d0096015922700bd00861ca86410056127c2b187dc803f014c00e802b077621d401685ed06624afc2d5801f10d200841e284b6803f014c00e802b0776127495f802d02ee0b8c13a887503ce07dc00f80ff01021d3200fc113067a15640158053072a06042088024803b0cf400e805300560eec2dc8603003e00b4022858b0b1e18cc31a89910abe157434b84c700c627a444d8305053100761718603003900a618580c6803b00ac0298029003a00b435384f110d6013c7e8401d805600b41dd801d093a4afc07f81870169007601583bb005a007424f80a7015602f48638095098e4d249c14029805200ac01680530776011402083eb00c6127c2614063a8da00ac02fd2332531011693a8df7216200ac02983bb093a4afc3308174808300ac016830b00a601040cf826103560aac320849d10260c241314041867a00ac02982750ab200a4016830b01ae01042eb87d70fb61f24396859f008a017c1ca807504cd017e015805304ea0cf4016830b0776097404f8cf91fd610b43d1404584ea00ac016830b0bae1f6c3968e3d04d23974111845680830eec2b384a7047608f40208e3d1cce39bc022825700c60e1c1d38e5d0eda47548f28775029203ec0488e7508ba0f342698139128901061dd8567094e096c12c8feb1fde3f6c0208063070e47548f283a70eda1dd40a480fb00be3fdc3ef8ffb0123))) (q (q (ReplayFast.packedGroup 6 0x45c44061800230c202fc0011885016e0008c3c80ab000458b4053866a04dc0cb808d01364bd2027c67f03c61d1c32083410542039a026c0010219010e0008c2880834f94007403f807e01046d7403f9f5a00fc83a8147029a3d348b48ee0807f003c01f84f5008601dc7708049253e049c8658045a18e5662021c00f000213d401f914b1f5a45a497d8ee1031e05e403181c7060501067d6806d029642848c78ee0807f003c27b9075007e3b848c78f4d028e3eb201fc14d1f5900f60188e990496377a01dc001065a3a64445403780020bfa00bc001070a0792004c00103f609341c282d51fad000e00081db007d0006007806f002e0b7c001804501ee068c00480570002136c0ed805523a212e401b89da802f013402a80170085000e026804300aa000c00bc0090081000e007867f0002005c1ff805512be452c0228009024e01bc16f803d03b6000c01d804f085e10ac43b8e8b0266276a027c00f01ee00240378045138a0694629403b801e03dc01d403d801e19fc02a804501ee068c004806f03b600f438c8088807b002403795330079005e1ce8017009e011400481db001e018400480f700b61a941bf800f00c20114004812700ae0004339913700be214c0e68d26809f003c0308009008a015c8c693ab084a01540ed804d00a602544ed4017802e013c02ac00f01ee0114640800900de27445d3815318f1013e0078061001203dc02d8045024e015c00086730d4a076c02781e700aa16ac00780450012076c04080f7034601bc03a828880ab003c0fd828325bd013600780f7001201bc02289e5193a06945dd4043801e03dc004806f008a27d45ea81a519650106033899a807b276c652848518a5005e007804500c2002400b403b801217ac0264009801e03dc007833300de011435281a300124a740af807929ee00ec041884d17e500ee00780090d4a057c609807906664a74a7b806f008a068c08d80548013003c042804500ae01bc35280090f421d1401d8ba7023604843af8bc3170245fca94403b801e015c03780090f421d14a8080450d4a00ec01e917f15b500f6a21806e8077015c037800905be021401d811b078600dc652403b80ae01bc00487a10e8a011401d8c86801301140d18085012601f404b8c870012010401e806f05be01bc02b81f1008a4c24648403d801e011463c8133190e0ccc352839d084610ac0d6803d001e01bc02b81f100c200043398f1f1bf6452ca3684088013003c02281a3010a024c03e8097190e31e4099806f00ae07c4481800100c219cc33883ff18ea0b2c1f2813d013a3c9469d822d046a3c5c78d80090085027600780450139010602281a3010a024c03e8097190e320463c813300de015c0f88333013e003c02b800100c219cc3388f2112be569cab08041042d027e007804500fa027619986a50079025e037809305be015c08d934707863292049c06f008a2e9c08d9347176101f600786a522fe01140d1806f2a52024c03e8adb02364d1c572409380de01145f9811b268e2fea03ec05700de07b404285e9008a01f2042c045034601bc626811b010a4d1c629408580de2e740228c4d02364fca041c06f008a0452026c00f00020184339804c8103003c343861d0c3601bc9a0800080eb003c2ee800100c219cc352809718d2013696f8955009900de00787a10e8a01bc17786ef0f321d1c00084db026655f401b406784222ec2030c075008a076c02b8085001e01d4022812701263b7400080f7010604b42698ee5218e3aa4030840307f248740338081051e3ada042c00f000201d4022812701ee027400380850106125426d81a309661e8437786a51d0a055422c813b044a0cc493a8eb6813b027429a4093801e000404e8075008a049c1f683eb1a523b9c11a822d1da24eac0034085801e03dc0228c8100ea049c75481bf13a1020e042806f0236003c04980f700de027c2e6883d020618b46fa8bb1193a2b940418c52813f003c0378057008a01d40938001013e0954198810307fa100c1f583f71dc234a476e8edb137a000c0528eb703e23292052c00f00ea0114093809d0d4a1fac8b3800704523b4204fc05700ea0114093806f03f608dc75b409d8db2003a04ac05700de526c05b81f11785024e03a89da81232ffc5c2408b8a3632fa044d4f700a9021e2e6800e810b011463c4081801e37bc41e4075801e01d419986a501ca3bc203ac169001e1a94199837d23760e0a037c06f167a003c5ab8075092a18fc5b785e10d0203dc5b0804503462ddc28d880b0f4a2c42037c00f00de1a9407b8b6102be2d5c58f8b110dca2dda03cc469001d01be5ab80451696261c00780f700de2d8203ac045169501be0df81191621018e0788b6080bf01b442981cd04663ad202dc00f000219cc34b804c80a7003c000867302e60114093804f0ce2069cab0805300b608cc40f405b82e6011409381bf1d41014e0b98045024e06fc690404f838a14ec0d0404d801e0634080948d28b60114093804d009e014c60181bf136a28d451b81191449014e0278125008a049c02b885b00a6016c42982350462348a02dd3a103f649d40e9888711bd014e42d93791dae349c7698ecb04660c3475a8e9724ea44d40b8404d809a013e02281da809b01140d1804d009e2d844bb897f0dca262a027c045024e0b7c45e873b0e8e) (ReplayFast.packedGroup 6 0x3c4081805f24460fbc1f480b3004a03e200cc007002e008c7a4885520ae008482d4015a296004c07980f101d203ec02f80c7000a001c8b492fb0272063c0fe802f004e035c1ed885513dd004e00980b1007610042a840138076021c2dc8005000e017c00b802d0346004c02b8baf0061004e01d83fb0802005401d85ef007a10041fd83ef0026038402f80470066013c13d806b0032092403f85ef0a0a110c046816d0836026203fc04d088613fc20d8e788033002404e801880d7017c301404f8bde002402f828d065a180c04e805f003300640504033808e00f401680090076100401f83fb010e004c02f8005002e45a497d80330c6202b403590db013a01fc0348c5101b6013c05d407f82261412035c5ef04f60232019c5ef01c2017c03680e30886028c019856500d500ce085841b006500f6009862f00da1a3c34881ae805b002401d83fb07de004c070805f000a00b426184c9002245a40248c1b013a180c00c403b802600140864013809639cc02f801301661a44713802507c602e4004806f0c620014ac7895f227e0314863818b053203f42728ca8804b02e4004806f0c5a18bc059868f0096079c02f80170cfe10142c385630986278c91386030b824e9c0ea92330eb60f6c7b980d301a2037401d8139004a02bc25080c31361004e025808703fe0754009868f0d220a42009c04b0026432a011c0cd01de083401140158bde112a009c3fb00da18bc2618087274e10041f78255017a03040768139036215442968012800b00149bc8097007a02ac072806d002a038a01ec005012e4de403f8017043a1c8c9d0829b1ebe4a8400d80e3007a02cc03480a1003241fc7f0808b20b50286034801720da3f7c82b808b894207c404380d4803301a400b80a1094200647ee81f10115006606680d90bea132c043801903862f3a050d061016e3d52034d1e900d1025e07480f1101900169bc847b01560394036868f0d220014032406981de4182027c5371f4e12bc7544031833a015c01881f1009d00c633f819d0062013e04d804f178500c63de83d30aaa2daa00bc01700be015c9d5800700d2336a00bc05f19b6025c0698031016601bc347862d002e161c2c492232742180c14c4017806202cc348868f00ae005c08b81148063046404b82bb01a6028481f9049043a07740188221010e005c6ef83db2542371c06c40a1812e0aec069821d0062077415e822100ae04046ef83db2542021c050906d20c23d5483f80b789a20362050c0af16ee305c4868d5e812f087c08c4085800e04d4097859b26d9005e0fd824d002d01c6863806f0c5e4294238958e80b30164038932118ea0b2c8388f8301ea0282038c00900be004402c8085007e03ac2288097016e044c839846d00e214b40a381b71ea902de3019082812f00240088059010a017c01f80eb08a2025c038c0091f623eac03d846d09fe01c42968f6f1f4a06dc786821f09a2203c003409780be002429b8d90810b4114825846d0a5a3e640db81471e7d016602f8011001213346548059007e01862988c9c80b3017c63a9265043e001c14c859b080204d402b4011802200fc02f932120d2002402c85331f51016663a92651b2241b2008c009002214dc7d440119f52015c82180610586248c075805900220134834401188a600448da4083899a0412004c00900bf020405b400bab824e8463b4009801241ec863807b0226025c83f8057010a40e4005805f010641bc2e98cde8017002483d90c700f6025c089907f00ae021481c800b010641bc25084d50ba62f3a045c087015d02168248221000e57044f685af0096075483e808703fd020e2368a848017002483d811320fe020c2fa808480130024654808b19b5002607f907d0012015c18a913f018e570490e89ec801314640058f1900121c8cadb4009a0fe03fc83e8057010e00242ee868f0d2e01b405786310e4611ac5ea905b089e043a004c00900ae088483f811b00da18c439193a120b6377c0578fe103e2043a08dc69104420024285932d00c9002e28c80ff20fa0a6c00580dd2b6e046602b811582ba2f52005c3e120c6489c83783db010e0f9c1f785c1007e36c48d0800a81ff03fc301907f0b26165483388a5000d03fe06980f1043e412400385af0c0641fa01ac035197d03f619b869101fe03f419082210531044e03d92d0822341b434d9056804b418401280d8821f2824044410d9052015a084c50d00c100a63488444800300040144035800200d2011c00100450076000801c820f00047c54039800200e2007c109001d041600082f48207000499d410180020e1207fc349001d03f600083d081f7000485c40f9800225ca07bc001119503c600088fe81df000448240e98002467a073c0011475039650b800e81c3000460740dd8002278206dc00112850366000870c81af00044cf40d580022222066c0011399032e00084bc818f00047dc40c58002562a05dc001127502e633e800e816f433400740b589ee003a059d0c9001d02c6351800e815b19b400740ab8cbe003a053c4f5001d02960008c2c813f0004611409d80020d5a04dc001186d025e00082d8812b0004596409380022852044c001166502160008c3e8107000461d40818b96003a03ec001171d01e600082d480ef000452440758cee003a037c67b001d01b633c800e80cf)) (q (ReplayFast.packedGroup 5 0x18c1a5933f03da07c46018ab3027e002a00dce9f16c100665b08043014a01dc033933f02ba014460140179942005600280a716c232040d18e9f177d003e008800f00ae003600280a7001a010c04f807d01120b7c32e81331e7a1d2417d820d00b500360048005014e068c001800d00262db45ad815d1f1a01445914013838e002400280a70346004c6548e9f191d004e16f80110006196c106815d082a4eac9d08051067202447ec400d800a029c5d38bb509b62c540e39369073e00343d0822f0321003e28d80431952015c5d88007841a0d0400780068023000c8a580111f9e004c029807880270014201801300360874025810c8027001400490cb08060fb405f80c1043e182c14c80348023001400180090092029c8658045253d000e00280a70005003e39193ab2742007a001c0090005002e5db94251931002605a8005800a002405c808703f6003c20083e7002a017c02b8017001600449ba8fdf254213447ec4009802a003c00280090026021c1f3840103f6015c00880171fbe13442668fd90ff23f8a00bc51d00b9004e004805f001e02cc03786910c62008400b83c9099a0074003801308ce013492b811303d206dc00c4013802a017c00280a90026412a00ec0210012005c26684d100be087c950807b1ea1005e037863101661a44347805f000a005c0118013004a087c10e872305363d7c235807b1bce0444844801d20d500960118007004a08ac8354025802a003c1f480c88047005402f8023001d008600a805f001e00146548105209a0084011d04305360fa43018d0f23d2413a010c01500be165c2c980071ebe413a00ac00500f1004e01c8056801f017c020800e802300140fd807901be04147e9400f807e0084002807900120054043800f016601bc206805900221a3c31688af0822004c99e86030532015c01c807120950056010801500ae00140fd8079002e008c3638fe31fa601ec0898039043e392a011c0f717864e1c04d4021800a01e414d802107b642c402b882907de4dd2010c47308e20374069829b000a01e40108087016601bc34786910c6218b42c4858701ce0f8c687806880430024002801703f6082413780cb04860d04298905c802b00140fd800900f214c41218fdf01063f4a009c4cd00c100160028013002a008406880f10272015c9ba8d0f010e4e9a010c021002a4bec009800500be005cad3813b027a463c017810b019e03a41ed935d0c16008cadb8ed901de053a011c007053a02140664021a2ea00560d4801380be001400980e901e2031c07980fb1c72452c00a80210032377c31882e500da01bc07c80871b8500868a5801301e6) (q (ReplayFast.packedGroup 3 0x15a005c0811ff2010a003c0030012001400880a70016003c0038043013e01f40068093012a02240ae86e500a20152006d02f00f9001e02b800900060044005800f000a029c0068015000e32a45a482e10025005600280a7174d003600480030022002c0078005014e068c26d80151952001c58582030c4d001e00480030022002c00780070019005600480030022002c0078005014e068c31387af0f3622cc9a3400f800a029c0d18c810032015c0078063002a3644039400f99522eac0038ca08017002400280a703460044001800f1902005c00c8057001632a40038baa8017068c5b08c8100ae146400284db0036) (ReplayFast.packedGroup 2 0x37011e00240028003000e02ac00080a7010200ac03a8057001a1a44005800f1a1e344c14095d4801f1a44347937900ca0abc8c68106801701e40fd824302123f4a000c0570012001c040800b038e00047d9400da29600a47e7400b80fa001c004800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30388 : (runProg 6 (evenMask 217) (s30388,get4 s30388 0) p30388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R Z7578 u28 28),(R u1 Z3 1)⟩,⟨(R Z915 u90 90),(R Z5062 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1863 100),Z5566,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2850 u56 56),Z6906,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4243 u56 56) u120 120),(R Z7766 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5176 u84 84),Z1114,Z1114⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z5771 u56 56) u120 120),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7041,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4579 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5309 u117 117) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2339 109),Z6709,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3455,(R Z7173 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z676 u30 30),(R Z4945 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1657 u80 80),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2599,Z6805,Z2599,Z2599⟩,⟨Z3661,(R Z7357 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3966,Z7603,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z5086 u84 84) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4294 u90 90),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5198 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),(R Z7068 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z484,Z4654,Z484,Z484⟩,⟨(R Z1495 u125 125),(R Z5338 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2411,(R Z6733 u80 80),Z2411,Z2411⟩,⟨Z3517,Z7210,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z4969,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5466 u91 91),Z1729,Z1729⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,⟨Z3715,(R Z7440 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R Z7689 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5114 u84 84) u127 127),Z1038,Z1038⟩,⟨Z1966,(R (R Z5650 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4343 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5231 u117 117),Z1182,Z1182⟩,⟨Z2177,(R Z5846 u127 127),Z2177,Z2177⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1560,(R (R Z5372 u90 90) u127 127),Z1560,Z1560⟩,⟨Z2485,Z6753,Z2485,Z2485⟩,⟨Z3568,Z7240,Z3568,Z3568⟩⟩,⟨⟨Z773,Z5005,Z773,Z773⟩,⟨Z1755,(R Z5494 u91 91),Z1755,Z1755⟩,⟨Z2681,Z6865,Z2681,Z2681⟩,⟨Z3782,(R Z7491 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4150 u84 84),(R Z7740 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R (R Z5148 u84 84) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1997 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6996 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4416,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5279 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2246 12),(R (R Z5871 u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3388,(R Z7132 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z628,(R (R (R Z4918 u56 56) u84 84) u120 120),Z628,Z628⟩,⟨Z1606,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7279,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1847 100),Z5519,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 Z2780 62),Z6890,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7527 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7586,(R u1 Z12 1)⟩,⟨Z921,(R Z5068 u84 84),Z921,Z921⟩,⟨(R u100 Z1867 100),(R (R Z5574 u56 56) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6914,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z265,(R (R Z4254 u90 90) u91 91),Z7779,Z265⟩,⟨Z1121,(R Z5181 u84 84),Z1121,Z1121⟩,⟨(R u100 Z2067 100),Z5777,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z3191 62),Z7046,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4598 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5317 u90 90) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6716 u80 80),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3470,(R Z7189 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z684,(R Z4950 u90 90),Z684,Z684⟩,⟨(R u1 Z1666 1),(R Z5436 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6809,Z2608,Z2608⟩,⟨Z3675,(R Z7407 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,Z7625,(R u65 Z29 65)⟩,⟨Z976,(R (R Z5092 u84 84) u91 91),Z976,Z976⟩,⟨Z1935,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1935,Z1935⟩,⟨(R u121 Z2951 121),(R Z6935 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,(R (R (R Z4304 u56 56) u90 90) u120 120),Z297,Z297⟩,⟨(R u7 Z1148 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2138,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2138,Z2138⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4681 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),(R Z5345 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2429 109),(R Z6738 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),Z4974,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),(R (R Z5472 u91 91) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,Z6838,Z2656,Z2656⟩,⟨Z3756,(R (R Z7446 u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R Z7693 u28 28),(R u65 Z63 65)⟩,⟨Z1051,(R Z5120 u84 84),Z1051,Z1051⟩,⟨(R Z1975 u110 110),Z5711,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4354 u91 91) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),Z5241,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2188 u110 110),(R Z5852 u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4724 u56 56) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1571,(R Z5377 u90 90),Z1571,Z1571⟩,⟨(R Z2501 u110 110),Z6760,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3574,(R Z7248 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z782,(R Z5012 u107 107),Z782,Z782⟩,⟨Z1765,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1765,Z1765⟩,⟨(R u100 Z2695 100),Z6870,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3787,Z7497,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4172 u84 84),(R Z7751 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2013 71),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7016,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4450,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5292,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3427,(R Z7136 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u109 Z635 109),Z4927,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5407 u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2563,(R Z6789 u80 80),Z2563,Z2563⟩,⟨Z3619,(R Z7293 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z868,(R Z5043 u117 117),Z868,Z868⟩,⟨(R u100 Z1851 100),Z5540,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z2792 62),Z6894,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,Z7535,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨Z938,(R (R Z5072 u84 84) u127 127),Z938,Z938⟩,⟨Z1871,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2938 57),Z6919,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R Z4274 u90 90),Z7796,Z270⟩,⟨Z1126,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1126,Z1126⟩,⟨(R Z2080 u120 120),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7054,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R (R Z4607 u107 107) u117 117),Z436,Z436⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2364 62),Z6720,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3500,(R Z7198 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4955 u91 91),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5441 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,⟨Z3690,(R Z7419 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4063 u91 91),(R Z7633 u28 28),(R u65 Z33 65)⟩,⟨Z983,(R (R (R Z5101 u84 84) u91 91) u127 127),Z983,Z983⟩,⟨Z1949,(R (R Z5635 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u121 Z2957 121),(R Z6942 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4316 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5211 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2157,Z2157⟩,⟨Z3321,(R Z7081 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z500 12),(R Z4690 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 Z1541 126),(R Z5350 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z6744,Z2459,Z2459⟩,⟨Z3546,Z7222,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4981,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1744,Z1744⟩,⟨Z2662,(R Z6844 u28 28),Z2662,Z2662⟩,⟨Z3760,(R (R Z7450 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4111 u56 56) u120 120),Z7727,(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R (R Z5126 u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5719 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z6979,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4362 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R Z5265 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2198,(R (R Z5859 u117 117) u127 127),Z2198,Z2198⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z564 12),(R Z4904 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1581,(R (R Z5383 u90 90) u107 107),Z1581,Z1581⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6764 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5018 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2723,Z6881,Z2723,Z2723⟩,⟨Z3799,Z7510,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7756 u28 28),(R Z164 u36 36)⟩,⟨Z1105,(R (R Z5160 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5752 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,Z7023,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z364 71),(R Z4519 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5297 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u100 Z2279 100),(R Z6131 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3441,Z7156,Z3441,Z3441⟩⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨Z1639,(R (R Z5413 u90 90) u117 117),Z1639,Z1639⟩,⟨Z2573,Z6794,Z2573,Z2573⟩,⟨Z3635,(R Z7298 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z879,(R (R (R Z5051 u56 56) u117 117) u120 120),Z879,Z879⟩,⟨(R u100 Z1855 100),(R Z5547 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6898,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3854,Z7559,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5078 u84 84) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u109 Z1899 109),(R Z5586 u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2942 57),Z6925,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,(R (R Z4279 u90 90) u107 107),Z7842,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5193 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z5796 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7058 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4614 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1484,(R (R Z5331 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2401,Z6727,Z2401,Z2401⟩,⟨Z3506,Z7203,Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4960 u91 91),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5458 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6820,Z2629,Z2629⟩,⟨Z3707,(R (R Z7434 u28 28) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R Z7648 u28 28),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),(R Z5109 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,(R Z5642 u127 127),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z6955,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4334 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R (R Z5840 u56 56) u120 120),Z2162,Z2162⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4700 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,(R Z5366 u90 90),Z1554,Z1554⟩,⟨(R Z2475 u64 64),(R Z6749 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3551,(R Z7228 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),Z4986,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1751 100),(R Z5489 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2666,Z6849,Z2666,Z2666⟩,⟨Z3775,(R Z7471 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4126 u84 84) u90 90),(R Z7735 u28 28),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5144 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6988,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4386 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5273 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2214,(R (R Z5866 u56 56) u120 120),Z2214,Z2214⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4912 u84 84) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5388 u90 90) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6775,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7261,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R Z5024 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),Z5511,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2744,(R Z6886 u80 80),Z2744,Z2744⟩,⟨Z3806,Z7520,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4216,(R Z7761 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1109,Z1109⟩,⟨Z2045,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2045,Z2045⟩,⟨Z3120,Z7037,Z3120,Z3120⟩⟩,⟨⟨(R Z386 u80 80),(R Z4556 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1364 u28 28),(R Z5302 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6397,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3447,Z7167,Z3447,Z3447⟩⟩,⟨⟨Z657,(R Z4939 u90 90),Z657,Z657⟩,⟨(R Z1653 u80 80),(R Z5421 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2584,Z6801,Z2584,Z2584⟩,⟨Z3645,Z7336,Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),(R Z5553 u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2839,(R Z6902 u80 80),Z2839,Z2839⟩,⟨Z3861,Z7564,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7579,(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5063 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1864 100),(R (R Z5569 u56 56) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6907 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4244 u56 56) u120 120),(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R Z5177 u84 84) u127 127),Z1115,Z1115⟩,⟨(R u100 Z2057 100),(R Z5773 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7042,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4580 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5310 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6713,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩,⟨⟨(R Z677 u30 30),(R Z4946 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1658 u80 80),(R Z5429 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2602,Z6806,Z2602,Z2602⟩,⟨Z3663,(R Z7398 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),Z7604,(R u65 Z26 65)⟩,⟨Z971,(R (R (R Z5087 u84 84) u90 90) u127 127),Z971,Z971⟩,⟨Z1925,(R (R Z5614 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z6932 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R (R (R Z4301 u56 56) u90 90) u120 120),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5802 u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3302 126),(R Z7069 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4661 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5339 u90 90) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2420,Z6734,Z2420,Z2420⟩,⟨Z3519,Z7211,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z4970 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),(R Z5467 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2649,Z6832,Z2649,Z2649⟩,⟨Z3716,(R Z7442 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u107 107),(R Z7690 u28 28),(R u1 Z43 1)⟩,⟨Z1041,(R Z5116 u84 84),Z1041,Z1041⟩,⟨(R Z1971 u110 110),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6965,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4346 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5232 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2183 u110 110),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z550 12),(R Z4716 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1563,(R (R Z5373 u90 90) u107 107),Z1563,Z1563⟩,⟨Z2486,(R Z6754 u28 28),Z2486,Z2486⟩,⟨Z3569,Z7241,Z3569,Z3569⟩⟩,⟨⟨Z774,Z5006,Z774,Z774⟩,⟨Z1757,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1757,Z1757⟩,⟨(R (R Z2689 u36 36) u56 56),Z6866,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3783,Z7492,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7744 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5150 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2007 71),Z5741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z6999 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4418 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2248,Z2248⟩,⟨Z3390,(R Z7133 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u109 Z629 109),(R Z4919 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1614,(R (R Z5402 u90 90) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6784 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7287,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),Z5536,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2781 62),(R Z6891 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7528 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,Z7587,(R u1 Z13 1)⟩,⟨Z924,(R (R Z5069 u84 84) u117 117),Z924,Z924⟩,⟨(R u100 Z1868 100),(R Z5576 u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6915,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4256 u90 90) u91 91),Z7780,Z267⟩,⟨Z1123,(R (R Z5182 u84 84) u127 127),Z1123,Z1123⟩,⟨(R u100 Z2069 100),(R Z5778 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7048,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4599 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1447,Z1447⟩,⟨(R (R u109 Z2347 109) u125 125),Z6717,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3472,(R Z7191 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z686,(R (R Z4951 u90 90) u127 127),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5437 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z6811,Z2610,Z2610⟩,⟨Z3677,(R Z7409 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4058 u90 90),Z7627,(R u65 Z30 65)⟩,⟨Z977,(R (R Z5096 u84 84) u91 91),Z977,Z977⟩,⟨Z1937,Z5632,Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R Z4306 u90 90),Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,(R Z5809 u107 107),Z2141,Z2141⟩,⟨Z3317,(R Z7073 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R Z5346 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2431 109),Z6739,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4976 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1740 100),(R (R Z5474 u91 91) u107 107),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2657,(R Z6839 u28 28),Z2657,Z2657⟩,⟨Z3757,(R (R Z7447 u28 28) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4107 u117 117),(R Z7694 u28 28),(R u65 Z64 65)⟩,⟨Z1054,(R Z5121 u84 84),Z1054,Z1054⟩,⟨(R Z1976 u110 110),Z5712,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3019 57),Z6975,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R (R Z5244 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2191,(R (R Z5854 u56 56) u120 120),Z2191,Z2191⟩,⟨Z3359,Z7107,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1572,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1572,Z1572⟩,⟨(R (R Z2502 u80 80) u110 110),Z6761,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3575,(R Z7250 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨Z1779,(R Z5501 u91 91),Z1779,Z1779⟩,⟨(R u100 Z2700 100),Z6876,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3789,Z7498,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7752 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5156 u84 84) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5748 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7018,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4459 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2255 12),Z6031,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3433,Z7141,Z3433,Z3433⟩⟩,⟨⟨Z637,Z4931,Z637,Z637⟩,⟨Z1633,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1633,Z1633⟩,⟨Z2564,(R Z6790 u80 80),Z2564,Z2564⟩,⟨Z3620,(R Z7294 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z873,(R (R Z5044 u56 56) u120 120),Z873,Z873⟩,⟨(R u100 Z1852 100),Z5544,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u126 Z2815 126),Z6895,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,Z7545,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5073 u84 84) u90 90) u91 91),Z940,Z940⟩,⟨(R Z1893 u45 45),(R (R Z5583 u117 117) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,(R Z4275 u90 90),Z7817,Z271⟩,⟨Z1127,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨Z2083,(R (R Z5786 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7055,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R (R Z4608 u107 107) u117 117),Z440,Z440⟩,⟨(R Z1471 u30 30),(R (R Z5325 u90 90) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2365 62),Z6722,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R Z7199 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4956 u91 91),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5454 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6816,Z2619,Z2619⟩,⟨Z3691,(R Z7421 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),Z7639,(R u65 Z34 65)⟩,⟨Z986,(R Z5102 u84 84),Z986,Z986⟩,⟨Z1950,Z5636,Z1950,Z1950⟩,⟨(R u121 Z2961 121),Z6946,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4330 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5215 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2159,Z2159⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z503 12),(R Z4696 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1542 126),(R (R Z5351 u90 90) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,Z6745,Z2461,Z2461⟩,⟨Z3547,Z7223,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R Z4982 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5479 u91 91) u107 107),Z1746,Z1746⟩,⟨Z2663,(R Z6845 u28 28),Z2663,Z2663⟩,⟨Z3762,(R (R Z7451 u28 28) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4112 u56 56) u120 120),Z7732,(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R Z5138 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z6980,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4364 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5266,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,(R (R Z5860 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3376,Z7119,Z3376,Z3376⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4905 u84 84) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1582,(R (R Z5384 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2507,Z6768,Z2507,Z2507⟩,⟨Z3593,(R Z7255 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,Z6883,Z2735,Z2735⟩,⟨Z3801,(R Z7512 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7758 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2022 71),(R Z5755 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,Z7025,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4543 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5299 u117 117),Z1358,Z1358⟩,⟨Z2280,(R Z6194 u28 28),Z2280,Z2280⟩,⟨Z3443,Z7158,Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z4936 u127 127),Z652,Z652⟩,⟨Z1641,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1641,Z1641⟩,⟨Z2576,Z6795,Z2576,Z2576⟩,⟨Z3641,(R Z7303 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z882,(R (R Z5054 u56 56) u120 120),Z882,Z882⟩,⟨(R u100 Z1856 100),(R (R Z5548 u56 56) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2825,Z6899,Z2825,Z2825⟩,⟨Z3858,Z7560,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7595 u28 28),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1902 109),Z5598,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2943 57),Z6926,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z290,(R (R Z4280 u90 90) u107 107),Z7848,Z290⟩,⟨(R u7 Z1135 7),(R Z5194 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z5797 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,Z7059,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4618 u107 107) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1485,(R Z5333 u90 90),Z1485,Z1485⟩,⟨Z2407,Z6729,Z2407,Z2407⟩,⟨Z3509,Z7204,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R Z5460 u91 91) u117 117),Z1706,Z1706⟩,⟨Z2632,Z6822,Z2632,Z2632⟩,⟨Z3708,(R Z7436 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7674,(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5111 u84 84) u117 117),Z1023,Z1023⟩,⟨Z1960,(R (R Z5644 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6957,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4335 u91 91) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5220 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5841,Z2164,Z2164⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4704,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1557,(R Z5367 u90 90),Z1557,Z1557⟩,⟨(R Z2477 u64 64),Z6750,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3563,Z7234,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z4988 u56 56) u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1752 100),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2668,Z6850,Z2668,Z2668⟩,⟨Z3776,(R Z7475 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4128 u84 84) u90 90),(R Z7737 u28 28),Z88⟩,⟨Z1082,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6990,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5274 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2242,Z2242⟩,⟨Z3384,(R Z7129 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4914 u84 84),Z599,Z599⟩,⟨(R Z1603 u127 127),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6779 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7262,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5514,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2745,Z6887,Z2745,Z2745⟩,⟨Z3809,Z7521,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4220 u107 107),(R Z7763 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R Z5172 u84 84),Z1110,Z1110⟩,⟨(R Z2052 u36 36),(R (R Z5760 u107 107) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3121,(R Z7038 u80 80),Z3121,Z3121⟩⟩,⟨⟨Z387,Z4570,Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2332 109),(R Z6410 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3449,Z7168,Z3449,Z3449⟩⟩,⟨⟨Z659,(R Z4941 u90 90),Z659,Z659⟩,⟨Z1654,(R Z5424 u91 91),Z1654,Z1654⟩,⟨Z2585,Z6802,Z2585,Z2585⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5058 u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1860 100),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2840,Z6903,Z2840,Z2840⟩,⟨Z3862,Z7565,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,Z7581,(R u1 Z6 1)⟩,⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨(R u100 Z1865 100),Z5570,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6910,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7768 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5179 u84 84) u117 117),Z1118,Z1118⟩,⟨Z2058,(R Z5775 u117 117),Z2058,Z2058⟩,⟨(R u62 Z3181 62),(R Z7043 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6714,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3458,Z7184,Z3458,Z3458⟩⟩,⟨⟨(R Z678 u30 30),(R Z4947 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,(R (R Z5430 u91 91) u127 127),Z1659,Z1659⟩,⟨Z2605,Z6807,Z2605,Z2605⟩,⟨Z3665,(R Z7400 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4054,Z7614,(R u65 Z27 65)⟩,⟨Z973,(R (R Z5088 u84 84) u91 91),Z973,Z973⟩,⟨Z1928,(R Z5616 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2948 57),(R Z6933 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,(R (R (R Z4302 u56 56) u90 90) u120 120),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5201 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3303 126),(R Z7070 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4662 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1497 u125 125),(R Z5341 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u45 45),Z6735,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3521,Z7213,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),Z4972,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),(R Z5468 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z6835,Z2651,Z2651⟩,⟨Z3722,(R (R Z7444 u28 28) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R Z7691 u28 28),(R u1 Z45 1)⟩,⟨Z1044,(R Z5117 u84 84),Z1044,Z1044⟩,⟨(R Z1972 u110 110),(R Z5652 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6968,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4350 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R Z2185 u110 110),(R (R Z5850 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,Z7103,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4722 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1566,(R Z5375 u90 90),Z1566,Z1566⟩,⟨Z2488,Z6755,Z2488,Z2488⟩,⟨Z3570,Z7243,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5009 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,(R Z5497 u91 91),Z1758,Z1758⟩,⟨(R (R Z2691 u36 36) u56 56),Z6867,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4162 u84 84),(R Z7746 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5151 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5742 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3092 u64 64),Z7003,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4425,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2249 12),(R Z5990 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3424,(R Z7134 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z631,(R (R Z4920 u84 84) u127 127),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6786 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3617,Z7288,Z3617,Z3617⟩⟩,⟨⟨Z859,(R (R Z5039 u56 56) u120 120),Z859,Z859⟩,⟨(R u100 Z1849 100),(R Z5538 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2789 62),Z6892,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,(R Z7529 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨Z926,(R (R (R Z5070 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨(R u100 Z1869 100),(R (R Z5578 u56 56) u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6916,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4259 u90 90),Z7781,Z268⟩,⟨Z1124,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨Z2071,(R (R Z5780 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 Z3200 126),Z7049,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5320 u90 90) u91 91),Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z6718,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3473,(R (R Z7192 u28 28) u80 80),Z3473,Z3473⟩⟩,⟨⟨Z695,(R Z4952 u91 91),Z695,Z695⟩,⟨(R u65 Z1689 65),(R Z5438 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6813,Z2611,Z2611⟩,⟨Z3679,(R Z7412 u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4059 u90 90),Z7630,(R u65 Z31 65)⟩,⟨Z980,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z980,Z980⟩,⟨Z1942,Z5633,Z1942,Z1942⟩,⟨(R u121 Z2955 121),(R Z6937 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4310 u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2143,(R (R Z5810 u107 107) u127 127),Z2143,Z2143⟩,⟨Z3318,(R Z7078 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R Z4683 u56 56) u120 120),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z5347 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6741,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3534,Z7219,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R Z4978 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1741 100),(R (R Z5475 u91 91) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z3758,(R (R Z7448 u28 28) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u117 117),(R Z7695 u28 28),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5123 u84 84) u117 117),Z1070,Z1070⟩,⟨Z1977,(R (R Z5714 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),Z5262,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2194,Z2194⟩,⟨Z3372,(R Z7108 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1574,(R Z5380 u90 90),Z1574,Z1574⟩,⟨(R (R Z2503 u80 80) u110 110),Z6762,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3579,(R Z7252 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),(R (R Z5502 u91 91) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2706 100),Z6878,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3791,Z7499,Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7753 u28 28),Z141⟩,⟨(R Z1102 u30 30),(R (R Z5158 u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5750 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,Z7019,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z361 71),Z4461,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5295 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u12 Z2258 12),Z6103,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩,⟨⟨(R u109 Z641 109),(R Z4933 u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1634,(R (R Z5411 u90 90) u127 127),Z1634,Z1634⟩,⟨Z2570,(R Z6791 u80 80),Z2570,Z2570⟩,⟨Z3632,(R Z7295 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z875,(R Z5046 u127 127),Z875,Z875⟩,⟨(R u100 Z1853 100),Z5545,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2816 126),Z6896,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,Z7548,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R Z7592 u28 28),(R u65 Z19 65)⟩,⟨Z942,(R (R Z5075 u84 84) u90 90),Z942,Z942⟩,⟨Z1894,(R (R Z5584 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z6922 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R Z4276 u90 90),Z7830,Z287⟩,⟨Z1128,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z7056,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,(R (R (R Z4610 u56 56) u107 107) u120 120),Z450,Z450⟩,⟨(R Z1472 u30 30),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2367 62),Z6724,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,(R Z7200 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4957 u91 91) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5455 u91 91) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6817,Z2620,Z2620⟩,⟨Z3694,(R (R Z7424 u28 28) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,Z4068,Z7641,Z35⟩,⟨Z989,(R Z5105 u84 84),Z989,Z989⟩,⟨Z1951,(R Z5637 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4331 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5216 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,(R (R Z5816 u107 107) u127 127),Z2160,Z2160⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩,⟨⟨Z519,(R (R Z4698 u56 56) u120 120),Z519,Z519⟩,⟨(R u126 Z1546 126),(R Z5363 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z6746,Z2463,Z2463⟩,⟨Z3548,Z7224,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z4984,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1749 100),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2664,(R Z6846 u28 28),Z2664,Z2664⟩,⟨Z3763,(R (R Z7452 u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4118 u127 127),(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z5723 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z6982 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4366 u91 91) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5267 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2212,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2212,Z2212⟩,⟨Z3378,Z7124,Z3378,Z3378⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4908 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1600 u91 91),(R (R Z5385 u90 90) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2509 57),Z6770,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R Z7256 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5020 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1791,Z1791⟩,⟨Z2740,Z6884,Z2740,Z2740⟩,⟨Z3803,Z7515,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4186 u84 84) u127 127),(R Z7759 u28 28),Z194⟩,⟨Z1107,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z5756 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3118,Z7035,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z367 71),(R Z4550 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R Z5300 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2282 100),Z6245,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3445,Z7159,Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z4937 u90 90) u91 91),Z653,Z653⟩,⟨Z1643,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨Z2581,(R Z6796 u28 28),Z2581,Z2581⟩,⟨Z3642,(R Z7322 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R (R Z5055 u56 56) u120 120) u127 127),Z897,Z897⟩,⟨(R u100 Z1857 100),(R Z5550 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2836,Z6900,Z2836,Z2836⟩,⟨Z3859,Z7561,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7596 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5081 u84 84) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u109 Z1908 109),(R (R Z5605 u56 56) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2944 57),Z6928,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,(R Z4286 u90 90),Z7849,Z291⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3232 u64 64),Z7064,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4620 u107 107) u127 127),Z459,Z459⟩,⟨Z1487,(R Z5334 u90 90),Z1487,Z1487⟩,⟨Z2408,Z6731,Z2408,Z2408⟩,⟨Z3512,(R Z7205 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4965 u91 91) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1712,Z1712⟩,⟨Z2634,Z6825,Z2634,Z2634⟩,⟨Z3710,(R Z7437 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,Z7687,(R u1 Z40 1)⟩,⟨Z1030,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1030,Z1030⟩,⟨Z1962,(R Z5646 u127 127),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6958,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4336 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5221 u91 91) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,(R Z5842 u127 127),Z2166,Z2166⟩,⟨Z3339,Z7092,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4706 u127 127),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1558,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1558,Z1558⟩,⟨(R Z2478 u64 64),Z6751,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3564,Z7237,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z770 12),(R Z4990 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1753 100),(R Z5492 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2670,Z6852,Z2670,Z2670⟩,⟨Z3778,(R Z7483 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4130 u84 84) u91 91),(R Z7738 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5146 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5737 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6991,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4411 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5276 u127 127),Z1235,Z1235⟩,⟨Z2243,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2243,Z2243⟩,⟨Z3385,(R Z7130 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u45 45),(R Z4915 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5397 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6780 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7269,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R Z5027 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1845 100),Z5515,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2772,Z6888,Z2772,Z2772⟩,⟨Z3818,(R Z7522 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,(R Z7764 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z5174 u84 84) u117 117),Z1112,Z1112⟩,⟨(R (R Z2053 u36 36) u56 56),Z5768,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3123,Z7039,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u109 Z2334 109),(R Z6554 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3452,Z7169,Z3452,Z3452⟩⟩,⟨⟨Z663,(R Z4942 u90 90),Z663,Z663⟩,⟨(R Z1655 u80 80),(R Z5425 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2586,Z6803,Z2586,Z2586⟩,⟨Z3649,Z7339,Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R Z5059 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1861 100),(R Z5557 u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2848 u56 56),Z6904,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3863,Z7566,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,Z7584,(R u1 Z7 1)⟩,⟨Z919,(R Z5067 u84 84),Z919,Z919⟩,⟨(R u100 Z1866 100),(R Z5571 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6913,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R Z4252 u127 127),Z7778,Z247⟩,⟨Z1119,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1119,Z1119⟩,⟨(R u100 Z2061 100),(R (R Z5776 u56 56) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 Z3182 62),Z7044,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5312 u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6715,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3469,(R Z7188 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z683,(R (R (R Z4949 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5433 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z6808 u28 28),Z2607,Z2607⟩,⟨Z3670,(R (R Z7401 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4055,Z7615,(R u65 Z28 65)⟩,⟨Z974,(R (R Z5089 u84 84) u91 91),Z974,Z974⟩,⟨Z1931,(R Z5619 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6934 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R (R (R Z4303 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5202 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5806 u107 107) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3306 126),(R Z7071 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4663 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5343 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2425 u45 45),Z6737,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3524,Z7214,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4973,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z6837,Z2652,Z2652⟩,⟨Z3750,(R (R Z7445 u28 28) u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R Z7692 u28 28),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5118 u84 84) u107 107),Z1046,Z1046⟩,⟨(R Z1974 u110 110),Z5710,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6969,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4352 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R Z5234 u127 127),Z1203,Z1203⟩,⟨(R Z2187 u110 110),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,Z7104,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4723 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1569,(R Z5376 u90 90),Z1569,Z1569⟩,⟨Z2497,Z6757,Z2497,Z2497⟩,⟨Z3572,Z7244,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z777 12),(R Z5011 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1763,(R (R Z5498 u91 91) u127 127),Z1763,Z1763⟩,⟨Z2694,Z6868,Z2694,Z2694⟩,⟨Z3786,Z7496,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4168 u84 84),(R Z7750 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5153 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7015,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4434 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5283 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2252 12),Z6029,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3425,(R Z7135 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u109 Z632 109),(R Z4921 u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6788 u80 80),Z2560,Z2560⟩,⟨Z3618,Z7290,Z3618,Z3618⟩⟩,⟨⟨Z864,Z5040,Z864,Z864⟩,⟨(R u100 Z1850 100),(R (R Z5539 u56 56) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u62 Z2790 62),Z6893,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7530 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨Z935,(R Z5071 u84 84),Z935,Z935⟩,⟨(R u100 Z1870 100),(R Z5580 u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2935 57),Z6918,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z269,(R Z4263 u90 90),Z7791,Z269⟩,⟨Z1125,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1125,Z1125⟩,⟨(R u100 Z2074 100),(R Z5782 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3201 126),Z7051,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4604 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R Z5321 u90 90) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2362 62),Z6719,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3498,(R Z7193 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4953 u91 91),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2612,Z6814,Z2612,Z2612⟩,⟨Z3689,(R (R Z7413 u28 28) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u90 90),Z7631,(R u65 Z32 65)⟩,⟨Z982,(R (R Z5100 u84 84) u91 91),Z982,Z982⟩,⟨Z1943,(R Z5634 u117 117),Z1943,Z1943⟩,⟨(R u121 Z2956 121),(R Z6940 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4314 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5208 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2151,Z2151⟩,⟨Z3319,(R Z7080 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4684 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 Z1536 126),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3545,Z7220,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),Z4980,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1743,Z1743⟩,⟨Z2660,(R Z6843 u28 28),Z2660,Z2660⟩,⟨Z3759,(R (R Z7449 u28 28) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4109 u56 56) u120 120),(R Z7696 u28 28),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5716 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6978,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5264 u117 117),Z1210,Z1210⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z561 12),(R Z4730 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1579,(R (R Z5381 u90 90) u127 127),Z1579,Z1579⟩,⟨(R (R Z2504 u80 80) u110 110),Z6763,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3589,(R Z7253 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6880,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3795,Z7508,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7755 u28 28),(R u12 Z155 12)⟩,⟨Z1103,(R (R Z5159 u84 84) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,Z7021,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),Z4464,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),Z5296,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6130 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3439,Z7154,Z3439,Z3439⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4934 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1637,Z1637⟩,⟨Z2572,Z6793,Z2572,Z2572⟩,⟨Z3633,(R (R Z7297 u28 28) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z877,(R (R Z5048 u56 56) u120 120),Z877,Z877⟩,⟨(R u100 Z1854 100),Z5546,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3840,Z7551,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5077 u84 84) u90 90),Z943,Z943⟩,⟨(R Z1897 u45 45),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2941 57),Z6923,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R (R Z4278 u90 90) u107 107),Z7831,Z288⟩,⟨Z1129,(R (R Z5192 u84 84) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R Z5788 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z7057,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1475,(R Z5327 u90 90),Z1475,Z1475⟩,⟨(R u62 Z2368 62),Z6725,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4959 u91 91),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5457 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6818,Z2623,Z2623⟩,⟨Z3696,(R Z7428 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,(R Z7643 u28 28),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R (R Z5106 u84 84) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1954,(R (R Z5640 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6953,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4332 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5218 u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,Z5838,Z2161,Z2161⟩,⟨Z3328,(R Z7085 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4699 u56 56) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,(R (R Z5364 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2472,Z6748,Z2472,Z2472⟩,⟨Z3550,Z7227,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z4985,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1750 100),(R Z5488 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2665,(R Z6847 u28 28),Z2665,Z2665⟩,⟨Z3764,(R Z7457 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4119 u127 127),(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨Z1077,(R Z5142 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6986,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,Z4384,Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),Z5271,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2213,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2213,Z2213⟩,⟨Z3380,Z7126,Z3380,Z3380⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4911 u84 84),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),Z6772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z5023 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1794 100),(R (R Z5508 u91 91) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2741,Z6885,Z2741,Z2741⟩,⟨Z3805,Z7518,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4188 u84 84) u127 127),(R Z7760 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5163 u84 84) u107 107),Z1108,Z1108⟩,⟨Z2030,(R (R Z5757 u107 107) u117 117),Z2030,Z2030⟩,⟨Z3119,Z7036,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2285 100),(R (R Z6310 u28 28) u80 80),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3446,Z7163,Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z4938 u90 90),Z654,Z654⟩,⟨Z1650,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2582,Z6799,Z2582,Z2582⟩,⟨Z3644,Z7335,Z3644,Z3644⟩⟩,⟨⟨Z909,(R Z5056 u127 127),Z909,Z909⟩,⟨(R u100 Z1858 100),(R Z5552 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2838,Z6901,Z2838,Z2838⟩,⟨Z3860,Z7563,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3915 u91 91),Z7598,(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1920 u117 117),Z5606,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6930,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4292 u90 90),Z7852,Z292⟩,⟨(R u7 Z1139 7),(R Z5197 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5800 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z7067,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z473,Z4650,Z473,Z473⟩,⟨Z1490,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨Z2409,Z6732,Z2409,Z2409⟩,⟨Z3515,Z7209,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),Z4966,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5463 u91 91) u127 127),Z1718,Z1718⟩,⟨Z2635,(R Z6829 u28 28),Z2635,Z2635⟩,⟨Z3713,(R Z7439 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R Z7688 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R Z5113 u84 84),Z1032,Z1032⟩,⟨Z1963,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6960,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4342 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5229,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z5844 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3341,Z7093,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1559,(R Z5371 u90 90),Z1559,Z1559⟩,⟨(R Z2480 u64 64),Z6752,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3566,(R Z7238 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z771 12),Z5002,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1754 100),(R (R Z5493 u91 91) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,⟨Z3780,Z7490,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4138 u84 84),(R Z7739 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R (R Z5147 u84 84) u127 127),Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R Z5739 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z6992 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4412 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5278 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2245,Z2245⟩,⟨Z3386,(R Z7131 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u45 45),(R Z4916 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5398 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6782 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5028 u107 107) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),Z5516,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3821,(R Z7524 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),(R Z7765 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨(R (R Z2055 u36 36) u56 56),Z5769,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7040,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4578 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5308 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2336 109),(R Z6555 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3454,Z7170,Z3454,Z3454⟩⟩,⟨⟨Z674,(R (R Z4943 u90 90) u107 107),Z674,Z674⟩,⟨(R Z1656 u80 80),(R Z5426 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2598,Z6804,Z2598,Z2598⟩,⟨Z3651,Z7342,Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5060 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),(R (R Z5558 u107 107) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2849 u56 56),Z6905,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3864,(R Z7568 u28 28),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30388 ok30388)
