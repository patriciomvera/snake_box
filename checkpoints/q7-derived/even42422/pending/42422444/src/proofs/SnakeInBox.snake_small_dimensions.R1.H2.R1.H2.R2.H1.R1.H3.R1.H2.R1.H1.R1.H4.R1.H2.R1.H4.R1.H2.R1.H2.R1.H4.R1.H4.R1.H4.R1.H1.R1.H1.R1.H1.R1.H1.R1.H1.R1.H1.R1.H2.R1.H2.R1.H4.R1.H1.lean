import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s10112 : Store4 := (node (node (node (node (node (lf 1204357) (lf 13134568226422340206660) (lf 1204357) (lf 1204357)) (node (lf 1302679) (lf 2105533) (lf 1302679) (lf 1302679)) (node (lf 855787295844221098) (lf 3539325) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14966972615) (lf 8412670166292385923136) (lf 14966972615) (lf 14966972615))) (node (node (lf 112711552868493) (lf 15638257893) (lf 112711552868493) (lf 112711552868493)) (node (lf 12013854883) (lf 17249067233) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117051) (lf 7527136358968959959068) (lf 140200686117051) (lf 140200686117051)) (node (lf 51132995510293) (lf 126458870415456) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1187977) (lf 140203773452463) (lf 1187977) (lf 1187977)) (node (lf 95669055742114) (lf 3424567) (lf 95669055742114) (lf 95669055742114)) (node (lf 125908377182403) (lf 136350985551916) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101272277) (lf 855785096081817648) (lf 15101272277) (lf 15101272277))) (node (node (lf 85771907383428) (lf 2007253) (lf 85771907383428) (lf 85771907383428)) (node (lf 16040583343) (lf 3457387) (lf 16040583343) (lf 16040583343)) (node (lf 1044953874766020804) (lf 2031736) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 8523620447))) (node (node (node (lf 1597587) (lf 9003074085041039229092) (lf 1597587) (lf 1597587)) (node (lf 15101075615) (lf 210015244632158) (lf 15101075615) (lf 15101075615)) (node (lf 12953559227) (lf 3441023) (lf 12953559227) (lf 12953559227)) (node (lf 15101206735) (lf 116561923440716) (lf 15101206735) (lf 15101206735))) (node (node (lf 918820095555379332) (lf 1630363545496207402) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8338730055520019054755) (lf 1157564758855778496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299262110) (lf 8265060165114212745244) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1098997070630109332) (lf 136354743648356) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 10403094675) (lf 2023669) (lf 10403094675) (lf 10403094675)) (node (lf 24741897609229) (lf 3522881) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295801989) (lf 1572928) (lf 14295801989) (lf 14295801989)) (lf 14967005387)) (node (node (lf 10604437650) (lf 2039929) (lf 10604437650) (lf 10604437650)) (node (lf 12550824083) (lf 3424627) (lf 12550824083) (lf 12550824083)) (node (lf 13758980291) (lf 9150503889449974857772) (lf 13758980291) (lf 13758980291)) (lf 140202833862815))) (node (node (node (lf 10000343173) (lf 9076870068535266394310) (lf 10000343173) (lf 10000343173)) (node (lf 105563720745104) (lf 141304358953183) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 1008921229322190992) (lf 123159530176596) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 1433745) (lf 892973) (lf 1433745) (lf 1433745)) (node (lf 94569074278532) (lf 3244337) (lf 94569074278532) (lf 94569074278532)) (node (lf 175926223028272) (lf 8412670146501176623132) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288981) (lf 675621317361434636) (lf 6510288981) (lf 6510288981))) (node (node (lf 14161240211) (lf 2023635) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 3490133) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125908377182341) (lf 136353133035596) (lf 125908377182341) (lf 125908377182341)) (lf 14094516378)) (node (node (lf 12550643867) (lf 206716307046488) (lf 12550643867) (lf 12550643867)) (node (lf 20669825044) (lf 3424633) (lf 20669825044) (lf 20669825044)) (node (lf 1062963875027697860) (lf 125355869110316) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1585320401457348696))) (node (node (node (lf 145136608681988) (lf 9076870068535266164902) (lf 145136608681988) (lf 145136608681988)) (node (lf 11476967587) (lf 1153061708850118846) (lf 11476967587) (lf 11476967587)) (node (lf 8523358271) (lf 94568469331996) (lf 8523358271) (lf 8523358271)) (node (lf 14295916739) (lf 126458065109076) (lf 14295916739) (lf 14295916739))) (node (node (lf 1695919) (lf 130307430383788) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3473717) (lf 1400875) (lf 1400875)) (node (lf 12953559225) (lf 125354795368476) (lf 12953559225) (lf 12953559225)) (node (lf 794713) (lf 101166076837924) (lf 794713) (lf 794713))) (node (node (lf 696341) (lf 1728691) (lf 696341) (lf 696341)) (node (lf 12819226795) (lf 3391845) (lf 12819226795) (lf 12819226795)) (node (lf 15638077639) (lf 1835104) (lf 15638077639) (lf 15638077639)) (lf 6241820749)) (node (node (lf 10537361549) (lf 893021) (lf 10537361549) (lf 10537361549)) (node (lf 16644571321) (lf 3391869) (lf 16644571321) (lf 16644571321)) (node (lf 14966989007) (lf 123157785346106) (lf 14966989007) (lf 14966989007)) (lf 843875)))) (node (node (node (node (lf 1335429) (lf 13134568226422340206628) (lf 1335429) (lf 1335429)) (node (lf 1564831) (lf 2007229) (lf 1564831) (lf 1564831)) (node (lf 855787295844221082) (lf 3359103) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16040845519) (lf 8412724209487914467392) (lf 16040845519) (lf 16040845519))) (node (node (lf 112710479093893) (lf 16712016101) (lf 112710479093893) (lf 112710479093893)) (node (lf 15235080355) (lf 17249067201) (lf 15235080355) (lf 15235080355)) (node (lf 140200686117039) (lf 7822284264148849655836) (lf 140200686117039) (lf 140200686117039)) (node (lf 12544200349672429731908) (lf 136354475212896) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 1450129) (lf 131407076245678) (lf 1450129) (lf 1450129)) (node (lf 102266259726498) (lf 3359035) (lf 102266259726498) (lf 102266259726498)) (node (lf 14295867589) (lf 105565599039546) (lf 14295867589) (lf 14295867589)) (node (lf 136904298930389) (lf 882809992917844030) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 116558702747794) (lf 17114800375) (lf 116558702747794) (lf 116558702747794)) (node (lf 1450033) (lf 3482023) (lf 1450033) (lf 1450033)) (node (lf 1044953874766004360) (lf 2080894) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 15101321423))) (node (node (node (lf 1597603) (lf 9003056068993060733092) (lf 1597603) (lf 1597603)) (node (lf 12953297041) (lf 210015244632126) (lf 12953297041) (lf 12953297041)) (node (lf 12685107373) (lf 3506559) (lf 12685107373) (lf 12685107373)) (node (lf 15101206733) (lf 9371900864724097204300) (lf 15101206733) (lf 15101206733))) (node (node (lf 918828891648401540) (lf 1941613) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689390) (lf 112160655638556) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1098995421161226388) (lf 136354877866086) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 12013707411) (lf 2007251) (lf 12013707411) (lf 12013707411)) (node (lf 26941055082509) (lf 3547567) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (lf 14899888330)) (node (node (lf 1294487) (lf 206716307046488) (lf 1294487) (lf 1294487)) (node (lf 2523172) (lf 3252619) (lf 2523172) (lf 2523172)) (node (lf 113263389532354) (lf 116559775957036) (lf 113263389532354) (lf 113263389532354)) (lf 17114587343))) (node (node (node (lf 10000375941) (lf 9076870068535266394278) (lf 10000375941) (lf 10000375941)) (node (lf 123158188507292) (lf 141304358756543) (lf 123158188507292) (lf 123158188507292)) (node (lf 12684992669) (lf 1277980) (lf 12684992669) (lf 12684992669)) (node (lf 1728595) (lf 8486529211176512684116) (lf 1728595) (lf 1728595))) (node (node (lf 1695889) (lf 15906676941) (lf 1695889) (lf 1695889)) (node (lf 125355399856260) (lf 3375413) (lf 125355399856260) (lf 125355399856260)) (node (lf 21475369022) (lf 116558702215196) (lf 21475369022) (lf 21475369022)) (node (lf 8120901717) (lf 6272631656766815633428) (lf 8120901717) (lf 8120901717))) (node (node (lf 1220629) (lf 2023603) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 3539285) (lf 7449485359) (lf 7449485359)) (node (lf 126457663250626) (lf 123159530176596) (lf 126457663250626) (lf 126457663250626)) (lf 6510321749)) (node (node (lf 12550627475) (lf 9445854497302812360920) (lf 12550627475) (lf 12550627475)) (node (lf 2539582) (lf 3449251) (lf 2539582) (lf 2539582)) (node (lf 936861435992506508) (lf 136350985551916) (lf 936861435992506508) (lf 936861435992506508)) (lf 1585320401323098192))) (node (node (node (lf 9664798852) (lf 9076870067985174806694) (lf 9664798852) (lf 9664798852)) (node (lf 12013838499) (lf 1153061708849987774) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 9150359765465805717532) (lf 8523341883) (lf 8523341883)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691))) (node (node (lf 113261375897744) (lf 1957999) (lf 113261375897744) (lf 113261375897744)) (node (lf 3959791659) (lf 3506485) (lf 3959791659) (lf 3959791659)) (node (lf 13624713411) (lf 136349911810076) (lf 13624713411) (lf 13624713411)) (node (lf 991321) (lf 104465953898558) (lf 991321) (lf 991321))) (node (node (lf 5704491029) (lf 1108019663920054450) (lf 5704491029) (lf 5704491029)) (node (lf 16040452267) (lf 3457381) (lf 16040452267) (lf 16040452267)) (node (lf 14564335813) (lf 139653010145376) (lf 14564335813) (lf 14564335813)) (lf 6241820701)) (node (node (lf 10537312397) (lf 25502253148) (lf 10537312397) (lf 10537312397)) (node (lf 2031801) (lf 3416479) (lf 2031801) (lf 2031801)) (node (lf 16040730831) (lf 7822338327135587500096) (lf 16040730831) (lf 16040730831)) (lf 15504023779)))) (node (node (node (node (lf 1597573) (lf 13134568224772871192612) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 1941693) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 3383707) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209))) (node (node (lf 112711552966797) (lf 136355080093924) (lf 112711552966797) (lf 112711552966797)) (node (lf 12013887651) (lf 17249018049) (lf 12013887651) (lf 12013887651)) (node (lf 140200686117023) (lf 8265006121918684200988) (lf 140200686117023) (lf 140200686117023)) (node (lf 12544200349672429731860) (lf 139653010145376) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 1712273) (lf 139654017433774) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3408193) (lf 1417261) (lf 1417261)) (node (lf 15369609413) (lf 1523770) (lf 15369609413) (lf 15369609413)) (node (lf 16711885013) (lf 972881985465417790) (lf 16711885013) (lf 16711885013))) (node (node (lf 116558232961156) (lf 16712130791) (lf 116558232961156) (lf 116558232961156)) (node (lf 1369121227842879504) (lf 3359091) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (lf 17114603743))) (node (node (node (lf 106663500726404) (lf 9003074083391570215076) (lf 106663500726404) (lf 106663500726404)) (node (lf 15101075613) (lf 210015244501054) (lf 15101075613) (lf 15101075613)) (node (lf 12685107357) (lf 112160655638556) (lf 12685107357) (lf 12685107357)) (node (lf 14027432081) (lf 123158993305676) (lf 14027432081) (lf 14027432081))) (node (node (lf 918828892453732493) (lf 893029) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6778363941) (lf 3227913) (lf 6778363941) (lf 6778363941)) (node (lf 1144019871287689374) (lf 9371864809538799108124) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1098997070629994644) (lf 134704671424600) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 14161191059) (lf 2007219) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 3391829) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (lf 14899888282)) (node (node (lf 18791202836) (lf 25233924200) (lf 18791202836) (lf 18791202836)) (node (lf 2523156) (lf 3375481) (lf 2523156) (lf 2523156)) (node (lf 112713566560397) (lf 9150539918246993887276) (lf 112713566560397) (lf 112713566560397)) (lf 17114587295))) (node (node (node (lf 11074183301) (lf 8781695141208057757862) (lf 11074183301) (lf 11074183301)) (node (lf 123158188507280) (lf 140204310257855) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 136349911810076) (lf 1564735) (lf 1564735)) (node (lf 696403) (lf 125358553464916) (lf 696403) (lf 696403))) (node (node (lf 1433759) (lf 15906676909) (lf 1433759) (lf 1433759)) (node (lf 1026915284114751620) (lf 3391797) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 9371900838335818137628) (lf 12953575609) (lf 12953575609)) (node (lf 729173) (lf 6493992585651732906004) (lf 729173) (lf 729173))) (node (node (lf 237589) (lf 1859795) (lf 237589) (lf 237589)) (node (lf 16040468655) (lf 3490145) (lf 16040468655) (lf 16040468655)) (node (lf 14027382981) (lf 1736788) (lf 14027382981) (lf 14027382981)) (lf 6510321741)) (node (node (lf 837756402579759250) (lf 9445854497302812360888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1573049) (lf 3539321) (lf 1573049) (lf 1573049)) (node (lf 1062963875027648652) (lf 112162668904506) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153045214564909264))) (node (node (node (lf 42334217805837) (lf 1908841) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235063971) (lf 1153061708313116862) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405487) (lf 7822257242551085383708) (lf 106115691405487) (lf 106115691405487)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707))) (node (node (lf 3288473609) (lf 8523735143) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 3522869) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 66526963769429) (lf 118759605059672) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 117108525670547) (lf 2040053) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 3391851) (lf 12819226791) (lf 12819226791)) (node (lf 15638143185) (lf 1867876) (lf 15638143185) (lf 15638143185)) (lf 6241755165)) (node (node (lf 846763051944411276) (lf 2105589) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 172627486793770) (lf 3441021) (lf 172627486793770) (lf 172627486793770)) (node (lf 14966972619) (lf 9150503900445091135552) (lf 14966972619) (lf 14966972619)) (lf 15369789635)))) (node (node (node (node (lf 1335443) (lf 9003074085041039229124) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 140753864851644) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 3408255) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14027448525) (lf 8265096220299510841420) (lf 14027448525) (lf 14027448525))) (node (node (lf 774704907479523460) (lf 1630363545496207434) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15235113123) (lf 17248821441) (lf 15235113123) (lf 15235113123)) (node (lf 140200551866527) (lf 7822338307344378200092) (lf 140200551866527) (lf 140200551866527)) (node (lf 1098997070630109380) (lf 9371981942711529554020) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 10134659219) (lf 24831082578) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 3440961) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369674949) (lf 139650460008506) (lf 15369674949) (lf 15369674949)) (lf 16711950553)) (node (node (lf 116558702747780) (lf 17114783975) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824099) (lf 3391859) (lf 12550824099) (lf 12550824099)) (node (lf 13893214411) (lf 112161729380396) (lf 13893214411) (lf 13893214411)) (lf 140202833862863))) (node (node (node (lf 4630585349) (lf 9003074085041038983332) (lf 4630585349) (lf 4630585349)) (node (lf 15101075601) (lf 1720444884026638398) (lf 15101075601) (lf 15101075601)) (node (lf 12953559213) (lf 116558702215196) (lf 12953559213) (lf 12953559213)) (node (lf 15101206673) (lf 125358016593996) (lf 15101206673) (lf 15101206673))) (node (node (lf 1302673) (lf 893005) (lf 1302673) (lf 1302673)) (node (lf 125905692565667) (lf 3408153) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019871287591070) (lf 8265096193911231774748) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1777753) (lf 855785093397463048) (lf 1777753) (lf 1777753))) (node (node (lf 14161207443) (lf 2023651) (lf 14161207443) (lf 14161207443)) (node (lf 8707655931444491223180) (lf 3424597) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125907840311429) (lf 1671244) (lf 125907840311429) (lf 125907840311429)) (lf 14899822746)) (node (node (lf 102814874558611) (lf 25233924184) (lf 102814874558611) (lf 102814874558611)) (node (lf 20669825044) (lf 3408249) (lf 20669825044) (lf 20669825044)) (node (lf 130305886871693) (lf 123156845821996) (lf 130305886871693) (lf 130305886871693)) (lf 1144037465621381278))) (node (node (node (lf 13221666949) (lf 9076843046387410583718) (lf 13221666949) (lf 13221666949)) (node (lf 123158188490896) (lf 1153061708850118878) (lf 123158188490896) (lf 123158188490896)) (node (lf 4362592315) (lf 139648446742556) (lf 4362592315) (lf 4362592315)) (node (lf 1745107) (lf 9371972926716181774420) (lf 1745107) (lf 1745107))) (node (node (lf 1695903) (lf 15906480301) (lf 1695903) (lf 1695903)) (node (lf 11678310562) (lf 3424565) (lf 11678310562) (lf 11678310562)) (node (lf 12953575601) (lf 123155772080156) (lf 12953575601) (lf 12953575601)) (node (lf 8120967257) (lf 6494019607249497178132) (lf 8120967257) (lf 8120967257))) (node (node (lf 5704491029) (lf 1859763) (lf 5704491029) (lf 5704491029)) (node (lf 11745452199) (lf 3514795) (lf 11745452199) (lf 11745452199)) (node (lf 14564335815) (lf 139652204838996) (lf 14564335815) (lf 14564335815)) (lf 6510321693)) (node (node (lf 10537361557) (lf 9445854497302812229816) (lf 10537361557) (lf 10537361557)) (node (lf 16644571321) (lf 3375485) (lf 16644571321) (lf 16644571321)) (node (lf 14027448523) (lf 8265096210403906191418) (lf 14027448523) (lf 14027448523)) (lf 827491))) (node (node (node (lf 112710479126669) (lf 66527500755045) (lf 112710479126669) (lf 112710479126669)) (node (lf 11476983971) (lf 17249067257) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405471) (lf 8264979100320919928860) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728659) (lf 125359358771296) (lf 1728659) (lf 1728659))) (node (node (lf 1187981) (lf 140203773452495) (lf 1187981) (lf 1187981)) (node (lf 102816082649251) (lf 3359031) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295802051) (lf 1409068) (lf 14295802051) (lf 14295802051)) (node (lf 8120967257) (lf 127555698081896) (lf 8120967257) (lf 8120967257))) (node (node (lf 117108525670533) (lf 2007269) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 3441003) (lf 16040452263) (lf 16040452263)) (node (lf 14564335753) (lf 1884262) (lf 14564335753) (lf 14564335753)) (lf 1826911)) (node (node (lf 1302683) (lf 2105581) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 3506557) (lf 105015911276715) (lf 105015911276715)) (node (lf 16040714443) (lf 8265096213702441074752) (lf 16040714443) (lf 16040714443)) (lf 15369789603)))))
set_option maxRecDepth 524288 in
private def p10112 : Prog := (q (q (ReplayFast.packedGroup 6 0x45415544638206094c22e446180fa00fc04a4291821a1164230819705aa01c40f581ab03a2014c02e805f04fa05ac00583d104a603b415982b707460a7c148811501e5101e14f840688c3065c0d381ab035e117e029841288bb0a8c090829187c6041406d829884fb01c421e8169052209f4006445b8546048414d4459821a065c16a8071089f07440be808703dd09ce0e2822304e50d9e117823106cd1116117823106d110ee0c9843a885b081c216820e888708c41b74087806a021c1f1443f8466113a21ec25f0466109a21dc4550355006603e843d02ce00621bdc43b06f608cc0394437853e10fa132c109086e0a8c13243db82320bda19ec0ad06790f4608383db02050a260ee8310847b08b41e88200844f089c096823d05110c06158830084cb04841324421832a091a039c10d00e6059c038843b039a095412c8099020608340a782d3084110b612b809887ef10b413742d3803e0fda0d2c2d3034910fe13182968877043421f422783f208f4113437b86f6111421e810d00e20fda1c3c25103990dee003800908850cbe0de832980b6104a193c32906f60c9c0ea832e86f7075c0ee8386865307640e981db06510bfe1bd81dd064501ce0cf80730399099621d829a8437099410d4219843209ba0ccc199034e06a409d805d001905360a682fe85e3045c1784457853e112222ac05301d9114e02c80ec88a30a8c14b444f828a1062155c2ab01d910de0908436889b08f41d04399847a0e6210cc21905dd0e0e1168382889709241434437854610da033c25d00cd0b7616e826e86770cec02d839a82bb05742254437853a0a6c13384368897055c10a402f806200bc061800700e91126131829a875b03dc1d642e9837e0ba2205c17908150816116820487cf0a7c1f3443d887a1114015444782d6065c09d81aa888b000c0028443818200e40b5444180e2073a21fc071039a0964083427f84fe10e221ec03100660304005816a8877094c0804439838207d216ac07105a9069602c81a484e7069c12882728167001c00080b2886f05fc06d8242886b0a8414d43df845e08b41c742d5832e073203cc09f07bd00a603c802883e70b540f94433840e10c612a81aa857f0afc076442f88520bba10cc2b501e1085610c824f0429009611b802502e910b617782b501d509d613182748857074c0f842ad846a0a1a0d1c1950345039615680e488530ad407640a1814202da213c10d050d109609d80170019108e00a820c85d30ba4138433180aa016419843d582120a1a153c2a707a908060fb82008843020c202441983f6106220fc119026510760c9807a81df014c077441b83b6015c0d244198442081a20bc1f900f507c616a81f0882b064c0e8441381da0af417a826e882307040d3440f80aa03b204ec09d01d5080e0fb820287ef019403e41b5838a0fd20d2c195036a0692169c0ed057a0b4a167c2cf05c90a061fb81a2814b0294053825a84fb0a0413e80e7081b096c0538106881707bc01781908813020c01d42f182660b1c178826e85bb0b7417643d187a209b2102c1f70409101e07a827685fb005403242d585aa0bf2202c0d90075100e1508296861707c416a830a80cf0a94143406380ce00040314401828606b21ffc255040d028e0cb80a287fb036409743fb832e069a1fcc1c307e90fde16882fc87eb065c0d443f3832e06aa1f8c14703590fae0a5820c87bb01c40e64305828e0f72167c2cf03490c0e0a2817486030bbc13742ff80be06aa17dc1ff03fa003217cc19703950bce085828685d30fac09942e38366054a142c30304d5054e181826e803300fc01d400f801e00f400c4077809201fc03b807480a301d402881ca825306040a940cf8252038414b40cd819e0a1406642d785e60ba2165c2fb05f10b2616582c8857b0b2c15e42d585ae0b52168c2d705a10b8617182e085b70b8c16d4247860a091a13dc30104f50bf617f827a85f30be413d42e585fa09ea123c2e5048d09d612e8274812f08cc04b420984be0822139c25d04e506a613081a8840f097c103420f84be083a105c25f0415083612f820c835b09840d641a784c2069a0d5c261035509de12e827687df08cc14342e7810201aa122c037006a0912158c2fb05ce091a156c2ad05610fb6040806887d70bc416343e584da0c0e13d82ef05f60be200dc01100350bc617982f0859b0bec16642f783c20a32009c03f00250bae0bd824485bb0c14181828c855b0bac15642bf857e09b203dc24704f60bdc172401380f6004a096c30705f60b72009c013004d04ae09680350255028e1308143034d028605080a304b50b0e1f282c2857f0bbc15ac2fb0569026e04d800c856f0c1415f42ab856e04cc15582c687d303b404ec27b013a0ada174c2e9048d0b3e17982ce87cf098c14c43e5860a0bb2160c2ab058203ca1f1c103020a039c06043e185e60ada1efc0d701810f7612f81a684eb0a7c13a40998206041c04c83db81b203021ecc10b020d0f5e15183d5821e0a1a04ec2f305f9026e04d809d04b5025e11b837080830204048401b8082006a049c097005e024a1e9c1bf04dd044e089828685ef0c1417b43d185de0b6617d82d8879f092c11b8286879b06240c7803a85170a2c17683cb860a0c0a1e4c1bb04dd0f1e0db819b83660e420ccc1990336003207ec11701f9) (q (ReplayFast.packedGroup 6 0x13611a804c80f3098c14b80e1089101ce1338241053101be047806480d301542094065824a048c01d405f822e04c202ec1fd0282081a026c1ff015e0822025c0d90185006608c811b06850036025804d04b5002e12881a68007003403780030016096402e400b812a0034005814f001600640db8035838a054a001c00300e6000c041401f80ca054a001c003003204340cb807107ba07440f5807d00a603b415e82f507a50066005801f001b022c07480e704b201a400c81af0352069c02f800c803301e400c806901160964086807107ba07440f5845f00f9006600c8035074501e6039808a80d301e40454065835e02640d4400d827e003201ac0350116039c12c810d00e201e40b483dd03a207ac03e805300be03b415e82f5033206bc13740358116096401a805d821a01c40324035845a022c0348019006a094c1268259021a0b54038816903a207ac02e807d06d2014c23440698116096401a8019015a03a4073800b021a0b54038808700d2028203ec1ab00fa05b422340a181d60ae416d8205027a06ac02f80f9016a0ee204cc05307d1022e04a8099006a022c0cd4099800605a40c980990069022e04a808b036e000c0b48193013307dc1804083821a01c408180830501022e038808b00690256038808b821a040c130819705aa05a414a817c80f704bc07080dd042900d600c800b075200641d1801906e600d40e9822d01bd01e6001807384b205a201ac0190735000e001803500df002c1cf4035806a000c005839503a6071417140358006002c00fc0190751000e086822100060e4400f81f703660654180401f80320e8a001c00303a6065411681f700f5000e00c839b03de06fc038800304b207441ee81ed01d2039c04a8035003e011421280f102e9000e038813b021a01bc04c810702060f4403c81270006029c16980a880bb01c40cb80a503a2053402e4065824205a200cc019001601941cf406f821a001c037406580e207dc116801904ba002c0868065054a04841ea81690472064c12a82590116040c083811f023a02e403c803b02ce11040c18181043601cc0d882d705bd0196038822d003201940cb8169006a014c07682b905b603d410e833d0405019603280fe80e711341d2406583ee0064038810d00e6028401a810500a6045407682b3056a0b14099842106fd0066032816f054a02fc12e800b021a01c40b483d50326095412c8197038a08e40818099020e0f440458115023e01e405481670882077c0c18181043604b400c81d3051a0e4c0b28308825b0e5c1d381d3082d0196032816f017e002c0b4825504b2065c09a81d300e2043408380790172040c08f811507a2026412e82a507aa08ac11c808b0152059c22081df03060604096821b073104d6038810d017e05a412c8103022a05bc12e82a507aa08ac03282cb060e0bda032c16f017e002c0b4825104b2065c0868071020e040c08f825d054a0f5411c808b080a059c22081df00ca074c1ce406584ba0a941ea822b026a07c413b401982de02fc0b4825104b2065c0cf810d00e20f440018103023a047c08a8107054a04d40328277003206bc22081df06160a3209ac10d026a040a096c1b1025a0a3a0e2c231045a0dc201ac10d08c200d404183e2836307dc114417d881a0f420b7c0bf01ff03fc0b4c071021a113c1ee414f83a60e5202ec16900b903fe0cb814e817f043411080be818310ec15840a181ce03fc05040bf817e0a7c12e8427018207140d780f1821a08ac0058071029e07441ee816f03be07b403e809500a600c41f1811508560aac1c08365015a01b40788179856a0aba052c13b021a0f4408381030006001c06c80a5024e00ec0cb82d2827707ac0b381ce80e7043403983d081bf02b404e40c184c6101a05fc00b021a0a7c12e8239050d02861f380db018100ae06f80a080470a2c137400b80160434011813b054a10f4038827d00560f441be8003017d00ae038810d04b203a40e8817d02d60014032802a829f01c408681f88277008c09d822301eb03d413a413b80160434113807104fa053c04381790502096407481d102fa05ac002813b036200aa0f8c1af03e10a0608383fd020501ce001800700e5089e1118022844301c409041a580b206920fcc259033e0f44001807283630bf4105416583f2089c16b8165082905e6119810d028a10b2090c12108c5008e0058023021a01c40a78179088a0dec1cd81d303620654172841705020f841d5813d01d602ac110820a86f70e8c0bcc023001605e40f781bd03a60a4e1b3815283df0f1c1b381ef02a505e60118367001605e41c681d905230f1c0a9427d80e20dec0e741ef83aa0e220bcc00b072100ae03e803f005505c6118836a829f095c0ff83d080e701941484023887a08cc005810d00e201cc0b882930206096412b80e903a209f4011814f084601f20b8c10d00e2002c0398087046607bc0a2817902ce05c2039c23300e6110205fc00700c902a605480bf007510be0be817f086d0df608683d100fa000c045802a852304342308083020509ce02e81028017051c005406f80de0f4202ec0e701d20032005c10d08b20a440cb82d500e207ac0f681a703560744029805d00be09f40b5800b07a2094c22e8467052609cc0d7846506ce10bc137837d08d307541f44467821a0f8c018809488cb) (ReplayFast.packedGroup 6 0x8c0e0800b0022003401880a307bd00360e08261019207ec097800c806306ec0a9402386aa0c4c02d817d082500561338174801f00540078039028e0874011802b835e0fea011c14707ee054c055822b041d005601180fc801f0114007822d02a5002e00a802b0132002c0158023809a0392005c0150056026400581af0056022c00580310045002e015800b043a00d40c080408063018401580310016018421f81c50056050c0c2805e80c3002c020836700f600aa020c00b052500ae01580fd03160482015c06103160f1c030818b0016054c10e81c501be02ac0404015805601cc0a2821d01fe07fc06f82330016005402080728103020418c8333066e08c40de8152810302740b8832f088501ce0158073024200ac0308073828e065c0808411081501860058367030500ae0158073005601360a18081006306bc051402b80160714015818b006100ae090827b057a03ac04f80ad0632047c1b5401f803e01841c7400b809a00ac0b6800a813f0e540748338809b00ac026818b00e70f7c00f81bb00e5007e189834f03ee077400f4073871e054c030c1dd067101260248060803f107400f404d8056062c026402b805608d410e8039028e083c05581bb04de0bbc15a807301de052a039c0b903760412015c02b008b06dc1ac402b806204c40a18080801f0e7c036833880170874007802b0126002c11a81128017035c15081c1043a099c02281e9079a090403980dd0016085412a8155082102660c581e50201017e13782ef056a017c0fb80c08103117c1f9405f873e040c19c40238046087c02f407b835e0fa402983f480bf06dc1cf402b805601060c58038806303f41e3808102a500ae05c801982fa04840a9400f84d208740078019031600e40c080d88033003c134821d0032036411a81130125008e0db83a0803302e40a4400f801e062c049400f801e02a4007826901ee008c015812b0032063c02083ba805706240c7802b02aa065c2084023837604c2007c269018a00c40c5843f05520f1c03d80f5078e09a407b812b0032017c058802301c6056c0af80d3001d01ee0c681870056055c0918140806309a407b821d0062063c0c4804d03f608d40738207023a02ac09e815b005604ac03d817b032a04640dd83c480f7027404c814e809b04840dd80f880570874015804d048a027a026c10b043a01ec05e803a806308740188327078e0bac07c804d03f608d405b811d042904c61ef810581ca054a080c2f902ee059207cc3df02a50206134822d0101003e1e083c3001e0eba005c21502ba084c0aa800a81eb0f1c18b832906ad017e00c83c702a20b7413782f50592017c098829103c20e0a015c24d0055027e0828215013e0402058c0190269017e07a805f01f1005600a80b0832b065419a81d9065906560ed81dd071505ee17f81db03b20c8200cc0190696045c1a3415186960d6c1ab81bd05e20d1a090c15102f503f607e812106a5064e1b3837503aa054a05dc003070a0dbc05d83788323018c035415183b6054207ec1db03a60c4205dc0bb01f9060e17183548303037c0a580ab00a606ec10c4149829205f60d9835482f70d340ee830e82a307641864149869e0d540ec8152807300e41aa405d86b2074c1aa403986b20cbc1894031806200e40c84015800205440a4821d00ba097c1038255049e00520a4c21d041e08240a882fa802305240b180110359005600a81aa810f08ec05d808680db06e40364091806600dc0484179827a10ec1804057832a015a052c1e50149014602881ce813708dc1eb406584ce026c032417583ca0116022816f83ca100a052c0a508b505b612f8235054d00ae12b825304b2085c0158104829708cc0a5843282d307040d64133845e0caa022c2a1086a01140fa40e582660cac0eb838c807b05fc0b5400f807a039400740c7818e01aa0b2c2f902d600142234159822e0aaa0a7c22f071104760ac811c8267075414440f581ea076c0e9832481030ce41ca8329075101160228080821308cc181409b854204ca01fc10904e500a601f8028802b005404d406180c2018c00b83fa809f000c11b8426808f011c02781a8829b07040454141846e0bca09fc25f055902060bd8080827706ec1de413582560f12099c26703ce08fc14b40df828a037a067c0cf053501b602a806d02f203b202bc1db00ae0b3a002c009000a018202cc05900aa0cca097c251060904b60d4815b035502fe05f82ef0791049e11b800281030384204406b80d602041d8406b80d60ec2080c10b0201048e12e83ac82030f6404281008243074c0eb830e823f016c1f4411d82aa081a074c05b01d103f613782c301f9044e0a383ff082103260e083f0818f032406383b4820f08dc089410584a6095c108410383ae07ca07fc233040d01f60a5843100f903e607c831f03a60c7207cc1d703b60dda07ac37f03ae0c8a078c16703c6072a05ec0bd020103a60ed83e881cf08d410440df8466083a032c2a300ca0a6a06cc36101af0d7410f835e801b0034030409f813e035c05b40c383ca073205fc059085102660d9809904dd02e6117834e815f01fc03a40a9828e08d420c40a780b603b2052c25104ca072a050c2b50876091a04cc2ef059a068a04ac23508620832045c14707f5021e11681b0810708b4100407d84660faa03cc29f00f1))) (q (ReplayFast.packedGroup 5 0x106c1fc8354800f046420f82c1058d000e1fc81c30091000600380010005001e1b08007038e0052003c00103ca0a8400381cf039601fc12880cf007205bc03880910485001e00081e5001210dc003400982fe090c0f280790002001e00183608003079415080a500220074046808900de007c04782e700a200ec22b8435053a035406d8251018601dc057800700020024013816b004207d40098109035e071405a8029027200bc225800f0046009404b4029844a03641df4021803a079404680a501120144037843504a2030c0578009031605aa00ec2a1006e00cc00881e5014a023401a8051005a05dc217843900320074021401183ca0294150810f027e00ac04680110042072c01e803702fe01d414e8007000200a409b804b0166033201ec08d007a00860528021013500f60f282a1014a00ac00881cb02d60024057401184a2067c008829a8057043c0f282a10186073c015819d079e00f2021c33b032100e60f2816f01c210d2018c25d053e013a017c331004a0cea010c1e5046e0a841258283049207340b7829b010a03840188021005e010c068400f8072003a022c11104be0a8c1f7404184ba0a7c083403980d6031c06583b6806b078c0b38050806303c401d402580160092009c18b028610e420881690392004c0b94025804a0d5411683e5057e068411e402584da08f40fb802480330064001402b870e114200cc00b0031009617782ed027a028200cc025011a00641ef834f07ca077418940198032002c012c01b01720f9200dc01b06b1006600c808d000500660128121001600640a783e48033002c00c826d05de0ad4053813280330064012c14700560534005802501ca0a12012c22f00d20caa00ec31506a200741a0402386da015c18d401f83ca023c0324011824a01d2007c0c7076500360a183f2800706ec005800d0006024c13582ef056a053402c80ec8007000c005826b05de0ad422983548007000c007800c80070d24006800b04d60bbc15a80eb01da02ac029807d003e000c05d80110325007e0a38094801f002c13582ef056a03b402980c8801b003c005800d06b9004608b82e8801b09c417782b505b207dc0bc808280170044005800f037600341ef81c50826050c0128053032e04b2006c00f009a06ec0a9800d003707541a7400d801a0d62008c00f028e06ec10e841307ee014c05581ab04aa082a006c00f0382003413480fb0275003e05f8354801b011c1f6400b801a0874011800f0016006c0e0808b0021006e0e081430802006c0b1401184f2007a006c00f004607040058269043a003406c81130192051c13f800502520582006c00f043a) (q (ReplayFast.packedGroup 3 0x400380b88003000c0298001000e006c1f440078006014c0008359000e0d1407682b905660af417082b705ea0f4c1b08159069203cc08a811b06c6010402283e7067e021c1ae40078006014c0008359000e0d24004836100620d8c07682b307960f6a004c00300a6002a003c001024e0434033836106b20f4c17782b508aa000a002c00100220d62001c00506c206d4001400580320034001c00100ba06941aa400180020d8c00180070691000e046800f0012014c03180ed05660adc07981150386001400083fb00060d8c00b811b007e0d12008c06d0625003e189836100aa002e00582be80130c4c20782bb05a2) (ReplayFast.packedGroup 0 0xa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10112 : (runProg 5 (evenMask 217) (s10112,get4 s10112 0) p10112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u12 := (R (R (R (R (R Z4765 u20 20) u56 56) u76 76) u84 84) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s10112 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2581 u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u126 Z3203 126),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1495 u125 125),Z3879,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u71 Z2021 71),Z5611,(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨Z289,(R u100 Z2695 100),Z289,Z289⟩,⟨(R u65 Z851 65),(R u126 Z3293 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1583,Z4980,Z1583,Z1583⟩,⟨Z2154,(R (R Z5844 u56 56) u120 120),Z2154,Z2154⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z2869,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1072 u69 69) u117 117),Z3575,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1746,(R (R Z5071 u20 20) u84 84),Z1746,Z1746⟩,⟨(R u100 Z2279 100),(R Z7688 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u126 (R u121 Z2997 121) 126),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u71 Z1175 71),Z3806,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z1865 100),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u43 Z2407 43)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z794 80),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u126 Z1530 126),Z3883,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u100 Z2061 100),(R (R Z5714 u56 56) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩⟩,⟨⟨(R Z295 u69 69),(R (R u53 Z2741 53) u61 61),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z859,(R Z3315 u120 120),Z859,Z859⟩,⟨(R Z1600 u91 91),Z5005,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2185 u110 110),(R (R Z5860 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2949 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1082,Z3619,Z1082,Z1082⟩,⟨(R u100 Z1753 100),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u109 Z2332 109)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z3071,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u121 Z1280 121),Z3837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z1902 109),Z5266,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u80 (R Z805 u76 76) 80),Z3243,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u126 Z1542 126),(R (R Z4914 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2080 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 (R u53 Z2781 53) 62),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z3547,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5015,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2243 43),(R Z6884 u11 11),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z2956 121),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1126,Z3713,Z1126,Z1126⟩,⟨Z1758,(R (R Z5146 u20 20) u84 84),Z1758,Z1758⟩,(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨⟨(R u109 Z635 109),(R (R (R Z3097 u28 28) u58 58) u64 64),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3860,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z1971 u110 110),(R (R Z5300 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z2664,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u65 Z843 65),(R Z3259 u125 125),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u27 Z1560 27),(R (R Z4934 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2117 121),(R (R Z5780 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2821 u117 117) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z3568,Z1023,Z1023⟩,⟨(R u80 Z1644 80),(R (R Z5044 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7205 u11 11) u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u121 Z2963 121),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u71 Z1169 71),Z3776,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1850 100),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u62 Z2365 62)⟩,⟨⟨(R u80 Z680 80),(R u62 Z3191 62),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z3874,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u71 Z2012 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 (R u53 Z2518 53) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2582 u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u126 Z3206 126),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1496 u125 125),Z3880,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u71 Z2023 71),Z5632,(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨Z291,(R u100 Z2706 100),Z291,Z291⟩,⟨(R u65 Z853 65),(R u126 Z3294 126),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1588,Z4981,Z1588,Z1588⟩,⟨(R Z2157 u58 58),(R (R Z5850 u56 56) u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z2874 u117 117) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1075 u69 69) u117 117),Z3589,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z1749 100),(R (R Z5102 u20 20) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2280,(R Z7733 u28 28),Z2280,Z2280⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u121 Z3045 121),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1182,Z3830,Z1182,Z1182⟩,⟨(R u100 Z1870 100),(R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u109 Z2429 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u80 Z798 80),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u126 Z1535 126),Z3885,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u100 Z2067 100),Z5716,(R u100 Z2067 100),(R u100 Z2067 100)⟩⟩,⟨⟨(R Z296 u69 69),Z2772,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z864,Z3333,Z864,Z864⟩,⟨(R Z1601 u91 91),(R (R Z5009 u56 56) u120 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2187 u110 110),(R (R Z5866 u56 56) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨(R u65 Z421 65),(R u121 Z2952 121),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1088,Z3620,Z1088,Z1088⟩,⟨Z1755,(R (R Z5126 u20 20) u84 84),Z1755,Z1755⟩,(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3854,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5274 u56 56) u120 120),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u109 Z2441 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u80 (R Z807 u76 76) 80),Z3247,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2083,Z5774,Z2083,Z2083⟩⟩,⟨⟨(R u71 Z322 71),(R u126 Z2815 126),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z3563,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5018 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2245 43),Z7083,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z440,(R u121 Z2957 121),Z440,Z440⟩,⟨(R u7 Z1139 7),Z3715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5150 u20 20) u84 84),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u62 Z2360 62)⟩,⟨⟨(R u109 Z644 109),Z3118,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),Z3861,(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨(R Z1972 u110 110),(R (R Z5310 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z2665,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u65 Z845 65),(R Z3260 u125 125),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 Z1566 27),Z4935,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2119 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2825,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u53 Z1032 53),Z3569,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1692 65),(R (R Z5054 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7248 u11 11) u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩⟩,⟨⟨(R u26 Z459 26),(R (R u121 Z2964 121) u125 125),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u71 Z1171 71),Z3780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z1855 100),(R (R Z5177 u20 20) u84 84),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u62 Z2367 62)⟩,⟨⟨(R u80 Z689 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z3875,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u71 Z2013 71),Z5598,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2535 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2585 u58 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R u126 Z3208 126),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1497 u125 125),Z3881,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2030,(R (R Z5635 u56 56) u120 120),Z2030,Z2030⟩⟩,⟨⟨Z293,(R (R Z2714 u84 84) u120 120),Z293,Z293⟩,⟨(R u65 Z854 65),(R u126 Z3303 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1589,Z4984,Z1589,Z1589⟩,⟨(R Z2159 u58 58),(R (R Z5851 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z2875 u117 117) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1076,Z3615,Z1076,Z1076⟩,⟨(R u100 Z1750 100),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2282 100),(R Z7737 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u121 Z3046 121),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3833,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1871,Z5237,Z1871,Z1871⟩,(R u109 Z2430 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2611,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u80 Z800 80),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u126 Z1536 126),(R (R Z4910 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u100 Z2069 100),(R (R Z5735 u56 56) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩⟩,⟨⟨(R Z297 u69 69),(R u62 (R u53 Z2777 53) 62),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u26 Z882 26),Z3353,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1602 u91 91),Z5011,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2188 u110 110),(R Z6554 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z2953 121),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,Z3708,Z1123,Z1123⟩,⟨Z1756,(R (R Z5138 u20 20) u84 84),Z1756,Z1756⟩,(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3858,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1957,Z5275,Z1957,Z1957⟩,(R u109 Z2443 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2662,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u80 (R Z809 u76 76) 80),Z3256,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1553,(R (R Z4919 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5776 u56 56) u120 120),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R u126 Z2816 126),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z915 u90 90),Z3564,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u80 Z1638 80),Z5020,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7084,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R u121 Z2961 121),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u71 Z1165 71),Z3762,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z1845 100),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 Z2362 62)⟩,⟨⟨(R Z646 u69 69),Z3119,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z3864,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z1976 u110 110),(R (R Z5539 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2501 u110 110)⟩⟩,⟨⟨⟨Z267,Z2666,Z267,Z267⟩,⟨(R u65 Z847 65),(R Z3261 u125 125),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1581,Z4969,Z1581,Z1581⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5787 u56 56) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u53 Z2836 53),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,Z3570,Z1051,Z1051⟩,⟨Z1712,(R (R Z5066 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2254,(R (R Z7253 u11 11) u28 28),Z2254,Z2254⟩⟩,⟨⟨Z473,(R u126 (R u121 Z2992 121) 126),Z473,Z473⟩,⟨(R u71 Z1172 71),Z3803,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z1861 100),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u62 Z2368 62)⟩,⟨⟨(R Z703 u110 110),(R u126 Z3200 126),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3876,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u71 Z2018 71),Z5606,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2541 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2607,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1498 u125 125),Z3882,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u100 Z2057 100),Z5710,(R u100 Z2057 100),(R u100 Z2057 100)⟩⟩,⟨⟨(R Z294 u69 69),(R (R u53 Z2740 53) u61 61),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u65 Z856 65),(R u126 Z3306 126),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1595,Z5002,Z1595,Z1595⟩,⟨(R Z2183 u110 110),Z5856,(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1079,Z3616,Z1079,Z1079⟩,⟨(R u100 Z1752 100),(R (R Z5114 u20 20) u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u100 Z2285 100)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R u121 Z3055 121),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z3835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z1899 109),(R (R Z5265 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2435⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2612,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 Z804 80),(R (R Z3235 u61 61) u64 64),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u126 Z1541 126),(R (R Z4911 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u100 Z2074 100),(R (R Z5740 u56 56) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 (R u53 Z2780 53) 62),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z897,Z3433,Z897,Z897⟩,⟨(R Z1604 u91 91),Z5014,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2242,(R Z6839 u28 28),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z428 65),(R u121 Z2955 121),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1125,Z3710,Z1125,Z1125⟩,⟨Z1757,(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),Z1757,Z1757⟩,(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨⟨Z631,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z631,Z631⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3859,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z1960,(R (R Z5295 u56 56) u120 120),Z1960,Z1960⟩,(R Z2452 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u80 (R Z810 u76 76) 80),(R Z3258 u125 125),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u27 Z1554 27),(R (R Z4920 u20 20) u84 84),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5778,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R u126 Z2818 126),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z3566,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u80 Z1640 80),(R (R Z5039 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u43 Z2248 43),Z7107,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u12 Z453 12),(R u121 Z2962 121),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u71 Z1167 71),Z3763,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z1849 100),(R (R Z5156 u20 20) u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u62 Z2364 62)⟩,⟨⟨(R u80 Z679 80),Z3120,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3873,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u71 Z2007 71),Z5544,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨⟨Z288,Z2668,Z288,Z288⟩,⟨(R u65 Z849 65),(R u126 Z3291 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1582,Z4972,Z1582,Z1582⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5840 u56 56) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z2868,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1060,Z3572,Z1060,Z1060⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u12 Z2261 12),(R (R Z7255 u11 11) u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩⟩,⟨⟨Z484,(R u126 (R u121 Z2996 121) 126),Z484,Z484⟩,⟨(R u71 Z1174 71),Z3805,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z1862 100),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2401⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R u126 Z3201 126),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1484,Z3878,Z1484,Z1484⟩,⟨(R u71 Z2019 71),Z5610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2542 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10112 ok10112)
