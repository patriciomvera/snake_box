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
private def s37519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 7231889373497756303386) (lf 57349)) (node (lf 11476983971) (lf 704519) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 15033172022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 1103509466014089296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 3219847) (lf 828759099868315690) (lf 1138699)) (node (lf 26941055082509) (lf 102261695397912) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1008911876761583680) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 8191147077034557440008) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 918820090991050763) (lf 8560289158177139441734) (lf 1187977)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1144037459110920278) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358887647) (lf 8781388846397831544844) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671595675) (lf 918836583665713163) (lf 10671595675) (lf 10671595675)) (node (lf 140200551866543) (lf 94565114232876) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 134702523580428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244315) (lf 828759098391920660) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3359063) (lf 7305703376888051138596) (lf 1597573)) (node (lf 1026915284114751620) (lf 1117015860944044043) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077639) (lf 1144050653250650166) (lf 15638077639) (lf 15638077639)) (node (lf 15638257893) (lf 828743704423596040) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000834017453136398098442) (lf 136348770959367) (lf 999900284157935664) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 1035944469373550616) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 9371900864724097204300) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1144000076319801372) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 116558702215196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 9150612004428334268512) (lf 66526426882073) (lf 66526426882073)) (node (lf 1157564758855778496) (lf 855785093665898508) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10537361549) (lf 1144016568994218042) (lf 10537361549) (lf 10537361549)) (node (lf 12953575609) (lf 1144008871808679980) (lf 12953575609) (lf 12953575609)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 7969876226739257507860) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 8781541981979301953572) (lf 4630585349)) (node (lf 3288653861) (lf 16644104312) (lf 3288653861) (lf 3288653861)) (node (lf 972891882010476680) (lf 1144016568389910586) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693613) (lf 8781325793804024987656) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 116553869885447) (lf 999903583229689918) (lf 253963)) (node (lf 4228259887) (lf 1117015860944044056) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 139651667968076) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 11543085067) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 139648446742556) (lf 105015911276699) (lf 105015911276699)) (node (lf 14161633435) (lf 136354743648356) (lf 14161633435) (lf 14161633435)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 1302679) (lf 112157300195339) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 105558888153142) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 1103486373450989606) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522869) (lf 6494001593950499291158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 909828290939273254) (lf 13221798021)) (node (lf 58827831861283) (lf 864785690750451736) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 7822338327135587500096) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017630382) (lf 7010510420318724866056) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1695879) (lf 196619) (lf 972891881070067792) (lf 1695879)) (node (lf 16040452263) (lf 94568469331996) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 9150611997831264501844) (lf 51132995624981) (lf 51132995624981)) (node (lf 893021) (lf 7969669056758351577100) (lf 893021) (lf 893021))) (node (node (lf 10134634630) (lf 123151745204235) (lf 10134634630) (lf 10134634630)) (node (lf 35738356244535) (lf 864785693569187884) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418591) (lf 1103475376321282056) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178773) (lf 6272631656766815633428) (lf 3178773) (lf 3178773))) (node (node (lf 105563720745104) (lf 14228185172) (lf 105563720745104) (lf 105563720745104)) (node (lf 13758931139) (lf 1026937269984591926) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616103) (lf 1103500667773452336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 972878684917268506) (lf 548871)) (node (lf 15235113123) (lf 136348770959446) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 125351439925302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 5460866824533992112136) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 614411) (lf 3441021) (lf 909828291207708714) (lf 614411)) (node (lf 11068262641749675245580) (lf 1008911876090232856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062962225558880396) (lf 9371972915721065496640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 85770967367708) (lf 8560289168072744091736) (lf 1712273)) (node (lf 417811) (lf 8265006121918684200988) (lf 417811) (lf 417811)) (node (lf 52232775720983) (lf 1117018059967332438) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 8560036924712169029644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008776339) (lf 954865384912748602) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019871287689374) (lf 8412724198492798189612) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401323098192) (lf 1103472078591655956) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375389) (lf 855785094202769428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3342681) (lf 855785095276511268) (lf 1597575)) (node (lf 1368103) (lf 15301640203) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 9150449853951027707962) (lf 15637995657) (lf 15637995657)) (node (lf 61030211084331) (lf 6051207670890045292552) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95118293049477) (lf 85771235328024) (lf 8560181059691454447664) (lf 95118293049477)) (node (lf 130304007577741) (lf 1144030862041055256) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1117004865827684428) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7969930263337716285448) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1035913683047989276) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 972878683977744396) (lf 3219847) (lf 3219847))) (node (node (lf 12684861589) (lf 105562176667712) (lf 12684861589) (lf 12684861589)) (node (lf 17248559295) (lf 918836583665713206) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 7674755343157132083220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 8781623046772594769956) (lf 2483200005)) (node (lf 7046832167) (lf 17046683659) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874766004360) (lf 1026922976736215098) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906480301) (lf 6125057697579801018376) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 9060401176) (lf 936856486981271620) (lf 647199)) (node (lf 7449468971) (lf 15301640216) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 1035944469373567060) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558232961156) (lf 1144008872681259052) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221082) (lf 1026915279751790636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14094516378) (lf 139653412798566) (lf 14094516378) (lf 14094516378)) (node (lf 3178765) (lf 6051207677487115059220) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1144026464598868044) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 12885426230) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422339960868) (lf 1103496269055787046) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522871) (lf 7674593214670058078230) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3391859) (lf 1044936279760633894) (lf 319495)) (node (lf 102816082665643) (lf 94565113888792) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458639373) (lf 8265096213702441074752) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712428351662) (lf 7969741112153366380552) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581133446) (lf 139647305891864) (lf 999917876880851032) (lf 7600842271574581133446)) (node (lf 3288719405) (lf 918820090991263772) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 9371981933915436531796) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105533) (lf 6272586616372495335436) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 126452897726518) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956063) (lf 918828889097732140) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 1103489669972656136) (lf 15101321423) (lf 15101321423)) (node (lf 3326229) (lf 7305649324896429572116) (lf 3326229) (lf 3326229))) (node (node (lf 123158188507280) (lf 1117009265149542484) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840311491) (lf 1117009263874179126) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 134703329247300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 1044936278686892054) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 7305658340891777351716) (lf 286739)) (node (lf 368677) (lf 1026943869403299936) (lf 368677) (lf 368677)) (node (lf 15503777987) (lf 15435874358) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 6493884492663606050824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 3359103) (lf 7969903260431649685546) (lf 1663115)) (node (lf 11068532859376786243596) (lf 1144019866924613656) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1116998268758081600) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1026906483658555403) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 8412634117704157593628) (lf 102266595197074) (lf 102266595197074)) (node (lf 103367511432038939215151174) (lf 1144040757645852758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061708313116862) (lf 7969759128750899150860) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 1008908580172857402) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 101165002874900) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3318163) (lf 936849888569327652) (lf 1335443)) (node (lf 6912663591) (lf 15435874315) (lf 6912663591) (lf 6912663591)) (node (lf 15638143173) (lf 8412670162993851039802) (lf 15638143173) (lf 15638143173)) (node (lf 109412288176133265261412394) (lf 828744803935240200) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 6346382602072256233604) (lf 9060139032) (lf 8560226095687728234544) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 7114244120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 8486529206778466173004) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 8560289124092278980616) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946361877) (lf 94567328825388) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 136354475212896) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 17248559289) (lf 1026922976333217846) (lf 17248559289) (lf 17248559289)) (node (lf 1035953273856082082) (lf 1103496268921569316) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 8560289130689348747284) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 828759099599880230) (lf 10000343173)) (node (lf 7046733833) (lf 85767678558232) (lf 7046733833) (lf 7046733833)) (node (lf 12175328513094792527882) (lf 126456320278586) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833839) (lf 7305649318299359805448) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 125353386082328) (lf 936857586492899398) (lf 1302673)) (node (lf 11879702699) (lf 1144040757645852696) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1144030862041071700) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 8559955859918876213260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 30238650343447) (lf 112159514787894) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559227) (lf 7822257251347178405932) (lf 12953559227) (lf 12953559227)) (node (lf 6510321693) (lf 139654620758136) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 828744804740546580) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 116557561380948) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1008918473160097846) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1103512761730449446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 6494019608349008805910) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3375481) (lf 8560181054193896308774) (lf 1368199)) (node (lf 783720904639398026) (lf 105557411676184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 6494019600652427411464) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 85770967105564) (lf 1071978769453793374) (lf 5435957261)) (node (lf 106114751783085) (lf 1026906483658768412) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 136353669906516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753864851644) (lf 7453178237092054122508) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10330573011789929414664) (lf 1105974) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 8412670155297269645356) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862815) (lf 1103503963624030216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 6494001592850987663380) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 123154362794070) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 126450683002934) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 134705074077790) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 7969930271034297679894) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 828755800930730020) (lf 1106053)) (node (lf 125905692565667) (lf 15033171975) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253893) (lf 136347495776310) (lf 14564253893) (lf 14564253893)) (node (lf 7047274597) (lf 8559919828922833928200) (lf 7047274597) (lf 7047274597))) (node (node (lf 42334217805837) (lf 3506559) (lf 891813893100847152) (lf 42334217805837)) (node (lf 95119232770189) (lf 13690830872) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7305766411889671651336) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 85771235967004) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 8265096193911231774748) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426882133) (lf 17046683734) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249067201) (lf 7453277316283856453644) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279072873654468620) (lf 12482723851) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421881) (lf 9371972904725949218860) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909264) (lf 1103478675795738646) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 1071957876316946452) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1071957877390688292) (lf 1089541)) (node (lf 1035923583015338118) (lf 868363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335753) (lf 9371900854828492554298) (lf 14564335753) (lf 14564335753)) (node (lf 7315742821) (lf 7674521149379438624776) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 102258473893899) (lf 891817192172601406) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 1026943867054456856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 9371981929517390020684) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 1026915279751708683) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957843482) (lf 126454307012636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007636) (lf 9371981942711529554020) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 7674755338759085572108) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 1008918473160097803) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1116994970222805046) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1103475378334548006) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 6493992586751244533782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 8560081975002093977638) (lf 11074117765)) (node (lf 1400875) (lf 85769020735512) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1144016568390074426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361574202983892762670) (lf 8781388844198808289288) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 9060565016) (lf 1071965575314260038) (lf 1433739)) (node (lf 11745452199) (lf 17046683672) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 6272568601973985820684) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 9060401206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 9150422824656682041388) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1103458883646619656) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303))) (node (node (lf 12953297041) (lf 1026937269984591883) (lf 12953297041) (lf 12953297041)) (node (lf 11953868503918561476612) (lf 13690830902) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 1103489672657010736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 7969786155846221561878) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1677860873) (lf 3473785) (lf 8191327237512327004198) (lf 1677860873)) (node (lf 1417261) (lf 442392) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 12885606464) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 837755296490422283) (lf 8781695121958818873412) (lf 9731940489)) (node (lf 97318457409680) (lf 7822257242551085383708) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 1035951066443415638) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 828752500785184780) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404098780955983101962) (lf 136348770959414) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691405471) (lf 9371900847131911159852) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1103472078054785036) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 8191102047635353419796) (lf 3490073) (lf 3490073))) (node (node (lf 11208532131) (lf 126452897726550) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 139646433148982) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 1103509465208782916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 828752501724708890) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 7453250302382673575962) (lf 155653)) (node (lf 12013854883) (lf 1106006) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117015860944044086) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1103503968992739416) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 3375485) (lf 7969786166841337839658) (lf 106507)) (node (lf 59926672416805) (lf 12482723864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027697860) (lf 123158187999296) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 8560081958509419560968) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 954848891969896476) (lf 8781650087062056714310) (lf 11879456905)) (node (lf 450611) (lf 9371783744745506291740) (lf 450611) (lf 450611)) (node (lf 1098997070629994644) (lf 1035953265466703958) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304358756543) (lf 6494001588452941152268) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102814874558611) (lf 918836587893719098) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866527) (lf 11543429164) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 1103500665357533196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277083) (lf 7010555462912068419604) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3490135) (lf 7969786163542802956324) (lf 1138823)) (node (lf 125355399856260) (lf 1117015862219309152) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027382921) (lf 7822284280641524072506) (lf 14027382921) (lf 14027382921)) (node (lf 16712016103) (lf 7010429355525432049672) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 136348502523915) (lf 1044936280431722544) (lf 95118293082253)) (node (lf 97318390243469) (lf 116555346771992) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1026932871938097228) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8560181037701221892104) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1144000075715018763) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 9150539909450900865052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 9371972933313251541088) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 12684861595) (lf 1144016568389681163) (lf 12684861595) (lf 12684861595)) (node (lf 141300197744825) (lf 136350985551916) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 1103475378200330276) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 7969885233938512265236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 2617548809) (lf 16643981323) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476048404616) (lf 8412724206189379584058) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315497005) (lf 6125012661583527231496) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 116557292929048) (lf 1044939579503476798) (lf 385035)) (node (lf 7449485359) (lf 1144037459110920216) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 9372062994310682837068) (lf 15101206735) (lf 15101206735)) (node (lf 206716307046488) (lf 7010429357724455305228) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85771907383428) (lf 11543863340) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 837764092583657516) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888330) (lf 139653278580836) (lf 14899888330) (lf 14899888330)) (node (lf 3227913) (lf 8781650055176219508748) (lf 3227913) (lf 3227913))) (node (node (lf 1564831) (lf 112159515033676) (lf 1564831) (lf 1564831)) (node (lf 6644359235) (lf 1008911876090232886) (lf 6644359235) (lf 6644359235)) (node (lf 13134568226422340206628) (lf 1103489671985922086) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3342703) (lf 936849888703545382) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 954857684640038936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688525) (lf 112163071557696) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407076245678) (lf 7305658325498614562824) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 136348502523928) (lf 999913478834339920) (lf 1433759)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 9371972926716181774420) (lf 51133264076869) (lf 51133264076869)) (node (lf 208915397443676) (lf 8781325796003048243212) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10604437638) (lf 123154631229494) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956091) (lf 105564659515436) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393488019486) (lf 1103478674856214536) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195157) (lf 6493992585651732906004) (lf 3195157) (lf 3195157))) (node (node (lf 123155906789520) (lf 14227767307) (lf 123155906789520) (lf 123155906789520)) (node (lf 14295802051) (lf 1035944469373550646) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 1103503966308384816) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 936849887629803542) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 1044936278955327514) (lf 155659)) (node (lf 8338730055520019054755) (lf 139647037456470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 15301640246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394278) (lf 6051162634893771505672) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155211) (lf 3473789) (lf 972878685991010346) (lf 1155211)) (node (lf 11068532859376786292772) (lf 1035933474257109016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027648652) (lf 126456722931776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 85767678558219) (lf 8781695136252470034526) (lf 14027202705)) (node (lf 3959873587) (lf 9371810766343270563868) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1144039658134208598) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061708850118878) (lf 828755799320117260) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12550660251) (lf 102263641784378) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588751483038) (lf 1008900881645305900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490649) (lf 1103473178103300116) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 882806691967041556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3211615) (lf 882806693040783396) (lf 1204363)) (node (lf 3691307043) (lf 15301959780) (lf 3691307043) (lf 3691307043)) (node (lf 14564335813) (lf 8486421110491804434490) (lf 14564335813) (lf 14564335813)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 94567060045848) (lf 8781541988576371720240) (lf 112710479093893)) (node (lf 103915460010125) (lf 123151745466392) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 8412724216084984234060) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 8560226073697495678984) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 954857688062918700) (lf 1220629) (lf 1220629)) (node (lf 2031801) (lf 10469687324) (lf 2031801) (lf 2031801)) (node (lf 12691792317210438565912) (lf 15033253984) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227907) (lf 1044936278015803404) (lf 3227907) (lf 3227907))) (node (node (lf 12684861581) (lf 105562445103168) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 954865381221548086) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 101166076616740) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7969930269934786052116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 8781650068370359042084) (lf 4630683653)) (node (lf 7046750217) (lf 1144050653854679160) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 6272631650169745866760) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81605370723245044590002182) (lf 5771558923) (lf 972885284000301124) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1144039658134208536) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 116555346788436) (lf 15101206673) (lf 15101206673)) (node (lf 136904835801273) (lf 7674512144379207122956) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 102263641554998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844155546) (lf 94565113970732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122059885199514) (lf 16643981418) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1144026463994478603) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1116998268757737526) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1103500667102363686) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 7969741119849947774998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3424627) (lf 1071957877524906022) (lf 581639)) (node (lf 102815948431523) (lf 11543085080) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551661581) (lf 8412670166292385923136) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 8191102041038283653128) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 774704906874748956) (lf 1044953873154637912) (lf 1187857)) (node (lf 4362477615) (lf 954848888547098652) (lf 4362477615) (lf 4362477615)) (node (lf 12544200349672429731908) (lf 14227947604) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007277) (lf 6493947545257412608012) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 126453166161974) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148527) (lf 112161729380396) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603743) (lf 1103490769484300296) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 7969732111551181389844) (lf 3162391) (lf 3162391))) (node (node (lf 123158188490896) (lf 1144030862645379156) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377182403) (lf 1144030862041055286) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 134703463465030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 1071957876451164182) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7674593222366639472676) (lf 548883)) (node (lf 6778363941) (lf 1035951068658057312) (lf 6778363941) (lf 6778363941)) (node (lf 15503843527) (lf 1117019159478976566) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 828739306377019400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3383707) (lf 8781695107665167712298) (lf 1155085)) (node (lf 97318390292645) (lf 1026932871938015256) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 999900281473581064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 1035913685262712860) (lf 1812127763) (lf 1812127763)) (node (lf 169328146415636) (lf 112160655638556) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 868438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148553160883421374) (lf 8191120057635816423436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15944730714125) (lf 1008908580441292858) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 1103509461987557396) (lf 15101272273) (lf 15101272273)) (node (lf 3522845) (lf 972878684514615316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3342687) (lf 972878685588357156) (lf 1597587)) (node (lf 56628540203047) (lf 15436177510) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564237449) (lf 954865382698156090) (lf 14564237449) (lf 14564237449)) (node (lf 109412288167125515646877738) (lf 7010438362724686807048) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7526974222789667537028) (lf 3624075275) (lf 8191327243009885143088) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 704536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 1026932872340865100) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8781695088973470040072) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1008900883591462956) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 1026906484061798428) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 139653010145376) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 8781532961585907662860) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 954875280248963148) (lf 2080595991) (lf 2080595991)) (node (lf 17248559281) (lf 1035930175722176566) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 1103500666968145956) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 6272586621870053474326) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7305703377987562766374) (lf 11074084997)) (node (lf 7046832137) (lf 1008892084880637976) (lf 7046832137) (lf 7046832137)) (node (lf 13893214411) (lf 9371981919621785370682) (lf 13893214411) (lf 13893214411)) (node (lf 69826438291535) (lf 7674584199774221926408) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 125351036649483) (lf 972886383511928902) (lf 1433745)) (node (lf 11879702695) (lf 868376) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 8412724220483030745172) (lf 5704933443) (lf 5704933443)) (node (lf 9187586568371679461560) (lf 8781316788803793485836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 47830836387863) (lf 116557292929078) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 8412553061706957799468) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 134699302215688) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 7010438369321756573716) (lf 3326221) (lf 3326221))) (node (node (lf 12953313437) (lf 1008922873824018516) (lf 12953313437) (lf 12953313437)) (node (lf 8338874188302428700867) (lf 1026932871938015286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1103478677137915946) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 828755799991205910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3408249) (lf 7969903258232626429990) (lf 1630343)) (node (lf 837765199746654346) (lf 116553870131224) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323595) (lf 9371900858127027437632) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007699) (lf 828755799051681800) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 85765531074571) (lf 1071984267011932264) (lf 3288473609)) (node (lf 106114751766673) (lf 10469425180) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429617172) (lf 139652204838996) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089087) (lf 8191048000041778364428) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853246472) (lf 442379) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 954857686116761644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587343) (lf 1103509461182251016) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 123154631229526) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 7114244150) (lf 15369674949) (lf 15369674949)) (node (lf 135805726957799) (lf 134705745166440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 7969759141945038684196) (lf 1138821)) (node (lf 125905692565637) (lf 15033491552) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637995717) (lf 139646433312822) (lf 15637995717) (lf 15637995717)) (node (lf 8121032807) (lf 6051198663690790535176) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 909828291610361904) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1117004865827602456) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7453340364479616499720) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 10469212167) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 8412670146501176623132) (lf 20669825044) (lf 20669825044)) (node (lf 48934106603545) (lf 8486529217773582450784) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018081) (lf 7969786150348663422988) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 12483387450) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 126455380754476) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7969849205141493235732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3490145) (lf 7969849213937586257956) (lf 872488965)) (node (lf 126455045701766) (lf 1138794) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638077577) (lf 1026922976333447226) (lf 15638077577) (lf 15638077577)) (node (lf 7315742797) (lf 7969669054559328321544) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 102263909990424) (lf 909831590682116158) (lf 139275)) (node (lf 1433647) (lf 1035951066443415576) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525584) (lf 13691076684) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 66528440295513) (lf 6124985642184786214924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704425477) (lf 1035922481624170540) (lf 5704425477) (lf 5704425477)) (node (lf 11585104749883086422042) (lf 10469851164) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967005387) (lf 15301689444) (lf 14967005387) (lf 14967005387)) (node (lf 3547567) (lf 7969903243938975268876) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1026932874287022156) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1144016568389681206) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 1103478676869480486) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424565) (lf 828752501456273430) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 855785095410728998) (lf 13221601413)) (node (lf 58826892337187) (lf 10469212184) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 136351925076026) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 6272640657369000624136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695883) (lf 7113736203) (lf 936859785516154954) (lf 1695883)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 8486529211176512684116) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 6493929530858903093260) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 5771804683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 9371783753541599313964) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 1103466580228128776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 8191029990041315360788) (lf 3260687) (lf 3260687))) (node (node (lf 15100780689) (lf 1035944471588290644) (lf 15100780689) (lf 15100780689)) (node (lf 11953940561512599404548) (lf 1117004865827602486) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 1103490772168654896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 8560081966206000955414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 8560262118987189125158) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 139646432886808) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1116998268757917760) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 7010555456314998652936) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 837755301926486044) (lf 8781560015069509140550) (lf 1187981)) (node (lf 864788446912544912) (lf 8264979100320919928860) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 123152416637014) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902398014) (lf 7453223273088327909388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404224882845061103626) (lf 139647037456438) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117051) (lf 1008900880974135340) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690051161) (lf 1103473177566429196) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522841) (lf 8560036929110215540756) (lf 3522841) (lf 3522841))) (node (node (lf 11476967587) (lf 126453166162006) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1026943867054456886) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 1103500669249847366) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7969732114849716273178) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 7674611231267590848538) (lf 286725)) (node (lf 15235080355) (lf 704523) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1144037459110920246) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1103509466550960216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3391869) (lf 8560081977201117233194) (lf 221195)) (node (lf 59926672416781) (lf 1144016568389681176) (lf 59926672416781) (lf 59926672416781)) (node (lf 936861435992506508) (lf 9150593972437638709312) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 8781442887394336833544) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 954848888546885643) (lf 8781695125257353756746) (lf 14026940553)) (node (lf 483379) (lf 7527136358968959959068) (lf 483379) (lf 483379)) (node (lf 48934106587207) (lf 125351439925334) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388927) (lf 828753600296828940) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10537361555) (lf 954865384644313146) (lf 10537361555) (lf 10537361555)) (node (lf 864796144299262110) (lf 1116987273641639980) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348688) (lf 1103509461450686476) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3178841) (lf 8560081973902582349860) (lf 1204359)) (node (lf 1026915284114751620) (lf 1144037459110920203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143175) (lf 8412580091001303466042) (lf 15638143175) (lf 15638143175)) (node (lf 16712016101) (lf 8191020976244990836744) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479126669) (lf 85770966892568) (lf 1071957878195994672) (lf 112710479126669)) (node (lf 130304007577765) (lf 14227767320) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1035940071327055948) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 12013756563) (lf 12013756563)) (node (lf 1573049) (lf 9371900838335818137628) (lf 1573049) (lf 1573049)) (node (lf 53332287332377) (lf 1035951066711900256) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 918839886428602432) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575601) (lf 139649520484396) (lf 12953575601) (lf 12953575601)) (node (lf 6913024035) (lf 1103478676735262756) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 8191246162823429537812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 7046750245) (lf 16644137080) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874094915720) (lf 123157785346106) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676941) (lf 7010456377123196321800) (lf 15906676941) (lf 15906676941))) (node (node (lf 647179) (lf 116553869885451) (lf 1071961177267748926) (lf 647179)) (node (lf 3154468903) (lf 1035953265466703896) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 1008922871206690900) (lf 15101206733) (lf 15101206733)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848892909928580) (lf 1116987274648551468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 918828887084285996) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899888282) (lf 15435907174) (lf 14899888282) (lf 14899888282)) (node (lf 3260681) (lf 8781695091172493295628) (lf 3260681) (lf 3260681))) (node (node (lf 1826975) (lf 13690830859) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 1026926274868150326) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 1103490771497566246) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 7231871356900223533078) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3482023) (lf 972878685722574886) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1008900880973791256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140421) (lf 9150503900445091135552) (lf 51132727140421) (lf 51132727140421)) (node (lf 139654017433774) (lf 7453232278088559411208) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1695903) (lf 139647037456408) (lf 1044949475108126800) (lf 1695903)) (node (lf 8781505959783715651750) (lf 837755296490635292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 1035944469642133588) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105589) (lf 6051225687487578062860) (lf 2105589) (lf 2105589))) (node (node (lf 13745439023113) (lf 125353386082358) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 9150449846254446313516) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424395685918) (lf 134702523547656) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 828752501322055700) (lf 3227925) (lf 3227925))) (node (node (lf 123158188507292) (lf 14228217940) (lf 123158188507292) (lf 123158188507292)) (node (lf 15369543875) (lf 116555346772022) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 1103509463866605616) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 972878684648833046) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 6494001601647080685604) (lf 286731)) (node (lf 1351717) (lf 139646433148939) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1117018059967332406) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8781695141208057757862) (lf 6124949611188743929864) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269899) (lf 3506557) (lf 1044936280029069354) (lf 1269899)) (node (lf 11068532859376786292748) (lf 105560230330392) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 9371981922920320254016) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 85771235803164) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 7822338307344378200092) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 15435874390) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118846) (lf 7305676342096147333132) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12550627475) (lf 102260353220619) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287591070) (lf 123156845821996) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321433) (lf 1103478675661520916) (lf 15101321433) (lf 15101321433)) (node (lf 3440925) (lf 891813891221798932) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3244383) (lf 891813892295540772) (lf 1335435)) (node (lf 6912532515) (lf 1144039658738401380) (lf 6912532515) (lf 6912532515)) (node (lf 15638077637) (lf 112162668904506) (lf 15638077637) (lf 15638077637)) (node (lf 109412288176133265261609034) (lf 6272568599774962565128) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 94560952975371) (lf 7969903263730184568880) (lf 112711552835717)) (node (lf 130303739076749) (lf 125351037157400) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8486511192379956658252) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8191327221019652587528) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329107) (lf 954857684640038923) (lf 1946329107) (lf 1946329107)) (node (lf 16644571321) (lf 1116978477548617756) (lf 16644571321) (lf 16644571321)) (node (lf 12691900403601495457816) (lf 1117015860944126048) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3260675) (lf 1071957875780075532) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 12886007872) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559217) (lf 102260353220662) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 1103489671851704356) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 8191327227616722354196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 3288637449) (lf 774704900767711256) (lf 3288637449) (lf 3288637449)) (node (lf 12175202411205714526218) (lf 9150611983537613340730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 123154362794008) (lf 1044942878038360132) (lf 1187979)) (node (lf 7449468967) (lf 126450951569432) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 14227783764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 7969660049559096819724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116558702747780) (lf 102258474139659) (lf 116558702747780) (lf 116558702747780)) (node (lf 846779546229620890) (lf 11543167020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321749) (lf 17046683754) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 6272568606372032331796) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1144026464867303500) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 954875276826345526) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 1103503965637296166) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 8191102048734865047574) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3539315) (lf 7969885243834116915238) (lf 1122439)) (node (lf 102816082649251) (lf 1116987273641295896) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947084) (lf 954868681233039424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974947) (lf 8560036922513145774088) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 1071975470918910040) (lf 1140957193)) (node (lf 4362477613) (lf 85767678771228) (lf 4362477613) (lf 4362477613)) (node (lf 12544200349672429731860) (lf 1117009263874359380) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007229) (lf 7010456379322219577356) (lf 2007229) (lf 2007229))) (node (node (lf 1261021641035644936) (lf 9060565046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638576148511) (lf 9150503889449974857772) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321375) (lf 1103496267042521096) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 8191093040436098662420) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 1144030862041055243) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 123151745466422) (lf 14295867589) (lf 14295867589)) (node (lf 108203214755541699262988326) (lf 134704134553680) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 7305766419586253045782) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 7969741127546529169444) (lf 548899)) (node (lf 827429) (lf 123154362876000) (lf 827429) (lf 827429)) (node (lf 1035941177349128326) (lf 1144040757645852726) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 7010393326728413020168) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3408255) (lf 855785096081817648) (lf 24740957921293)) (node (lf 97318390292621) (lf 1035940071326973976) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 139650862661696) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 1044936277747367944) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 85770967531548) (lf 5570256915) (lf 5570256915)) (node (lf 20669939748) (lf 9371864809538799108124) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 136347495776342) (lf 1777753) (lf 1777753)) (node (lf 17249067257) (lf 8560054939110678544396) (lf 17249067257) (lf 17249067257))) (node (node (lf 10478164980977407000588) (lf 1026922976333217803) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369022) (lf 125355869110316) (lf 21475369022) (lf 21475369022)) (node (lf 17248821465) (lf 1103472078725873686) (lf 17248821465) (lf 17248821465)) (node (lf 3211559) (lf 999900282278887444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3375457) (lf 999900283352629284) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1117019160754192486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 116560715481146) (lf 15637979273) (lf 15637979273)) (node (lf 109412288176132714901618730) (lf 7305586267904576503816) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7527046280383705464964) (lf 9328574488) (lf 8781695110963702595632) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 136347495612440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 125358016593996) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677893637) (lf 1008900883859898412) (lf 1677893637) (lf 1677893637)) (node (lf 11585104751532957909034) (lf 125354795368476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885013) (lf 9372063005305799114848) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 954875276826345483) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 102261695397942) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139264581) (lf 1103509463061299236) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309873) (lf 6125057705276382412822) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 7674638259462424887334) (lf 13221568645)) (node (lf 1333122667527847972) (lf 1026906483658555416) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13758980291) (lf 12483117114) (lf 13758980291) (lf 13758980291)) (node (lf 13503516619794991923246) (lf 7969732104954111623176) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 126452897726488) (lf 999907981276201030) (lf 1695889)) (node (lf 12819243183) (lf 139646433312792) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 8486511196778003169364) (lf 1745107) (lf 1745107)) (node (lf 9445854496202495295672) (lf 6051207673089068548108) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447000599) (lf 116553870131211) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 837764095804915756) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 134701181263908) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 7305586274501646270484) (lf 3162383) (lf 3162383))) (node (node (lf 15100797085) (lf 1008922874092453972) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 1035940071326974006) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 134702523875376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 8781415873493153955862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7969930279830390702118) (lf 1122313)) (node (lf 837764100167843978) (lf 5771804696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 1008911876090413120) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 7010528434717234380808) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 85771235541020) (lf 8191246185913173721150) (lf 5435957257)) (node (lf 864788446912544912) (lf 1144000075715231772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 8559982881516640485388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1138742) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 116559775957036) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587295) (lf 1103512759717183496) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 7010510426915794632724) (lf 3326231) (lf 3326231))) (node (node (lf 3422871587) (lf 125353386082390) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 704566) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777095) (lf 134706147819630) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 8560262110191096102934) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 8560054952304818077732) (lf 1204357)) (node (lf 94569074278532) (lf 15033171979) (lf 94569074278532) (lf 94569074278532)) (node (lf 13356277897) (lf 16643981366) (lf 13356277897) (lf 13356277897)) (node (lf 8121032805) (lf 6124985639985762959368) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000833945388945089052676) (lf 9059893259) (lf 936849889374634032) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 116554004594712) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7969849198544423469064) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 10469212171) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8486457122796149047324) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1026943867457142880) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 8560081960708442816524) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279072873654419468) (lf 1116994971229945914) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575613) (lf 11543593004) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 101165137092630) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 7453367392674450538516) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8781532974780047196196) (lf 1409359877)) (node (lf 126455515504774) (lf 136348502524010) (lf 126455515504774) (lf 126455515504774)) (node (lf 15638143113) (lf 102261695627322) (lf 15638143113) (lf 15638143113)) (node (lf 7315742765) (lf 8191029983444245594120) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 105562444922904) (lf 936853188446388286) (lf 253969)) (node (lf 3288719403) (lf 123152416636952) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791076880) (lf 1117004865827848268) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1693419988264484952) (lf 6272559594774731063308) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83418980732527781374738436) (lf 94565113888779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 1116978477548781596) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967005339) (lf 1117018059967381604) (lf 14967005339) (lf 14967005339)) (node (lf 3383707) (lf 8191264172823892541452) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1026932871938015243) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 918839882200645686) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 134702523793446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 7969732112650693017622) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 882806693175001126) (lf 11074183301)) (node (lf 58827831877675) (lf 1144000075715018776) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 139650460008506) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 6494001586253917896712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302663) (lf 9329000472) (lf 972888582535184458) (lf 1302663)) (node (lf 16040452267) (lf 8412490002516081475612) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1026937270387376212) (lf 1728659) (lf 1728659)) (node (lf 1007725) (lf 828744804203675660) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 9328836662) (lf 86871553228934) (lf 86871553228934)) (node (lf 864795044787617948) (lf 7822284272944942678060) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690001951) (lf 1103472077786349576) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 828747003763834900) (lf 3293455) (lf 3293455))) (node (node (lf 15101075613) (lf 116555346771979) (lf 15101075613) (lf 15101075613)) (node (lf 11953940565910645915652) (lf 116554004594742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1103492971191943216) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 855785094336987158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 3539321) (lf 8560289140584953397286) (lf 9731907717)) (node (lf 26941055131661) (lf 864793387331960856) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651140118577370775602) (lf 7305703361494888349704) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456909) (lf 864776894657298443) (lf 8191291226307494019142) (lf 11879456909)) (node (lf 105564995960976) (lf 8412553052910864777244) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098997070630109380) (lf 15033172054) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544365527102) (lf 7969732107153134878732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87421711769747) (lf 139647305891894) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117039) (lf 1026915279752052780) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 1103478675124649996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 6494019607249497178132) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 7114244107) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1035951066443415606) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 1103509465343000646) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 828753601236353050) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 936849887898239002) (lf 548869)) (node (lf 12013887651) (lf 136348502523990) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 1035953265466703926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805189808295) (lf 1103512765085892696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 3416479) (lf 855785095679164458) (lf 352267)) (node (lf 59926403915789) (lf 954868679756480536) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 125357211287616) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 855785093397463048) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 954848892238331932) (lf 8781695128555888640080) (lf 1450129)) (node (lf 417827) (lf 7822284264148849655836) (lf 417827) (lf 417827)) (node (lf 52232775721031) (lf 15301640278) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 7453232280287582666764) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12550643867) (lf 954865381221548043) (lf 12550643867) (lf 12550643867)) (node (lf 1144019871287689390) (lf 1144008871808516140) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1585320401457315920) (lf 675621316220600340) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326235) (lf 8560081965106489327636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3277145) (lf 8781442902787499622436) (lf 1335431)) (node (lf 125355869642884) (lf 125353386131556) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564253833) (lf 8486367067296275890234) (lf 14564253833) (lf 14564253833)) (node (lf 136355080093924) (lf 8559955857719852957704) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 85763786211339) (lf 8191246178216592326704) (lf 112711552868493)) (node (lf 103915728511117) (lf 1117009263874179096) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 13690912844) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7969903241739952013320) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 918828891043889196) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 1026906483659030556) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865689) (lf 126458870415456) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 954868679756480523) (lf 10537312397) (lf 10537312397)) (node (lf 141300197744817) (lf 9372062976718496792620) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 792723702625468452) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 8560181044298291658772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8191327236412815376420) (lf 4630618117)) (node (lf 3288653833) (lf 17046757502) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874766020744) (lf 9150593969139103825978) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906676909) (lf 7305604282303086018568) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 116557561364504) (lf 909834889216999492) (lf 385031)) (node (lf 4228243499) (lf 125351439925272) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1026937269984608340) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 7305577262904345001996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558702747794) (lf 1116987274916986924) (lf 116558702747794) (lf 116558702747794)) (node (lf 855787295844221098) (lf 1008900880973873196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14899822746) (lf 136354877866086) (lf 14899822746) (lf 14899822746)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1117004866834595916) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1035933474257109046) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 1103492970520854566) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3359091) (lf 999900283486847014) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1026915279751708696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 954868679890862144) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 7674593206973476683784) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 139646432641035) (lf 1071971072872398928) (lf 1695919)) (node (lf 1450033) (lf 864776894657511452) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 126458065109076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 6125012663782550487052) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346069) (lf 125351036895243) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956087) (lf 8412634126500250615852) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382309134366) (lf 1103486371437723656) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277077) (lf 7010501419716539875348) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880251736208) (lf 1117009264881107028) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289283) (lf 14227767350) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1103512762401538096) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 828753601907441700) (lf 548875)) (node (lf 3020202019) (lf 139647305891926) (lf 3020202019) (lf 3020202019)) (node (lf 98531217821735768159698950) (lf 1144039658134208566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 6272523563778688778248) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 3539325) (lf 1071957877793341482) (lf 1400971)) (node (lf 11068532857727317475340) (lf 12885426200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 12885770304) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1008892084880637963) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8265060165114212745244) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1117019159478976598) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708849987774) (lf 7453250294686092181516) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6862900449933387776138) (lf 102263910219834) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019321196232862) (lf 9150593961442522431532) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101321425) (lf 134702523645972) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 909828289731313684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3277151) (lf 909828290805055524) (lf 1597579)) (node (lf 6912598055) (lf 15436144742) (lf 6912598055) (lf 6912598055)) (node (lf 14027366537) (lf 8265096210403906191418) (lf 14027366537) (lf 14027366537)) (node (lf 109412288176133265261609002) (lf 6493929528659879837704) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 94567328481304) (lf 7969930285327948841008) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 126450683002904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 123158993305676) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8560262102494514708488) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 954857688331354156) (lf 5704425491) (lf 5704425491)) (node (lf 16644571321) (lf 8412724189696705167388) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987498008) (lf 1144037459111002208) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3285391) (lf 7453340366678639755276) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 12885426187) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526449) (lf 1008908577555300406) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8560262109091584475156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 828755801064947750) (lf 9463472261)) (node (lf 7046832165) (lf 85765531074584) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 9371972912422530613306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 828752500516749320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 123151744958475) (lf 1071964475802632260) (lf 1187975)) (node (lf 7449600047) (lf 15435874328) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1117009263874195540) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 8191020978444014092300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47830433718291) (lf 102263909990454) (lf 47830433718291) (lf 47830433718291)) (node (lf 855786745484361882) (lf 1116987273641377836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 1144050653250650218) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 6493929535256949604372) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 116557292945492) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 112155958018102) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1103509463195516966) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 8560036930209727168534) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3252619) (lf 8191246172719034187814) (lf 1237127)) (node (lf 6862972516324592599178) (lf 102258474139672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 1044957171689521246) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1008892084880850972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544182333624451366932) (lf 1144030862041235540) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 1261056275853262868) (lf 9329000502) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216705591) (lf 954857684774584364) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 1103500665089097736) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 8560027921910960783380) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 1144030862913814612) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 125351037157430) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777123) (lf 134704671424600) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 7969903249436533407766) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 123154631311456) (lf 6778363941) (lf 6778363941)) (node (lf 14027382981) (lf 868406) (lf 14027382981) (lf 14027382981)) (node (lf 66527500755045) (lf 7453115184498247565320) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143932933) (lf 3441023) (lf 882806693846089776) (lf 42333143932933)) (node (lf 130304007577771) (lf 112157300195352) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 9372062987713613070400) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1071957875511640072) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 85769020735499) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 954848888681562140) (lf 20669939732) (lf 20669939732)) (node (lf 53332287348821) (lf 16643981398) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 828759097855049740) (lf 17249067233) (lf 17249067233))) (node (node (lf 1279072873654468628) (lf 12483354682) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369008) (lf 9150611975841031946284) (lf 21475369008) (lf 21475369008)) (node (lf 17248821457) (lf 1103473178237517846) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 1044936278552674324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1044936279626416164) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 1144040758250029158) (lf 95668720124038) (lf 95668720124038)) (node (lf 15638143185) (lf 9150539925943575281722) (lf 15638143185) (lf 15638143185)) (node (lf 1941613) (lf 7453160220494521352200) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 102263641554968) (lf 882809992917844030) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 139646433148952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 126457528238156) (lf 1712209) (lf 1712209)) (node (lf 139654621749478) (lf 5682263784414951669772) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5704458261) (lf 1026915282100977708) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 9150611967044938924060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 126459138850916) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 112159246434380) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 12482723894) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 1103512761596231716) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375413) (lf 6272631657866327261206) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7969786164642314584102) (lf 10000375941)) (node (lf 1333122666856742920) (lf 1035913683047514136) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893198019) (lf 1116994970223198266) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 8560027915313891016712) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 126453166161944) (lf 1044943977549987910) (lf 1302667)) (node (lf 16040468655) (lf 16643981336) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 123159530176596) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 6124994649384040972300) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 116557561364534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 102266124582956) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 134704670924888) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535))) (node (node (lf 15101075615) (lf 1026937272333533268) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 112157300195382) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1103486374122078256) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162431) (lf 828759098526138390) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1677795333) (lf 3449251) (lf 8560226090190170095654) (lf 1677795333)) (node (lf 837765199679471754) (lf 123151745204248) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871749) (lf 1026926274868330560) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 7305676339897124077576) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 837755301658050588) (lf 7969930296323065118788) (lf 5436219409)) (node (lf 105564995961004) (lf 7084387479601361141788) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530389) (lf 1026943867054456918) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 8781343810401557757964) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85231410240267290920763402) (lf 136348502523958) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 9150539918246993887276) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621381278) (lf 1103463281961631756) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408153) (lf 7969741118750436147220) (lf 3408153) (lf 3408153))) (node (node (lf 6644097059) (lf 125351037157387) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 136347495612470) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777063) (lf 1103512763341062206) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 8560289131788860375062) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 828759099465662500) (lf 1335429)) (node (lf 125355869642914) (lf 15033524320) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564335815) (lf 17046683702) (lf 14564335815) (lf 14564335815)) (node (lf 136904835916005) (lf 6493920521460625080328) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 9060139019) (lf 972878686393663536) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 1026937269984591896) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7674737322161552801800) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 10470121500) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 954848890023739420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348761) (lf 125359358771296) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 8781442889593360089100) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361557) (lf 1116994971498381370) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389105) (lf 1116987273641803820) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1103500666028621846) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 7674728321559367811092) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 7969885242734605287460) (lf 2483101701)) (node (lf 1035923583015338118) (lf 136348770959466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766020804) (lf 12482953274) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 112159246352408) (lf 972881985465417790) (lf 647185)) (node (lf 3288719399) (lf 15033171992) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 136353133035596) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670547) (lf 94567328989228) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 136349911810076) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 1144039658134257764) (lf 14966939803) (lf 14966939803)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 112159246598220) (lf 1302683) (lf 1302683)) (node (lf 6644342851) (lf 954868679756480566) (lf 6644342851) (lf 6644342851)) (node (lf 59930162274341) (lf 101166210834470) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 8781388851895389683734) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 891813892429758502) (lf 13221666949)) (node (lf 58827831894059) (lf 94561624227864) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 9372062984415078187066) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017630414) (lf 828753600028393480) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1433735) (lf 1105944) (lf 1071967774337515594) (lf 1433735)) (node (lf 12819226791) (lf 774704904928591900) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 7453160222693544607756) (lf 1007709) (lf 1007709))) (node (node (lf 86871553228934) (lf 123154362794038) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 8412580083304722071596) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1103473177297993736) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 6125057704176870785044) (lf 3326223) (lf 3326223))) (node (node (lf 15101075601) (lf 116557561544788) (lf 15101075601) (lf 15101075601)) (node (lf 11953940565911115702276) (lf 1008922871206674486) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029942616135) (lf 1103496269726875696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 882806692101259286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 8781650069469870669862) (lf 79174032212100)) (node (lf 24741897609229) (lf 1026922976333217816) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8486511185782886891584) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 7969786148149640167432) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 918820094950866972) (lf 8191327255104513048646) (lf 14026940557)) (node (lf 105564995944592) (lf 102265050841116) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098997070630109332) (lf 1117015860944044118) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141304358953183) (lf 8560027917512914272268) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 1035922479141011500) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 792710508485935116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195163) (lf 828755799856988180) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 9329000534) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 123152416636982) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 1103500669920936016) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 828755800259641370) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p37519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e08381e2a3ef032c8fb8158a53b03f494dc07105a603a294cc0d501ce0be294bc31d243d4a5601d809ea527035417e5291891e01941e08408a51f0194204528d895e1992945c2dd0cc901ee032800700f51d7e3af80caa51321bc395528781a24a1607182f8a50718ac22852818e86204a93fc755019549f6071866490d3221c434867ca4f7055462052798bba19a293bc06500f549d6032804100f549ce07182fca4e309e417a526f8ede1e02394c01701961ca439347a990621ea28f5c08f23d549b608b9268a4d7203c25e526980de073c0af47ef90de1fba933c1fb0569499603792638382057a3fec7db0ff945fe0d3917ea417482c065526180b20a640fd821ca4bf1d5c065472f8666032c3978176a4bb49041cb525b8d720caa92cc06501da026c03d92578e861d32131c33304c5476e03891daa49b038c9265255810e098a929c2ed072d494608383af2485493e44a87cd910e1f32926c0d105f9492e08382fca49320543ed8752a48f1ea44188750a48b041c921c2d305f9483e04580fd0546483a920c8750fc148fe91f8131026e2c7a91fcaa30272296211bc2d3046d48f635f923b8dc621cc44388848f3f21943cf523980da0144891523781a2037403f416180de045c0b047398e7220728edc2d323b5463e8c78582a46b1a7435f487590ee21d2919c75d0195208e411883d1131206644388188fbb0c1418b47cb87261f743e546fb8d4e156c37d5231860a0c52917c30b06de0cda8efc0fb23bd48b625486649123224c44891c68ec71d8c4408740a45712d43325229895203a2913c1c9071d482607c9208a44b03543325223803a448a3d1c87f0f4548860f985e704691e5e4378796839b07340b1474390de1d0a0b1c06f02c5487e03380cb23ee056a90ec8930f95486e084859303d14866072838ea42f0c5490ad1c50d7d1d2e440874aa26b19f4371913510cd484e39e86faa4231cf48e3520f80b202c23d2c8810f494836065809d24171d5443f8748a413022c02780b0a40f013c02881ae8e6b1ff406587350ebd1d663ac80caa40b032c20487590fef21bc3fb5203834e0782900c25d18a147fe1e0850f081d47f622f8a9880ff014403f51fb812247e625180e8a3eb47d4065476f90de1dba8fbc76f10de1d628fac75b22de055a8f9c0cb0eba1ed617787318e621ed28efc08b034e477a3b5c87f0ed5478606591e10e7d47c616f91ef80e208da3c1c85f0f0547b60d981568eff22043bf51eb83f609da3f9c87f0fe520160bc80cb0e5f1dfc394c8810ead00260bc877f0f061ca43978757100a032c004844c8f3303e403f415d822e05723b8c77110be1e628f4c76b10fe1cfa8f3c8810ec5089e04782268f371cc43cd51e5912a215e4438856a3c71e6c06587310eb9089e16d8272843f087c00f8226a3c321fc3aa51df80ae02c28eec07105be476e0fc8236a3b301c416f81f90471475e89086bca3ab008401a821c8e7b224439e888391061b8a891c10100fd0e2634e9122870f0e2407183868f931a641f684fc8e771cec3e451b1a3621f2a8e9c203040a1a4a8e8c2311f95473e34a85350c461b32189c12b041a0c4a39cc73910f5473634c86f0a39715442c151c9814a122a8e3c69d2369469e8d387caa38b21cc3dcc8870f711cde43a87370fc20e4a392c725101e12ea8e1c0e70aed46de3718585236e22128e0d167006d1f7639e87dca37f07ec02c8220a37b1aa437d51bb8fba1f0e44987c2a37320648dbc887106d46d636b86fa8f771eec1ca87370fc146ce44891b191261eda8d7c31722d31b8c8b487baa35b0554190486b90d619f240dc877103546ae358870ca35305540b747798e721de28d3c89310e1469639b87c70641468e40b8821912620828d0c34906960c34138519f8f1a467643b87baa33700c401985b0a333082416e8270a32f1abc28f81550a2546563409136a3270b6413851918c8a0fe4241518f90ea21dc41c518d8d2e13f28c5c7150d9d46260fe81fb0699461e1a4834d011e07ec16d8270a30b0dec1a4518380da040c03f51818236050a8bfc117028545f665a8cbf0c2e32da36ac71b0da945ee0a18031044545e61a9834c8faf21fc3eb51778e3245d61ab86f0a2e7035407281e28003001c00180010922142c203815922e31fe48b7c85f0ee145b606d80e1006d45ae371884522d321dc444516783fa07fc349516580e61b343598414a2c719245ca516182023eb60e081e09f4b12d40744f5b9f5a3d6c2858fa4a2bf1c7436a515d8d661b4a8adc1010382078a8acc10122af01b403f41eb822e05120f2c1eb01a207928aac5370da9454e34a86d4a2a31a5435886d0a29f041c17d514d820e452e1d782fca293124400380010a0e15f4203914789721fcc43f880ea28b0b5c33345978b2e1bc28a1c1c503c2078c8a0c71f0de144fe35185290d8144f6324868322770d6c37851398d0644de1ac86f0a26b224c441513385ba09ca898c20104dd44be35f85c3225b21cc421c887108544ae37187b110ca222a894c683224f192437851258986132c07451238d7e1be4890c871223f224c448511d8d421484360511b8d1a1a24307860905c208da88bd11719ae446628c8cfca22f14742918ccca22b1a8c360511389ae136401b51118d82443e3388314a21b1b6c1858361066908fe10082d9047d) (ReplayFast.packedGroup 6 0x4d7e0208409255a49da9aec04f01654d6e16b84a90cc54d6608f9264838f071c08f818ea6af1924244535583720c740ab5353823206fc0cf818ea6a303c40238467013d4d3e0c781270a854d36083934324054d2e0e083a503d10a9e9a191df034e015c15482a703ca053434c8596a6930e940e181e8a68f129c2bb53458066046c08e84150bf717ec3008692a687477c0d380570552053434c934085f70b5417d5273a4e607821e6c3cd07961a4a397c087058e1cba99fd33f26830ecc1d686f0a67f06ac2cb82fd05fe039c05784cc85670aa415942f585aa041c1d282f4a67b070c1c2533b82160bf299cc58f03d1219643293378062050a99ac03b08ce4cce93b9331a4ae0272997c81509794cb601d9276a65746ec1c9532985ae0bd295fc06f257d4c9e07181e0a64b0e94991c2d524954c8601f9276a63f0ccc0da8176a63b0e7c98dc2d505f94c661bc80e8a62f0b540e892b09f4b07447d253158772101a00ac01508114c4625a9310a62712c420a4fa585c63e92988c70925f94c3e1828334a61b48c48d88334a617119c04e530981a603441c253078ee208d2982c15922de1cb2155c2ad05561bc2981d21d11050e8e1d186f0a6031c2433352ff8a1e056a97ec2e30ccd4bee273813ca4df49bc0bc52efa5de0e1297cc3c508294bde1988384a5eb177420a52f38e661eda978c05322ad4bbe171870aa5db178c975c3b908114ba62cb81e8a5cf129420a42b388fe02d2157c2b30dde0aba972c1ab01614ace38482e3071945ae8b585c6a557178c206519587de19148ca85d2a52b00ec443528f8dc64a0e3f38394a4ff01641568481016949660db87fea46f125425d51518e2a4542917c31f24431f0c3db521380a2455a908c889107615fa8ffc117246e057a8a0c057034e4502004c08900112bde0418af6a37b1b5c909517b81ee12ea8b2c4972555098e0438262a2ab03d425c489381124a0a447c06b2441223624c91fe91171b5c9084887810649621c4c6d70711221634a9164910301748bd487f80e64aca43bc491251d21be041929490d71b6c917486580ba0872431c6d72379218634a91548c6b1b6431a46318db218c2319c6d90c6518be36c862e8c5b1b643164177810a05da04fc083013d0996043826482f302140bc417b810a05ea205c06b0815102603584088137020c04d444f8112113a203c06b080d103e035840e881b01ac206423580d208d20adc06702b50566033815882af019c0ab444d8112113204ec0830139028604180a084cf021c13344518112114237bc6d70ded0cd636d833486771b6c19d43398db60ce219bc6db066d1be636b86f88dfb1b5c37e407f80de01fa42fc87710d5214643b88508f8f21dc3e3484590ee211241ec88711091eb644387ac8f17221c3c5472b90de1caa3b2c86f0ec91ffe43f927e8e4721fc39147e990fe1ffa3f3c7e90fcd1f563f487d48f831fa43e047b38fd21eca3d0c7e90f411e4e3f487928ef71fa43bd483b907a20ea40ec83d1039203641e880c8f2320f43c8485b90ca216a429c86510a5202e432880a908f2194423473391261cca42ac89310a92136449884c8fb71f6c43148338fb620ca414c7db105120563ed88148fe31f6c3f8483190622182417c85f105d209e42f88268e4f220439347ed91021fb2371c88f0dc5222644686e2910b2214371486d91161b8a433c8890dc519f6436867c8e67219c33e40178e66005a396c72d002d1cae39580168e4f1c9c00b47238e46005a971c333036a0b1c1b951ed8226019c8f6423780e208da37dc6d70df5473e35991cea333023c8cc5193811e464a8c5c69523151b5634a86d4a2c719148b1515d8d2a45728c0c05d2301457e34a915e8173022c05c40b5811602d22eac6970ba911660488458847701c411d423980e208e211ec071047909de047827684df023c1374271811e09c2139c08f04e544c6047913084eb023c13a46cd8d2a1b3227fc69909fd02ce04580b28163022c05840b7811602da0afc06f02bd174e34b85d28bb71a5c2ed45d78d2e175a2ecc6970bb1140e34c850289fb1a6427e45018d321402367c6950d9d1b4e34a86d28da31a54368418f811a063a11fc071047d4b8638b86f0a5bf191437852dd8b520f4a0aec06f02b91ec643287b0a5b711fc2cb514181f6022c05980b103c2450496cc64906ae0ac296bc1c102c5450607d808b016602c40f181e10c920aac8a052d58c920ac2911c06f0382488a3ccc04f00de1e62893c357224d4b4e3248482a28707148a1835703c14b460e2858d03c54b3e2c681e4882b01cc20a52cd8b1a4b2e0e28576a59345cc2bb47d990621f62404c7db10114b1e3a4877d90fe1df2962c08301de0a04022809aa5870854897526380e2498a960c2e123dd4afe0e080e8a57b00d4200512380e2014c89152bb83f2088a95cc053230544ce0479132a4fb12c4309475b81ca49f2065c75b01954ade027806d0f314ad60299158a567042c25280e8a563042c957c4a701d14a2600b92890e992bde905809e95cb2b941b38af6a447488c0af476785ae0bf23aac85f0ecd1c9606587250ea94ab63f9873ea5570194044873525214aa63bf87f4a54f039c1c7475d81961d7441888610dea195a3abc0cb10021d5a941c3c125054a963fa880191022002951c08f05a203a2950c10701d1)) (q (ReplayFast.packedGroup 6 0x154404a830b0d4622d436d86411106024404689df0b3e1ccc1b6c4cf0a910a36173828c812b1a8c2a886db0122022c040808f011a28ac444883d107621cc89f86c10a3a27fc185855104ba513c7ff8fd31e1642241b6836b012a510424784990b0928ae048808b0c6e190c31e89c31456277c1fc8488a923250c0b685510a4625bc40e84df03221b6c045802b003604e40a584ed0cde1b04760828710e525be36d887b111244544b7548f8f721f72a46c31729171f0443e86c0a913022c04782b5055e191ca3454878a6213f2a42c5c32907211c3de4f47860604c418b496386060c5a483c6db12de258c4838f47273722d44ab438986de0e228d6d16924613dd643987b924613d4e2cf85c282db05b41954f4d812202342b585469e8f1534291888910ce20749cd4e23918e255c4ea923b227d270e31e89c282db05b44c9c3591311263e045802b003602344a74989811600ac00d808d116a253e0a481ae920f022c04688fb825606ba0b6c16d116b0244046947482db22ec0b6894f116a23d44ab8305062e1efc40e85552902257245dc8bb026204e446348bb915204dc483416d8122023445d816d0aaa23ec454830b062e15242a387b7099e24342ac88210d5e055428d8512917700ac00d814328e2023c04688c713120c2c18b87b70f86274435781551e8e0c820b6c0d9005a47bca3888bb11f60c2c18b87bf0ef222a4015801b028603348ab80d7011e02341d081e302da14dc4c98f52917700ac00d814301b200b48f780cd22ae51c47ba88bb06060c5c3df8779103a263c1d783a102da14dc4c98f4b048e3d3a4c9cf4d02d20c747bb416d82da388c18e8e1c931f264c9f5898e9ea73d1c7a94f4d9c4605a47cd4f479e9a0ccc7a34f838d5e46b27bac02b0036050c06c802d23de03348ab947101ae024404685470a92156426794830ad60e3ca4288e906de3dd47118247075e3e0aa42c30b28fe283c18b836f0f7e3d4c711881d02d213b2a41c0d7019a078aa40c4d10a3613b2a3fc5550d5e055428d81330a26468c276547d8a9e219aa3dc4ed28f30c5ca3bc7c1103d51d626a8548a8e7006c016821ca8e3035c015815e8bdf17bc34953038db64c0c19d546f86ae022c00d808f005a45dca36d361056d51ae06c80cd05f951a600d802d0445519e9c1862ea8cb1cec35f54638db620f2a30ca3b0c7a250aa27c6db289d517e351945ea34b469444b540987825022a2fc3210d821cee39d887c92df18f44b7545d860a46ba92bc03b24ee495c437545b8e7213b2a2cc85f112d515e06c80cd05f14ea69d48866a8ab4f2c27551e9a4ea47a40ab545385a6511aa28c05b0169144633686770a210a1e3dc883d050e0c6aa27c63d04ba220c90e8334840f081c1048692a89b1ba4372830d28971a4c104834ca893021c15e9232a88f07e411c44518aee0344266440f892e0f0420792a508a1511608584cca887179c2065441822647daa1fc25320d150f616581bd0eb150ee35286f8a873041ca1bc1c301d150d623b86f0a8670ebc17b5431820e50be0e280e8a85b0b4417c542b83f609baa14c1c305aa0e941c251119e56010c7cb47e1872a1f7c3f087b910ea4442448c89110e144b689686bea84f167c2e3542588be11747625423a4764452a10cecd02d23ad2a0fc809002d507619286d0a837042407d8ecaa83300ec22f809ca48f09f4923541780ba0522923c09b248e4952a0ac6050471504e0d9811302ed4a0694084baa82320ec44452fb80964beaa07c08f05b603a23b1c4e70ec649daa06c10f02263ada3b1c7630279502e23f84cca8131c9c3a051f780ce47daa03c0610b9e088aa02c7170e15500e17983570c92029c15a5401893e177c20453ff823e057a9fec1c906860b6c1c253fb8c5e0d7c12c8346a7f30aa417fc0fd01690bde17f80d305ed4fde8ce87e0a7eb145c83c53f3902e4fc688f86f6a7df08c482d53ed8b3a170a9f5c4d10a2e13b29f4c84d108122662c1883b11314f9e38e86f0a7cb04640c74147829a00740a353e387da140a9f0c68d0ba54f7e26a87c8a7bb0b6c1c653db89aa13f29ecc53327914f5e25a8666a7ab03fc26653d3908a21629e8c0ff01694f3e36686870ba94f3618187c106294f2e40e8888a793135427f53c78c724dda9e2c8191086170433b84eaa787135428053c186c60ce29dfc0af277b061c0d753bb87e6140a9dcc71f0b314ede181836706414ed6436885b0c651eae42a87aaa7670fe42ec53b18f9e46743ee53ab8a324eac27653af830e15128c6c3f323194eb62d58036a757207443d86c0a753206c27653a78c7a18ca9d2c69d0d814e8e1f7848a87170b6c1c553a18fda20429cfc8730d814e7634b92dea73721d4276866f0d814e660a08500a72f16ac2d48036833315440cc539589aa150a9c9c6890a854e461a986f0a71f49041ca538d83b60754074538b8f621f429c4c13903354e1e3d9828ea70b14649ba538390b621b23c4d21d0f114e06371866b0d814dfe4418305243a0cea9bed23b0d794dee182833aa6f307ec13853778112021c9b85375a4761b020ccc085010606629b9c8750d814dc62cf8632a44f0b6c1a19226a6df022424d87fea6db022c07d80e8a6d7007410e536980b602ca9b3c05d04454d963a587f4a55f071408492aea6c7019c287888d22e2056a9b0c6970445) (q (ReplayFast.packedGroup 6 0x3a84853c6b320df188c3664ea19156147c4af8231142522ae45588b0919b15fc5018e3d00e601c4285816920de3a8438e88cd1162145c11888c3239e2352750c0731406142c87e857f1c7a01c4039906f01be091c99d90a69c7b01cc037806d1d5a38f42858ea0a0ff15fc83b907ea20327e41188958a0ff43a403990d500de3f9c2858a02a0ef038406e90770e2a15da83bc0e101ba41da749c0e101ba033c0378e93216205a483f8fe6a163038406e80cf21d241fe0f4871d20ef1b447fbc6b10aed3a4e07080dd019e01b40f4871d0da21ac42bb8e929f6308d43b8815a9d6303740678e8183d20d640f1483580da3ac41248e808b033a4c7f381651f2915fe46f80dd0b0203842bb883500de41fc2bf907712d2247c4fc457f8b020374070857711be20d429a8f7900da01bc2bf8e3d04963fda712c54d232d15fe364858101ba03842bb88df106a41fc29a851500da009400c8fb10afe05240aa8e25026e273a7d8cf7902ca009400c814904963ec27bcc07100de01b401280191cd63f340b281491ef141fe07080df00e601c42ee866720fb42c483e906f0bbe41fa858d0b12202178488150b18bc6179c88548358d9610dc871457f80e601c44af895312b225ec4b4854d0d4e18442bf864d27e220d283bc0e101be01cc03886b320ab1994308504380e64352809c36710c60e4c755c7e7113538e61208e8293af1ee418b48ab846223522c0d4bb0d96145429a8e3908561602452c0df019e0bf22c0ce390e2a1a5406e80cf004a00640a483250b02078c1a880e1019e061c7ff940b035d161e7f888a48b0338e419280250032052445589850b02274c4eb92310f7e20ec2c349d7841a084410a892b2966275a455c7150d2a038406e80cf00da006401383af0756078c37884cd232a192411188ab1ec63dbc1298e1a9157084410a89368b0326142c08137119916062a68581106e1ee409b9231041a084410a88ab296623424c2c985026e22da74fcf871c3e092c7b84e3980e601b471c84429ca7144c8d184ea9c73394c06f80cf00e201b480985d11c723aac83b8247229642c271cc6b1296201cc038806f00da410c74f8e391cce178c4fc88d502aa25a2821c69501be033c03882530496415417e917705f1404ea548e5380e201b482194bd2026092c72954bd80e201b412282511ccd410e038806d1d5641dc1219042a9771c54358869501be033c038806d231610dca5b90631d1e091c121909d20620be41d682a50de152e61238243203d52de06e94b5819e07a2a59c6470bb552c60398071295f169c30754ad80e601b474594ab848e4262a54c019004e088a8cbc4d1294e468c8cb51278e3a1a5407080df019e0be48939444a94f04dc9f5546d8dda51b2a52d1572947007c8f7407b8e8a1fe403d8406a9431a34348820aa93f0d4c1a4549d89fa0522a4dc48f08ba11341ec87ef1005526607280d503d14c0606a80d32601201e8e991ee800b113c32a8831100d000e199827d000a05dc0018011248d00163c287830f521d3c13180050135525e1aa86f0a48f0af4923549587a21a4aa49c01f0285524606780cd078e017c01b5461858a08d2a27c05f080213ec2235441834a4f929cdc05d0bb14c0e9c786c2a5cf12bc1e88458a2eb1a843518bf4a11321b442d862ca10f21543db4a55a10e295409b8b1aa10f04c409c8a9e914b229409c88c29fe304c409b89029ed33da47b5850b1e913fbe43988430b813b8629081551dc23fc422f8fee9fff0d443784fd38d6a1c2a785c71f22e9388e22292e7089128ee33c831893ff167c2e049ef8cde19c4a3d49df8386503a4cdc69d0d79202e2d38e2288df190c04c886d101611ba4bac35b0c9202bc15a494987ca0fdc01b493f86ce0e5249dc05b017124c62679134925f036401691ef02da036c048808f0cc625d45198a3b0462246682790610c5641aa486c6b311df1c7436748af82560c62454c867233a0c52110d08d1e5609f48514095933605b44ba82210e3e077404a88a9126222bc368890d127d22be4778091011a14cc49788af09a225bca3f490d81b6036406b86b30d6224ec334838f1292193c1b790c4915305b40ee947113be243448c825d011e22a40aa8fd293bf05b44f78f0b04ba024404689ff116a151c2a489df0ab2133ca3f88dc93df0dbc45a8091011a3d342a38549141e27bc2ac84cf28fe23a2785c0d901ae023c8438f4d071d025604a8a449c4718842e94a2b8d5a168489a4a1f86be1c324f2c54d06160dbca2749c385023c2a110c095044229124c9c6370de125be2ac85469287024404685468443264c110491f82aa3f9a45dc0d90a9700b48f7422182da22d42a589430e3a1b3c015801b005a18941108145117608447b2454b81b6035c048808d0d121ac42bb854a918f50442c1409592ea22d44a1809502da231c48f896f13ca097431e830b011600ac00d808f0aaa4c0c7858193028a3dfa4b7c9df012a231c48f86db0aaa1a8ca30883d10e61b0429388dc920f207427548f58aa64dd2463c1dd143d02564a18095116a23d4048808d120e1534463913f0a8e152443889d10ab2133c4109196920f15e436d896f0a46241a4b7ce230c7a277a483c6db0122022c4b7883b0b1212dc88a8873107a18dc3218487138523d62bc88f506b2241a04ad491273651c40b689432922) (ReplayFast.packedGroup 6 0x1ac446553d840608eaa78c48f29e1453616b914ca84f18e4a1354b386ce218a959c1d125654fae2a693ea856703fc159486f81da21ba8c2c3512309218638d8860a70f1c54a5951ab8e2a46aa898c2d9226126e62ab89b8922f11ec14f95269223020c043891711da4e1c4885527aa4e54e405a553b88b213541e3850084eb116401a83cf275e09d2a9cc01f004254de13880e708b154d6373870b0e221a241a18544aa67061c2a355318dde54be0c3952d8a8a1a441a6552b810a021c9bd55298dce5472a93c0d301aa09c401a8458a6ef4ddc51c5525896a0b740745377a6ee1b6431b894110da020c04387b104220a3a9c1d19f062d4dde36c86370c8e28a49c19376aa471a2c1a35521842e0a3aa8fc12b063554762988598aa37061ca7a551983f247ba9c3d377042e4e1c42e5517826e5202a8ac4fd0d121b32a89c37b0e19544630c82130c824fb2a87c2d30479543612b93ed10861e72a85c031003a088a8ccc349069e0d4c8cc52e581f64b92a84c1f90475541e347860e88170ee4205550581fe02daa81c4af05ba198aa30c1f328c1540638b870ea9ff01740a554fd87ae509aa7dd4fb1a7618fc65d54fb8c7618e465a54f995922a641eb8aa4a9ef0d341499186a6bb03e49ae54f589aa1512a79c1cb27c916be2d78036a3af1a748eb86f6a9e30eec22e844ca9ab0e3c1c683510699464e1009192a347468c12394d4a407070407d9202a9df01342de83da8cc3084410a8adc8cbf197c0738660a9db3e0471092b91ec94e86233804701e212441dc93a1262a1fd43fb87ed10260f6429284b8a743119c02380f10a36147c1ec93a10971336628d851f0a423362a75c3b90922119c023935115ee1d340a994e98fee101a7f7c1e31e1607822e0c63f0b8127c634f859d1fde1afa4e9c9f113a614744e749f18a4614644f854e781ba033c0cf81e2a9cb0c0c89a54e3899a1102a70c0e101be198aa6fc1a10165448637b91210d815046a088588a9bb15fc47154db863a2562a6cc1bb0a1e0562a6bc1ab0de153561219020a9a7010c0c9813ca9a3174ca67c68d0a0145069a691df053e4502a66c281013d532e2d385d2a99321e436154c78ac620cc3ba54c583460782a61c7c10635530635086c0a97f1afca5ed1c5062d52eea4185c8a9671ac4366548ba9161f72a58c243206152a643987b912c507d60fb81f50e654fc63fc87f722de1d6400581588f3f1ef43cf8256a317167c31c85c2a24f169c2ea4e399c7239b2881c8010f2918463dc831a8c1b1844343860ca1631a7437b50778c9202bc2455043874207a27edc3c108993e9e4398f798f720c52741c2152461394e40c8837142715342c1457f81ba15fca5a49db8d62462a4afc04124ee0f6c3f687408aff237c4af85350afe276c311912693b7257c2bf86cb13b601c4037802500323f0c0b281491ee5276e038806d1cbd227e9b2809c906b1534463457f8e3a257c2bf84b70d2a01cc038806f00da009400c853508860f544ed86c9029220d45098e5304a6227c7e74e5380e201bc72983af1f81394e0388165075e3dc2509c07100da009400c8149004e39b470e8ff106b20ebc3788e5d049e39242e88222906b257c29a871d00e601b42bf84b708860f544ed86c90d2a284c7298249048a038406e806d0032009c1d788351c9a15dc10e82230c8e45da729c06f00da227c71f4a1380de092c123889f075e3f6a44fc02500320524039806d1426227c7d381651d45284e038806d1ef60594736489f804a00640a4806d004e227ca5882231426395c12083af1d05284e0b282431edd227e2488025003205240368063220205540a9814f113e254c4b48137045e08b42028e2701ea01dc39449db92be1454367869b0d663fdc8218f7913b6178c87749db92d2276c50989f90a9a13440aa8e529d3b088c749c6470de1257e2bf84b700e601b4223895f0c4a188c74988ab14213a4e83b8e9d12be01c400c80271d26088c8818243048e0ebc811507f826e13ca83bc95f064a42c274ec95f01ba033c0368ead20ee3fdc83f87150d9a07a4038806d1cd201bc71d8019004e18941118e55048239fc1cf8e9d063a08544b24ea189a213aa4afd4b70afe12dc039806d1d421acc22386c712be3a4c4554ea18e3a1b34750895ea6bf142c7da52f387724d7a8d1d011049a414a8cbc21513e9452e9798314a24f25c41188a2ea21709041218e7ea213520c18a507f81c203742bb457f8afe0c9483f50fd848e05ac7b148cd9c5e059c70f457f919a3fdc83f857f00e201b400c80270e3a1b3487e895f1cd218941119103a02a0ebc1269056942301c400c80270446234410a901492bf01cc038806f0032009c31282232206257c46882151f6a142c808495f8032009c111807100de147c4af8a1102aa08547da51038032009c111807100de01b446489f5042a39240b48fb4a1fb1c742bf88cd1fee1b3487e8ea18c463a848804ff781c203747fb50fd8e3a23342bf80e101ba01b400c802722063aa42bb86b1224e1b3473f824121fa3952881d07f0afe440c12383af215d440e466857f0e3a038406e91031fee1b32881c019004e18941119127048e090c81148cd8afe01c400c8027140638f446690790496090c884904721fb189411148cd919a52da7e6c7ed07b12336038806f119a3f342bf8a030e3a)))) (q (q (ReplayFast.packedGroup 6 0x44be91a8f79a25e21cc33c8f78ad2f19c4884569580ae02c2acbd5970d855a4e5d086411a7d5a463c68793233a1b8c33a8316ad1f520c9f6568d8aa2065ab45cb330c822b7aad4c1312b515a2602b80fd01615986b42868b0c2659848c982df06955a1e0d28500ad0b0d341a482db04e15a0ea118c0ead030c0ca46567fa0c6091c7474d118d3e1a84688567da31e1b02b3cd19d108a0c64b3c85c6a7070c0c0989383033527fe1ea89feaadb4dd443386712ad959eeb1c942695bb18e431e8adcaa6b18e4a9a567987aa04ac2805677a90a0c6ab3ad6750a9e154458856759956155c597567389aa59c6030805d0a015876327961d23ca50eab37c68b0c1d1cde39b86bea25b08546d449ff8c7244b44ff566dac3a4794b2b566b908e5442b34c6411079599e4ff8907920e2122b32c8310ff5598e3459661a3de184ab2fc13709d959763e0910eacb70f5ca2a5659a3de183ab2bc64f0d4a1bda9cfc30310d24e7ab2ac3d72789594e09b95aeaca300848ab564f8a462feab26c0fb016154d631e8b5eaa6319fc3408608a94b040ca524275aa6209d42579534ac970deca915649a8f213cab23c4d10e65591633d8318ac17582c42456438ab61bdab20c18b07061514344870eac7f1534577563d86061ab439953ad8bb617541fe93acac7757146695639a9060c6ab1bc3552c06114c0c3952f0a8a1a3434891870692176416d83fd04e2253c01389deac6b1a3c8c356338fce494ab18d57727d556ae26895ab12c558be2a08692ac5b085c7d3cfa7222913a6360887310861ee4a1384e90635586e1aa81872c35253e052894eac5751e4a8b56298d621c2aafdc69f2bf5589e02c80b8ac4b085cb11c303062954be1aa952ea92b0f3ca4a54c3a9861b8ab10c35127cd587e28c852319ed2d9e31c8b66ac3b1684327862c99333264a9c952706aa061c4a7561b8a8a1a0c37853cda79a1b8ab0cc7c1063132ce25780e896d332cc320863f16d132ce5c9864319652d9e31e863b16cd54de3448544993300c401995369633148c587c1392b5d2c365878c99161a153c58c4c998aa2155c64c4b0f8aa615342aa8b0eac2f01640594c6198c2155c5835615a9060c62b09c84910961f0440e960f063158462518598ab5f27bcad755a986ce56a2b07c67b09e1583607f80b2ac1720742795609a10e18cab03c963238b471435e5605841a0c52b01c4dd031a1512b00c21527d957fe3459184abfb128c22c55fb8c2e1afaafcc7bf0f822074371867309e127c631f89f09ca7156c72993eaabef156c46355f5879212ac22c55f3887e01542235523aa461c3a7d3c3031f4d422636c859f0c724222af8c7892a5557be04180851dee3bbcad28085010628c411f85e71dcd57b623893daabd71acc30955e9ab2e1b02af3c091222613f427f83c7027e00da9ccc0e507190fee1fd9398a6e71a749b955e586ae4f9aaf1c11902854e3e1b0938eabc31c54aa855df86ce4e3aaedc3ed2bb557765238a1b0ab6280aaedc1430a0155063509540abb30b4413b55d7806600840a455d5835e574e0958316aba3134442f55cf86060c62ae6c4c701d1572e09b8316ab931a5438d86f0ab8f0b9c1cb525da4ba1b02ae2c51d198d4dc631c9370ab870cbc6d455c1896e41daadfc12b02ea06baadec7171fa556ee38c870aab4f1b642d0869f10d2569a8d8d1b1261d56e636d945cab6f207442455b58fba471491a5571aae2225aad9c5230a3233eaad8c3ef101556be360954990e61ee440c9548ab5b19ec276547b8a2a51eaad5d47709d956a63dd8962aaaf0decaab55658dae5592ad3c8730d7d569630f85a72b45532e30f94caa7974f2c27855a38d661822ad0c8592b3f467418d559d8f6e0c52acdc64f1a4d56663278ce694bb04e409b8a5cab2f1844439559580c2088aac9d1570885564607b8724ab1f167c961c61d25854eae26893aa98fb18e463e558d8042088aac5c67f0de1562601380df04ed555e38c9556a7cf1a549f3558781c607a2ac2d37b236248c2ac1c8910d8156062d0864f0c6955fe1b18c3eaafb037c01b557b898a14dc2cc53ab82724eaaabcc3ef0bb14eae35093aaa95352a488a5577903e1f044b1538fa71e4452abac21b0bb155ce7c48f990dea3e52ab8c875246955be59f813919e155b68ce8316aad706fc0745569a33a258aab3c3fd0915559641e88732469294e09b813914a5558e2f191d6aac30b4417e555f90e61af2aaec4f32ab751dc18d5555886e5552aacc20105b209daaabc7110e1e1ad4a815555883e1832aa9c0d301a209dc018818eaaa31ac4387554f8232052aaa6c51d1539552e0df81e6a76b1b6431c93b4aa9313b433d8316a6ff1b6c9bf53b58b3e4ed2aa3c6d70d3a4dd291dd23b0d8555161938deeaa871b649ba55418a3a4dd2002c49b0009000e160800288df155c23753038a524c0a397c1b50e5d27c630b89f0a8db1baca36407b81ea01eaa4dc3bb2935491e0779246a87b01a4a1e4451894e11429b1c1bb26c54d162599344a9fb12548bd516581ea45928ccc68f2331534e31c94fca697041c9a554cd8222534a022c0452999529e2a694a6a94b0b4ca52553f836e05eaa05c0ff2815510e24f9442a61703c4985543985aa50e2a3fc4d128fd4efe1aa93bea66b03c499a4263858e098a449c4971125223e164888e911b) (q (ReplayFast.packedGroup 6 0x46a43488549275e11ec2ac857503d206bc2c180d3025620dc8d0881906be13b45434c678a2a20d61aa96c70c6e1bdc0c3970d235215249d7830108f615642ba81af03d204ac06991a106be20d4543d6d1150d2d769fb8316950f31ac5ae8c67042e2a1c18d97318f721ddab97c2310bd55cb638a91ab096a5542b95d63706aa5ba4b42834d0692007c013803105b6081c1c180e909aa253ab1bc57308a6151a8d4c3552c6e5a12543cbbf23522a1aae6c4bf2b9922a610b88a8a8eb061ca3a5729826e5c0ab66c6b12d995c9e37b83550e2a1a5432586f096d32d9c5b45725879a1052b91d5b70b91599e1eb9666ae4346ac16e8270a8f304dca3c571f826e5572b77c2e1100d5b763129386ad47048c932539b821207a407284cc9783479c3fa46f797820d5437b939b0e3a5aac0c396a32e3e5a14b6e801f2ddd5c7e0c383550d220c3c2a484ad08b200840a496f8ae1b061c1aa970ca7371bdc9cd86252e295c762ac835f2bc15c5619289daadaf5be4b2bc05b035d4e6e5e083552e2a061cb5196d72d5a4e6c9ee8691061e1524256845900420f1cb2b96f8ae3725242e957198a2a231ab8bd6e30a914f761a693dd069158de00f80312c6d5c5631286f6ae23061c88c562b826e58aab86c69109ba5a1400f9636acaf505c2eb436d8dae1684b36885f08960db2b1ac6890a914e6e322835507de58d25ebc0d50aed1bde9cd8bc1030e0d54b8691192d4615645eb8d311a9e50ec1aa81872dae33c42a6883d112a352c6a88c1d10c6595c354835f1a8e1bdc1a583490c9a464c348868b0c2657d42a456d3907a225437b4bd797825c34b51855927362f5ca1d8bc12da6153429197110db2231ab88c5230a9a0d540c391192876551c6a656d3993e153c88b970aa2330decb694bd7a73650ec5eb97111a56300436c911928455c465eb939b2e115c365e0939b06aa061cb6b970d2d6e5c44678854d1a96307468b86d90606145c2688867145651548ce8d4707aa588c10686210bad5c4e1c691a09a9f1b5c36c8d4eae235c34698570f895a1162b86d39b178250ecb868c6d0a9a148ca9c85230a9a50ecab64c6da22e50ecb828c6cae1b4e6ca1d8bc12afa2f5c6578553222e4dd4a9c86d9190155b66478b4b179131b6a9c8c6d16962efaa9cc18706aa55b49c0812b0fce5be400f9685072a1a441af85492a720d2ab85cceb16962f9ab84c553195d5a8e0c396a30a8d5c1e2ac9532ae0b153c64f5703860646bab80c6e70bb5594e2939652adff1c8c3f583daadfb169c2eb53858d424e12b7dc5590e1d2f5e5e08cd696971b64a114b45968a190c31d8b4a968b2f5c31e8b448e5b1e0c39656f9835e03ec05a56f7a7021f0418a86750ce24dd2b7acceb0c7a2dd2ab3c6450156559ab79c3030d460c7a923d01f20323be4727803b248d5b5e34785ab2d095b061aa834906965bc418696c0ac6f0524b6b544d85da0e4a9cdd6ab0c8a2f041aa81872c6e5bcc381834906961a44347830f011e1524a2680ab07fa4e6c0d756f386aa061c5e096372d5a19142bb83ef2de55ab606b96acade7129c2298482ac6f1914b1b9532ade3023401196d4addf00c40a456eda97a0d1ab75c027041609b407456df8ab63892b60d6df2d815ba6046802d2d09472608491c8adcf1a7468856e5895a12bcb1456e3895a15dab70c4fd0dce4f82b6dc06d00e6033c07096daadbf037c13856dd86aa5a140d7801f03b202d2b6dc4cd08855b5e1aa96cb03860d22b6ac3490696023ca5e56c9811a023c1a54bc187e62f02b63c0cd01ae07a2b60c355297a00dca8ac1832d0952f6186830f006d3196046808b035d2f061aa96c12d8e135445a951b030e15cc2ba84fd0a021524095813f0282513422c80352d0a0c0434596c92dae1c0ca8a85152daa50eca5e8bc11922319436c96d98a9e46ba5e0c6c10d461a845e056d786aa468406981e8adab0d7cb6856d386960d24047868b2d915b463dd8316abff57fcb6156cf8a3a14a455956cb835e03ec0f4538190fa4e02b63c3552d825b2c26a88b52a36061c2b985010a9204ac09f8141289a116401a968506021a2c18b87b70f8634c438a8c012d8e0d7c67e8f83157d5b3638a941cad975b041aa84d5116a546c0c384fd0a0215cc2a48515025604fc0a0944d08b200d4b4283012afa5232b64c71906f65b1e8d0834b2d8b0b74386557d8d421a8c5f6544d830e0d54b5584550dfe1c0ca26957d23415b0e38c837b0e1d5b061aa84d5116a546c0c38549095a5ab42bb56bf87f25af61e38458aa2b14d43129514ad77353431e8ba4ac9718942eb543bac9618ec31e8b6aa7f7168432793fb28755ae66a5863d17455adeb5b863b0c7a2db2b5bcb9f0c8632f2b5ac61f0da55ace31e8b4caba7133c33d95d289eb1a2427a86ccad63084418a56358ba658d42ed56af8c7a2e32b56c0e303a24682ad8c6452b615aae34b8645292d475e2ad851d23ad574eae98500ab3f459c10e47afab3e1ebaa93c1af2a4e114c9b656a9812212acafa894f01d123ee433886d233a1ec418c828f012623eab53c2112c455a963ef8396ad235a440ce4e538a2e394ab51d52f19321914b1b56a18ab6472ab4fc2810635592e65d8643173958a638a9628aaaf0d44aab87192c955a7669d864117395a6e28e852915615a663509374aadb55b433586752919) (ReplayFast.packedGroup 6 0x55f42cf8c678c724b0a411c6a702aa52cc411851296df1904a484b618d3a560a454cb610b852116a2594c9235222a434e86d7106a2f941aa81872e720d24b42834d099e007c01388450a3a148c5b78bdd1996085c2cf8c66908b0d7c422952717021bec9b98896aa4f1bdcb4e869d2b1d21168c9825906f20ddc1af88352e721a34344869d108a153467586f72d3a563a4b7c87310e2215c88f9371238e112c4b74b6f8a3a148c5b74845842e19040c3869d0dae0d54ba18867107a46f433c8845112a15642ad85c30df2151c30b864d2d52184c68654c9a9921bcca8ac355030e0d24a69c1c327b927fe4ff8500a2134424a1354c9a89622a2a48c21710ce21148ce831b062a04ac33c97470a0146a60c391a90ce1512e0c391a986aa0d2434c84d52a365ce4383944a91f70e3417182df0c1922a633888350dee33cc2a6852311522e84b498b7a915319c441a8cf30a4615341aa8187069a096436c8639276a112ca998559118d19c61b686f71a820db4698836d174646a441a8671060215341b691b31a9e22a2338d1a906da20d42a691b31a9e0d540c38349069a0d7c12c94910ce2306410b88fa8ce30d540c3834d04b20d241af854d236620f4ba193b5112a19c4225970723695246ba58c20a73f20d48f2c6912e7146ce3208639173d46a61b68cf091f7061c354830306aa23ec8de82590ab254b267dc2172c4a0c0c35491b30f6e1ccc2ac84cf275d20d641a8cfb230f1bdc68f4cfb99f620d437b8cdf0a9a461c5c986d923522df28c3ccfb0dee20d466f85230a9a461a8d4d69d2709461e69d86d90c7a452ea11969917dd33ee41a86f718f70db46a04c6da49212e25bdc2172ded2d8642394c8906b0d54b888834929f1a8c9cf4835906a335c4a78c6d0db218e45bd8b6098db2e2c67d8bff042e14647d34b7b8dbe55f42cf84e9042e2dec5a3851909a24e7a274c4e909c61394b3d4b6190ce4e148ce8b7b2c4a2fb24a7c36d1a6120d637b969d16c231b441a85230a9a0d540c395392b5e4e044a7812b0fce1a440d7854901561154b608394906b0db46a5836d18da153436c883510ce145c8ce8bf72c4a2e1241ac36d18da153436c859f10ce46744228835042e2e14ae88b4e906b1b641b68c6d29a6588c41a8bda96c31bdc63d86412a6a2d8263dcc6d18f6148c2a6956c98f731b42a6836d18f6324426886d90c72167c4339719179531b61b68cf1230e1b7c636914b106b061c4a786910a9202449d78575061e0c340f49741014a0424a4888350915461e37b969d06da33c48a5970a929f061cb1b83552dd22f948c3834d06925a148c98383003e08244a796eaa29714a4aa64d3983b203a2672d5b729a5336e0c384d52e5615241fd973291334464b9c436d86da1bdc44c8d1e82e3090c0b8489986da22646954c75819620bc2b14c678606452a5f2c35500625452543c6152e2922660c3859f0c721b641b686950dee0d5444c871d22323ffcb9c864b099e1a3434881d92dd20d241a6968506be0de41bb82592326009c07484532a66156425a84b12bd628ac37e973f180a3404b8c88589133061c31c869506aa226426a88b52e725d04358812b28960c0418b87bd108e5c5430a82151ea5226644c970c9457566c69948998b3e1b641b6818706aa46a4b63830118ce5d041a5812b06be0c5c3db87b90fbe0e546348bc318ea1abcb23485f8606572a1b6c85f2e761c7454386950dee0d540c397391ffe133c346869109aa5a7432596e90692461c1a6968503b20d7c1bc91932dd6114ca998559096a12c4af58a2b11325d142a691b519ba2f8466d889706060db2515cd3f181e338c69c86d906061534515485faa4e1b5cb9d871d150e1a5437b8355030e5ce47ff84cf0d1a1a4426a96e90692461c1a6968506be0de48c991e50a9a192cba781d919962f94b7586a70df60c0c229889710be54cc2ce84b5096257ac672574f830e0d541a6919304b20d241bc835f2d0a461cb7486950e3a3ffc31b864b03b25bac22995330ab212d425886fd2bd656628f2c18706aa2a1cb9c8691069a09641a4835f2e761a5438e8fff0c6e549c36b883d112a1bec8f28b8117e65d2e10b830311f547961aa818706920d7c36b86950e3a3ffc31b883d112a0d3412c93b5089654cc2ac91e4ae330c0c357885eaba30c0c35795d0aa4f5cec54386f72e721a2434884d506aa061cb428027069a0d241bc86950e3a3ffc32581d9281e114ca9985591a9a549c2a68cf2aa4f1b6434a871d1ffe18dcba597190da1226637b973b2e8a2a1cb9c86890d22135426e8355030e5a14013801f06920ddc1bc835f069a1c74ba581490da2549c28a95330ab222648da574d861e5a12ba5c35507420d228f2c6fb10c62fd237ed73f23ca1bf2ba4c1651fb15a76b4e863d0c722e52ba3c3d50b8d5d1635386a917dd5d0e10b88faa36752cc8d99622ae830d54b6580e303864682b9fc59f0c5d1ebe10b87af051d5cf610a9720a897512cb42573b950e5c36b8697389933061c64c8546ae73061c1aa93af0a925ab4b7157378a9a337ab9ac54d16e95b061af96c0ae671154a5e570d89aa5c32543c3552e222a1ab93d5d310d15c86b1194831ea55b3610b8c6ba2123d4a633c30d067e5c825c8c5a117212a1eb9387150d2a525cb668535030e319c36f86750ce614541aa96c70dee))) (q (ReplayFast.packedGroup 6 0xd9c1b18bb8912f1f1c44b4cdb8236047434949338d3a24ca665c1371ca52ffe5ff9051049639e265ec30506062eba4c8c9910ab6262a654c6cb219132661188d2898f713742a24c658d7e48d46884bff8492094c72f48f58a3223d25f9c1d107192e7eab890b096f70ddc98c4b67a75e54cc558c4db08b105fe13a817e947b085cb3b4a178962111a49bc9370a32149c558420999e22b5c28d8d1682ff08240bf88358a2a4f7c37ec6fd106924de6658521154520d62718ccc8dfb14642938ab289c71484552417fad3a082449b86fd174614540bf8a1716f505fe271835502fe20d434886851726251623986f089c704541aa818709c628f49ee44e383aa04520bfc515022a16640bf8d4b1a9e0d540c393dd0d220c043428b930de211ec4a28217035e442409584e3235d1bf649b81150dfa1a2c41a49378412045426281150e2e14542b585988fc352ec18a420984122e7c34887e109fa0fb434c835516cd0fee34883fb030e24da5f2c4472be6455a5edc69d0d46307a5cfcb7b04112e4e0c3854897171a2427e4b7b822a0d540c3951b06925a141a681db02fe15a4013940e942f1a443e4496f81a603441c649378d2222d4b998548911716642b7938c8fc30824298811489d3167c316427583ba0452104c11503ba09d4342820906aa2d9c3488115099213a23d6c1551fc913a635c8a1689830b541c64275ad3a08241aa818704ea0d241a684c106be096404987e1111613a49d2887312de1eb4a908b9c89d32e946a68d19042e1a84274488baa8e2dec5d247e198de2dd410b87e084130824445868506aa24dc5b3c64b0de2045451ec6910b224eba49bc11503ba1a4449b8a17861e1a14348811506aa06441988187275e15242b6809108aa057cb8980df297a0ca401c80ab0b2216342c78f29286a43847f2900921964c2c50ad2c7282525166a78b7719da2fa46388cf50b3e33ea49bc4c9022924d600d814918c9222e08a81dd022a1a2c37ec71b0a6e5072264c56b275d13065f283552d0a06bc00f8148841309d44458b69098233c46a782091a2a32f42688553099108261aa8187069a464c12c9685041200d41a4835f19e2045464c85590ad211642a484cf0d12354437e864d0c9e351c65f860b0aa61854b33417f86aa05fcb56488b822a0d540c38349069a0b6c0ea888a92671a9c3548bf691b31acc38d853720dd222e1aa96e9022a061cb4281db004e03a422985692a6520d608a8355030e07549ee46f786aa0e0c0bf8348899333b4b2d8cbc89830d5408a864b2b910ef61c096c5068d0db626484c101d109d608a871706aa5ba40c3856b06925a14b2095332c360e04013827503b658dc0744115822a461c08a836d0dee0ef469e88350a3a341241ac6f706da04541de8d3d17263024338c2111f4d0ef61de88350d2219c241ad44b1069211628e8934906b045437b97370dee045442288d9106a1b641aa818706920d7cb4e96831116508c2ad8bee877b0ef48f28932926b14a45564933877a545246cd61f2b8922661818bdb28450ef641a8699108a1b6408a86f706aa13540c3944b275e22d42a483010d1615cc1de812b062e1f0443e8899235e153c46c8cdb152644fc5e948d991a244fc4b24899906a22d434c81150dee18f45b3893719b5211637b8c7b022b0db44228691061a0c3c08a88991a5a2e2c5ff82171ea6285c50a8fa70a2a13fc4a284fc91330454422830f061a0c043488f5311b2145427f84fd025605041ea8ca9126624d444c48d99b5623647a98115108a0c043488355030e4ebc2a485732afa0ef4095948c91b30db46988115908a0c3c186869106da04547a98b9f0a2a13fc27e8141147a14a41f188d911ba52f251eca3f147a22625cfcf53022a21145cf83010d220d540c393af0a9212b41de812b291a1a843518bf2973f2e7c6d5d1e510892e7e08a836d173e085c51e91b3147e3d4c422830d0d161a1434886f706aa061c9d7854919b644642b983bd197a05042a78329044a36aca484f53a73e2112654c2172c2a509a5edc515235213fa4a2c14111330f8c01b4115908a1a4433881150b3e18e4422830d0d1e0c043488355030e4e7cb9c93af0a9215cc22583bd0256050444c854f062e1ef43e0885b10fa18b4afd864d128a1164afa80292cc2579c5ea8515222925169cf8691275e15d445a868b0d0a52d466d4899908a4e7c1aa8691030e5ce49d785730a920ef409586390db20c048d74115908a1a4408a867186aa061c44c41158c721b64422811506da251c4a286710d161a14180869106aa546c0c397390a9215cc66d83bd16da04acb6c41158ce2167c31c86d9108a0c0434882172cf2219c2a788450d2219c431c836d0602167c10b967910b20c3c18686f706aa0cc4a8d81872e7215242b996ad0896057c9b8862d04b2096c1de81410652089408a8f5319521abc5ed4f538d0a0d54a8d818706961c0c37883810d22152445a868b03220cc466d847b229e01b492343bd8a0206bc23c953a822b18e42cf967910b24f1c36c8191062a1ef43db88470e663d4ca1383bd07aa140427e8141065208947fc8fbb022a019ca0987810fee1caca008041205a109c72751a9825646ba897d6970b8534be2908abe908b512c42245af8b5a16ba422c84523522e2c10b86410ce220d4697869d0c3a44ba8d4c671108a) (q (ReplayFast.packedGroup 6 0x278434d86c10a9a463a46ac0e101ba22c42bb9536916315ec362867f14361c6446a88b1124e240cb8c868b230a1a6c35a86c110f620ec43988570cfe1a242a4844b22ee472c47b8913122a4e9c475490391621c1c50d869b0d8a1ad446a86c110f620ec2bd892710e6240c3778a1b0d361a2c34480e101be03740148025004e11642a4818f068e09c4a73967d0b06153c4dd49038dde18dc34d868b0d12037c06e8025004e19241388347031e152423b89710606265ca4686db025620f4280854d0aa2240a493c9710cfe0d6438c86f10d361ad436088730f721a2c34489f10a922e4c0ba89970c6e1f343dc86890db61f749bd883d025615342a789bb125626fc12e892692571914495962d04ba289a495c92b07da14024ddc6b90d361a243248647136626fc4dd917d13fd27c61ac80e1005214fc8c289970fba04ac0d789d388f61162458c69b0d8a1ad446a86c110e61f3438c8689116215140ba94e10e220d7c8cb899691ab1ad450d851d11aa27e2458c7190d6a51922bdca1b0d8a15ec45895dc932704e44b148f18d12555c2a148d58d120384067807300da14544e987c9136e538c1ea83f313e227d2458c8b1117f147429488c891631ad42ac869b0d121b0443987b928be550445f88b111e2264c51648bf803200940a1815511aa258c2c395db0a0222fc1ea83f313e22342aa0c959119224241818a2ca8bf1a6c36088730f9a1c642ac945ea8cb0decb6d545f8d6a1a249d7854502ea5384388835f1406465c45b81551295465e1828336945b14a4b3b49c98a020fb41f989c9145a153c31f95408af7156450d86c50d12517c2bd855b20da264628e94c110f61de44398819294e27ac0b7812b0262140449083ed07e64ebc4e48a2d1342153c31f86db2a8115ee362945f1416156450d869b0d1215ec36088730f7241b4b9593af13221f7409b89cf141615642a2972b030e26443ee9231025614041f991968af7286c505851513a615ec3e493db136e0fcc4fa861d0c7e5592a2fc6c50d361ad4a2f895913f20c0c880861b28ca0c8aa2fc7190d6a156450d86c50a3a558c4b4830328be0d7cb6dd4e10e21558e50d86c50a3a1a6c36088710f8625c418182310645264e38c867f0d1219d4182894b06a24ebc4788551132655028e8c30b063d3fde2f395629ca701bc18e8fe68d8b5c1c52086891436037406780290032009c2bf8ff71ca61b1475881e30a864f9c8e8847722d94746039806d088611ccb6d506d91ca156c4644e538d625c4c3598071004a006472989cf220205244648525026e3dda729c07100de156c8368e5323a228dab83ca1b00e601c40378a410afe1ac435997130a6a280c2ad906d146e08c4b838fcaa0db01cc038855b0a1e142451b823120d95cae06e80cf03c5292e525855b140d5c6606e80251ffe1bc41ac818eae2725642ad897aacfb1534291967cae231b6c1828732ae1b1ee436d83052ba61ccab85ce5f0bce3a2ab83c5071f8d516ea2d86bcade321cc40c8ea0add7191ca6785d8add30fcc9ed56d987e6202a03dc49100f545063759140ad8b02bc9ab44e98c7213a2b60c6392e7d4ece32293b2808b03bc02255518e2a5542ab6c6472ad9316636b8c58a9d7019ca7551f580ce47d299fc0ff267d4fc603393f0a1fb090c87e56a580920ee42de84e707b95a7e02991c0850f5a7c142c6dd050a0a1cb52569f907a219c3ef919d2d3e0e5ab56c2f305e203a2a3cd517060a51e2aa8c6b10e160b8caa856a98d6a1974386569982721f72b4bc10924515a4e134834aad07467c3ee567983be591ab3bc131291959862298542acb70b5ca18564786fe0df40744b5d96ba4c62b0dcd4b0c7632fa4cdcf931d2205947f248919122266ab0ac2b9056e0bc413b522581a64892afdc08b01221222af5c08d01221522af3c4991fb557461b08392ab971a243458128ab8b0d5406b80d9071a5bc2acdc0f90169561e2d483eb0ba5000e07780028c07180c3494a6f86c629baac1c63b2ae3153caa0438b83860e2aab6c5ab04321752aa6c0d32b0d4dce9b98c96aa73416c1218e86aa6b00dc0c196d4a423156c908552d84ba0a2a843c25d230e421c317552787f2122aa8ac27b0725316636d86d918b153261f584d70a0152ee37a9028a0330234047834c938742044e19018a96b422c84f827d1e51420e04894b49e3707441a44f119e22420c78d827f20453c46a5d827b05023c42a5dcefd04fa406a9d3c5a104ba4e9a63dc18518f552e62bb8546a6d7097419a530b808e4c2a856c25d2b0941ce018936a9d4f41cc7538247215952d61e38036a923043c0ac544b85b609daa13c62b04c91eee3dd8314a83b3a4484f824720c94ede16f823882fb05f40e08128a73f1aa49db537398be0d84610531986c60e52963c45509054b0e85f90e90dea43b2927c4dd030a45b4923d70f0a9145b62a1854508b206148b651e5ac4648849db50b18302151267dccfb216146a601e92769a0b341472794b9201d461e1089230a29f048c3494f5381a603543344d059ea6341289fc2e10471448634e9120a16330a41b78bcaa0df419481982431d213fe60c2854886730d8c8da924f06713d4e12682411cbd394e4f58517141536ae74a8d29a146091c8344d11815e121a542c3611509341682894b91cf1308e02f8148977f308c1b78bbe99f7) (ReplayFast.packedGroup 6 0x4bfe97f824f048a414297fd01f0492403a755c7192c8e1c3a49fceab127d4af60848598a3f3155441e51e58e3614cc36651b598f255fc68c51a1a34a46825a4c21504222d228d2c61b0c3a34da8d0cd410c32351a2a5c54b01d13c261238f08a2fb0a9410f516d8076026a8b3c11302b1451666d8142a25f459c9b35121822605e2880c2cb0ffd43fe285852aa0db0f0424b8408a08714c427f4ff789465af219bc30b066d3fce3ee8b569fe3072c0c74fd5839e058a7cdc087010a3ba27bcd05f063a42e27adc7f10ea53b8e0298223043a191c2e94eb1820207040f44e538b4e187c2ea4e3d84020b648f74d87847a038c0b14d298206490a633c1c12d95292e0288148946f04040f44a2d89560f2420a4a2784a2387250dc2d725264512501c3c72e1d27fe0338069064527e62b5854493eb0b8411e49d7826e275a4f8c5692c22150a4f0c9e10cda44ba4f0cf790d7d274e09c85552b5d1ce639c94c09393018495e8224937f123c25d49bb825613fa4d4c68d0a8a15241e8970e934351648da482b8ac605e43bf882a932f3f5413f8ee293230184841498588ea4f524b6c5192de24e924b4c07517fe34a24b2c6a923c924862f385e121ad24561aa83490d0a0d2c04794970c924682489c1bf011a04248fc48f7837e063a471c3c1092e01ac04481b30ebe202422648c3a3a608ea45bc415006a08ea44ec1bb0a1252423b1c49d26291cb604782d901d116fe24b83c1080d16e623093328b3702cc01084588aff00f43b1457b87520e7437843bf83764bfa0fbc3b909ce0f62070c8f70fbd018e50181f50af6018c070857f0e2a45442ac870f01ba033c82140e1a96e286c4b881f701c2055403181f500e216fc1bd832b0643419418e90be83ef147448a40e180c601bc1958fe480c725c40fa88e300c6055438a857b0afe1564387835f0d5e0c0c19087c50f721f34489853512c615ec38a857f0ab21c3c06e80cf1fe203844c296c303d103861af80e101be03740148331232e0e140ba8359035e151c4e993e680c71c542bd857f0ab21c3c1af8a1b0aba14543578063113a0c0c29a88c30a9a1344a5b96c3116e1b6c490819106b24f9c31b892b025e04ec0fb831528aa18dc89a83d5041a166c2dc964b11a107de36d84d106061abc3db87bf0f864874399881d063e465c75081f702f20efc396492b923e1f72490c8c30b0e58c248fd47727d5238e47188de91d70d7cb7d48e383ea25c429c94b70e320554471807100de01b419588e59c62090c7e148e382aa5cac34c83590de2238c0378019004e0cac7dd85cd0445238e038806f00da0cac7188fc304963fa22dfc8e30b7e22da434d5e1065116fe18286db0a3a1a84a60948b10e604ac3dc8819279248c4461820d0a9a13449c28ea110d218dc2df83d50b361764468480b82564f0a362c3f30c8e202a0fac57b03ea1b1450188e524b61b12472c51514365304438911f0d72038406e8577123e23ac29c88e502aa13544c8491f8a2a286c07080dd0aee25ec350807300e2156c89090d520ce19347fb89690c26169c2cd896d18ce2592475c0710ab6248437d46c583ea1b1450388eb1227009400c8535029123ae36288c90d8a281c0fa88eb026e14d44e748eb8d8a281c505857b00e223ac4898f7311de188c880491394361b1450581f5140e14d44e7854d0dae244a475c959060626a447596d09227256418183251d624f9c31b91ae8d8b244c36281f50af6286c039807100de247c357830302aa24ac2bf855b0a6a27ac2688137294e3d446c38f551e96205c36587330b3617943078a3692571b1448f815501c203742bb8a1b00de292c1958fe6923f25dc50d97130afd244e0fa8a1b004a00640a489130a6a292a489c57f1481240e35391a50df51b164958a1a83eb038406e85770af6286c037806d123e07d43628903122624ae471906d0afd244e28f899a9207281c368871d296d1b16037806d0d8a2324294899a8d8b01bc036851d133641b487441f5923e038406e8577143601cc038806f148e1b5c495869d0d8a4e94438911f1226156c37d8e3d21fe41e47f98f5b12060b2c2868ff7021e06e40b2815703ea4c1a4c5c79b0469244e4958a470d8a4e9443988190d3a286c48f80e101ba15dc06793c9139e1534464813703c6522c2768191099e244a362c6c51257286c523892b1406156c28f94dc9257291c48f80e101ba15dc037892b2792273c46481371eb203740678071119207a409b83a11f36536c7bb492b943601cc037855b0afe38f47f98f5b02ca238a493c1870d220d2248fc0250032247c0a449219ca6419a48fc0e101ba15dc26a8545004a00640cf8142922b147c471491392124ebc4c54233846617aa475c9a906ce256246ad0c50bce42e245fc18711630d541a4457b8af652da362c8bf143515ee50d86c5117e038406e88b10aee15ec50d86c50d1223ac46a8a0b11ca4474439887b0f7220ec8e58921275e268436d87dd02562722481c07100de41e418e8ff291ab1b14475857b0d361b045b088730f72244c36286b91162038406e85770af601bc46a836f131622dc195891e91ab037446a8025031e240c4a5491381c2037445885770d12150c014802500324ebcaed84589207038406e88b10aee1a240148019004e1f74095850107da45b247bc7cd232d23ae2bd8a1b0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x28d212fd46b012f235c45d809704c225ac4bc88e306f6097a4bcc08b011e191c720425f803600b430a821d04be5c544a3496b81b2035c497838491c7098404b80d901ae023c0468615071a5354334868b146a22861d088ee84c3025c45d80d9005a18548f780d901ae023c04694af13f61ad4a6a425f8116023c065ce0f0196382c13d8e10819709f413f8e4c812f22ec048808b0102023c04686151cb6235c51988a112f228fc4d88e6112d651c44cf8e4706c2391473a8e151d3639ec719825f04c203bc24b83c10366044c47180cb0e521e0c04b817892d70364047808d069625ac3778e649cc326c44bc80d9011e00b40468a35047239844cf834f0d2257aa730ce4706c2178c7304a3391760364016861514661ac473385a72cb1399e8d580db01b2198a716c551282128ce45d88d71cce28cc334c0d901b619a401682391c5a3a92733c0db01b21994ad24e47811e023473b8e991c8d38b62f18e2c9ccb54648934e5b8116023c72580950c8e0d5c15a4e43819a008c06b80db01b2152c2d3860d0c1e1ad43324e4186a60ad2543c0d901ae02541c249fb8d16541a4b5c60d011e02341a791992cdd22ee45d88d7819a006c8ab48bb91765cec06b802b003600b45438e2d0bc625ac46b815f044627ec0aa82451c5138de1b791bc9c5b036406d866701b200b411c8e36950f03640168239150e38b471bce6f0bbe28ca716c6f301ae0244015808f0bc625ac4fd815f11ae05547168e371c820b1424b83c10c561964b32940093f7178c4fd4a87950e178c5194a878056035c06c802d04722a1c0af8e2a950f036401682390122399424b808b1c1a0234721808f1cb61bcc0358081022606cc5438e6b0e123984163833302f61e0c06580ef01e239749ad8e66950f023472181b3012239941e084970a1e159ca74882c91772a1c52286150d66036c06c88bb20a95cfe1b38e869c97023c0468e70950f392c5438a44a553023c046835306952a1e047808d0c2a276c543816d1ce30d441a54e4b9c9618544ed8a449c970c941bd816c911b2234954953e9c1f383c72582811ce13a661998e98ae7b0bf4157573b81b200b48f78e6300365cea752cea50bc2398ab9dc245044639429d6c64527591e7e3cf8318862300d40198310ae7319142e955898b4e558aa67c3f9299e4eca7f8c6d90c76155c41e4c2f8c725cf257dc2b7057256249514af9985e2bec2a68af8985f15442aa8c2e98d315247f88542960f31a42a88b06ae6f1b84a70c61d29c15cce2a8854d16355cbe1a9972b04d65bb2b95c037031a5b52b8cc699030e0fec2bd8348ad2f114c2b48542aaeb191c1ff9574abdb0adc07e80b286130fe483b96c52bda0fe483b96c50946191c34b951b038a486c8bb92cc825b0c240968316ac23154441e559586c6038498c4b178d2e2c5a539c1a10a91293e5398139149d4cbe0fc959508854c1e257854293c318fc4f0521581ea03cc6ef512da536182a758c21519c136c613483469af31a8c90a96229ac349dc6add32f0e8d2e2610a821117112c5e151821e8f6b19e418a47518fe6209209acab32d2e04d4293852902d61d443da8b23162e4adc34a81dd2e320cbc6f98d81087610a4662cded274237aa591c6970d32085466947b5820235e43da475195665a5c09a85270a5205ac34a86991aca0cbc58b81dd198904d60b581670d2e1a5434c8b23225a04dc6708215026a3ac40ec87512c220ebc3da8d691aba087c0308223006a07ec4ba84008f6b455c95a80551b591d461c886990d2a1a5c67082150dda35e46b28d5d07420ebc6b38751034249846ad93071ac11d466b182c10d2e1a6434a8ce1042a357410f827903223564077809b0f6a1d426bcd2b7256a35e46da843b085236c49d08dae9d631a541978d9b1d623592896c6970d2a1a640ee9719065e139c6b28ce1256a44b2591c13716455c6634a81dd065e58466f98de9086a359287bd2ad0b7d2cb632090f6962f1a64b088b2d0a4e04c458b57138af21332b83c7f30fd5451e8a385beadf711e4200562f888a111cb1796f188fa4da244fc0f10b7e117c44f56db83725242667c0f524e92cb634a8699199e04e459656d18d2a0ca46f44b238d2a1a64553813116455b2e2938acead2f1a5468b86972cfb1874683565b8a4e2ab2b25c13715ad58be07f80f9088d584634c8a5102722a720fbc04b03ed57fe182833b84ba0ceaaeec6ad2e5d576e8348fe9063a430aacdc1c5037e57faabfc555235d539636c859f29c9559634c913aaac738f4309554186f60ed2a79c54929e6150a50fc64d143d43de10b89e0995332a487b53c5a78a557aa73c26b22f1538e02b80b8a9c308544f054dd8c8e17528e8c10103c541661fc84fca02f12d4b2d473b86de1a8c30d8e570e7648d278dc1cb1e35395e11891d09c73405c71c8e56a02f405c12382432049405e80b824d20b138d6032806700d638d2855c491092a42aaa6dc035005a009c00f83552dd95196027959aa7a301649e84b53842a2d4aa2fc05f09f90cd61b7830b06695166b17834ca30301748c08143031a0d229d3c6450bb54e1608c811d0a894dee04782dd2d2d309e85c85e320b50f4e22a83d2978f3234613836f178d4d9e32f8663096a1c3a999c2dd04ed4c1e12c817506660d2c61b47cba21a0d843e552ffa5fe40dc851824120d1) (ReplayFast.packedGroup 6 0x19428a8493280220bc3ac874324ea058ca104e39892a12dc7648d9525d218ac1dd8e3890ff125424f849b1d963b1c764809110fd51262fb9446a867125416787589dc33b847615427893e179c20452e9a80212dc7648d95091e12e2914c2d7245117ce2f98ebb25d2494676a8ebe8be701041dc849f0bba10243fe87470fee01ac28a92511d7e03cc12692771d7250848ee8ec31c7a17cc82a8ebca5d339ec704810b105e35dc75d82431d823ae4a1983af05430a9415092e885930b24a13542585ae198a9f8d3f1080d504693a8ec4a81b106c762540181ea4d6a9fbc42504963b42976ce09087a10cc76892ed1d8920be9ad882f1d76038c123900d1d7d4f861038276a7770cc40bd537381e64d6e73d8e08905f038c8f7801f01a2455c70480d101c647bc0fc8eb9049a3afc17e8e091d8209341d78ebe8acb141c3b18565105e1fe2991c3cb0a014afe287840ca5770a4c17c5257a2ae38228dec1071d7d469e8ed8eb8a333041c95f514d891e0eec2274fa985c212cc3314e7b9f5239ec76892b51d72093ca528ebe9f533aec73d8ed120323afc95c82451d7139ee2148ec71cf63b4c7d48ec1229a3afa7d8c5dd1f623b2c16c8ebd05a63afc1708ed300ce0aeca2488310cae039c07186f30dea3b3c2c785769f630b6475e808705a63afc1708ed300ce0aec07b84950ebe497c3ed877f0caa195c31586f51d923b3c29f8eb7281a0046199817a801b06e4033831d00161d6490f8797002208d2005c00b001a3ec28a7c15f0242453a89dc5dd081944d6036810301d1415604382c70eb13a96248848f092612547638ec91d9e3b4c0488a2d202e3a9475f4e77837606dc73b4fa99f523aec80cd2b504823ae27d4ce7b1da60b842fb8239003e456273dd2231d6a3ea473d8ebe9f5310d4762849f1f524c543fd879b25723ae480c82d32019406675d82cd0bce07bc11a8ec1063a0ebc9918ec29cf704048ab84351d8a3ea424f8021087a3b3421d93151d961fdc07b8813097612f422d8d950afa39ea806d24b1fef0ebc7604fa9887a3b3428592231d693e7e02a91589e1303dc25e4f03887a3b42770c1b9036a39da76dd5191d7139de73b8eb49dab090475c8247256a3822758c4711fed3a9630285f51d7609247684e9f88b657d274dc15f1d693a662f98eb49cf75c3c7674e77a6b23ada2f9c1b102c517be2f985ee9ceb51349fb96b098a7149c2948cd2978f2f1c6298361182930966078c8906c2313a5e2ce75178a0dbc6124e7586ce0d8c5d84a85978e0d9c1b18bb294f7283c5428a90941f283c53d4cfb99f64dca52bc35314ad39be737827f04f63b6a737ced504fa3ee2735c6db235d399e52e8aa8949b2934098813715b52936531813914993936a128f9e9b2b36547d484611d953656233845d1d9136266d98d951b5e39346c44e6587725002730c6972575397629c8dee9cb71a5434c85389c9b142c09a4e4980c21002723c0ed24ad391634a832f1b01390e34a95c29c33016c34b86991c31390622e8e150c5638e64088801089d38ce02f814a9c330f1cb7d4e1588ba26fa708c6952a89383e34a8e0d865e363a6b0c0f51ac1382e09a8b238d2e1a547058b230a3208546904e0b8d2e1a5434c85170a3a3ac26d5c4b30829327692484ba98e71a541978d6497ff11d4afa4b5da3ee4fc458ec013080d29c6537903720d2090c74a4a6f94de092c1228e4e94df403c1288e5e94af45e40e48346947f295c09b8b1c946b28d451f8e110492383251fc24b04a63c0a51acf1d1e123862519cbff1b55283e5378a7093f710e413049d5812e03a2450ce9f1142389c1238f7a93a304940c748a19142092470e42619c72275413089d11c7227541308e4c93e72fac61c836118e5275671c824f04a2091472e49d1849239224e6c359028d26c602f89ab822e05224d2c1392c1e46ba4bec5550aae32724bcc4170ba525762db913492af255c28c852313e5255e4e8851d13a92546268851909d90d3e048808f011a0d3c3488548926b04e4abf48bd8c8a22f247ad115234e4432474c3f327c2521a45ec3f92bf5199629893ba8047035c066802303c2023404881e30a921a0c7a680db01b222f478586470cca26c245ec0d7019a008c0f0808d0122152434888e30129008e45a80230122022c01589430ab225e40ee858f0b1a3d3449a86ef06b6121c474943b01ae00ac0af8091011623d449f89ab117a3b844d2493f927e52ca47ac69d0dae25744a888f512ad23a606b802b02be0244045897d11d227347708a0e93631a3434480230d720364016861523de267e30591a092f3035c01588b5019a07a41ac89348047008c522409781b6035c048808d2971008e04b80db005e008c20a49698116023c37386e9056d228612582531ee1008e011802f0036023430a8969121a22840b683a12da925a64b496c692d709fc13e8f6292d3025c06d802f148a236420a48e386a2406246bc649227522ee345868f0c1122861ab8351012919a61828b5c812f025c52288a10cd20c92450c02301ae036c06680d90a9619a430a80d9019a0bf44b446698c2a19a40b6890d125d19a606b80d90c2a023c0468e4b06f6535434588a084c3092c12982512019097e32283ef2bf5025e45d86151c86025ca2b809711ae023c046861504be24bc954837b22f20e7c334868b11de)) (q (ReplayFast.packedGroup 6 0xdce1b98ebf01a6049c75d801d24ad0dce0938ebb024a3b1c3c08eb500ce031c16b82d11da63af42f3808723c65182093c603024e0b4c75f93730f023ad416f8ec303723ec2131c0111d6e0494763853f11263b220bbc025005620bc075940101d2129c765400b8062002c75d91f102ee3b0a11ac6f5141905de0058ebb28e23afc9b987811d6a06ec018823b1f6247ba005c7811d6a002c18e83731d85002e76a8ebf024a3b1c11a8ed30bce098c3c08eb50376143c063810d02ee002c90f43739daa3afc0928ec7046a3b4c2f382630ab220bc760839f071a58a41964263824a3b1c3c08eb5021a0b4416a8ebd1d860c743b883be846f00347618ec1073e492a11aced51d7e1e0475a81bb024a3b1c28780111d6e031c086882f05ae51340ab921f063a3b0c1d28107070a060c0f0415780223adc01880871d7a063413b4011824a3b1c3c08eb500ce031c04281b3071e3afc0ab93730bba0044767849d0ebe1ff495f401180223b0c015838f1d7e08dc012882f26e60dcc11a8ed302ea00cc00e87092516098a094cf031c1100461c78ebf00223aec3c08eb5063a04a21c7c2351da60094015882f05ae51349508373846a3b4c3c08eb5036602140928ec700ce031c24684af096a1d7c7648ecf0ffa0e3a0abc2351da61e0475a81b3010a04947638067018e3afc9b983730ebe1ff40ab84af096a3b24767838f8782143c2034157824a3b1c3c08eb5105e08d47698ebf046e055c0088ebb063a3b0c1c78ecf0a1e00ac01280e926e606cc063808500ce0dcc3af88331ea61bcc2b3438f8056009498080e886e71e0475a80111d76055c18e8ec31d7e08dc11a8ed3024a3b1c012802b105e123424e80e926023b3a131c38f297a53520abcebf046e04947638025005620bc1318ebf02523b0c9b982351da61e0475a81b3010a049476380c7021a487c28793111d9d04a611b937300620dcc0ab812926b63af21b9c1251d8e0094015882f04c71234248941b01d108de11a8ed300223aec3c08eb50366043417182dd1d863af4199826302f508d60088ebb0f023ad411b83731d7e4dcc80c82351c120c743c28ec286e708dc0928ec700223aec3c08eb50366043416882d51d7a3b0c199831d111e1e543bf817a846f049476380111d76179c3c08eb5021a0094015882f046e03aca00937302ee03a47658ebf063a129c2518ec31d823b3c764839f25ee223211bc0111d7649443c08eb500223aec11a8ec1063a3b0c0928ec7093e06cc063808500ce497c3bf810d105e0e7c9dd8384846b0494763849f0f023ad40d980c7010a019c3af87fd24661e6c0088ebb0bce005600a823482ef049476387811d6a0434012802b105e03aca0080e91d96129c2518ecf26c63b22008c011024f00c411d4011806247c476181271da217dc0084129824a3b1c3c08eb5010a06cc08680c7243e142c766850f1d9e019c91987d924be1dfc1b9812902ed055e0928ec70f023ad404281b3021a031c90f850b1d9a143c767806724661f6492f877f263e4b8c094c19107224b3a008c1251d8e3b4c24f87811d6a06cc0428067018e0434a388ebf26e638f492f8ebd0efe0042093c781024a05d430a812705c2180a093d5cb117618243468128824b1e0475a8125046e3aec760831d1d8639ec704815700660074012802b105e35dc3c28ed51d7e0e7c1c683850d6a52f412582431da23ae42f88693024e0bdc1a994f68f0b0b543b9c2471d7d08de73d8e0902ae00c42fc82370ee63b422ffc7811d6a0094015882f0bfd055e0198157082917fe98b810b1d864a6c18e8eba82af1e0475a80c7021a00c4073848d096212ac25282391d9e3b247658ebb03760224a00815723ee39ec70493f72841055e2528ecb28021e0475a8067091a12c476781bb018e12ac76480890ffe1cfc09281550a123b3420c84271d8a49d470441258f023ad403380c7021a049424684b1095612947678ec91d9606ec04494010ebe487c40a85091d9a106470a8ec4824b1e04092916f0e8a39ec70481571d7617fc75f887f284210943c2487fa6e649d4129940c8bff00c441785ff05a621fa0abce7b1c1204948b78745048e055c75f80bf0bfd055e3c0824b1da2109420d9421282104967528ec302ae03242ff8ebf1cf6382409292f5848e3aea092c2df0249055e7528ec30f023ad408680250056055c73d8e092842109476894390ee53a963c08eb5021a00940dc81571cf63824a10841f084a3b2c7688ea50bfe1dce1298ebe8bff1e0475a8067018e043401985ff05ae0b4c16a82d11da63aec7618ebd0372021c97a875928023b2c20f84211da21784a30879b08461dcc704942126a91dc63b894608bff0094015882f254104963c08eb5006235dc0dd81b31d9e3adc29e81250bfe08e243fc87f282a3b4aa38c2d30c054bd63cb92f528c11e161298ed084c71e143ec87a903e60c7413182ed25c5495e1239256a81b5034768544d804a00ac41780eb280203a42548eca8c0f09dca4f82708bff17fc3038692a6b70cc413b4781905e058a063c2bb006247bc0634603806247ba2fec5fd0c05031e012802b1d760b2c15f8ec31d7e50e475d82cd1da612bc76484b31d8e0f0425a8ecf058a3af415f8ebf05963b0c06380c305760434018827104ee0a4c19883431d723adc0f7953f0f021cac01f935aa5d3) (q (ReplayFast.packedGroup 6 0x196c3854a3f87de4e9a51dc6170d3e485a507c719076a405c3864a0d812639bc7db82811fa1266e0699326914b28fc09c81311541224e35a870e911f4bbc387457f822215fa446c499089921fe02e8059035d21de02b960c905f03ec404c05701651f6e098816f2e62258a3ecc52326f91cd6732849f0e691ea69cb85d68f37210c3dc8a3b0b851e5e1eb85c08f2b19bc335855527511e1e861908d0666402a3c2c55502664ea23c1c0330042050a3c0c13702622c823bfc09100e20b846594773812212b4a1740c7818e3c7477f827b1e291dc60988b3e8e9f019c0358f548e4f1b9c37783b48cb3131424546039fc63e440b28e8e8bff06fc8e845f3933617cc7a8816b1c6117ce0b481671c4117c618196768acf191c2ec440f8d124632002c3c100091016095948a877f45a4b53426386aa098a1c7c25d06690b1627f842b0a010a8626883d70aa613aa131d3af04c62e4a133c30313ae21cc88e42639e365b8a11bc61d1a4508ae0e8857683e7192408a41778c9234420adc493037a1ffa0abc2e3286d049e5078a7b06ce0dbc53e4007892603c422f81790f0e1e0c404874f089a001c04e40c7818e421413f9024818f0a0413e901c80ef016c84140158016004607e82952859002e00591bd1cf6382497a800b01a6055a005c12700ee39ec704812702b60aec16c8ebd00223b2c04382531da200547638177001500562fc822b002a3b3a005cec51cf63824093815b049a3ae40088ecb0772542473d8e0900ca002c41785dd10ee057c3fb80c71d6900460ad82e11da6049c73d8e09049a3ae41298ed11d82108421b842d1d8e3b3476285f3002105de73d8e09049a3ae40fc940682b7049c0abce7b1c12093476d41279d7e056c7688237024e3aec2fc950e824f098c7658ebf046e01cc41782a1024e12542478ed31d920b5c04880e8824f0a847608ebf046e01cc41781271da60b5c3b380e902da0e7c72541279d7e05dc0ab8ebd058a098c76594011cf63824032838f010e1d643cb9461054208dc039800b105e049c764809101d20b542028ec2824f3afc0bb81571d7a0b141318ecb280239ec7048065071e021c3ac879728c248cc3d4875f0fb607cc093862b05aa1964133836f1d850e3e7608ebf263a3b82150c1571d7a07cc1628e7b1c12098c76594011d7e08dc03280e7091a12c425584b31d9e3b247698e77024f021c91987a9024d055e73d8e090486055a131cebf02b63b4421082379fee17c411b8e7b1c1220bc6bb824305ee0a8475c423784c63b1c0bb882f1d96103c764838f1d7a023c951929b1d760efc0378eb51cf638242b39165059608da2b3c1b9046d0e3e76381771cf63824765840f1d92159c2ff8ebb058a0e3c74c91648bff098c417807105a6152a2b3c40f1d923b1c76585670be3490c75d456782ee39ec70492910fea1e940f982c522ca1d9c7698ee105920b54938440f9d8e3b2c2488e7b1c1250041318065001620bc048929b1d763fdc1df8ebd05fa1d9c16a8ed31d863b8482a8797111e101618e8e9a877f20bc45292a2871f124473d8e0928020194760839f1d863b8418e90550f2e51821b9ce3d23b60ada131c0e7201908de1d28ec282ef05dc75d8ff70ece3b4c2f38ec702ee3aec0ad8ed11fee1d9c76982cd0842106c7658ec5046e20bc03992a31d7a17745168ecb105e38e42bc81e8846f12c42558ecf1d920224115c41b1d8a10947668e7b1c1239dc97441778bba543a0adce7b1c12092c12891a71d75015602a915682af3afc75c812985a24aea093c2f904f20b22092c4af05ae44d2085c49125d5005625880150829031ea0082df05b20b847618ebd1da606e40439432802b500401a83b7078a0f247628ec9091e08fc89f8ebd1c823b4a008d50900ed003608592288017049476380111d6e002c24e8497071e3b3a005c00d1da6049c75d800b1d9e00940158e7b202e1dcc704400d801a002c76781291d7e00543c08eb5024e3aec0bb80c7024a3b1c2f382368253049c03bced51d75003600a81271d76002c76780111d6e1e0475a80c7021a14fc764808900ee003476982e31d8606e494b400d80ee004475b800b1d9e14fc7648015024e3aec0928ec70f023ad406385e7001a103c761862b05b63af203bc0e7002a002c76787811d6a043405e940126e63b2c75f85ff05ae0b440ad8ed31d7a1db44008262802b049c75d800b1d9e0494763801528024dcc0bb8ecb1d7e039c2ff82d705a23b4c75e85e728c2440c1314015824a3b1c3c08eb50a163b340938ebb00163b3c0088eb7004a00ac00a81b91d8639ec2c68e0900ee091c75f9431074a526203bc58d01a6039c966837d030a552a00ac1271d7601dc761801505aa494200ac3bf0f023ad40938ebb002a3b0403b8ec3024a3b1c2858ecd00223adc03380c7105e497c3d2822b02523afc1cf93fd070a3af4198925504f20bda094c247049204a200ac0771d86002c76783730ace3b4c0ab84b50e1249e400a4077824a3b1c3c08eb50a163b340938ebb00ce031c086831d06e6055c3ac925f23ea1fdc00a8405024e3aec0928ec70f023ad4033810d045a1c9c03b92ec802b1e0475a80c700ce1d643cb87f7024e3aec09280151d8d159e0938ebb024a3b1c3c08eb500ce031c2f383bf0eb21fdc3cb8014877f002c76780111d6e02241c7c53f1d91) (ReplayFast.packedGroup 6 0xfbc22c540d892a12f2a03c05304454dbe0e285989d8f1c5ca808ec70b3138cea7f8e330bb119f610a96190cf94d969898440a697016411153498ee2316c64986691aa14bdeb4c8cde98bf1b5c36d8c5ea557445c92ccd311a2e145c678517b9a3e341c2ad8d42a29313ec0a34f898aaa04e4a614a2b945634aa271c51909c53d7697b8b130aa232ba581c4af08b12b9e7d4936526a120160479524802b3e547c88015100a10a47cb807504920914a7649d1810a4962402ce21100a10941258f96900b20147c08e2101ea124c7c9857d0972204c407874315ce041c71080f500e601a41258f97083627447c58f99199e0b349b785f30ffe3e3c0e0808709564a8c7bf4ae7836206ec0db8f5127fe3d72402c2471c4100567c88f8d15ce388458180150abb091c7c0401581ea124c083917b097215e42ae91490fee0054a1e93491f1100560438083002a3dfa2aec579020e01a4287855d1ea249940e0934b021a047c0f18f891eba06441658085100945ee03488131022203c3fb88012292143c7a892650056047c7ae8085036e1ffc15d82cd23323e6425795e71f1d452698a840d1f16178c2188f969607388407a84931f26141c2be91490972204c12387f70e863e04a2185bf24ee3e647c785f305ae0244257919895cf3e347c8849315ce1fd43fb87ed10262c0c7c9857d097203c495b800a960701d4219843d1f163e5c1dc94ef22f653b2573c49315ce3e2c08587630bc63e4c21e8f9695cf10cc21a8f931f2e141c95549d195ce3e044e884291c412b9e2fa84b32849274657382471ee50d060e4834113a12b9e1708253049a3e5ca248f6495cb2b945738b028b8b167410a85c49eeb3dd435e540186f64fde1a88346a78b43cc4909068a7771e0409c8a5aa74b1254ac8496b92d6002a9d1c70d202e1c3a9c4c38721794dce17b909ca6c757e418b4ec19d823542786c08701063c32952cfdb254a16fa3cbc55307ae582c3cb535b8d161a3c30551b3a3662e5c31e8d3ca6ab085474186192d1d4ce69ca84590f0654ea26cc4d90285171630c85c4a0b3416434693b281c305d40704e7b9cf60e52996c6a3297d449e3109126a64f33ac31d8c9e91d720dc3ef88eb07294c8e819909f04824192475c8eb0b0503860708394a63f1684aee531d8ab224fa733c1c3111d297652e8e6702622c9298bcc550c7630b2988c0330042052a980cc2d0c7e312a0cbc139032d4bd6ab6971a92f310844bc4b0b960604e461c4ae595ca2b9e97a8b0b06de2b9a580cc470aa22c023b8c77115ad4bde2a7855716614bd61b1836115e92c262aa813928b92c1e58385550a9a2c22977ccf30a9a34ca976c2af047e0982762c6ef13521762640cec52749065eb41819698fb31f46404aff986a04e457f52ebaad21e32974cd4d0c72350a973cc0b0c72305a971cac90c722b4a163c2cb058e413a967d2e70a853096a3b8318961f2cd466f8b0f1a812f165e28c24a5930dbc4314ecf8c7e3b3a763c1091d8d39be3528e6ea57f1a9cb2152bb8c7a54b2950c1c5267147d601891f4a53b19149d1417f8b6605fa94bc53127bd49e62aa9388800706d400151bf848e50fa7edc4971fb5453622e914c9f53124498a4299853246fa302c6051f5149d625892cc824b024409252718382486a92bc08b25394946076932c930b128c4c251bb895e4a2a44ec16711391d8e28387628e5b01c4396402f805e46ea927c71b2af515be38b856e905f069c4174f9b81063e6a07fc0ff2de1490e036969ea4670d54a9a522986ae5852635c63918d5487e31c9666a3eb007492751e38c7a5b328e0c6392e4146f632095208f5f19043d751bb8036571288cc3512231469e2ba9640a31f155458c5185878a4c8a8b6d4c7292145a607d9368a2cf03eca6f513f80ba470289ac143028e017c9ed512b8366459a1d3c27d22d90e6e1cd83a70de1440e16e93788ebb06f43ae508f8a661c6c2cc508d828204fc2d7508587de120a841c2df047940962a783d70a464f1280ec3611dc1406608a900d8c92525a805c6910d125b0c29e91848b4b16742d296fe9fef16cc313433790e61f3419b4a0f8e32283a72bc6ad1cad3f4611c94530b56175271bc55b1c6d3bfe0aa8efe9f6f463ca604fb183f64cca7adc44925f2111a78ec62312193c5629a93de9e0707149644eff86de0c2c4814a138a4a284a770c30b1f053b6e29984fe8247045c09184fe9dab1924ab24ed38a625ba2768c5a727653b3e2a996549d9b4f6c75893949d9719249c84ec98b3a5772749c6971d253b1e25481568f5b14843d64ec5a4824c622e1c8431032170c3709480832f04e42aa81969d87423c796827d21493b066a3864f1a951226322845507d21222737c5a10c9e17aa148c0990aae44ac1484cd199a2149c55b4a0d941a39bc76c4ebf820e07a275ec31107993aee0aa83228fb705543ed4eb99c7a08f416f83469d6f0c1418c4eb5ac724fb2752c387217d3a6e0aa8fdc9d3304c4b814a0f941e1c3a73dd1bb063d39de8e9913e9ccb1a8c91e4e4186f6283cb614e39842a3442704c71906a2550225dc491097535de02383d91eb60272688c86d0dc6211c3e087b50b8532ce09b8b708e6b01ac39a42a18a2e0a8253ed00f20520c747dd45b18f0616c48cd94928cfb1674355867c8fc30c143f04a7b8bee27d22b7c6b50ade)))) (q (q (ReplayFast.packedGroup 6 0x444a508c0152235282eaad95169117005438b888a940f3b2c0bf49eb8ad627e4558854693cf4d3c2a349cf8c9245da483c015015e41dcb628913035d19be1c9825905ce25d2336c0150d6a15bc75545c18c92579206ec55307ae0374336866f120e17024e3cecf2abd26deae08588936708542ce83032c7a56724ced4832a21254e13b933305b61c32493c649015e0ada478c01503b254d2468c0b91276015c28048c986aa249c5c948ab8b1a4f222c3c355277905463588533019f00542b58f4d1d8e01c2039c50f18e901c62b5940480df23c4b61406d802a54bc9d7826b286d018e0df819f03c1009e41781a70286051c08e87c8804b143c5734019820e558200ac063004e033c038806f00da005446488d911560064012850b1f6a38ac10a825111a218947e74025819e005403188d9115626cc013807100da39a4508901504a2189483d4019804e033c039807100da4044731821504a223443129070802b005403180250032254c0a889b32791054600c8015004a05244d98063004e26740ee858702a126ce51780ce804f0054067871d004d26b61dc83d8933b0054037806d075e17ca4bdc66b0ce6516a4bbc4d1275125c686990650bce43b24acc137291524261208d5e91bf45bc03d40278032009c46f821c819f033c03148ff8c8a42120a8c07100da054447f8e1d0482387a47fc243049a3dc246fc01506ae006401393611d39033e067897089df1a5c3238f0a82a301c40368f5f1c36091c7b140df9ee2387c1218f62819f0cac06f80cf00e201bc036897711be16340a88a0702aa3f0c71882470486092c7eb8fbb1fd20be415184370862196476e8fe31fbe119c4e341518a621454038806f00da44540a884ef02aa3f0c1258e3089df145488a8873103214c400a80df019e01c4037806d02a205547e18e311fd2091c121843708623f5c7dd81dd1fc63f7c17c82a30cb23b7423388fe82a321ec3bc8873103215e4039806f139e25ec484815109de3f8418e899c82a305440b74909802a04cc0ee890889df15e400a8025003213bc4ac8f94933b00547bc83a5295925ee039807100de01b47e1905f1cbe419c0a8816509df1274277497791be005400c806f00da17cc012895292b307740a2495383ba050a47fc9b3136e53bc47f494bae923e1248ace2b048238a2472c2431f81228e0658f1102d22832416d1e50a661a2427f4015864a0052277c563105a1fdc98a840709a613ba39cc6472ac919a6181962a8bcb0d84a8a910c878714747db436586064cb20fac35b015e192415c40bd817a49da06ec63f204900a628c87390aaa3a8200ac8df03ea0374039806f00da009400c802909be05242f994b72436163400a8a07026e3d447c6850f1f290056037806d0032009426f81490be6163428a8071026e56bc7b98553002900a6038806f00da009400c802906ca05242f98515139e254c7d3815511c90d960148669135a0374067806f00da0d942f981e10256069c0cf819107861a8c06e80cf03d21c5c4d6807300da0c0c4b194bf0f7218543ef8447088a0e5495083f306be224c8d243c380de01b42f9812b07860cc4aa089590a423f94794900924ba57a450a92c487870f0c3ee894a87871f0443e911d12b100a633481f513ce00a41b2c53100c500a60fa80dd019e07a4503871712ee0374067806f00da07842f9819f034e04ac0fa88a3135a037c039807100520064013830312c61abc0aa87b71b3a3f847188fc31fca3b743e185050a0e03b47c187331fce0d7c165836106ca0f0c2f292a1240a26742208fe31fd624541f991651606088c121902e8cd307d452089ad13d6037c06e80cf00e201bc0f485310cd20e344bd832186423f924bdc0df01ba19a41c689ad0a4201bc0368a0b2e7e0d9c0b48fdc8cd3037406781e100de01b40f485310be6067c0d4812b135a25ec34e866912964f74180948d0a4225624f5c06f00da009400c814913d617cc28a95df12a53fb627d8c228b4b16948164f7980e601c40378f78948f1acc36841f583ea4544517c53700c507d606f81f50c4626b406e838d00e225c45238a2f06ce4fba7bccf791fd907d643089db03e955ee816900f0b4b179c81c45a38b461692750c5191d4155ae1268e68aa8b017cb2b4e4186a20decb648e40aa831a843518958aa7f15cca7a5535ac8e283aa60c68f0d161a4430796ef1175490635094c124820e5c12695e8aa5b3f540e695e0a9a319141fc94d0aa4b0fbcb9c5521841a28fa9e5d5f9062e19d433d93caaa0f18941f985352dc21b32a7fc6252e02189436686870bad46363448535231953be2aa813312a148869108322a9db16ac0fc85d4a9d3117c43753d3a7a613a284dc62b2135537e046956aa7e34fc479380f71e2d4fc607780f121392d7623380470772042cb8383da801f142c5ae800f27e13bc604180891de1531e28c8cf2a9732e941768c94a94b127c2064657892a0b0c32b549386a60d1a8a6c62b229951c61768ba2a493123c22f84b92492027aa30c08701060224787545d8a62140aa26c3b9240951262858ae6a40b01ac24f9204a887139c02583dca87f1c5cb54543d8d2650de26e84db006d50be60e8c9306c2316aa10c0530446169c77146598c921962a0dcb3b0c762c4a848c08701124242a0ad0990a163f5a87dc491092a123c87d5411878e) (q (ReplayFast.packedGroup 6 0xd4c011861511f636c4074548d8c2a556c5869117245a32aca27d56d0b4e191c8f789790c1950c61818bb6a72f53ec5ed969f26b73d749ba5339a72a128c99c4ea5ac7e327c2ab8b2099a7138c6538ab328b63332655cbdb29f65a7c9ba4b0f8d722c3c2ddc5bb0c723e9c60b4c7d9326300263bca2d296d303e84a82531d0d2f7e1f6848a978f1a44345880726b52e2e30695550c16105c5c54b6187ea01742814af9831615220c4c353006600748178fb504d20624074423795de52f411b8b6117b61b0443e87e715f20e4c6078c770ab631f2542ca85178d295e34294c0917722ec3068e3d14ad2c6e5778ea49623185c5564b0796222c6a57ccbdf160e574457c4ca18d3e5a3a64dd43119a632aa630d5f51d62111258dcc9b163508769cb821c97c72ff42918be298a70634ba64bd198a654d2574cae90aa2155c5e84b1598c22c942a98b1498c315542ab8ca0960b31842aa855316092f7ea468bdf0aa22baa588c5550aa62c42644d5f5289d1d76250875c989f0f5c2374c0fa97a551a577c61d178908de6448237297e148c577938f181d2bbe30e8c4e95bb2b74b454ae995d2153c5774c1b8dae1b6460d53a98272219c9d4919d2c892f36a828bcd0aae2baaa82c5550aa62ba29b1c30302720f5c9b1493baa0a24ea607c61d181d5a7e30e940ead3318745f0568f8d421a8c5f84cf987f233e2b41c55502725922270c4e129514b3e34392ceaac3339c693956116322ce2b40d4f3279159e632491ccacdf15ac1a09500accf2f64b32d57117e9596eace8bdb26e930b6b29943b185a59662a79422acaf1a5c32292e0830306042b5888eacab04546958c8318022e3447a8c44aca71b6c36c8c54ac8f051c00556438d46508cb4086d902722ceab20c555275158fe2aa8553162552362aa963e91eb097447a494f8d460c0c09b852729191386270894eac771b6c36c8b54a59f1a342b592cf00e1587e1ad8e92ac2b36ac989870aac1f0fa4b9c560d90ce46b48ce8aff95fe0c6a9d5c61b1a1a339c9d58b38ac17186c673553f8c3654faafcc61b2bd3351431d8cb6abcf0fe4b9c55cd8c8a4afe51f94d111d208340958d2f2bd133e630a864529a24e9c09f8cf88e7b153c39e92beab8b1c7c89b55c1954a154cae055c395a618ecae0ca3f153156be569863d14d55696ad2970519ad56962a69708ab3b1b5c36c8d4cab230474611557f8bae1a3427e51658c8e4592ab0cce70a9a349aaafcd450c7a2e6aaadc0d301ce13321d1cd4d0c7633021ccc3990745550608484cca72f00741ff954119f31854ac386970046174c3468687272d335606a8f5a999333e4664851d19a933e629185190c3633e266ac61b19a9332630d8cc898731b6c61c5541804618542ed85d507fe4432a32d19b19b550f6a1e965b198d24ee49d9465089154feb658cc90a422a829d4c139275154d655c8523153d32c67918cb09937155c64d54058db65012a8ad4f5095a53ca669c55319a553ce26a94f297af03445eb55118fee4152a77ce8704a240a2a6fc69909aa1a4aa63c3f50892014428154bf8c3a338aa5ed4bd0c3a58eaa5ec61d2c3d52de95b844298ef187463b4c898c3a3222a56c5770397072c2a4548b85624d2c15a545fa8be13faa2dc5532ca54e5e89f850099a3531c668511d8aaa594a2dbc521223a21cc43887b929164e5c91885b72e2125666668ab312b230fa697d6cf1a5e33f2148c643052150f62908519153d4eae2aa93aa9d8f1c5c7635439896a34e2a1bc65d0cb603a2a18c54f0a9a326aa07c6d70db234faa02c6d9189130962688139184a13b2597ccdf165e501468f4b2fae66155459754058d72148c58753ef865643aa455c8ab2a35256629389589207055448153bd827252fa9d6c5752bc20724a7a53a38d3244da9cbc4cf13754e3612e96c08fb7147c3ed537ba6ce1c3242ac84110aa5b02763cec70e154db69a989f8a69f4e1489a533d8d6a16bc349533384ba4dc2996d33d0e214bd686b8f2b21de43947f480252199479606a80e503c1478e00a870c9ce307640e98015030e39c286dc37b053e068473850c9860a478a863c4a909093c9638c83a523c93c8e8648f2508be11747914f25a18e119c79250c99e4e436c23090c8a58b3f5c7dd824d1c612a1e5439016a563061ca3a953f2a754a8eb11820d25454abe3588ec72c514a8eae381f4924f0d6c4934805816212123c2c4d10f0901be2b5806e802b0054402525d802a537a919c0152a69486e00a943ca3f70054a1b4e41802a3902763c0151d8d44fe00a913ea3cb00549d15165802a4bd2846c0152119283e00a8a0e8f5300543d44773802a1dca2d7c0150b5d449600a91fa80ef005403b4991802a2642006c0150019055e00a81569a73005469c511b802a5cba88ac0152e55444e00a9718a21b00549cb49d5802a2752755c0151d55421600a937aa05f0054b76454b802a152a812c0152d59405e00a9646a0230054b3c4913802a244a804c015202d3f7e00a923296f700545bd436d802a0db21fdc01507f53f0600a95cc9f6f0054a5e4fb5802a5b527d2c0152759252600a894893bf00544ef4f79802a4a8a7b8c01528613b7600a940e9d9f0054a1c4ea1802a4db274ec0152719367600a92ae956300547d24a41802a4ac2074c01501d128be00a9124806f005401b4a15802a) (ReplayFast.packedGroup 6 0x446a014c017041e04b410e802907e61854ad88645232231dc2454029841e04b410e83f30c2a11b4014846f8a2a4f6a014c3f31f4e00a410686370bb511b64ac820f025a0874362943b07e61854b7e820d08da5bda10ec20f025a284410e42379802148c5f3421da22e4eac107812d22ea08747d386c1041a21cc8938637046e20f210ecbe715e62f6460b8bf5027218ec36c8976841f27cc7ae8cab07da45d458d8b8b166217c455f412d977e17f42dd89310053508c9c086d90f822cec7a38ad2802f087400b8b2f025a005c01486151eba32ac1f68b1b12ba2e341068217147e347a096c21d002e2cbc0968515002e5ba4096820f0eb504b6107801700521854237812d19425732237d69d0c1a185c8a586d91a75083e1078017195600a410795b12d3a005c1f684b722ea2c3a107c12d002e083c236c5152dd1083e014812d0d7650ec5778016825b00a4a1d84b70b11005e00b89f3098a3a9200bc017098a00a4096861512da2c64a9088fa825b185436e969d147e083458c4017805226942d9943b002e1b6449b8236802f45d4a1d84b71106222437187c3101a2f343e094230606588cb8189ff0092334c4c9812d193e2dd44f1809908de083c23683bb002e1fc41ee49a5934a2b9410e49a5805250ec25b89a512db1b644b6823692bb3e9c5c5421d92ba33241f786152e7216ac51f8645005208744ae8a1119912c666d88ceb1a562c6459d4db19b622b845908b3115e618f429196429b6336c437187c12c4630045f38523275136c6b7a96af0c7a04e429194a9169933264ae8db11d4a25746648db187e6135499c948708a13326014959d287622245e6943b2b3a1b8c3e094231992334e5908519165533264c98c4fad4e2dd25e6c81d17ce2bcc09c895117e92c365fd855115e125765868bcd161a00a4b4f969d096e13141f6895d171617f46278cab8a2a4f7a627d62d16362e325c5cc0117162c6a4aecbdb19561b8c3e08c4f0606588cae9895c9957300460f8bf517164842627c84522952c36b4f80292d3a12dc4d284c511f526967528b0d0dc61f04444881d0606588c33682170b7a2b844d28b74961b302c5a6969915e6313c5ec45718c3a2d2c65a40298ae22c342778028981f0d5c749466d99be24d459a4571961a00a435c80230ae22c3433684c5179b2f6cb4f94fb1262187465a8b35179a155c44c4bcd996a452c5a5c557166924c630e8c0a913322642908e99165522661818ad31592167c498889891772fd42908a788cdb2c3426280290d72008c45d8571a342130c26590170cda15c4a1f8a2e961b00a45a586470d2e45dc5a586470c2a2f6c58683f30d8a176c1068d2f0d8221cc3dc8bcd2a3e53425e6cbdb2b3a57e4697935a961b2d2c5088b4b0c2a556c916944f161a445c30d95e90c192efe30e88449717300428e8bf4969718742fe460d9a8a2d2c60845fd9a3e341c59a8c0b0fb62b22014c615005217f40f2860d0c8e23a2306d1a50e2e14c401186150d6a3b1c2b88a2f0cba5aa416f8b8b0c1a1a3420b9486965f13142b59338961f162436086df10e61ee45878b1b180234ac181859f2e4d2c6e2a88af3162b4f0c09594a8961f347c7168b348eb71d6c30b884495df211457786d92d3634aa577c51515de3004b818b0582564f22577c51d17ea344cb8194e50256133c1624845908a347a2c4c5890cd61a8c6008e2d15e516269ba86c10db221ec695883b0b1117f62fe84c511f62846ad893aa91f723ec4f9c9f31642154466b49f38a9a155459848fba97a23ea4b6d5b319d523ee58789f28bfb00a430a896d15ca55b432385fd2bf245d4a9f88fb2c7e582a2fec6970d6a169c4bc860914ae52bc50885fc95cb1ae457291a092db1ae419386152ab64cec4b6956d23de185430d92ff146610bca10956092db2c34a7d896c95cb1ad48ba8ae50a2a033a572cea529f623ea4f9c23726ea1a8cb4c8c01231e2bca4b6d4bd12d925f635086a317dd25b68ba88fba6ea08de36c8c172c8633aa014c6b90c2a08dcb7380290c92131447d92bf234123ee30a88fb147e33241068fa712b3186c60848fbaac2185c5974029846e1ae430a80292342191c47481e48eb7343428e8d26805308dc35c80230c2a4684ab6864700520e1c3ad820d0bb617544a48eb10d1a06342a4475babf2186c59c959d1f12339a014c2370c2a1ae48d0956d04760c9c011875b07aa0fdc1f2842f223600a4743824b20b51d6e11b86b92342191cafc86150bb608343ad8c590c362ce44be960c8eb7185435c8237234255b432385d30b52008c2ed821b06a64452014cae5236a00a4271cc3513e60d8c5df43a3994e18ec6894237846e13140f24237846e1b1411b86b9064e177430a84e30a621d6c1c38aef16360e8c20b842328ba2204a7743a38a62132c85c88fb26d210bc7908e87074605a47d68fdc91f714c4a2e921308891d6e26184cb0eb6105c26a948689c734bc9cb43a398c23a1c85d9251255a41b211bc6b907461314ad88721222e138c88b86b9064e0e1c577823716360b9c21c8c0e89c7131c25f875b083e384476543a38d720c9c30a948d0996130c45d85a70c8e53742e98979041a0f54215875b070e0e8c5828bcd162a0d9c85f84e32c7e33321d1cc592c1a2f6c99383a312da256245dcea519a632aa3adc61514ae23ec3ad88ba91f7))) (q (ReplayFast.packedGroup 6 0xc241338bc9002e2d34361963310f90c2600b88a90612099c361887d0fce21ec3bc8af3072e04c4acb824d02e50c264548267002e0c24361887b0ef22f9c09b8bf5248205ca184c73704ce0c2439b864706b622a4133869725c2307c8e6858b19022eda2c5c4d52a3651d42b4858b2d7e13f2184c0170d8621ec41d83090dc218ec6008bd907f226da184c0170d8621cc3dc86d9107a2d545ec830907f22edc40587dc96ab153c6004737802e099c39b8c0a9153099c5e447378b3e18e410a88a88ca328740cc891c84cf005c5aa826703ca1a8c35e88730f723b4c3c0896284cf099c5aa80170d461af443987b90ca25a9c5354651951e1a5c35186bd10fa1f9c43887c310e61ee41ad86470ca24b8456c83670d771a8cb11873704825bca328cabf151e1b649518a990c765962133c651002e1a8c35e88730f72099c35d4b2f85da2e0a35dc85f189d099e13386bb0ca22d5434b835b0c8e4b8400b86a30d7a21cc3dc885f165d099e3288266985b07d400c89268d77194400b86a30d7a21f43f388730f721b64133885f0d764a8c99395a526e919463288c6316a92c6eb118963041a04ac664465196362d5400b86a30d7a21cc3dc962312c6083409594cf19920454b2a8651185933261f996ea96372d546318b1a995738f41584c63802e1a8c35e88730f72258c095866496372d5400b86a30d7a21cc3dc96a716c6318c58d89632c460fe4095820d2dd5318e6418b55002e1a8c35e88730f721b64a1189632c46153c095820d299e318a63bc2b72bb20ae25aacb5525c653845644b5596aa005c35186bd10fa1f9c43887c310e61ee45e68d0702aa0c0cb11839704820c8a5e6c63929c12d565aa8c86977f050409f910c976b1a24a804b93848e42525c5c55124752d5600b8c2e966729a442f8b728f034eec3c08aa48d77045436c86a3002e595435d87d90c7a56bc3288b56965f577c6794b1b8c76318a58cccdd10be2b1a4cdc99b1d412c5631d8bd8961f028c074426784ce31ba328c361260508ce2d0865104652bbe50a826b294105f69328163024205f22f8cad30be22cea2dccb331e8e2b1a2c4c0ed0b7106267a68588805700ac0c44a8786f62a1a036c94300d9037629180dc95cb03dca0643a781da0e9a56ec9f11f491eb634587ac89f313e4ac84a1182124a824ffc03323e927c62d4960e934b021477849a18db2519a4b6c6d713411f662a687d892bb0b0c9d245b9808e16e2415c1b71055256607894ea92232b74488495185a63f422f8c6a30be115fe0b5857e8acb12742b24007836e001a4a7c6db235924de2a9921e926357bc7cd48fba552446a47ad6c9205d23a61b08b5491331a8cb034883a9e6116407293e52a29203695590ea8f5b1a44b3789f88eb730042a68be68d7731bc5f38ceb16ea23d461a466d82ca3fd230bcce30a9a348a162c2c51a3918365f0854d17f517f61b78ee08b6f1c5c2b585719cce5402236d23b247a1a84351957d0a5229d2208d541256a110a1f1c5870152160c2ac806c87a71b6c36c8bb4858b1544599421d95fa154462141238b5a10441f084db07a500a637386e90561005e00b821d02460f8c0148c01182e29e49738c0b0a521b642cf91750d82599c439887107da5c345db811503e60d54a8d83fb20ee3c6c88984c703d100a61f18123002e0874697802929f65a74a5483ed20ee04ac26a82c48053087401483ed024634bc58a40298d46048c69786c110e6087400b94a9025600a441e965b2562594a014c029024634bc2b885b707c611b40aa94a902561a8c36088710f86048c10e8017190640749cf8c45256234ca014c1231a5e52a40958017043a1a64014959d2ca61c6408a8fff21b6161a014c1230d4634bc01493748b6f2afc2a78a988ae333f42a78ca680530f8c014846d8a9e15c2014c3e3024600a21f1c123002e087467c83e31802305c5ec8bf50db2560a1f1c21d07e6048c697861529523e9c095820d0a021a342eb4123843a005c298929722ea17f40918a7918162fd42db8bb709aa4f6ca8d8b9307c65c3a091c5fd08da087429885fd02461ae4b3e832b0f5917f6769821c8b1315ac2b795bd0cba3a721d1ca39278e28a2133c26718f108761d1821d1262253c23642ff85460bfa1d1d175074656c437e86c110e621c43dc87c30b122f9c5528ccd2c46055418182450645162637e85890b7729e4a2d8bd88b1318547d3894f041a2b4cae095c32a850e8eb058959129e0e8a2b8c61d1969048e09192648a4f14c49ed93df09aa27c4b4083e308b111b630e8ac888932f9c2938a78843b187466f40298c3a347a00bc46d0c2a08740148017089214c4b748570889314c41f693e324721122236c029043a14c400b86b90c2a11b48d088e90cca0fcca948783262610fa236c02922ea185410e8531002e531c23685bb126216249ef94fa8b7714c434c86650b4e103c8a2458991324dd21d1c61b159d08769d5821d2b623a942c483a31642296c1338b2a87470874ad88589074633ac55293270db21e04b8143a3843a1ae419585890606051c9dd89931b221efc40e8951074516265f38af3223a29e21d1c3a3126911b6107959c874756c41d1421d843a24c418186e10dbe1874336421d9262187466f8b350272264c3df881d12a2341a107c6b5019d04b6324848b090602b4053845316f6) (q (ReplayFast.packedGroup 6 0xf8c2dd8be687ff10b4218859887cb159c5df96ea87c70f94351801707c60f9445a844907fe27fc88688fb04ce005c3ec86470e72159c58c818713511f6635186bd10ea471408a963b28762e34a3e8b6a87cb11243ec835b1d2625ec323826707ca26a61ad83b305720ac495b955913510f9634b864722ee0f924d4c3b3076234124bdc6470d2e3c2c13347d9802e23ec3ec911723891f6647d897b28761a8c00b963b16ea1f645c6497b889209d413348fb889223760ee826687cb27fc04b81871352159c1fb83e5129201b447d8fb704d607441bb94d488df04e44f795490d79112623780171d4a23745f38af3027245d422486bd10e61ee440c921091bb11bc752801711ba33ac99385b891bb1a8c00b88dd0d7e21cc3dc8993283523762378ea512f6005c46e497b92f62cea46ec6a311b925ee00b85b88be32dd44c98ae088df0fcc2378ed3002e17c45748abd182d17c635185f10db225ec7ae923a8c431884b7e52198c8e1a5c8bb51c58d464714b534e91a0663a44126909ea423258c18b95ad17cd25ee58a863b06062c4cb3b8a9884ef25ec40480d304ed4806b598c16a3eb147cb505183aa7240a28b6ca7123064bfa2fdc1bb22d917be2f785fb08854766b9a8b8ca35b3f0424551a5a56e10ec2425191a472111a8c7c08f0116033406c973ca2971914abc5145a56e4ae415a51338a7e555a88ed1a31cc6090473e422184424bd288dd4711925215642a918aa22b0f04a0f8fdaa22705545f3433b86160cea885ce3d1f950bfe02c82fe97c72f8c91d4a6d95c608c45364207840e254a65bc71906fa5aa25f1cbe324792b8e65b863f1a6d29b66878c0a8f0b2ddc5718b850f0a29b249bc4d10a2e24da86dc63f193d407640b87c30645343e31f8bd89827343c5fb86ab1825343e35686af1a1d033e80e80cea1970dfc0c74ef1887e11142518ef0a17b03940c74b3d94d6190c54c4a09967a154469649e99a9618e46a0497795c615445c74957941227a44ab8976966f2cdc2a88d2085f70bec3884a17942e3d6a7d6d5510cc53b163778ec50bb202348864d3d9f5a34f285dc4af0e152b5611c93b715a942c61ea9486a1371b6c36c8c56a10344cc113870c87eb0fd49e14a238aea42c243bc80910ee03545114caf9a3e18fc6574f6192d63d82406c5391019415e21a84fca05f16742f5501d8d124db25f1c69f0d462f8a621c54d18853fd6622854d18692d8e5b18641190d3f961a3838d068e07241a642098dfa0822065ca0d02ca032a7e8d3591faa53d27d6cc4d04ba2e5a7d2c0e727313e767c4854d14553e26679959919d53ca67328a969de304142664ee19d5e3502763c6d72da53abe31f8cbe92f757b4158479592f61e5274cca990c7e2b22739c5c927da0f5c65b4a23882a11024abc95713d2288c28b8a089ccf5c5c2a24e558866122a726d3e1055d22ae45589189c5b3f8c85e831d20c519b67d7866d1d5d0b4e16988069b2b36547268f9c9c23386c1208e1c9b634764a2983b4948f1c745234d91a0ca05a47e14d3f9a7e17842f190d89a7f417c2ef906a9a47439486684671e55347668e910b1caa091c8114d1da0ae55ac80a494b9a3a091c4a54d1d9eee05947e54d0ba01e3c1413f904e9157342c12388aa9a17420484d90a499f309f40124ce399424df266ec0d301c6078a669d4b51fca43a479490d321c200948654cc9a50a078a640d3d32315318e01e803b0015313e32291cc9893143c86c4b8ba4022e6a5b9c6491fdd2d56073921896670744953822a9637436483585e321e50ffe1ff814127852b2e685852115952c6626a858b078e1522493c1f5124e0b449f04b05830a00da57ac3ed278526460fa897520ee05dc0fd8c7b13211e563ca937c95bf2fac2aa8af495ab0b843864abd8db22c5491d4a97ac9e2f82546cbdb0d7d296631c863b17a526de56f813916e519de33b84f091d3168432795dc91bb0c0c9de41818e2e06021fec3fd006d22ee069860691573a3474b862b1ce522a668f8b8b166921f63d686928ef315acade46bb9292159a2c5c4d5248e53d2133c2670b1622ea2dcc6a30db248f22c5c58b0dfa099a2c5c267002e1a8c1f1c6bf10e61ee428a8b0512c5099e1338c1704ce005c35186bd10e61ee42c583e32d4e29a21f1c2670b162a3400b86a30d7a21c43e188730f720f8c54083610d750f8e133858b151a0f8c52c80170d461af443987b90b72264c55145b986a61a64133858b151a0f8c00b86a30d7a21c43e188730f721aec18483670b722b5432392e104ce162c54681e507c70f8c9c78a8087c7005c35186bd10e21f0c43987b90ef22a8c1ad88dd002e1a8c35e887d0fce21ec41d88710f8621cc3dc92a312c61aec1848b19152e04ac1b386970c8e154c56a92e107c62af23bcc35b11ba005cb1189630d760c24106812b06be2b1cb7594c907fe3f7c13588f48b17162c13385f08b171de42c580170d461af443887c310e61ee413388ab11525a9c59948ab802e1aecb5388e89153005c35186bd10e61ee44b1812b0ef222ac08a4779802e1a8c35e88730f72099c42f8ceb002e1a8c35e88730f722c6c00b86a30d7a21cc3dc858b12c604ac42f887d0fce4a8c43887c304ce1de435d830906ce0d8462492b11a7d1de61848cdc8e6f19141f492c68b17099c6474309842a588a133c26714f2) (ReplayFast.packedGroup 6 0x1ab43528c209d5341d485782471d514e962fb82e1288d4e7e4728d1ca73308445b653978a6e4aba3e4c56b0c921c5c34186ed0cfe1514038870f03920b8c3e480a72aa6041c15a4f618a6e493c2628a168197032c4b5c96b1ec14cde00f9336a71f30744db8c0aa70340e485282811e594dd610f8db5172f08541088b968f131e2493c4edd86b21a5c38c92de83a3074476e536d8d665ad28d8c6e32cba48f244bd1b10fb91aa6354831f112e218a9b4c36f12054886181823124425a9a9b1c54d026e149447588198f7220649b150878c7a421a72bc36f1cad4d8e18b867b2cbd4c6e4b7931aa5eb4bd464350a9842a2b22838c1a906b9414e3f393189d47086c10c80369cfb318c93b4e639cfa414c75182491cc5414e129824720e139f68548e7d0496414a9afd0311d1e090c83151a381f6585a88ec4671fef1d343f787f70772042c1ed85dd1fed2d7e10a821116bd43f637486e705ee49347bc82b68c3f187ca6e50b384222dc2810c11504e539460458091090d38a65f4854d18052f7e38f939c963b13145ef45ed8c3216742f64a8f8ed61fcc287849d163a5362530ca8f20422982472c8e5216638a4120911d0a1638aa714ce510a1638a2859d1a3049a091c9af507983860714af0504782d643f40b48f4aa0430bb45354fb996ea0bb46374e2fa08e42cc1209078951f0bb454743cd879a5852472d0210a163ee44728e2e9d5b143c756535b8b1a23dc2a24b2f965e31e2949c0e725254a9ea4a95fc9cff4a9c0d74e3fa49a3afa336c8a10cda38fc0b3816b1c5e09247154e3f929639a41248e7e8cdb19b40b3816b1c7d4d3e71e950f055d4ceea69949ea04344748105339a10627d48d553278942127c86a4a378dd206bc0df8a36895312a4333530387f24e9a980d4cf07a5415e21e9056a4fb12d493e52f7a0be127483352f585da2e52973c1dd25554b1e9568a15290d3eb67d69628a57f3a8415c52b1847e4edc1a34addaada00dc10d8adca55b191c2d582190bb12856346957514294a9e0df8ebea5471a5438a88d6a5430fcca43529f945a4e5294bc5a113414a1622a9284a29f07048a7528589b64b1c9a385428df7226c37d519fa33e0672924c119006d491e69892418a9a33c2916d29f0769487e36b86db16b546e69f591b923e93df6641854d18dd25ae005896b05023df28cdc6d72bed453e8a7919b02bd146678185189a6b15a422989e699eb34d42a68cf487eb050c9e1414182820fd2642cd310a9e32fa540c6db0db22a02638cc710a9a321261cc6d71871484626a8e66a38b5c1c4d6518d811e022c15a4105820a122a886c26b29b5196634288d687e302b41f886588f9357acb4b80e889b31f2426c93e2a177184c212860a9f0f15ccb304f5d87da1212794c77321751bde2409686877b1c641ac837b0dee0ef4b6194390e193b264ba895303e93a962b9865b1fa538de658913e998310c421b90769977061c1a54cb1806a56324a9c1fb12a5326e10f80dc936f005c4db4bcd898a0fb4a8e948728ba14ec8ef8484936f2f3460b82151af1226660b89b7113131de1ab871f2252521a61ec305286109de13b8c7689e30f5c278487d8d321354967887c986703741334c258aae18fc9b14b4b8dae219a3cac1390f29282e09b8a0a960f186476442338d5a08ca483c35b120d23c68c6950690871214658480b8d4e38da3aec2cf0eb90a1637082848e0b1554612402780ae009a2e4d34f279114660df94f481bb0374405837b2852202c06e88430e0a172400b851906b21ae4a448b070cb60cac4784b0787a6037400b85190d72202c42186270e120df433184af272a07741d0880c90870374405837b2852037400b8519101617241ac87192912210c7e9857315fb076480b48439016420c35c83d30c4e0cac97f480b8b92037400b85190e321ae45c682f110160d6438c88431126196c2ba89891a71210e3319367095e12d49c9480b8b921ae406e80170a321c645c682f10e321c3434487110aea15ccaf58d388b930f4c06e80170a321c6435c864b0fb244dc0ee85c88f370cac50745c986564aac72e45b99e5248ea294d5372b7514661e994fb0a3253841e994fb2cea302c2dc8d3a8a330f4c28c852922ea1afc43982150f7248c498094e08a4f077c074451987a60374037897d0e321afc43985270f722c1c61e94630a3114a603780dc8a332bf46188c3b0a3211ba06ec0170a520374a70863f198114a606e83d31a8503765a583d329f60374294923510e6210c10a85c90f360f544054529996a48d443d883b1a3e2b248bd854f0a52160a06ec3d329f62d2c619869d2b1e0372619c3d3246a21ec41d8bd11936347c8bd8582969707741e994fb29c232d45a58c32987b4c0497b8b3498671a7436b94fb24792efe78d857681bb34ac65d80dd19d52ea630e8b94971b0d6419583b4962b007c11d4ae18422407a55ec0f1249109de02b827693df1b6c36c8c3293531b6c36c8c3c90eb13549e193531ccd18863468bbf0a0116ee2ec84350ba911b609c941a88933dbc7c3824d1c4d101634b86f087c747ec0c28e6687a70f8c22482670e720f4c0ee86970c8e45dc60d887487a70f8c22488fb022a0f4c2dd8739002e0fcc310846d27b64f0c65089a90a2a10124d4cba90a9e2eba43acbd92cca30023ecc71927451ce658a8c168b77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4084906308b6117c233906114064172173c1011cbe0b9c8328d9102d63dcc068815c8f97107482f42e7820203ec78282e720be03f406a80d3019a397c7b887cb1a0a0424831849101d6327406680d501a63dc4828858d007603ac437809d04f209f40c8904f03ca50ac70492cc8f9703f407d8f050212418c233905d019a03540698f710ac710c451942e793e610941738427146503f6084906320ce03f42be90650202041c72f90510ac6417c21291be8ac7034406980d50212418c8338ea11e0a158c830889101a2034c06a8ea11e0a041c82882e901a2034c06a810920c63a8478281011cbe124c0758c9d10dd158e0849063020e414406880d301aa3a8478281011cbe124c1e0845f0ac653a43a4844d8fd211322b1c0d305d309e4140827d201e4de482740fd8212418c83380fd20be03ec7828101020e397c828803b0ac641843e582e91579158e0808e5f020e41442b1810920c6124c07589f109722044682874b10de09e413e861693e3042483180d51123116c23396bd20b920ce0b08fc28ac741ac4f9808300d60424831849301d60b0c572880f0ffe27440dd848881fb419c2b1889120c20f244198f0501f203f482882c3057a41ac8278b03014e440c6824833a0ce0424831849313e21d4c40a883313e527c6833856313e2040472f49f1912241844f983c9058641ac581845b05d221ba448c10920c6124c4488811100227c44f9c10720a127c6084906329e2417420d91bf1323107472f48918212418c07584b908be3c1407e8f0920a1158e2b1886381f63c12419c1091e12418a2b1c10920c6419c24980eb0106218c7e1806703761ffc3af880f106612e4233905d0ac6142420c906490c704248319067092603ac06a80d3019a04048cc8e5f20a2019443189d110d74d647fe48638212418c075880f097246fc233841b20b91f2e72f803b00ca4144041810920c6124c07580d308be2af425c827904fa203c682904f13a2056ca158ffd0686416a3adc53f1ff91a76723804504f209f48078617a206413a306c43720d112267fe8487a6b23f0a19ad4ed25810b666c986f0812f1d6c04b8487066a097416c82ed0f95121e4f9809704f204547fa43b18d2a1c5480c42d99efa569416c89b7076256c424343b187620b64b9b8486876327cc04b8279022a3fd44f98edd25de0b6404b83b11a4e186c91a88730f72461a1d8c9f31dba4bbc7ce82d90a9a582c8eb8ccc85b30b6492389f30d2e0d6438e92df2b490b6624392472b4a025c10b827913e604547fa8305066a097416c835f26190b6604b825d060a27cc13c8115042e1b8416c81d3221256143de83d502ea1ec442d828f26e25b04049844b0c9a12142a391ab268d0b6604b82172462589416c433599d6153469542d9975615345d7411d8e3a18948ca4097ab4a4764324848913e6025c4e7871928de1a0c342867f1f0e288c1de90251d91025e24489f32b4a476408e8991012e185c4db8cf4812f025c4c882d9136e491a0bbc7731b3a05da16cc48913e656948ec811d13222b7430680170d3a2f4435e887310e21f3488f8335076256944f991d9277e061c244835903b2058416c855910c60d7c1a588c904d21dca1d8cc4318610b6624489f303a60764ad291d90c9226442a285470d0644e42298539268215ec1d880e906420b644ba43358c920dbc4488559066a21ac12c817512ea1514341934093234764ad285c10913569424489f1248226424f8d1d92e6e2bea4c8c48923b22bec4db89f318e238a44c88e2918e22bec4f889f3277e34b409591c112c608343dc81f50fbe571a57dc9f30236121a56ecce10a9a34824f8c017248d26464c8836101c1264661b854d188d241e8fd8ff9006d21fe07285751f5912268ec89f32b4a4a8c04b887f13e65694951848890ff046c1ad8187185a4cec658887f1f6d22ee305860f09664a2a337c1cf268d12264f9835b1efa3fd4244854d233e34ca244c35b233e33ca243ccdf0a9a347a202c1f51f6225d21f1c32b2459097e7b78e2704863dea10cc06b011244520c2c267192230641b08c56823702bc244811b06b6191c34b8597015e191c243811b2ace39440c284ad023a4a4c4c8418583b607541ad86470d2e1bc42c88c7b00da3a8c57d411b823a02bc1ad869704be086496f840507c6559c337956d15ba47ec0c28c7b144606bc3818ebf03d2046c45d89748cdf41dc08e85cf18590f8e08e825f142231ec1f14405823a19bc3238033004227c41f483cf239207a466080e3293a241a10cc11d0d2e086439088d6843318944f8825f043204741f1cea31859086608e9499259631ea08ec0af06b64c641f18405043608642e796c5160a06bc08e8033079e3f7a08ec35b015e4c64202821b0432074c58281af03ba1a5c4e78037023a399a582c48916093f7e660949c880b07d4323869726810f8e98c80af06b6191cab689f115ba0f8c00e9229080a0ea47ef5319812219ba1f1c1d313e22b740ee821b2ada1a5c4e783e28cdf0fbcb6240e181c204ac3ee87b70f7248743ef866f261d0386057835b01c206ba8cfc363015e4c643ef87b90f9a1f74adf91969e8f097419d938b237919de2a88131233e3d1a1c7c3192c261efc2e3881d0ced0c2e185838f06de1f3c3e38f82a15f212c1819618989343c46248feaa0eb29544db956e9843) (ReplayFast.packedGroup 6 0x416c7e18437083e10ac834905f25ee417428783b9080e1fdc3ac82c1058e41440948a6e808b001c831842b20ba107c82f83b9086e41a4011859300123c1400c8e5f01da020c07e91bf20a229bc71f9325008a04a40e9905b1ffa0b1c006819f20d63dcc39a816508110116011905f00123c1400c8e5f01da020c00390631c7e4c940e9905b001a06d48358d3f059e481200cc00720c610e400390630032163c8339065085e417421d842320d2417c3b187f50fda48e495a8f732d4a403a00cc01924723dca00cc12b20ca059c7e1915b01fa0704740800926b206ba004c00720c601140d381a103563dcc00c811308b611d423f847d20c241741dd80091cbe10e4211906527c6417c0b3849703ee3f0c3f58c670fe64f9c66c84068013001c831811308ea418423f845b008a06847fe81a71ee604440c88dbd02ca05ac7e1906524e20a647ea857b2682419c82d905109320b040798008822701140d38f730226397c0b59065000e418c21b812505fe29c2092c00720c601140d38f730226397c0b59065086e28ca089c019008a069c7b9800720c603f421784390876140c83281671f8607041994019808a069c7b9800720c6164c832816b00310116003906301fa4adc72f804503c6164c8328d9102d6044c7b94045a56e397c032800720c603fc82e81b1037e07140e181c11ffa419c82d8fc3010a05947b982a7105e414422d847501e60b0483083bb09321d5c4464019a56e397a003c0fd008a0064003812503c1001e00392b703823f0c0228e5f1b2205947b982a98a62051a092c019008a001c07e8dbd03ae049472f82a923be59347b9801d02ca057c7e142a99b7a03f400380450032075c092871f05563fbc1548d04824b4d745b992088033001c95b801920be03f402281e303823f0c0e290670a1e06fc7fe80850386416c0d8917303ca3374248806b000e36f472f80f502ca3dcc41791df2686116c4e7905112ba0b0483587590cce1fdc89d4045800e069c7b9812500890a660db8fd520cd06a672f80f51b7a06a42bd934120b61cbc8278a331a0a173c14c41a980b603f493f848127f23412092d2b7000d006600392b70031044e02b917e8033001c0228f7323be015c0d3882f1cbe006407e81130382480c0f58c7703c5044e00380451ee6069c72f8d91084a28cc9078a70808b011472f4019800e03f46de80191ee601160b285c2803320bc0d391df09023fbc0e091491b21001e7828007037e3ff409292d71f86011482e8e5f1b2205947b984fb0226070c82d856301ae27cc03380f1028e06440e9872f0032413a092c04520ba03f402a4007a5ae3f0c2b1804520ba3c1425b80fd000e41946c88e5f086a41a420e812520b60b541d2838d03c2185c75f4125a0be142c01189f300ce03c404181b9024a419c804906b1a7e50cc0a6c7f72949049682f80f1010615f40a6812520c2117c8a3414da0d634fc3ae4007808a41742b192d71f86019c78280f101fa36f42198e5f02ca3dcc02f932520b605340f08ebf00c606440d4858d0b2a3ff437890670226124c003872f20c2413c1e382d1052e3ed4139414d808a417496b8fc30866397c0b28f7309f6017c40881dd029920462b183b325ae3f0c6de80fd008a41742198e5f02ca3dcc992905b0372019c78280f103c606440cf91371ffa044c408906709261cbc82782d1052e4082408c0f1010603f420c905f09221cbc82782d1002a1dcc8359061059e482ca0c46179b22222c72f8023086a41a22b1c04520ba03f402a8e5f0ac60eb22ffd4691c6d170e96b8fc28ac703f4022905d00aa158a2d1c1171fd90eb68328d9102d605847b9433383d2445c8af925882b703c464e809c808b3c1423383d5096e17fc022815b01b24c94199924a82b727cc72f806508ce4c940ad827926a21d4c40a91550af238fc1d683b304f24d443a4905b13e636f42d182c7052e1bc22d1d05b01e2020c2d1415ba64a416c4f98e5f00ca03c404180fd02b60644985874905f20aec2d1c7ff037210260da848882b74c9482d89f31cbe019423380f1010603f42048811101e200417c82bb05a20b5c3ff815b209e41ac0da9067229a3ff429f9060881345542bc8cc88667416c046808f0122392c7fe904f090a0ccc4c140458bfe397c7829051008a1fbc2ff8e5f20a23c14204804588ce1d34409886f008a53f413c827d201e185c8354409a0a2397c0328467008e020c3fb91bf04a6341412689f11ee601742d1840920be05842128d9088133dcc1dc8491081226b47d483db0d56137c2ce814502c2170c0cf8fc3109e3ff40d9895d205d168e7b98065021a045c08c8fc31b223ff40d9895d084a417c1dc8491081226b47d483db0d56168c81785c3109d27c60b5816520ca3f0c4f8842520bd27c61dc83db0b66542c93245ff9e0a27c400d801d00a601448078f7315f641a42de92ff08ce011c4f98b5d0bfe417c3f7842707be139c83245ff88ce03c43a68813261612e40c881930af217fc7fe4b5d88ce011c20183b916ba0f6c69f87eb20121fcc8338fa90a1e2c169328fc295f710f421490652742417a56ec77702e527ce24a849320d6402483349f181fa455a431c4671aed1fa695b8f0485d3119c636930a85cf109c82f40fd90c61fa406680d501fa034c7b890510202397c17382e91c8d224624790608fd3)) (q (ReplayFast.packedGroup 6 0x419c44e81c11f850106020905d0af2418c2c69067092601142138e5e808b001c66780f51ab5010682e906500323dcc27380071549006600c814500fe4f6c0a34019828a0064831842f1cbe01fc07f8f05008a417c02f9065000e494439f87450ed6209c02084df0296045c08c8fc31ffa142c8954041828a41940208579000e43fc4194019808a417c03f800701fa00644098743066641841538f0524a21202153c47910110066022905f003210240a29065092212dc02f80410af2001c23f8e5f01ea0a9c25c8f0508b649442008745088e209c2e78c33071a14ba204c07f26210cce0a290650fee0e342df401989be417c03f800701fa006472f833310261d0c9288f0507da2022199c14520ca0a9c27b8f048033137c82f814520ca12440208579000e0e34295843510c20fcc41290690fe6006420640459322011420b9062808b0ccc782840908b6117c0224409800e49443a388150e821d2c07680410af212e424a848f20d64184048869d13e64142199c07f000e03fc831841d1cbe03d415388130e864c84807920f06650a9e03f80ff20c603f440480410af203d4153414580820aa403fc07f02890e9e2178e5e8667106c51942a788b611e444884b883d710ac8324113a09e0e9c828407fa47206440cf8ffd106601fc72f40bf8366001c3b5877d0ffe47b4a0982bb06d60cc41c2905a80ff06cc00392510e7e1df4890407b8e864942022d5f520c1010600380fd00f6011482e804109f60644089845b08ea3c1402381251cbe10e4211807f20ca417c7e1850b017e02743a687490ede2a3c895875b20cd02fe03d800709f60644089845b008211d4782804520ba011c0928e5f0846417c21c906501fa01fc7e1850b017e4c543fc819f22de0a9a092d25101da4cc2089c07b0812010602081251e090106199906901fa0104089807f008a397c82e90610776001c2c480ed08c206444af85bd201e01740f5433381fa044c03f8e5f008a417483083bb00f6001c210905f092e0494782925108c2113439f4125834e015c02081eb0227418403d800701fa3f0c0898437084210ec832905f1cbe142c23881251e0a202422d92a482273f0c830833320ca044c028805d14e10cce03d80070872107c72f905f0b2a04942df8f050ff228cc538916f0666483a2cac07b083e417c020850f20ce129c96589db0a71044e7e1807b0082044c284850b20ce417c25384230b2a145498892ab22ba10522cace5f0a2a4184022905d0082001c0c885891e0a069495596350da5044e7e1906100f6001c089842320be16fc3fc916f22563ff40cf800700f6108c82f85bf0ff245bc8958ffd0082553a089cfc320c201040038e5f08e2158c39f876b2256044a2b1ce5f000e49445198a71241e3c12238c04520ba001c0c88589028b069c782404580f6001c215842f082e419472f905f028a3f0c285804520c204942df8f050ff203fc8b78333834a0a9a022ce5f20be41947e1850b008a10220a2c041136101ee020847120ba017c4d58fc320c60514832856320ce11c482e80070b2a417c2858601086a397c03d916f22563ff429f9061254a049422d83328c0305142ca91908b4712d40744595828a41942b19067008212c49659151255505663f9876b080e004c0ac45638082158c7e1811708e2308c82e4563828a4194284859520c511c62b19067028a419483184711f8614242cac57d000e2aaa238c0fd038201fc2384563a47203f40e2906308e3397c23881e2828b418c020800701fa158c82e805f0866106472f905f0b2a4b440a281eb20ce04347e1850f11be53622cace5f000e06440d3819f1e0a3ff4928873f0efa3fb42d1810d1f8606cc0bc45638ac648e472f45638082051c238c0070322069c23844fb8082051a238d3351e09044eaa78ffc808b001c23e84711e0a0494830404180824f6c022804120ca044c83184df07da10d420d8e5f20be0ccc27bc38d000e49443a288270e7e1dac092852b20c215f483381610a7e0a9c7e144999f52011c23391c482bb124c2be8d60808b41a4011804120ca044c831800701fa4f6c1f98499083a13dc022841302ba15f483381c503d23a0496586b5246505766978ac0808b41a483280071eb6285c02280e520ce05742848fc289ef457450b929e89330104832800720be2acc1c6c5070a16419c9368fc28083044c83184df01fa13ec27b905d071a116c0208481a426397a020c0071b7a03d40208ccf0e821d1c3f68815135a0f641ef905f076e0eec212906120d2024451692370b7a41ac80793450c0244fa1c6c113071a418a23fc0fd24250e3627d905d071a119c199438d800e2a620e5cccf08ba0eec7e6874082270e349ed838d20ba11fc08984f7086e14d483481cb20c2001c00b8a9b08c23c149ca857327a9072e0e5939488ff044c204c0fd08110e3608980fd071a102625184cc871b10bc72f811301fa105c82f84fb20ca41841c69067075b129c26641cb83964d1a1c6c0070a0e0494199c82f1e090b1e3a8852c854f44ac7fe411382264f7a14cc50b024b43dc928411388b6137c003843909f6397c82e8041083e417c4d687f10e8e494493b8f0501e60a9c8284045955e00665888ab48013142455940078032397c1d680091e0a006472f80ed00ca020c003906301fa164c02281e325a206c40e181c120ce) (q (ReplayFast.packedGroup 6 0x3d403280fd29b2419c29f87731ffa0aec04281b30eb101fe00c81c11ee501de3f48045803200340208f73008a3ff40c980130872397c82e804b000e049422d81e2808b010482e80191ee6001c9ac8fc3021e14fc833804500ee417c97b804280ef107c0064045801a4d647e1853f20ce06ec00c8f73021e019c041804120ba001c07e9063002603c40c880450926417c255925d084e109415d91e10ac501162488043a9b2143c3ba87fd2629010600680191ee6001c0208f050832417c0219063002603c40c98ffd0866397c73e873f26b23f0c547815c808710ac0064041878e003400c8f73000e03f423c805b016606440208e5f007a10ac83180f524ee1d048f380450802137c0214045801a10c407e847928a255b403b804500b603f423c80b3095a31ea022c4792d79010e0e0813c808310cc006c00d008a010420e905c808301040c8800d013a3ff408f906700323dcc08880431e0a419400392fb00fe1d82020c04500863c14006804f023e419c83280191ee6001c07e80b308ea11e4281906320ba15f427380c90a561424020915b1f85032600c8f73104a01fe3b5889d028901160218f05001a013c08f906720ca00647b980fd20be141c02280b308b611d423c906320ba3ea4b8381f6808b047c833906520be141c97b800d00323dcc04e8ffd0222001c0c8804520ba10bc831857d1055003608f9067013a3ff40218f0520ca112c07e8e5f001a0324079906320a2128c23a8bff05fe417c0bc81912e2601fa0bcc50700323dcc00380ff1866417427382c70ec505163cc8fc2823f047c0218f05028a02bc23d80fd1b7a450a0a2c0191ee641940218f05023e11e482e84e7009611d4831845b013a3ff4088800701fa0514058819125f61da43f883df0b66087c00c80431e0a047c23c905d01fa3dcc04e8ffd0222116c23a9063028a02c40c8800720ca4bec3aa8745199e397c02584e70ed21fc40fb905f07be403c2de842920d1051600c8f7320ca139c0258007009e016472f900f199e1d043f6821507bd047e08f80212e1d047e501905d00323dcc04e8ffd0222010c7829065000e03f4059819125f61d843be89ff02f206cc58241138b1e133204ec15d00863c140d0811300863c14225809d20c6032483280191ee64d7423c905d0a06139c5904113813a418c83281910896032400c8f730afa124c003811f1f8614242fd40c99cbe03d4006409d81fa010c78284750946166c02181a11e09010e04880070086397c928809d02263ff204ec043089602740ae40438086108c02184ab20ca00647b99063002606440c98ffd023e3f0c0ae80f1092614241534043a0be419400c8f73000e051425b842f0876417483484e700863f0c06490670ec61fd48f394cd10d50326508915f0a06005c5534043a0be0ee400c8f7309ce01ac0218083000e03f46df810f0a16071c83381c505ce4c5420580c91a7e524498280150eda1dd4183904f0fda20a40f89443147614b2173c4e700861fd43fc87ed104e0f64295854f08d646da0e3c89d22e21d8a0a2d05f20ca00647b9800720c6004c078819103263ff408f8fc30a7e419c2be814482bb14fc833414589222a3c935411f8a7e45849dc915a813b397c076800da0ca418400c8f731cbe00f4003800d02ba418a006d0651cbe03f4251800d099a128c00c8f73007a001c07e8dbd08b611d42398f0524ee049439f87410322064c3eb876b0e963ff444e925d2a963f0c15d8391268215ec0e3905120b60cc434e81bd06ea1bd4835400d898a397c04e842d146629c420b82ff20be3c1400681451ff9027683280191ee600f4003905d24ee1cfc3f987632bea417a009c0191ee6070400980191ee6010c003811f05ce397c0929251252a116c3a0827923ce04f426f809d066627242e78446813b00647b98043000e02741738e5f1d3e0492199c279012603f4682942d1a150b9e7cf8012813b047c83180f100323dcc021800720c2117c04e874d0eca04f4009800700323dcc021906320ca418422f81251cbe03c404e8753102a123c25c8517113e1f2a08fd06300323dcc021800705ce397c08f906108be049208fc2e71cbe004c83180f100323dcc0218093000e39f4092873f0e8e205422d841920be0f1c08f970f20cd0b9e2198013a0c6417400393351cbe00647b98043002641940ad82e68383043c088848880274c2c3a6876501e2139c97d801310c5056e248846702b5047e0788491097a001c5478fc324ca047c0e042a7810600647b9800701fa043c0dd91f705764972089c0191ee6064c088873f0e821df43a5811302f1078e00c8f731ffa064c72f80ed000e03f482e93350afe418c83284a3036f164c266411380323dcc0c980fd036e06d4833905b095a277c76781128383119c82e845b00323dcc7fe8193000e03f42bc80551cbe4a5413c81c1003203f40af8e8103c60074b7c400d894615e407e8593037e497415d800d0376121a006d0650106128c04882a701de41440068ecf20d6416c37a85651d624172153c507093a01ac63a414580323dcc2bc819300fe164c832407f80323dcc088849d0a0e20aa022c76317824bea020c041083a01048318e5f01ea00647b9803d0af2001c07e841b083249dc834873f0e8e008c3b58815008a12f4246849501d241ac16b8a32808b419400c8f73038a) (ReplayFast.packedGroup 6 0x155423741f186a60ae401480ad04d600da0f5d2ab1f25078e390956483971ccc2da84ea82fb0584b51817c838f0d6466e41c1abce0fe445e8620836f145c8cd41b3aade591a0d8c35104d20ddc1a541ab986641cc1f981a9ace60fd20bdc4b70e6d05e602b8119034a050a0aec2310001056629a8e48828b509c2f3898b0ff504f674b82472149047eb858e968223070c8e840ff82aa488207ec21f01fa2e5419780fe81fb044407e8215023e35e45a6411f81fa2cb4088c0fd043e2ea4193861d01ff0bdc97a8ae081fb0bdc88d821f172e0cbc80f40c9ad5e34aa055ce9d00fb15ac03882e32a0101ee38c83591dba01ec9f387d9226e44e4afd8f87144607640ee80e9196e189c8d085392556381203dc64900f61a2403e94571e4901f603e86491dba01ec38c86eb03ba406410f868921021354348868d06b207640e9898f0a724aac05594a11a3a0cac90d920725fe15048d240ab8e3202ac386943713e902ae38c90171d4a420a03ec719015632dc752807d03b2074c2a5407d8e3202ac7528cb706b201ec26a86490dd6077480c898f1dba087c34490810d221a34a50921b00fa3c94064407da40e01f492e40c98c460982055c35900f6135432487190dd6077480c898f1dba087c344908109ba1a443469339079a21fca50815f243602ac06481d92c6e481c9198f2504c218543658d1d273e04f407f8c2f17e90326344853d0a8256ec8638fac80f7076403d40c7847a1ad4403407b8e321bac06495eb14463e1c0ee86491dba0d6480b80e92d5203f4aa891ab0d62193417094252466453c0638113023e01ec0a286150d9613f4088411fa4264adc08f81af270e14fc4fd8484828b01ec3658d1c82231454366811f273e04f410a8110827b331c556852519ed047e90992b7234a14fc0d741139b560c44b92411188b603fc2cf918b19022104225884d234a044442a8b8b160e17a43558bf48223100c47292a481ff344c569851f1a5503f6af580c71f0e288caf590170e3203a4b548edd0c4e46845c6929b0c920cac0b195db169240da064c4c92031031e76e83590e32087c05786492d8a44f432c958b08a6288c1de902512a60ad205fc7192a2502767b28f81049a388203dc2611cee01de03b807b1d660934826407b84a6093c72c4077a16a3a14128902680b7008c045808f28ae031c4a3404391c624ba020c69f184100f604b923c8027004c4908b1a8033309c861400da1f23d142309104800f034c16b912c800303f400380191ee6003483080010026397c01e804120ba105c1e2841b20c641a407a802324ee1d048f3804308b6117c782945122d2064402d91671ffa044409e84df080255b44834043800e004c72f80191ee600f4000804120ba105c83180f524ee1d1c40a800d137e4182020c04120ca00647b980131cbe00f4000800d20c2001c6de84e70396418c252842120d2094480780430e8249442b18f05146606ac99f82ff25b6502a021c0191ee6010483284e7000e004c72f800d20c20eec000803d0396418c210906904a2403c07e87ed23ce0f6422d84611e0a585c0c881a100ee4bea020c0131cbe00040069061000e107c20c906300824172009c001083a010c832801320c6003483080191ee6417402584e72935010e21380008027108c000d2d720be03f47e180430002143c285906720ca4b440c892b71e0a10e4009400180023f0c006906120be01ec2df407f8686512a03dc0191ee6043c00690610782125c00380fd1b7a1fd43fc880122de113ca6c912b2db6419c7fe905b011a2ac448c853d27fa489c1a183a90e0e081a021cfc320be003483080191ee6001c72f803d008602742df404380fe397c0008fc320be143c285906720ca00647b9803d001a418482f8497000e010c83180f5250249da021d05f001a4184003804308fa3f6c782807b100501fe00c8f731cbe00f40008fc3001a418482f83c1092e001c82e80bd0a16419403f90631fb6200c3fb87ef20da0f6c30c860c80ff003483080070083333c07a80408087163407e83ac800300647b98fc3021e0034830905f092e001c07e845b0002418c03f905d0086419c2538112817b012c98a809d8ff21ff48b78747017a524203fcfc30002418c82f807f1e0a0e9c0069061000e10ac14c906480ff3f0c0009063001a418482f849700323dcc0038dbd01fe06847fe81b300fe41442178e5f007a03cc0f5850b24ee056439f407f81fe016c159933e8003116c00c8f73021e0034830905f078201ac044800701fa117c22e8f0520ba016c8b4945122ce06447fe81b300fe03d407b8e5f20a210cc14a82a320ca413c807850b000207c4982407f836600647b9810f24de06cc00c8f73021e0034830905f092e01ac044800729225364285906720ca07142198e5f007a49dc0d480bf0e7d01de0888ffc808b07c416440418e8e205470a400d801a03f40228f050082128c23a81b68083010482e8091000e03f483180771cbe019407a8ccf0e7e1df403f809d20be12ac96b8fc3019203a43b9925d0362070c8338ffd23d2416c24989d106d605ea064c007012200348318077013a417c255842525ae3f0c020905d1cbe333c3a180e320c6397c07a806501fa032482d81b9146627cc7bc9055209d03267678a32813b170c248807f000e010482e80771cbe333c39f876b0e86)))) (q (q (ReplayFast.packedGroup 6 0x15ac38b88930ade197405b89f903920db407481010a8603ac3d68071067a0ca46c794350bdd042607580cf0e2e02dcab7806f00e204247068eca821315ac05587170032224c4fc81c900de1ad444740ab81561c5c05b86831d96006435a806f0b6d02ae05580eb00e2033c00c87790cba1c5c2b7806f1e9a04248d380e9020e063a084c4cf01d6033c03780b70ad61c5c00c889306be083c28a835d273a2cfcab7909b2d720424b208b768213426c0a88109042e59046704151ac8230da084c3051d6e1edc90e936b19da1c1468a40b78ad61c5c00c88930ef219742b78f4d13d6072451780b71e9a00642b787790cba15ac38b889313d60724074810700de03ac13393fd0d6a21f403880cf0af23a84080956f065206cc7c78e211efe3e047c88c6304fa2af205bc0190ade15ac38b89eb11261ad4075806f0392223c19e826727fa21f496787ad00e2033ca2c956f1c1d01c62b593850032083c3bc8fed016e03ac3d68143028e014434c84d500e217ba075c189003102de2b580190d6a01bc9ca8547016e051a038c0190ef219742b5871711261ad40378f4d13f20724447836d099201c2067c0190a6e083a05bc187030102ae037832480fb0cf444740718f0657f200ccf4d0ad61c5c00c807103b6067c4fc85470d1201f479480aa80e315ac00c938500de1c5c0388571019e1a249ad4071803202dc2b5938524721c5c03886890d0e150c4fc8a2d01d6166448983810e22540ca918eb11d9a1bbc7198627088903ae154801880e301bc03e822100e102de0a8814680e703c41744019803201bc2b5871700e65784a8087110d12150c4fc9359037e02dc3bf8869234203ac31395da81d7099c60e40b780e615aca8086890e2e1c442a184af01a6198a039c019016e01bc2b587170386078406980d501d6076c95e8109020203ec984960302be14dc037856b0e2e15e4194866300e21a242a189f9145a4ff419e8e352b160b8c32482672a7601ca171c06f01f901ce0d9956f01063e447bf8f811ea23e547c68f99092a0af40dd807283c3070c0378f4d0ad60bec0ab82e3095e0e14a9981e085f7070c00c80b700de15ac03886890a8627e49fe82fb01ce078413983b712ea0abc6588458876f15ac037962901f90bee2b580710d1227e40378f4d0e2e0edc07440b780de3d3405b92931d9d02de083856b0e2e5404388868905ae150c25780b6803301bc2b587170032041c17d8e9306a650a438882d72c3e479405b42fba6520bea00cc06f0ad61c5c00c85470a8606fc344888f00fa01c40c38221a3ca198a00cc56b003201bc38b871100e21a244fc81c3076e088408081e103464e74b288458844301bc2b5871700321c440e180710d1227e41db82732c520ca413393590442164c2f98ad684e706844cd42218ad60064b1487170e2201bc038868913f24ff41db83bd0652099c9ac8a2d04e6587c11043bdad7e4f0a1dbc0e723ca061c996427380de15ac00c962906524fc438b871100e21a244fc93fd04ce4d6451686970af208840c8818703461bc499680e705be504422185cd22364d7c84b8f1721560ba2110d1e52ade06cca088f911efe3e047a88f951f1a33e47c54019895e0064331418faade446c7c040b79e9a15ac92e8157176a27e200cc06f0e2e034c07180192c3e078200cc4af01a601f434489f90ad65544516868705c20b8c07195030e2e02dc22c96bd0066008411085990032063ca91401980de099c6a386970e2e23dc0d186f1065200642eb843d1a09088603782671a8e1a1c2b587170442562ca9183290032175c21d8d048033099c2e6942f003108860108033031f475476240b780de5314b2b406f9e9a15ac38b806f031e02dc0ee81d72022077c4f380e92bc25404388877f05ae0b7434489f926a623dc018801d006602c422c82210b322f3494e85152d3a089413987271caa3412139c3ab20ea562c4b5963b0f0a26dc8b14221816e15ac0ee806f03ae279c7a690112a021a244fc88f70066131422c40b78e2e3a9407280d501ce063c2b5806f03ba34d44f380b7094612bc25596e51e52166413985290e221a249ad935907420e9401893b7076e10f42198220876f41cc682418f8ad601bc38b83571d260edc0ee83bd078a150c1e080e5095e063c3888031003a459c1d2944b2a160aba110c4430442004c00b8d46878307741e083c580de1f244e743c18ad61c5c03783b7077a150c22c803311ed0ef634484dd21961c3a1dbc3570ad61c5c4fc85470a52136c8948b02851f0edc14783bc876f14d4298811521365adc5c78b5916da153c18291af02564f0c1f98b97129d0a3e29a8531022a5adc10884d50a6a426c2988515051e0c6c09593c307e648c46238c4d0a9e2dba147d09b0f7a1edc3e087b110b6487441086e30a9e33fc5108c471a5a0c1412e95ff25764dac147817501de0b040da846329ea162c31986310ab20edc28885a124090ef629a8cbe877715cc257939485330a645a743ad90b64cca1c6c38d0a6a2b5a1c6ca790a2a2acc35089b71592005c35e88730f720e321d3d3b307a50e364b18fa7041a04ac9804375a2a20e84af0436b89aa15149e196732bc50cce09c8a508623168484343078b521762173d4bb20690b265c98e86858f00c462942bb9a7e4f12159c21504222e62153cb97206d0a661098c0c83ef) (q (ReplayFast.packedGroup 6 0x71c05883570c920ebc15c40b180f21c7495b848907b208fc11d9509047a543c00f80d301664b6405844898c4a1b34b1786872a4a24ec32394dd12f23354b0b43d980f20f6410f85c123450f6695b807907b2122424793e300ae1362247c079038e051c18f8a7514a22abc5568a9d0462085409c8f5e863f0ebc18f4489a4ca058c00e80d10b8202c21ecd2d700f245a40e392b700f212241d78d1d07b22aca244c78310ed121e10a8a9280d301a488044818c7e302a23fc23f2a7a420c9fb447982d6252a217ca4f026204dc575440f9cd2059c96b8e2a881704c457643df8e3a3a4c683438f8aa6085431f83d7071d0db6157864a863f0f6468e425d98222b3c69b8ce715c6085409b90af1ce501e603c825d0c46343212ec0790e3a1b343598d0c84af08541ef40cb84ae08c45fa407980f2032c312807197062fd40388d0681971c7436693870d121a2c34d8ab301962fd468c840b04620db41af836f187e068445840cb8e3a2acc36686870bba032c91181d9256a456402a801f0bae08ec5fa8d070462186412e40cb838e01e438e8ab30d9a4e1c2ee80cb02c20b041d7826113ea08fc03b88a304c5032e0e38ab30bba0ebc96b866d047e54240658b828583087c839840f282d095610a8aa517ce327c3568303046211e2077d6c902d901e607786250c2a09e41c8847f0d4a1b5c5fa8a0514022acc683842f060608c42ce8215099e102c308879f0f3a1f14427807904aa0c7c19185eb058206e432991f2881704ac09b840a88ff2fd468c8ab31a0e1ab418182312546085465384798c7e4fb4420884b0f861e843e0832304ae0594ae740efa70e11bc31b86471a322fd46838d130c32085407793ec88df0d649f3445f99623924711444da56e4bc415c4263970e193c5c0425da0f63f3c0b381691ef648e473641c788de113412e871d0da21a2c3449151038e117c1188bf514f23e4c27e8be7028e0774231947904c62eda22fc46f0e3a1b4434484fd148e09740e384790e3a273422f447988f23dda0e3c46f089a097438e86d10d12291c0e381dd09fa051c23c815d17ea29e428d8be688f308eca84823d2a1e007c06991570139071e23982310002113c0e3823c88e72fd453c851f180111c6a85941688df11bc226825d0e3a291c8a9843504620004227823b2a12543c1ac801f0062050c04e446f88de1c748a98625181511be1ea844d04ba171410a963885270d5c1da829327ed113638e91530c4a1132231c4fd012d11365238c11089a085412e95cf0f7a211c38e91530c2a08548c58a471a8911365238d3688571164634440d87ae5c8c110425d881a09745238acf026e339a205c4ff1999097612e842b081a333212ec71d0da21a2409584ff089a0644215840b0e3a1b443458a4722a2118c1188001047e420ca84823b2a1e113c9fb801f06ae2c2c9728b79138609746774463881610ac38e86d10d16454c523844d0322057453d823f2106542411d950f089e4fdc00f835725ca48fc32790c527020dbc5a8444d88561c74368812b0d12291c8a9844d08c611bc53d823f0476543c227801f06ae4b9427f8adb163e193c761446f82ba102a231c40b0e3a291c1ac8461889e0572226c42b08161c74368812b0d12454423081dd09fe335c554851f08991186215871d0da204ac344915109fe2c9222fc001089f420ca8783b48857454426f842b026e117c22781dd14b9117e8a88ab6889f04dc2159151089e145c561444f8816113638e8a4722a645441188001047e420ca84823d0476543c07180e7003e00c401a8727076a3a4421a8577082a10ec0af95e525ca334a215c13708562aca217c9b31a0d10ae205813709a21b5c38e91530c4a26cc564440b881a102c5f3440d8e3a1b4434489ba881704dc53c44099c4a302a1fac363176d0f7e1088b7c82331bf428a93c9106a4f6c58c811900be050c28a93db07e626dc4228019159620d458c93c90256005c0c383df246a1484439948f14fd0f7eada8c3a87b71f7462243d981be411c1ec81671229037e06f8e11049a091c7af43d9a08e2332166c0db0b5e49f20a2c2cd02890f360cf8146878b52c474743c18c4a276a1dec6e322d61f043da43b7826e4f2a1b6c303245e258a0dfc1bf034247921aed6e508b10cf600b86be866b167418482150c325212194c841109a17b217dd05907a50ba631f854f1c710b8e320894e8553189451f92b5055109ce3439524837f06fc139412580760492154c8d91ec10a0e53d8334844f54249a7422587e64b1a110c55309e1083e2d3861e83c3328460941b5812e255a0d9d5fb2359065e36b873c82b7011c0ad418f8a6e45420c4c55105020a0cb48418182625a320a8c9030cf6208a084cc99180503be9f488e881d707640e294368097085c2cf863d060a0974918958522121ef43db804b0f62216c90e91bd257618bc319930f01de064c23082cf093606d490640b7a71a287c9b540ab99ae025c505407d8f720c22038c99d061101be6a883631925006638b856b00de006435a889300e202dc055869929ea4e549e181c900fa50d2055c0ab00de099a055c0b701d601c406780190ef219742b587171126083c2b7806f1e9a02ac4fc8175039203a40838ea12ade04240a8935b06ba089c018801d273a089459f896b16b2065c5bb415180de033c7a680190ef2) (ReplayFast.packedGroup 6 0x51447548ea723fa28d2102d29904090c7e19480b103fa025c03881c719ae2afca3c81ff188a11fc08a92d7028e0c7a194c6472bc90c7628b8aa11552156c83e42739d5a38ea102d4451eb507fe0fe950920e64994a0b831c83fb4f6c0ff81c703fa1c7436390a72a7a08ec10294de83fb071c0ff843503fa09cc038817d08360ebc9cf41ff816209cc38e84f509fe4e1c0cf81d31ccd07f613983590e3a07f40ff84fd0ba2173cac586cc83ff07f4139871d0d121b342e693a283fb4f6c0e38061044607f40ff83290d8e537a194c71d1962000c85380b1270e13d427f92b50652114450b4329a72a3b34644427384e6172218ec1c7075e19b2172c11d0d6617e436642a99c5e3ef4287903e84e713541398003163213f2139c53d28be578c27f41df885e229411881551f963f1c7e28ed727423f220ebcb7b069103fe3c088a081df4bc4a7f40df848a289a058c8d9038e1c741d783ab0162189474980df01de09cc08e91d504c103be38e80b101be000c31286cd0d12077c5f2858f18c2150a06fcf9f256a53fa058c1df03ba071c1d588d9000602c407795c90476007c05982270c9502c60e3807111b21c7496b83af01be0aa40eb80b103ba0eac03a8f9f256a140c17286cd2b1618dc85480fe85cb3e7c28192b700ea01c496b88d9000610ec74c93b901fe08542438a552e1e3652077c1c700e2236496b83af01be0aa40eb80b107560e849cf95c9041a087c077829b0c6e140c4168b6111ea0f5430a839e855300d40108cb1047645649cf40df838e075c0ee83ab075e236403884032b92047431b8273004232c48c2915901be098421788a514aa18543578231042a0ca49f6427391b21c7413941d783ba071c1d7871d00e24b5c46c92390f064cdc440823b273e098402f8421277102c638e92d711b202c408e81d704e7017c20a84c32771075e0e380211962456418f411d847a039c45b40b183be07740e383af00e24b5c46c800301624adcb0b80b3162a4e7a058d3c911b2071c058822703ba0ebc96b811d01df071c1d583a101de075c1d788d9000632c495a8e49088257942c78a2f05364e5c32f82e4823b089c0018071273e53ec03a80ff042a295408e8155181504767a782411e9503fe7b4842f114a295411884888163077403892d711b2087c9e480b11ed2293421788a50d5e03fa058cb4907960c740aa80b10a0e3d52025c1c523a1000e2e0871d00e2000c96b804b04e60aa446c924f098a15640ef8bcd063a0474516931300420f84402411d828e2f947b4861502390e7e56487e115050c7610a866121522d24a3f90b28553077400142738552000a025c2a9043d000e38e85c1000609cc10f40038e3a429c2e0804b00064f7c20783df038e543c1cf807108164a1c0b184731ed640ec80a8fbd063a10ba1efc71d081e429c2e0804b00064f7c038840b07be11ce0e58473157e588c28b87bd153e298cb358aa0881f191431293ce87bf01c41ef8211149a3e1412782411f5e3ddc312847f081d102e33090a916921f6c5c443df8f023daa171c6d7136507d671e950f0561072e28d851f19ad047652a842f185e48fa025c5c127be0474038817d0d2a1c7480c8003012e07d41e583df15022a0c18292310f6e1efc90e881d2a56012c26882e314ca297c5338a690a2e1abc0e58c6a85c72a0c1718ac880972a7c5318aa31182012a1efd3df023a1c7403880030d2a40640be81f50796087c09b8cd70a3e444c7de43cb8422085465990a883eb087c34a840f1ed63da47a485091eda12c402f83cb07923af435894ac80bf12c498986231109000e9ef81472bae27349f3898f0006308c02f84770062241a001c1c727be051c0cf81d30d2a1c7420580710256406408e81f5081e000c03d8c591cce133c34486cd0c2a188c1ef4479929e2a0a0fac3af03e9000e9ef81472472047434a871d203204ac03880030b82103a001c6950e3a102c0018146881f084410a8b8916a624ac5b8440b828e505c46b907287bf11cc35783032b9e1ef43db88470f861ccc1ef840b2316349428f8acc88172b1428f8d1a87bf0c0c35782310cfa16841918155158d069e10882151729000e0e3819107420ebc0d3819f207634748118efd1ff638f4001901a87b3025c3ed866919ad0ab67ec820d0482442c1574263855a535a058c21f1eb23dac0aa8b4880f3026433b407180e21c7485340719a1a071c03c83d904c601c410680b104620f7ca8592652a1222042058ab3081e0ebc23c440b9a1a01e41ec826300e20834058823107be542c9329509110238747bb8f4b02d22aca058ca7508162f3c5f7863f01610f7e106807529f62fd411884891a0d01c60388d0c81970854058c6191d6901c60659239038e098c1d780710162071c03c80cb04c61a5497686c70b62336c89a40cb838e01e405883d904c64b5c55983a1091e0eac0658b27194604c4005809907be2df2065cb2b0c3208540988f491ed618440b4879d0195123e5948bf1194a340c098821500163d247b38099063a2dfc1138f5e89131864a864263a5ae1c7431286cd0d0e1224b6e865f038e537455994ff07ee01e4478814701620ebc8ac831f00ee08fc451826316fd122655981c72a1201e447881470c4a0ebc96b92b50cd90f6638e83d904e7189413986cc87b30f642e0821e87b30f640388d0c87b3))) (q (ReplayFast.packedGroup 6 0x3cba05dc08901061294210872d1e7e0924783400f810602240d1835b2b920a6c77d82971e32003c79a8089010609341278e1708523cfa007c9a50106022479d82411e0e55640c189a50176031406080c30112020c0cf926900163b7c0b3800e83470d6cae4829b052e021404181a31dd63b940df955904823b9a0dfc1db03aa0d6c38d82690ee644940df41a3830e068a0dfd08f0459068e2a093530e360d6c76d822c80c7060438d853703fe068c9bb82550b324dbc0ed81bf00c645044d2853b14065c3ca4395d6837f14dc0ed871b26de166437788d904de140c0df96f9035e00840279364837f020c0df800b0a7e02240418f3b1e723cc42728465136909be37785370112020cb6b94510a7e002c79d84e504de23140b393ff1dbd09be478864a84ab068c0ff88d90e36132c26181d50b1e09bc12a945d07fe20b212ac1a326ee07fc4e285530102163c9cb86ef010a09544d389ed2b2a261a137c06322822d9c15441a391b214dc0d1826e855328c40428083010e3ba44d291312a063b9c77b85e70bc23bbc2108ef48347130c04095c90e361a540428083010e163ca6b81a31d3a4e5c7798ee9134a0b6c8dd8eed1dee1bd4524426fab920d54518871b0d2a021404180870b324dbc0ed94d703463ba44d2801522623bdc77385e7145a3bba0ffc45b0e361a5415686ef0c8a2f340ff826f055223820ffc6ef03fe24b2156c71b0d2a020cae4949729ae41c44708b1d001604dc4f142a9826e06544928981273a020c04381370f5e06544ca426f940e28a212ad5c90e3624b40ff8019030e54cca97864b2bea46ec48b893083030604521822f8a6e000a116c6952b92235c9bb89e30aa627120ffd39d13ba07fc4ec421386a22f7a0ffc083010e4f1c3d591bc832b4ec4a9541818302290c0ca88cf032a07fc38e8695045a084c89b88a68427084c0ff422d86a21c742a89377239a23140428083027249e43c6881b27d6232a0cac71d0d2a08b426f809726ee44dc11781951246242cb6f88f2832b02140418133032a1e3440d93eb0cee256a117c085010625849c1890e845b28740ff83510e3a1a541168213239908b6041809712aa4ddc33b91371209084e9bb85510a9e27142e081f3042508162a8854f120107fe0ff8085010e287448e8999147215449bf863d0c7608bc4a041ff8e3a1a541ac86f1143a26649bb854f2a5627143e8864510b60e8a0c0ca1d148607fc102891d0aa24ddc11681812c4225320c0c1ff040a247411680852a561f4c3c88181116508b648e855126ee020c33b9621117254ac3e7919d2d4d084e3228910840b07fc35886950e32021404183590de24ddc2a7809709aa3f444e28edd0762081c10282131506234c4598f4711b5084e0428087042625344b382172b09084e042808302aa27dc4c68f4713f908160428083010e3ecc37b8ed883ff07fc9bb854f0aa20814109885d0faa54ac116822f8b822712116c92907622492109c719042624a476e8939278e24f2109d61f0b8226f49e389c0840b24042e088ec83ff1a5438c9137123a0214af29621115a2494af8818083fb3e047eb81651cf1077e89180008397499c15c41c7806e3edca734153ace2088a0a7d10d022904ee4f4961b02365ae2078ca5504262932077cd8f0de102c60e285a280e32e144db8b7c80bf44749a840038e3a429c001405583f24d2a001c13b247201c409d8055270e10a421d8435267202c40fe81ff0396488c95b800300be077c0058f591f563ddc7d08fa30e9e020c0a98155029e03c4233804709220ee45ea822d045e1ca202fc1c7027601549c38435256e000c38e869500be0e841d792b50202074c8d58015226e0abca7f864a80bf0dd402ac1c7075e02c409d80550096071c0388003016207f409d81ff03960954077915700aa114438e802100be57cc30a82050d8e156400f92f124264adc04b869506b244dc2c392cb0c6e06bc073853d1c9a09bc788921f118d09ce5ab947916e9015609d871d04e61c740388003016204ec91181fd03fe072c12a805522ae007c11d92f11c5e03bc16092b72be60aa430a82050ab60acc1568155183d0b06211843b0d9a3bc49c94273885228b49c986cc84ab040409d41ff84aa4e1c09d81fd016201c453c8ad903fe097407780d317ae08f455f855b159e2a9411893f483ff000c058813b03fa01c408081ff01df0154077425d959e1864564425583fa01c405880030c2a18940ffc25d05ca2b2209dc13b0c4a01c400180b103fa04ec30a809704e60b042ce82e504aa1344a8b81ff102e1b74b1e8d0e84ab07f4001813b0c2a09cc12a82c085cb3a640ff8aa485832b240fe8cdf038e01c400180b103fa04ec30a82050d8e025c20494790ab2156c62596c31a8509ce00181fd0276185412e420599ae32bc26882051a3632b455d8215026e1032102ccaf012e1aac0ff8ab917f6545c1818155046240720ffc0972c022124425881d0f82545c1848a7882771c740e38003016207f409d81ff08be0ebc130413b8e3a02c4001813b03ff0b9411e955b088d04ee038800301620ca4102831f270e1c7436681fd04c207fc16091d528e641cc4508e2324ca25240f681fb073e105caad845127a238d473184a9154a0c7451a82732bfa04ec0978ea721225024928439f84c2475471184471eb628b455280d50a2e) (q (ReplayFast.packedGroup 6 0x113c00081291d2a4b5c7f480670006276c13c8f2b007603b451982f305e20e948618085059606e443081810322074c04d8d390e92123403441819e564b448b990ef0cce0aec8798419083e12846918af6821f003c0018433219a0d5c38e92d71fd2019c4868279089e4ad491c92b70872000481b8f9722223cac21390e503de043c86b935107724a22094c18105e63a541ab871d121a113c477868b25ae3fa456781651f2e0e94aed8a7102520a4c9a98787176506061ab871d121a113c519417b8ae64c1c38841099816347c6838b950a3a19c2062c6b1065602ee06280190e321ad422783b5020e1ac4343867f0d161a2490c86f105f24a6432282d105ae556c9fb8181017603748ea85d10b9a105420840bb9a8e02ec8ea85cd082a0aea05dc64501761164539817a817700040848d4701762b5c28f802122ae060c0ca83eb0bad065632285cb051e13f20c1c53920dd0606322800102ae03746a38231183905ee6a386450002105422c85a505764e642e58f2282af4754839842a827330f418a40c5818a1c6435a844f0d62189c8d092d72bb5031600c87190d6a113c00086b10d3619fc34580c5117e44dc31b862702ae26dc422813917de301c5d8861b0db63dd4406957116923b545e941579a8e30349aa8bb8818b006438c86b5089e00041da86b102ae351c0848c0d17ee186410a80c5239a189c8be903682af006408387190d6a26dc09c8bef180e2bc458683c30a3a186c0fb855917c21c44a7a83bb05ae497209ccd1b04622fea062cbe92c96247c18d40bb82ba2fda044d14b07a5021e87785e321a90216725892e8107025c4a7408180324aaa03fccdd1b39018ead0862c801f003c03191750679018e031800f136e28a2031c8730f721e2c4b980632d4e2502031c00f010a020cb118963041a04ac1e9811b299e247493c89e2801f06044d78063001e2502031c21105da020c04382890f621f8c929400f80fe290c0078181010a020c04080c500c61c5405d815712fe0d4c04489a724f204e49754157810202ec2a893771486018c38a80c500fe1a540cc878d0f261e448ce883f0fca258c4c9839502560d7caf08559239614549e49391130d02ee52180630e2a0064062808100fe02140418c4506a6055c3df879124f2335c05d96791372066a0abc0bb12c5018e062808100c6290c0bd8a250e36055a0bdc0830cee239a062c063018a29220abc07f00c6268c1a9808114861a54ae48ecb26ee155c4e540c58032258452187150d62020403f8695030215449bb9391131a25fc0cc878b1506147c475408180fe018c521800f124623e400c871506a6243c0408089a39a59e410293768103060400788fd00c6248c00c890f14861c54358890526c6229a03fc07f00c6290c0448081018a28949ec812b032903160ca80bb803204c446740818112021404180bb0032020466b40bb80c60214041808113d90226af8819881031e24a95407f801e2472031ca3900fe018ca95899880ff018c04480870fa2216c9e39581146226645148a43010a021c3238e53041a5612031c06314720d4c03f89c5148602040078089010e24742ab93b51d2628a2040c71b143901fe00782050dae01fc48e81990f261b8a03fc63b1389018e52183530c92572403f84dd09b6018a03fc6f300fe020452183530c925724187818d1e36399a040c07f0ab2290c1a986492b921bcc040809700c611541f38af9250902060078089010e287451c865100c61e4c9da883f145205ec2c2407f94860d4c32495c92c06150c22a80639486003c0408089010e247450e8a390ca215443c793b510b628a4ac08ea300fd003e5218181001e018a036c13719ad018e0368063022901b60368085010e02ec52489af13320ce43538a04817701b450e8a490ab62812036c08100da5b9405d95e12c524c240ab40bb817601b403180c51f3603ecaa68772818b1c543589080817701b429f95e12aa207241c2406d80c61c5435880850112021c0369081200501b603181a10e2a1ac40448083010e4204787406380c602040368187134a0314a4c96bd017614d49ed40bb8102061c4d280c5012e02042c38187134a4ddcaeb970f017503160c381f30762114c06092cb01770d6c0c3858718f61514a0b869105723b3ca4f406d86b61a54036809701761c549bb86f08177018c0428083010e26bc05d8ee907163bb452483631331030e1ad82b7056a505c73f406d80c601b405d80c1a9ea0714908406d89aa1a543588715275a081c7cd94610a7e223a031c35b0d2a02140448087015e0684031871500da1bc414f93772006025c4c296e516324014a9d9001025611940ca898080db020434a81a100c61c5405180a906b6469ca4b806d053e15cc1a5838101d101fe1078a3080c7287452489af010a021c03f81a1015e29244e280a301520204044806d13fe28e42ac81c70c7659b426d8a310a92188c03140bb943a02140438187135e292403fc99927820d8c50287d50df5018eafa8985078e564a007c063001e1c6c1ad95c903aa45049ec822c801f1a5438d88d70106021c0078f9b28c257d4786853f1e264d6476c850f1409003e1ad871b001e14cc116400f83462694044808306b6572414d8efb052e3c6438d80811e76003c79e8599257a4abc0ea90851e8202ec79a850704823c1c100807f046a) (ReplayFast.packedGroup 6 0xed40fe837d0e12091c8f588ab000a05ea07cca7902ba2acc5668abb154208e4562402581d6000c34a87192bc25544a1483a113b6185421b8025047a10f411a80f90a6a063c7d6917314f25b94682815d1566087c1318843159a2aec5508239926e2a5207cc0f92bc108d6af083a113b610c40014025ac52000caf083a113b650a41ce955101d61ac438c823d125e10f411a8eab2dca12cc31284312a5a00044ed84370d2a1bc432582790472180c0fe8581048e34147458e311d120aac0128e1284734d4c2a34235ac52554407580d50cc503ae07582392bc105b6b3f909c81d71ac438c80eb04721c32075ccb702da47bc0168d9d0d623c9401a8695018e14f400195192ab216342ac851520f2196c53d8605286e03ac7508101055e162ca1d8097046a110c1ea88c7051105b600190790d621c6411c91ab02da50dc79280eb02023c7436591cf028e03fa0b6c16d1e3908e61d08f1c843b087c153400583223414000821f2a1609e413194171e46087415f82471d1a3a5c745811f0009087673c8f1703fa4a520bdc1471c42047c4524139843e3412084d1ab01f30e841e040bb823202ec36140c98192148cb7a40c581f2084444c40bb90e61ee409c4095812e005cb4e85b880f70ebc05d403d802e2cd40fb8cde807700ec04a8019136e00f408c8c33041a59d403d96f6807b00ec00c89b7047200f44be810906ae15d42b987190c9259e4a37958b17a2409436088730f72031410692d50572029c80b91e2821300ec00c89b7021103169188fa7176102561ac8989007a15d42b986b90e32025481281d9018902560ec809506b2262401e85730d721c64062d017171902561ac898905ea0314792407b9f4e025201ec239007a01ec4db803b003205ec0ba94f5051e250c10e428f812e005c619820d1af230245788a9717c229643ca417b847200f403d803b136e501400b8019051e1a2433f869b02321af4439817b186659d410682a126f905ee3e6807b00321c644a1821d0a8644dc31b8c4b232e518c1af809702f64d4ca9d428f847200f403d89b70076006438c870f2b760d7c14782a912862bf2154d405002e006475283bb012e0464a7d8ce2851f005c6199675051e0834150cd79012b2964604407b8e32273c4a186830cfe3e1c2a2870f2b76405c1799403080a554a01ec239007626dc00c8719012a00f41ac821d02ea01ec5b4864b2746562c04b870f06be0a3ea0286e30faa005c7329197176101ee11c803d051e3e1c1ac80950e3201ec31b958b03b23aaa03dc03d047226dc01d9405002e006438c807b27460a8203dc03d051e150c23b807a851f08e401d89b7280a005c00c8719227218dc154421d8e32151429485470d1212bc57e870e807b00ec0ff8239136e00eca02801700325a74154854502ea150c225828f0c9a00f465b8ca102321af49be8873161a0b1410e87cd10ae0cec5c8862c851f26dc01d80190472501400b87190e223f4c4be811906be338c35e8b0d066e087201ec019007626dc00b8239280a5a741548719007a0a3a154c4d50543025c2dc403d84720dfc2a293e500765a744db80190472501400b897d15ea00f2147c8930e1e198c344817a84730dec1a783510d720cac0628a0e81f318f42f896b281033e9c900403b80761c6434b80f9226e005c11c86b90102173400c85390d724fba082d5f51de103e611c8781002e08e435c808100760834acb403b87a60fbc34b83d30e32191411c86b9010200642ec868d0d0e16ac2d38f87051e03e43878fd524b60f4c32285d90d0e1c642d385ab1dba051c35c8ad5064210bc01d40f9939e0e641cd93b7150e341407c8104851f006429c42398d2e1c6426a9219051e0f4c17d83a707f23b74a678ed10c8a4c0c34385ab20ae10dc24596892d2a034c11c937b07323412147d2190d2e006438c828f06a20dec7ff85d1278604548c0428f851e0a4e1f993c2851f0a3c76e921923aa4d4c2c5428face64864432415789aa47548398157217a162a144c09719ae32f4529964884df0d9c9414181842e060212ac6af02aa1f0c4108f832e3a144a11ac675135227bcb158a80845b0174acf422189ae4b72103d23115fd08163488301115e14020ffc21f186507d6322952680d346c43358675242d003e007806883e7003ca2641eb801e1cd20eac00f0e4907260078722838b003c3af41bf801e497a0d1c00f0e5506861eb82150c7e0e3c33c867b0b8e56dc110419baa1207d20ccc211215906567d2822a830718941f797390d0e1b4a0c0c6411a2104a6299800282233394150410f826e206204dc09b04fe0a046e9409b9b4609f46d2408587920f44309403b8a7207aa009c90d0e3a0d5c009844f14661a54009803b054a4d0201dc3570e3a24342278a708027021401d88ef0d16000c486871d13b61a541ab8279020210cc96b844f256a48e421c853510c2109c08782f1074a044446b9137052e197c1a3801301361dcc7918a9518562f5465c8ca51dfe32b204dc65f0002026c1228a7d05ce3052088c00122e6199c00988a5048a3d92087c10122ae4ad41ab83b5055e04449139206813731248678f2d21ce2b9c86c4085a56e243438e8357089e29c41518a328077243438e8357021e113c01d83a5146500ee01d83570e3a2434087844f076a0a8c538403b801e0d5c38e890d021e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d46d9405f8d2a1a5c04d804501fa0e4410f803f0036110c2fb805f000e006c90a85dd08821454049824d1b6d024e161824d1b5e35546d6810b03e61fec3fb87311062204c177865729fa2b943218092813700fc01685f91ae609340e58db4808b00fc01685dd00361a5c34a80451ae617dc6ba809b026a10c46ae8d6f042a04646a0409b9ada0b0c6b5849101ee354c6b48441021607cc28a87fb0fee20c440986570caa53f4572863b012711942af88c6808b00fc022824d039636ba022c01b008a017c24880070036485401f85dd0d2e1bb437286eb049a06646d48de900aa04949798d8101de04c40ad405f8d2a0cac6f64045800e1bb43758135195500fe016801b000e1bb43758de51bbe17e46ed805f1956001c00d85dd005a358c6f285f91bb617dc6f38ddf007e35f402f8da50d2e1a5407e8b9701ba116c10880931bb238646ee929123261fd46e987a50089024e07a810b0fee204c25d403f800e37946ef80f500be369401f86970dda1a543758093057203f45cb80dd08b6122c2188de1013e38f404d409f813e391c3a685210299017e00386970d2a04d47308055043e376401c8d7d04f2017a016c0070d2e1bb4375817b000e00b40768d62826b0184730402d84a6001c34b86ed0dd6093c0bd8d5c8037001c016801b026a358c1278d5c826b006c129802d0036001c076c2511b49009e34b86810cfe1a5430491a08037006c21b828e80371a0c076801b005a001c0138135049a03ca09ac0071b4a045e1238da081e7090c6dd4027805a009c00d82a101e608048f840f385be10b400386ed0dd60ac413186970d2a1bac0e18ea1172e06cc07e40ed8946129c2a1401b805a35740038d63121200b46ae80070d2e1bb434a86eb01da13146b28e3d0562006c19340ed805a35740398d6e804f009c07684371ae503b6013800701da10dc07940ed804e00b421b8db4804f00b4131828904e6001c15380271ac635cc6b38d6b085a35a41208d5f0bee35d40768d71037a1bd403985790ac903b62c78072804f0a240038027049a376a013c007004e10b4079402784e60a241538007088a009c1268dd8804f1774003824d1bae090c6dd85f71bce045c07680271b1a382c09a858f0a0e378a08bc2cf093e001c0f992f3037205ac6cc8d8d022e498a153c0071ade09346f04289805a108414442a19b6a001c079c24d1bc903b600380f301da35f2139c02d000e09cc34b86950c4d0a3e0168289800e09ce6b98de504df09346da4239800e092c1248d62846b1a5434c82088397001c34b86ed0dd605ee0fc8e3d011f522c10f402d8d2a0cac0168de900c2001c34b86ed0d321bac10f8cb126c2100423e81ca805b001c34b86951baa35940168df30c4e108421b85dd1bd637bc04782470001023e0038dd501e61bb437286eb274a04946fa80ef093e05ac979402d800e094c6ea401b99362e5a003c0070036023c016808b28da515a092c05d1cc101ce34b86950d322c8c10a8bd11a11001e37686e50d321bac003814700e60ebc3c080ee80e7041c9394007800e05ec11a8191020e1a54926832f18e607a43b38df500e6360458b8e430486491400040738d2a0cbc30a86970d3201cc6f7823915ae049494a943d04222782039c579084a10dc218858d264e37b40398de884731bb437286eb02d205ac6cd816101dd05ee34a8699075e05ea11ac6ed0d2a1a6495c8435087a10a421d9239256e06bc9ac8d89046a08e41d792e71bdd08e634a832f2da239146628dee846b1a5c854417b83ba4b9c72e4007800e066400b8df2800f001c92683af03a605ea0ccc6950655001e34a81070d2e06645cb800701d20bf434a8ad70d2e1a0433f86ed0dca1a6437583af1be646846788413026e183c077934306e5066634a8ad7020e1a5c37686e50d321bac0cc800705fa0ebc6d48cf12a1608e2003c6810cfe039c178800704690666083819884c71a541958da884c3183c8d041998d2e1a0433f8695250e4a6417c8199000e46820d9c1b301b905ee34b86ed0dca1a5434c86eb028e05ea11cd417026e03ba11ac67f0d0a1bb4372869505aa0b4416b83470e1a33ec7608df683331a5c34a9374831f34ec3278d4282f741d4077417586c64a3a099c1332371056613786e282271774230410985ce40e207fc4ad259503e61ad919e81d70bdc80f40c7a4624c5a03dcfa7168a5bda01dc03b04cd012e4d986dd0669009600c800506f60d4438c80252d86012cacd837b0e320d4400283e2804b00141bd83510e320094738870d009701ec5c6402586f6566c1a8871907c5001634a80030d6200141bd8e412d8646ac1d7858d0a6a39c4805804b19ba031c3588e41028e000c36580fe800b000c012858d01d61ac434a8719000a18941e081090a6a4ce4a9683a1075e0eac32684b526ce0b74089954119ba587c89b80f904c2174422140f98b1a48e495b92b5035e05d404b815901f22a0c569819914d505666868c3f1a260c445c140f9987a09ccb1591131419001600180250b1a03ac3588695267224bc00283a10d9646acb96811301f24ad465881592a82110a07cc6b11e4a000c2c690790d2a1c641308101256e474400a836d226d00160758003267200942c6853513b6185407c8001084a10c421e84370d6224bc792952d0d2a1c64682821f1962542c1ab835d282e) (q (ReplayFast.packedGroup 6 0x50409f8a23211a00dc89f933d23a6249c18090bb0c9a1974a1b8fc123920294377848508960c5c01d87bd0f6e216c3e1809f09d234f4318409f8076345460c8f8306be1e6c0c2409b80e200ec84d807f2b6227a49ef83ed278604ac29894f30896026c05087dd013e56e2050cbb916025c0a04dc00700e2024e9ef85310c9245dc0f2407180fe56c404d969d01264f7c298838d0a2a02846a78d4100e234c40608551167d0306b348d511a2e02c641b91f5167d01c60388977171e466c5d340a180fe56c404d93df0a62024c28a89b7002e503cb4e88a88137024c03f812327be14c41f693c3116a19240f283572cf2026c0969337098e12fc20f843701422dec015918103e20adc178902514ae062c303409b87da4f7c29880930a3221d2049c09307da067c9e14093a7be14c4060407fa7be01fc21b809303ea189a049c3ed278605e4a7a807f27be14c421b809308a64b2c003807f07da4f0c9ef8437012611ec31384d5116a026c83b8621035a4ecc62786ff0459026e003857523be029c7f7407f89aa0fb49e1807f256e02842218a2d0135028626a83ed278611d404dc1790a9101fe9ef8531116a0fb404d81f50142070403f836a81374f7c1c6832b0a624b5c1f693c3234243347f4809b0076351c10e822702ba307204dc0072342135435b809b0cbe519446190d721e60aec2ff80010772343481b81ef02aa0512050c3ed20b210dc9d3409f8f7a25dc50483ad166d026e26a8a2d272a12c4a56409391fe189a047c215216501ce00b86c310e61ee47d3910f18362ba439c923c809300ecb7386bd10f2214c43988572b3a07dc59d8af316722d0448d83031af20d942d082330c9e39bcad38049025e13842f4838903de134c0d1923b04321e9c31e92550c6901964e98af280c304dc4eb877702dd00b618183670f75009e0038eca8037043c41b40078d32001c34a8208800f001c00d8695087a0cac6f7400780c2001c0138de11c0a01cc03080271c0a00b400d86970d0219fc34a9123133d009e00d86970d021bb43758433004e3b8c032821e804f006c2198439011e00b400d8427004d023e00d87991b6a37e470080071bca1bb4375848b05723614233828116d501860168061000e006c34b86810cfe1bb434a86eb011e10a43138613224636cc71e8211042a0ac45ca408f80c21a547028697234200b40038de11c0a006c340867f0c16448c039c24f1b650186030858d1cb5019e40a81c480c3006c030843900ce006c0308d9f1c06108c702802d1c0e37eca98808e80cf006c21d806180360184033843d005a006c34b8695084e37f4a9891a080cf018401680070dca006c3418e071bc2367c2cc8e031bfe37ec16184a100ce06ec07b8543085210740ea845b02090186016840300e654c40308e071b3e380c702808f8a1e177c68640618d2a1a6429c801b080610cc01680732a62001c37286eb0d2e1bb434a86990202023c95a92392342018422682d901e236d2047c02d000e37d46cd8df11bda37cc6f48dd5058606ec07b81ea80e7006c21e861500d600b400386e50cfe1c2c00d86970d2a1a647038de11aae367c2cc8e031bfe0b0c25080970376143c07b81bf1a0e345c5ed8ccd0e96271c0c081f701424adc6c1406583f64512030c69503ba0cba02fd2b7057100b60cc802c807f294c66b402d803600fc02f8061084e37cc0038dd500361a5c340867f0d2a4684016860e80c3017c6f980071baa006c6f780730492077c6d4405f80361a5434c843d255637ba01fc03f1bda193400d86e50d2a017c6f98429087a10d46f58def0b3237a42ac806115ae4e8495b8d8080c337bc34c803b173e334202fc0071baa006c34b869500be10cc6f482490002448c6d485bd002e350202fc0071baa00fc011801b0dca166408080b105c201161248000807f006c34b86810cfe1a5421d84231be6098400d843b1be6001c6ea802da246093c6d4401b80be00fc016801b008a023c03081991ac9018637580070dda1a5c10f948b03da007c15a8cb12a16177434a869900ca485412982471b92373c0008db900c211c41978d8b02d605946e58d97086210941d092691b8637146e08dcd0922042c0de951080c30af46e782790bba1a5c34a869900c2370c667873f0e8e1e8c3f9881504ca042c6e285f5084a37446e594fd15ca04646788d41126e345a030c6970d32106c70c8e491b8a371c057929102961ff40308d8a811f001c0cc8dd480c31d1c8d4405f805a006c00386970d2a017c10f81fb24c209e49b0803900c201740478ddf1ac636ec6be8dd91b1a08e49a884671bca3fdc7238ddb02d610946f0408f80be07ec9b0805d00c200e434b821f04f2498401f802d00361a540478253048e37246bd8dc31b16373c9a884670ea63fdc72388151b8a05aca7e85f5084a381a047c01b00be49840fd936100c200e434b821f04f200fc01686951ada357c6ac8d6904724d442338d730ea63fdc40a8d6b29fa17d46ba405f805a0116022805f022e357202fc24d121101160038d6301e6369201fc02d000e1a5c34a8627234235cc6f282471b9d00b600386970d2a00b431391a1047e35cc6f2826f000e1a5c37686eb03f2023a016c6970136011410f802d034e3572016c02d0136011401f805f0d2e087c04985f704dd024e34b821f0d0219fc3048431049a) (ReplayFast.packedGroup 6 0x6ac08d809306aa061c74980f30ae615d438187010dfe4aa41a5834904b209a434883010d1e03a42a480a3089657d450181af2b12159c0958209041a0c642d0960881e7061c1aa953318f61514048868d079e191c0e38ea32a8a176204fc0f3015e0d6c3248187035e164404f854509f241da0fbc6f302ae01bc070c0e10375064638f8c0f0197032c09f91a1041208b409481f70321032e11681ff041204a406541918b3a06420cec41525f200cc01087a882f705ec0ee81ac832328f4040417b83220d44094817b17be0cac10f81a71eca015c0a3417b832208d400c81290112258c3df8791033a064411a820112c646740bd80992e061b5c0c7417b969605ea094c1dd0f02077409481de82a3147c2ad836702a1075e1a881d684c30e9498d422187d6088211cc0cf076102f60b280bc836f15340db423786a64cea0f1c64703c508d611b8057046908de0d98557035908d608c8555035908ce70d824b1ebd02de10b92310f7a1edc42d921d060a02da0a7c3050606053a0a6c64901dd005e00b814c845b005c6a040b1802e02c210ec01715ad01be00b806e8433005c14c4213802e321202dc01700b5082600b8d46836b005c0da4201802e5ada0ffc0171dc107de00b91b283eb005c75741f3802e317a0f7c017223507b600b934883d7005cab741df802e1dc20eac0171d81072e00b8cfa838b005c6a741c3802e5ae20e0c017148906fe00b8d16837b005c61441bb802e324a0dcc01716d906ce00b8cbe835b005c59f41ab802e352a0d4c0171795068e00b8b8e8333005c5b2418f802e2e9a0c4c0171a61061600b8c9682ff005c6a8417b802e330a0adc01716b1055e00b8c5a829f005c5dc413b802e2e1208cc01719e1032600b84ef13d1031e00b961a818b04dcadc40bb802e05fcb558d40812b5a4c0744093802e04ea044c0171839020600b8ba280f719141f4830680e7063c69b4069996a153c68f406589c60612024c231183d010e71e823b2106536a01ecb9b05da322a01dcc4b06de302a00bc04904ce053c01e803b002e1ae41f9805707a60834032806902321adc63288730f7201cc1028043255a188450a809280d300f4024805707a608340a7801700d2045405d4069807a012402b81aa80cb00f4024805707a6019403496d90dde1b141f982c7035101a60328049007a015c1e986c502ad01960a7803b007a012436283f304ce04540e98874809300f40a7804900f6191c893820d012e005c0348d790e722f9c11b811b00c901ee01e8049029e169c0448119041a56c404b807a8093053c04b803b002e020462c80c50092557c5f14049812a116c01d814f007a005c02440c5812a116c01d8081029e00f400b80c50093046c0bd8c6510e61ee402440c5802e319443c887110a61f0c0638b9d018a2d3472b8ba4818f3164b738097002e031c62a923d2d761cec60b40c7812e031a04ac03b0102053c04a803c818f18f45f140c596b623a45a14095802e31944398c59012e1ee40634081829e025c01e80170102025408d83d3041a06246bc8738812b005c01d814f007a319443987b902f6025c06283d3041a02540c440c5802e00ec0a78c6510e61ee40bd845b0093005c024852302b502060a7803b002e319443987b9022a025c00b8199107a0324062808083331ee436b81ac8313005c034417b97ce005c01d8c6510f2214c7c48ceb263e339a063c3d3041a031c41e414f91ba062402b803b02f6053cb5d8199034621cc3dc883d035b19d436c96b11741068e00b8a8c8333005c0cc88730d7e1a8c56f41998dbe5aec5a091f919e5062647d803c82f7099c0a78017246a21cc3dc803d02f60c6c10682111866084c7f9417b91ba00f409586650f01053e4bd803c812b11b418d403d807a053c0bd403d812a04644db803c829f068c4db8d3b012a053c13389b7166a005c91a8873027e3fc465a414f831202544db8b350076005c91a887b107604648bd91ca812b099c0ee89b704ce00eca07814f1936015c04a414f936e34ec4db8017034648d4438911f10f2214c133803b0d724e3c0cc88e9189634dc0a7835f22f6471a0a7c187036222fc0a786910d161a3c8f793af24fa4b2a0d1c03b136e350a0ccc9b7246a21c488f8c0b22f64b220c4c9b71a3d02060648080830b3ee41c98c6e8303070c76792be82f7015c0ff4179a5322d54393415b98fa2cc20a6ccf10f2e32fa0a5d32b1f0505160a282872d2105163708285033a1e343c8919d0fca0c6c0c48396828320f4371894f0fbe1f542f2413f8c92029209ac8a104a6093c8ee8e1a800f001c4a24131800e4a9a097c007226d04b60039494824b001c1694123800e2f1a08bc0072b89042e00389ce820b001c89f40f5800e4062079c007201903c6003839a81df001c97040ed800e44ba06ec00711ad03060039242814b001c78540a1800e201a04fc0070b2d026e00386f08127001c349407fa9865c0c5a440579e2a015a038c6af1d75015e1f688b527be4f0c298807f024601c404d809f01423edc02b809303ca22d488c959b226632dc7e08f5c814301c41f693c300fe026c04f93372b620284049c00700fe01c404d809f0125028607e9401196e09c204fc00709aa0fb49e188b5028204fc1fd933c8137001c03f95b100e200ec4f493df071a1ad409183ed278604ac26a88b50136))) (q (ReplayFast.packedGroup 6 0x13b4a3b83da816333749b340a5837e046400c8097043a19a40444099813215e40528097002e0c1408c81bf2c560872056d187010102960d980990a9e005c06395b9129e04ac9e183f3042a08b204cc019031100962b98542802f005c0ab81b3004a026400c80a28133029417b8081035a084414880992c4e369a052c02503dd005e0ab81ab014a005c11a86d9018e0512052c01703bd02767278fbb02ca3d92042d48b03f200a203dc0d700f60de41a9818b069606ac072825901a2075c186868f0d2200ac00b82350a92112c35d93b5045901ee06b835300f60bc41bb8269015a0ac203dc07b010a02c406b80a5015a02cc04e85490a860d0c2b48ea1055d027606b80a5025204fc00b844b01d20abc9ae83a122820272074c0d709de06ac116812904b24dc442c9569011102ce03d808501ae13bc0658353027e1a2434680b3251a1504afa9563069902ce26a80d700f6029404280b1015a04a405992251562151c1a183a1079a0abc95b809c8167029405684ef019604fc293868d0d12005c06a85690a8e0d0c15780b3003e47bc20986128163035c052829704c24fda042c0d709de032c09f86910d161a3c0429025024a15a42a1928d2bea184a042c68b0d22035c27780cb014a04fc00b80a1015a0d0405d8549251a0212056c32b0e4d01ee00b80d700f61a2c3478117015a05fc06380b10d2202840a6817d01f605dc074417d818e1a3c3458691204a04940a68177846a150c2ac927d02f9053611681ab046a112c94695f50c26075484440bb8176152208bc14d022e05dc063414d804201ec348801702ee03ec07480b308ae053415740fb835602c4116818101f60aba0c0c691002e08d412c834504cd045e01080d700f605fc187868b0d22005c8128457046a150c2ac811702fb07840ea8ec682ef01ec34880d706a6192405684550a92150c1a282b114820f8496940ad804e1924187869106a63edc0f880ad204a0adc229814d868a1522078c235011207acb8140b18d1e0c3418786ba80f7035c00b823506a605fc36b81ab035a0624058822d0c8e01ec063886d2c22216c44a93fb224e082203dc64706a601ec74980a701e240949fb949f08a609ac14a818d07fa4d5a053c353057207c4053818d09ba03a42298548816306fc00b86d7035a06ac31c96110162087206bc01701ad0516b818088826308d40d681bb028a0622096cf27200e064c7c8411781ce028416640ef8fce0e5a06dc0810366155c10080db29860a4409481ee81b71b5c00c817e8133026417b81ef1afe0a4206cc21d02ae01bc0df808902fa0e1c1968e9a81af06ec0bf81ad011256a410e40cd83d6225a05dd70f0a8902560518095013e02ea04ac117012902ee00b864b005d02bea6184e7077902a626a94f50a9213f42b496bc813f1b9c00b80ba805f061c04f80a9019a035c06c80db005e045c4ea40a981460d5404d80a90b221512054c0a30152005c1aa8691069a5a141368e9c8153045c1aa809f01ca15a42a2869127b9028e00b8114813f005c1aa80ef0229025600b80fc8123022410a93cc802f061c04a8057013e0d5404a80af035e04ac00b809101ba1c0c324814d0702098c11681ab0c721b640da818100ba06c204fc09506aa024400b837b029a526204ac0950146027c00b80910ae6061c00b837b2d8e0e046ce8707070606ac131822d015203a47b884d50202152450195f52e1e110c0968615067e0abc106918b2906081204ac01701220dec051835f04c602540d540a981162c3a051c019002d027e00b8019002e02441bd835f0356098ca8d8095845a06ec04b86d90c724a3a048c091013e4aa413480a3012a005c2b98f7081470d5434581870691025600b870f012a1c4a04fc09104d2096495481ab002e098c1168355013e061c1a4869106021a2c2a285490e1a15cc2ba844b0dce03a49b880a310b20ae40d7919d0625027e0c3809504c608b40d586390b3e024412c864d0c5e21648ce835506920c0404d829f2ba9025600b83550e02061c1a486910a8902461aa8cba802f061c131822d06aa027c04a81af02560244a998c7b29ea15146118a4b0d121a4409881ab2bea167c22085150886185400b40918122077401780a903b605da054c35506960d2413486911d3a15a42a240958122077401783550152028c0d88569038e15b404a41c78122077401780a90362028c0bb41b198f6151426d81c682ef02440ee8263013e07fc2b481d104ca05fa04fc09f01230d54048864901ea1c841d9918d02ed0246131822d0356167c0c3817f126609c41af80912a6615242ac84cf12da0c0c044409184e20d7c0c3823703620764131822d03ea06ac0bf844b012257d4946961d16f6082422b84ad04de31ec344868d038e528c3094271846e098c11681f50356061c0bf835506921a442a4854504de112c2ac966d041108de0c38355046e0d24348854901fe151211bc263045a07d40c3817f04ca0cfc11b426586be06ac0c38355069a1a44345868f0a92151422595f504ca4accb0e82df0c260822137c1b106aa15242a295f5251a5c3c25680350b5a598c5df417783a6061c0d881d902ee03a4229953284cf152422593b484cb0d545f9834a84c7098c132835501e63a4c2c8872084cb098c1aa818701e63a4c13284ad0a921a441d4834884cb03cc0ee92ca84c7) (q (ReplayFast.packedGroup 6 0x25c04489db0122025410a809f18f234640168bf4813f02646378c952dbe2f2204cca0b19e605445f3409599be341c6658d4280d30034044861500d2024c29a915c80d3003430a89db0c3223c402b8d4322f6341c6438cb500d21b5c0a8851f0902231a049c00d13b635246458d0d02a23042048c00d0d661b3c373915d0b4e532c20c860f0506568a044c00d190618544ed8d3319fa3004181836702aa052c127896481033fac878850921d901ee55d8ad10ab63432035cd0d17fa156c60a406387ea2f2202dc00100b6091ca0e8425023d016e84f843d03f9013637a90a0808f38c4745811f005f142c68640199d0e40a41269094802f18645e2400d802e0064017800d03820892006c047001a006400b802f009a1bcc0f14047801a00bc02686f3011100be031802f008e02040d6821101b5011e01780630132005c0068019010205fc36b83f3278604ac098402f802e0064017819f052500be031801709aa0264a7a85490176115c50192cd09f9006603581ff003200bc11a800d014a035c06c402f80b6011c017804c80d70034052807b00d5022606b81ec80f7006403d808901f20132044c095014a00340c281f7012a00340de8305014a061463c822d0332085c10e83150f6e1f0c2fe81a880f702540ab406b8032035c031823503fe055c11680a503e6219c8ce8e8280c7015c00b405b814a003406b8156809b02940bf4047801a06ea00cc0fd001b005c04f8017001a1c7c00c8351008e59e40ee84d50a62410ca2f80a9031a050a023c00d02f6006610e81ab003202040bf81bf02ae0c2c0444019802e1354006812909de06ac1168017042a42c4b3d400d8032005c26a8057043a003410081ab029e0134095850107aa0fcc11691090432085c0ad813b03463bfc0c7400d802e1354023812b0a020f5402b800d0d8a07fc11681ab0426167c00c81f3042a45aa026c14f03e6084c8d74047802e015c1098017001a006402b86c503fe053c0f991ae808301bc3b94019802e015c06381c50082028c11a86e30f82022418181c100310106051823502fe020404486d703860efa006c047002e024c052800d0322191c10481d500b6561c00b83f30356168402b80c7038a100c0208615084a17a4026884e80b7005c516805a809b005c26b84631079011e04980a5001a005c1f992ad00ae191c1ab93c31d26011c4b4807b07ca09da023c093014a003400b83f309aa4f0c02b80c703aa06ac956820d0436011c05d808d2491011e09582090b42005c04982210896018a006c209001a0294049801707e6185432f802300ae01342eb85db0d1a1a3c31085ab0b521bbc280806b11064ac419582ba801b02940ea80a50cbe005c0528093001a011c02b882f0cc9011e00b805707e6011c26a93c3017606944684047802e0fcc02b802109ae02d405c80d117ae028c280944129e90036006801700ae024c1f9804d008e1094035807789ae13f2035d5f5002e016e9899394809b0294839947323aa005c04983f309aa4f0c35b8104808f005c02b8201014a024c023818f027606e426a92a1032e068a023c209002e024c0d585a1001a015c10080a50082011c317885910ba21443d985eb009a016c108828a80b7005c04981ab0412015c10083f30502024481e8469252d01360d5801700ae0804317885d0f663c0414682411e3d011e1f985b309be096412d80471e023ccc79b804d04f601ac1dc83dd1e3e1fac94392990fe6072408680771e861274203850f02be265a023c3f30b66137c13f827d207a4104813804700d60ee4943929907ba1fac3f981c9021a016c8248763209601de769857680b7137c29884370aee057c822904b1f7e143c24c400d802e015c100809307e6029410481ab0cbe07542d08077001a016c2eb904d0d1a1884280823529c62684040827f1e89003600b805723aa02b485a929905fe116400681b2815b43e400b8057015a11648828091001a11749e891068123024400b40ad802e015c07380d501ca4de484980ad27a244940068f4504fa06e2056d2f1088501de00b83f303aa197c87c80572bea441403b91d5082a1294883845d036501de00b83f303aa197c02d957f033a109c94c8076814b027c00b4093802e024c04fc0570131024e0bf86d701964684116801703120ba4048c057036501be07191c2804f1a9c9f994808033581403d4017814a02440138019002e062404b811900de1b5c444881d037e07ac9f5402782ae046401381ad0db601bc5844027802e009c1168157012e01bc10a894e804f01bc0488157002e025c08d86db0dc61f0405640178122005c38f81190126055c013817a8127077411a8093037d024600b811900de02640bf86d7012207740c481b7037d024603780f0802f005c11a806f03d606ac36c8144805f1b5c0ba4019813e00ba00bc06f00320cc4017809f0356005c36c8119037602240bf81b30aa6056200cc1190032072c0a78091037639d40404091837600640e5815700de03840d98553019100660ab86db00de006406680910459033604481bb0132046c04086db0281006600c809681931b6c9474093a8f20872037c0c700de06fc0498119031202240f5963080df06ac31e81bf0102024c06480e902ae00640bf806f0d4e03ec37c8629019903ee0dd9053113503a606b8717004d0296052817e8167) (ReplayFast.packedGroup 6 0xc00386c919ba028204ac3af000d01c60388079801a08bc0348cd7000a2c845528be70fb63332038c00d000e0014034814700061b2c3c0809f041a003403480050f0201e4117809700e2530a047c00d045e00140348b3119fa2afc1ec8c0081070034117800500d22b645a08c1f07b23462009caf3002629e203fcb2b1a0e309465340658c8a0192002c00d045e00341ac80690e3a025c002939d01ea02d4b4e807f011e253c61a407f801a001405a8003000e1c7407a8359273a1b24041807f14f22b245418ad314d602dc4f28ad880ff0034002871d01ea594c05a8359273a5a740348097026e01fa041c00d000a1c7407a8c3d00d2025c04e4005812a01a40028aa5157e020c5648215156604445694083800a01a404b808314d62cf408a821108f1020e006871d2c3d0016006809500d21c74002881f0f82020c5f3813703421f746058bb72c3e0452041c00d000a207c3e096a700d21c74041885f2c3e2dd2041c005060602540418137071e01846834083800a207c3e080690612337a002c069012e025404180bb19ae00340348ccd19be436c0018515000a466c67940bb81760c0c09b9481071e341a05dc06917ce04dca408bf48107003438e961f00d2025c08a80bb01062dd409b9481170502ee0348c35026e520461f4083842202543218069010502560348097193e2a6409b80952902329a04acbd9153201a464f81372aed023e034808e80f3003436f86750ce651ec00140718c6e019604a800680c3003440f87c106321dec40b87c3000614540aa817100e1016e00680030a2a0c0c12a401382662fd2003c00700d21e0403c800d000e01a40a380611f1a08bc009805b0a1e019203cc00700d2051c96b8f5080c300340018061000e01a40a38427084a38847cb825304963e04a87800080cb3c0c7ca40138176001c0098025826e0cca009cab3001a009411780650c4a23bc00986872a4a2fd467e8b8300f2329a032c00d00d2001c0a3800300ca09e41ab8013086e10f421284311f2238847c68f8b15ce002c0628f65042a341a062c00d000e01a40a380610e3a36c4907855d000101960038069028e087c12b8f6480c33c74006405b801a016c03489db000e000c78e83c1087a051c3c09339043e388400082431ec9016e006810b000900965958007801a0d6403481dd012e016c002823925461c749ce89db0c2a001c03081d90d62263c919969d000614541db8a81001a5b94a2a84cf004901860348cdf00d230d45ba90c919d5001e006805b00d20d64002898f0d62076400383d500ca4adc792871d273a4a8c78e93390271016e006806903ba025c001851500b6335c5528cf317ce0c0c78e92d7199a339c2ad81550b063f9c41c927500de4f5c3e38fe11fd6179c038405b80b60184006801304e901860068f1d00b61c740ee80f50c4a031426880c7026e01845ec81a11815031e56c8a79159e0b8c56440c5801a3c741ac871d17ea044c686405b801a016c78e865e813b2afcb158cfc80b7016c56c805b00d20774679800d00d2025c0018515026e043c3bb816f00d2025c03d94791a3101ee93d8bba80b7003403d871d06b23c74227800125ae000c21e80c50192001c034805b078a11c4301405b801a01ec06280c9000610f438e83591e3a113c066827925ae10c421281dd0a2a01a404e950b282e031c1308b3300b6160468680d18ab6349a063c00d0e3a0d641da82a5018d0276006871d06b2113c0008003087a074c68283a523060b2c01d8215205640b47dd809d12b24d3477c40cd83b20774034821f1a0a0e9417c806f0212095c5a4821500c242ca065d69d00fd0326312800c818b003403d86250c2a01a40ee809725c61b5c71c8ac880f7003403481dd012e0d6403d80bb018a18dc9f340c5819229d40628bac81930c0c0648ab7188204dc73540c98dae5ca455940bb80d2333203dc00d00f608a4009806903ba025c00185150192335c61c80bb2dea466c41e8beb0f8a0c0c03840bb83ba56bc05d40c980d2077404b80c928f2003400995af14f201a40ee809715b2202c55f40c9950601845db407b801a004c48681dd00061c74000812f00f603240bc92cc80f700344778689121a077403485590a8628b415d8d0d00f601ac0308ce6819343bc87885e11a922b3c61e8d27182231449b48d0c800f00341ac81dd0e3a001caa08003086e004c477958b13b609d40bc4007801a000c21b88ef0d12074c0ee89db268e0d6438e80070a85031e237800c8177003403480970006145466b919b155102e60068515086210dc65440b5801a1c7406e40ad914a08c421740a980ea112409a82511ec502963778094813f097c06f82328133003400186cb075e3374a8c88a0812b00341d593e681131e04034c00d0a6a000a032c00d0916121437796e52465018600681550606000c28a8060805b00340448069005a025c30a89db0126186404a80990c6e1b9c377864722a61b3cace82f70a2a1a2c343809f0dc64bfc44485d70fce3ae440e83d520fe019204cc00d0c2a276c0448069005a024c30c8095012e029434386d30152176c1ea83f7086602648b6824f04a2254473c40a9812e027e106809e814b00344ed85d50ba608341ea8098813f542404f815d17e902660528c6f01323332052c5252e3d028e09b810f15b900b6006861500d2)))) (q (q (ReplayFast.packedGroup 6 0x1e604a80cd01a201e46a48367182103462f38001012a045c11e4067812a016c02285071a1a019c00480c58afa33f2033c095019a556c254823d00020aec2f3843b0279016e02d810b0011016e02280cd00b615f4062405ba13203dc0668d3319fa016c50c82eb01a2124c2b080670979034606680c5a1aa031496540bf8a0e046a022c045012b01d405f4083a83a54247484045819a01148748bd700de04a404a90ed01fe422c04180d121ba18ac6a64083819a01148748bd700de025409490ed01fe422c04180d121ba24fc3158c16825b032403940ffa13e08fc000941d2646092402981fb21d6032411140d1819a03fa041c0cd008a43a409490ed00f2193c0414045819a011468680d11a91011602290eb025a033453d8f53019e50749789322825b04b44b8804521d6032406690ed2a1201cc10a9032825b156402290eb019a047409680e1258604be0ae8c1e825b10540648429196241ba022c045025643b42ef85e121a622dc000412b819a197a022c0e701fa08f4022909e8127024c693412980de4f5a093d0d90dea42e2040c0cd218a020406f409381262b3a03bc0b70b3100b620a92f900ed000e001802c8127000c04940638006018a00bc003002d00f6001803c801b0954006412587820032091c1830019030e00180c28237000c5974119800651aa08bc0032a99045600194b88227000c530411180061302087c00321f9043600192f48217000c9cd4105800638fa07ec003252503ee001924c81f34db400640f5800628da078d339001903ae001918e81d3000c5b140e180063e9206fc003236903760018bc481b7000c54240d98006049a06bc00316bd033e0018a1a819b454400640cbab920032063d24f00190316001949881831b5400640bfa2ba003205ec537001902ee8a9800c81731c5400640b78e36003205ac6b3001902ce358800c816314d400640a9800631fa052c003177902860018c6e813f000c1c3409d8006079a04cc003190d025600182fc811f000c0f4408d80062a22044c0031521020e0018c8e80ff000c54540798006322a03ac623001901c60018bc880d7000c17b40698d9e0032032c6d300190186368800c80bb000c5e1405b8006320a02cc003191900fe0019715001900e636b81588063000c0ca4023800631e200ec00d0e364c742cc4009801a016c0049031003a1894854401da1ca000c0049031049e0944122909d1d1e34a40004009801a0024311915d21ca00742138e8f04a6092c84e91db00010076006862301220074891932e803b003431180911962542c87286b3003a0234000860f04961a340608e8e801301a400e9359001a008c87286251962016c7f18031007200248704039801a1894a858535084a02e421e941721a23a3c7c8849d0a1e02f2018c00d21ca189402d90e326264344559850d018d008e00680030c2a218400e93592a120004124909d1436493494990e7098215dc2f08e2d00d6438a00ec00d00b60194030827906a600743128023042a40c48c4822300a600e402c805d1d1e3c9c09688868047016c564401d803a00c401190e500ca0d4c8bc823f00020924122909d29ee40c2011d0e50046016c347803f22ca0972018c00d00d2236431180310d221514037922b024500c600686b30c462364034805b007e0194a4f917900621a3471e88ba803b0034032806900b60c3c00e88d9007e527c26e80318a8a1524256822a803b000c018823b00ca0c3c00e806900b600fca4f917912de09a417e915702d901960328069801a000c8a889db087a3a3c31180cf2a9a38fc84e967f049a511c81840658006016c093938880c300fc02dc06100b63a3a030c00d0006040491c9223256a455c7c88fe32062007c0b390e10a6e10f4aa690e523de0914000405b8006016caa68e3f213a01d4b3f824d2a3240c202dc00d0a6e438402d8f9102c23f8c0b492391d1d016e0b581671d1e488c7f1403f800629849b94025806a3edc13594928027000c1a98fb71fc9002e0018324800f000ca5c80ea800b0794001c00d000e0c0c0058069045e025c00280030a2a1e0403c968309e62cac0308a5a800f0034005822f000a001c00186c90a2a1c74012820d042a084401f808f00f2004c6058b4d2d06020c1078c3d06f602c405f403f800a2bca012c00d000a01a4217800b045e025c00185152aba01e2005c00d0006009403a80050a2a01a403c808f0016020c3c0803f09a24fac40b881f0ef61f0402d899302e629e202dc00514b6016c579403f801a01a41178097000614540518ab2801701e40058013800a004a005c00d0dae000c012843900f2488c95b8069000a051c181803f0f02002c032807108d6119c49a8f5714b605545954071801a08bc002806916262a641ec8ca6807f003436b807900d208bc04b80050f0200fc2e080ca807f001403494f92dbe01fa012c071012a01e40068089000a08bc04e84cf00d2025c0018515004a00fc0594089800a02743488e3d27ee022404f402580d200143c0800d004a001c002822f00d2051c00186cb0a2a4fac495881f15061dec3e0809902e611241288206804b0034003822f014a027434884cf1c7a01a404b80030a2a0094276881f0f82027c3ee8347187d027e006800700d200140a380030d9647740548449026a387a012c00500490276006822f000a) (q (ReplayFast.packedGroup 6 0x44c80f4011a106543ca848018800b0024002400f97f656ac67b4009817a001e00780070182032410f8009087610840088095034e020c0098d05205a361c28592c4800f03340088009001e011400380c9084210ec10f8013034e40b42858507258a19bc81a4007808a025400480cd01760194374868b002a001c2018507002e000400e84a700624d1c0948bbf039e00a200ec011012a003c043803d2141005e00a8045000e141c2858095019a08f46c3806f1fcd001e032868b01761ba43738095001e001c0668021007a007411e823b210604744fa8eb900de53b409390f5002e435a00ec0210002007412490d6803b004400e80088043004404a80210011005600880950012003c686811b21460054010d099023a00762118a32802b004404a85e30bbe00044fa90a48023003c0354009812a003c003806b0012030430a80c9043e00440108215203e00f400a80e90c8200745a64015a7da210488f8015066a01c200ac2ed29662d32009c00f043e01ac12b811b203d004605b85590b3100260048015001e01ac06680450026032409180bb00ca111c020805b0dce1a1c2dd844b0022448c32f82bb007a019c8504013802a004c007821f00d6001c0668021042a40d480f806f025200f411e957a80430434605901301310056007806b023a005420a91d525fe10a46824015896612c406680e1023a003c0358015019202ec03286e70d0e174c20e8a32802b01140078007043e04245a480d717120d9c2be90c08027003c10f804500d615f45c4902d017e407a008c5070189003e012800f0022004c07280fd02be341451980c92a15004e009801126b2003c0128095019a49940b180330242038c07d8415293e199c00082c900f2036a009c1cd0023003c04a8025019a004407092fd04c20004a0e802f082a01e40238d0d048e5052008c05f001e025401280cd002a00ac01684150066008401a80b701820184064868b196205242f9918301b2524c68281070022004a01ac105002a02540158415001e0094017ca331a0a0324658402b802a0354072808f0962129403b4015801e00940008095000e00540158035258600bc0234035806a039406a802b004a0254014800f095a00dc464809c806f0d4c05b80610d16524c0658025006d00d60158025012a00a41a9800f006a02dc030868b2926032c01bc29b1a0900d60158025012a000400a800f019a011402392cb005f001c09e8247009900ae0128095005200040078007019a03ec07e81071ef2524c3458061016e01142bb804700ca090c06481090546004e07e80fb004a000404a8007019a3de401594930d221a2c18680610dce02dc08781530aee03b4ab980c30159003e04a8025019a003c07d80fd019e040c0888f79256e488c009802929261a2c186806100ca043c064940680274adc007810301fa046404a92f90852108c05d8013021d00a60008007019a012400acfdd11aa42e401790be801f009495a80eb009610ec21a8029016e01843458687001e031c32480cb07e2122c911923909060a7429f820b2b96115401b400f805202dc2bc804b0876002421a842901924ad413c80cd256e4fc4157936f0b32040400a8035001e488c01c400f80120094000800700761dcc87d8f230972003c407403b804a000404a80cd04d2036c06e82150b4900d607081d0801f003c1b48371014900a602580c90c2a00940008095000e014404b802914da00d2014c04b086a10ec014804b0c92015421d843508524ad40758095019a013c3cc8057053a017c01d826900c619242a284830136062c22a80a680c700c4241853f08aa3ed201dc045019a027c01d405f812a04aa02bc649008a025406682b106a6197c066809f012a00ee01d80d080ab4ad434480610dce1ba402f4051808a012c21a8429256a03ac04a8025019a015c27e850300b647fc0288aef013e197c01d404ba56a009497f40138182011403286870d1202ec3738053041a025400386d7019a10fc2e9846309fa3b8c516865f1962542c0fd931325a61054a7d80e701ca0384009815f010201cc0578f888093036c1188062807342fc85c8f21216e51247ee40298c92122a012c0391c7a012401280b501f2018402a8028804b00e40248e3d0116033411d90832a1204744fa8d87003e00a401280bb01a200ec819804b217d0346066902d2172012e10a80c901b900ee00380cd01a200ec8148215025900ee06d80df0c9e1414064803b0096305a068c0cd218a042c7f5404981f603f492b40399c7a089c05a80f900c21b9c3748373010900d636b8e39013200e46054007800e033404a950f000201246a44007812a03346a480cd01ee039c01a80bb00ca1b9c34380070ba6175497c95090cbe0aea003c0cd006a02ec37486e7000e066c097403581a203dc16f80e701fe033484a909f0476080c01a823f0192001ca4984151b0e505406f40ff81ee0b7c073823b006a080c170823f019a0454a4984151b0e032407f90d9218a3fac876810b8a16037a07fc07318ba4ba49aa40f7847a03460008231019a307a03cc001027a047c2f394aa800f033410f82b3000d019e0668bd700ca1a24a5684b117c90106066809500ce01e40688bd70252010486f40d18cbe43c203cc0cd008a025402d806700f20344000823d00de0b7c86040d18bce3434693851f159d) (ReplayFast.packedGroup 4 0x5a00cc009000a00540078011000e02c404b80070a2a007453c4011800e02c404b8cd70052004400c8a7700da00943798a2b004d00663348abe802334345f680010041003e00480070162025c00a80050022335c00c8029001e34340008bec801f025c66b80290ab2001c28a802b14ee01b40559479042208546228b4701e6003a015c0010cd22aea014c0230152023402e947902ba010c62240198042009400c8a7680433404686802117d9009600380b100da335c04b8515015619a410a8c05024a003a008c0150022005e00480070162025c00b8023014201c4006c0070a2a0034044807f004303c40ae400d86061abc26881552a2e275c40b87c5001a0c8c1188058802f002400380b1012e005400280170032007e00480070162025c28a801f016602e4092936311d601f466f401f8012001c0588097003e34343348ce8803f0c0c00a80050d5a08c40ae8e7b2a1e5424021836100f64b1200cc01f15a20574841950f2a12010c06c8018803f03c40ae8ace802f29e400380b117ce005c28a801da94e282c051881f049a03ba00bcbf917ba29d405980b926c500462ad80231a1a2fd4000c23106ce0044000401580120414003843d002a007c11d805325fd0056003800922ae10f421380d301aa00fc11e86670576024a009c21f2152))) (q (ReplayFast.packedGroup 2 0x8c05080710606389403f800d02ba08c4379804301b21aa2000c009000a00540078011000e02c400b801900022a846868151003d006600380b117cd005e0048005002a003c00880070162025c28a80191a1a000453a801b142500060048005002a003c0088001002d00660048005002a003c0088019127e) (q (ReplayFast.packedGroup 1 0x24408286e90dce28cc71e80850026000c08b8006801b4adc91c80f4800f3a5451990a3049a546481b4001800a002400380150162025c00780110002) (ReplayFast.packedGroup 0 0x164b5c0048005000202d403a8069001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37519 : (runProg 6 (evenMask 217) (s37519,get4 s37519 0) p37519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7335,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4609 u56 56) u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1763,Z1763⟩,⟨Z2656,Z6682,Z2656,Z2656⟩⟩,⟨⟨Z194,Z3868,(R Z7633 u28 28),Z194⟩,⟨Z1088,(R (R Z4822 u76 76) u117 117),Z1088,Z1088⟩,⟨Z1969,(R Z5634 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z6836,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4079,Z7830,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,Z4977,Z1235,Z1235⟩,⟨(R Z2187 u110 110),(R Z5801 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3245,Z6958,Z3245,Z3245⟩⟩,⟨⟨(R u109 Z629 109),Z4379,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1594,(R (R Z5281 u107 107) u117 117),Z1594,Z1594⟩,⟨(R Z2476 u16 16),(R Z6062 u28 28),(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3445,(R Z7118 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,Z7515,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4667,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1850 100),(R Z5508 u91 91),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2695 100),(R Z6738 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z271,Z3966,(R Z7694 u28 28),Z271⟩,⟨Z1113,(R Z4863 u76 76),Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z5716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4118,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R Z5018 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,Z5841,Z2252,Z2252⟩,⟨(R Z3315 u120 120),(R Z6992 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z680 80),Z4418,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1638 80),(R Z5309 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,Z7148,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7551,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R (R Z4722 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1866 100),(R Z5558 u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2790 62),Z6763,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4009 u76 76),(R Z7738 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z4887 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,(R (R Z5751 u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4243 u56 56) u120 120),Z484,Z484⟩,⟨Z1485,(R (R Z5055 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u109 Z2339 109),(R (R Z5860 u56 56) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4539 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),(R (R Z5434 u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),Z6414,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3570,Z7216,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7591 u28 28),(R u65 Z71 65)⟩,⟨Z1041,(R Z4771 u76 76),Z1041,Z1041⟩,⟨Z1931,Z5598,Z1931,Z1931⟩,⟨(R (R Z2873 u117 117) u120 120),Z6809,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7759 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2143,Z5777,Z2143,Z2143⟩,⟨(R u62 Z3191 62),Z6913,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4343 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1554,(R Z5243 u117 117),Z1554,Z1554⟩,⟨Z2420,Z5982,Z2420,Z2420⟩,⟨Z3412,Z7083,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4578 u56 56) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1739 100),(R Z5467 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2620,Z6518,Z2620,Z2620⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R Z7358 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4616 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R (R Z5495 u91 91) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6713,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R Z7646 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4831 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1975 u110 110),Z5642,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4086 u107 107),Z7849,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4984,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2196,(R Z5805 u107 107),Z2196,Z2196⟩,⟨Z3257,Z6969,Z3257,Z3257⟩⟩,⟨⟨Z637,Z4384,Z637,Z637⟩,⟨(R Z1602 u91 91),Z5292,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6114,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3451,(R Z7128 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7522 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4683 u56 56) u120 120),Z917,Z917⟩,⟨(R u100 Z1854 100),Z5519,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2723,Z6750,Z2723,Z2723⟩⟩,⟨⟨Z290,(R Z3976 u76 76),Z7716,Z290⟩,⟨Z1118,(R Z4867 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z5723 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6874,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5024 u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2261,Z5845,Z2261,Z2261⟩,⟨Z3320,(R Z6997 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z690 80),(R Z4434 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1642 80),(R Z5420 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z7158,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z7563,(R u1 Z43 1)⟩,⟨(R u20 Z977 20),(R (R Z4727 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1870 100),(R Z5573 u117 117),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2818 126),Z6793,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4014 u76 76) u107 107),(R Z7743 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z5756 u107 107),Z2071,Z2071⟩,⟨Z3107,Z6895,Z3107,Z3107⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4252,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),(R Z5216 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5867 u56 56) u120 120),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3372,Z7039,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4550,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u58 58),Z6430,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3579,Z7222,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7595 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z4780 u76 76) u117 117),Z1051,Z1051⟩,⟨Z1942,Z5610,Z1942,Z1942⟩,⟨(R Z2877 u117 117),Z6814,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4048 u76 76),(R Z7763 u28 28),(R u71 Z333 71)⟩,⟨(R u20 Z1183 20),(R Z4955 u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2154,Z5782,Z2154,Z2154⟩,⟨(R u126 Z3203 126),Z6920,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,(R Z4350 u91 91),Z555,Z555⟩,⟨Z1563,(R Z5264 u117 117),Z1563,Z1563⟩,⟨(R u109 Z2429 109),Z5998,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3420,Z7088,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4584,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1744,(R Z5471 u91 91),Z1744,Z1744⟩,⟨Z2634,(R Z6538 u28 28),Z2634,Z2634⟩,⟨Z3620,(R Z7255 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z7494,(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4650,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u100 Z1794 100),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2664,Z6720,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,Z7674,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4837 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5648 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4099,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5006,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2210,(R Z5810 u107 107),Z2210,Z2210⟩,⟨(R Z3261 u125 125),Z6978,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z652,Z4394,Z652,Z652⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨(R u80 Z2490 80),(R Z6131 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3456,(R Z7132 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7526 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z4699 u56 56) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1858 100),Z5545,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2743,(R Z6754 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z294,(R (R Z3990 u76 76) u91 91),Z7725,Z294⟩,⟨Z1124,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z5738,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z6881,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4220 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1447,(R (R Z5039 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u100 Z2279 100),(R (R Z5850 u56 56) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3326,Z7010,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u80 Z1651 80),(R Z5425 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2556 u117 117),Z6382,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,Z7170,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R Z7578 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z986 20),(R (R Z4742 u76 76) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1897 u45 45),(R (R Z5578 u56 56) u120 120),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2838,Z6799,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R Z4026 u76 76),(R Z7749 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4897 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5760 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z6899,Z3120,Z3120⟩⟩,⟨⟨Z499,(R Z4328 u91 91),Z499,Z499⟩,⟨(R u126 Z1530 126),Z5225,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2364 62),(R (R Z5872 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,(R Z7043 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R Z4556 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5457 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6446,Z2605,Z2605⟩,⟨Z3594,Z7227,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7616,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4800 u76 76) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z6818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4062 u91 91),(R Z7767 u28 28),(R u7 Z338 7)⟩,⟨Z1210,(R Z4960 u91 91),Z1210,Z1210⟩,⟨(R Z2161 u58 58),(R (R Z5786 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6926,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨Z2437,Z6018,Z2437,Z2437⟩,⟨Z3427,Z7096,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),(R Z4594 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),(R (R Z5476 u91 91) u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2642,(R Z6558 u28 28),Z2642,Z2642⟩,⟨Z3641,Z7283,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R Z7502 u28 28),(R u65 Z19 65)⟩,⟨Z897,(R (R Z4661 u56 56) u120 120),Z897,Z897⟩,⟨(R u100 Z1846 100),(R (R Z5504 u91 91) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u20 Z2670 20),Z6729,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z267,Z3885,(R Z7690 u28 28),Z267⟩,⟨Z1108,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6849,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4108 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5014,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2245,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2245,Z2245⟩,⟨(R u126 Z3294 126),Z6986,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4411 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1633,Z5302,Z1633,Z1633⟩,⟨(R Z2501 u110 110),Z6190,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3503,(R Z7136 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7530 u28 28),Z35⟩,⟨(R Z966 u84 84),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1862 100),Z5550,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2777 62),Z6759,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,(R Z3995 u76 76),(R Z7734 u28 28),Z298⟩,⟨Z1128,(R Z4883 u76 76),Z1128,Z1128⟩,⟨(R Z2052 u36 36),Z5746,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z459 26),Z4231,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1471 u30 30),(R (R Z5048 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5856,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),Z4527,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5429 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6402,Z2570,Z2570⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7586,(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4747 u76 76) u117 117),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5583 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2851,Z6805,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4034 u76 76) u117 117),(R Z7753 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6905,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,(R (R Z4334 u91 91) u107 107),Z515,Z515⟩,⟨(R u126 Z1542 126),Z5233,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z798 80),Z4567,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1734 u36 36),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,⟨Z3611,Z7244,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3862,Z7627,(R u20 Z158 20)⟩,⟨Z1076,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z1076,Z1076⟩,⟨Z1957,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4067,Z7817,(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4969,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2171,(R Z5797 u107 107),Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R Z6949 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4364 u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3437,Z7104,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z840 65),(R Z4602 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R (R Z5480 u91 91) u107 107),Z1755,Z1755⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3647,(R Z7310 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7337,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5492 u91 91),Z1765,Z1765⟩,⟨Z2657,Z6690,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7639,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1089,Z1089⟩,⟨(R Z1971 u110 110),(R (R Z5635 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2952 121),Z6837,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4082,Z7831,(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4978,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2188 u110 110),(R Z5802 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3247,Z6960,Z3247,Z3247⟩⟩,⟨⟨Z631,Z4380,Z631,Z631⟩,⟨Z1595,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1595,Z1595⟩,⟨(R (R Z2477 u16 16) u64 64),Z6086,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3446,Z7119,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,Z7518,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4668,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1851 100),Z5511,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2700 100),Z6739,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z287,Z3967,(R Z7695 u28 28),Z287⟩,⟨Z1114,(R (R Z4864 u76 76) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5719 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6867,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4119,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5019,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z5842,Z2254,Z2254⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z681 80),Z4419,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1639,(R (R Z5310 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u57 Z2521 57),Z6354,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7559,(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R (R Z4723 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1867 100),Z5566,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2792 62),Z6766,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4010 u76 76),(R Z7739 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z4888 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z5752,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4244 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R Z5208 u91 91),Z1487,Z1487⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5861 u56 56) u120 120),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3353,Z7035,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4540 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1675 1),(R Z5436 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u58 58),Z6418,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3572,(R Z7217 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7592 u28 28),Z88⟩,⟨Z1044,(R Z4774 u76 76),Z1044,Z1044⟩,⟨Z1933,(R (R Z5605 u56 56) u120 120),Z1933,Z1933⟩,⟨(R (R Z2874 u117 117) u120 120),Z6811,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4042 u76 76),(R Z7760 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z5778,Z2147,Z2147⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6916,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4344 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1557,(R (R Z5244 u56 56) u120 120),Z1557,Z1557⟩,⟨(R Z2423 u45 45),Z5986,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3413,Z7084,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4579 u56 56) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1740 100),(R Z5468 u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2623,Z6522,Z2623,Z2623⟩,⟨Z3617,(R Z7252 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7360 u28 28),(R u1 Z12 1)⟩,⟨Z859,(R Z4618 u107 107),Z859,Z859⟩,⟨(R Z1789 u36 36),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2661,Z6717,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R Z7648 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4833 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1976 u110 110),(R (R Z5644 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4087 u107 107),Z7852,(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z4990,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5806 u107 107),Z2198,Z2198⟩,⟨(R Z3258 u125 125),(R Z6972 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4386 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1603,(R Z5294 u117 117),Z1603,Z1603⟩,⟨Z2486,Z6118,Z2486,Z2486⟩,⟨Z3452,(R Z7129 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7523 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z919 20),(R (R Z4684 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1855 100),Z5537,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2735,Z6751,Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z3982 u76 76),Z7717,Z291⟩,⟨Z1119,(R (R Z4869 u76 76) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z5732,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6876,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4214,Z440,Z440⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2264 u36 36),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3321,(R Z6999 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z692 80),(R Z4436 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1644 80),(R Z5421 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2542 121),(R Z6363 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z7163,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7565,(R u1 Z44 1)⟩,⟨(R u20 Z980 20),Z4730,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,(R (R Z5574 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6794,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4015 u76 76) u107 107),(R Z7744 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4893 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),(R (R Z5757 u107 107) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3117,Z6896,Z3117,Z3117⟩⟩,⟨⟨(R Z491 u90 90),(R Z4314 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1497 u125 125),(R (R Z5218 u91 91) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4551,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5441 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6434,Z2598,Z2598⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1054,Z1054⟩,⟨Z1943,Z5611,Z1943,Z1943⟩,⟨(R u57 Z2938 57),Z6815,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4054,(R Z7764 u28 28),Z334⟩,⟨(R u20 Z1187 20),(R Z4956 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2157 u58 58),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3204 126),Z6921,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,(R Z4352 u91 91),Z561,Z561⟩,⟨Z1564,(R (R Z5265 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u109 Z2430 109),Z6002,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3422,Z7091,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4586,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1746,(R Z5472 u91 91),Z1746,Z1746⟩,⟨Z2635,(R Z6542 u28 28),Z2635,Z2635⟩,⟨Z3632,(R Z7256 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7496,(R u1 Z16 1)⟩,⟨(R u20 Z877 20),Z4654,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1797 100),(R Z5501 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,(R Z6721 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3881,Z7687,Z247⟩,⟨Z1103,(R Z4853 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6845 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4102,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z5009 u56 56) u120 120),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2212,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2212,Z2212⟩,⟨(R Z3263 u125 125),Z6979,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z657,Z4396,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z6162,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3458,(R Z7133 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7527 u28 28),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4700 u56 56) u120 120),Z935,Z935⟩,⟨(R u100 Z1859 100),(R Z5547 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2744,Z6755,Z2744,Z2744⟩⟩,⟨⟨Z295,(R (R Z3991 u76 76) u91 91),Z7727,Z295⟩,⟨Z1125,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z5739 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6883,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,Z4226,Z453,Z453⟩,⟨Z1461,(R Z5043 u117 117),Z1461,Z1461⟩,⟨Z2280,(R (R Z5851 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3327,Z7015,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z4514,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1652 80),(R Z5426 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2560,Z6386,Z2560,Z2560⟩,⟨Z3534,Z7176,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7581,(R u65 Z64 65)⟩,⟨(R u20 Z989 20),(R Z4744 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u109 Z1899 109),Z5580,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2842,Z6801,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4027 u76 76),(R Z7750 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z5768,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3121,Z6900,Z3121,Z3121⟩⟩,⟨⟨Z500,(R Z4330 u91 91),Z500,Z500⟩,⟨(R u126 Z1535 126),Z5229,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2365 62),Z5875,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7044,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z787 80),Z4562,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1706,(R Z5458 u91 91),Z1706,Z1706⟩,⟨Z2607,Z6450,Z2607,Z2607⟩,⟨Z3595,(R Z7228 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7619,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4803 u76 76) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1953,Z5616,Z1953,Z1953⟩,⟨(R u57 Z2943 57),(R Z6819 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4063 u91 91),(R Z7768 u28 28),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1222,Z1222⟩,⟨(R Z2162 u58 58),(R (R Z5787 u56 56) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1574,(R Z5273 u117 117),Z1574,Z1574⟩,⟨(R u109 Z2441 109),Z6022,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R Z4596 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2644,(R Z6562 u28 28),Z2644,Z2644⟩,⟨Z3642,Z7287,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7508,(R u65 Z20 65)⟩,⟨Z909,(R (R Z4662 u56 56) u120 120),Z909,Z909⟩,⟨(R u100 Z1847 100),(R (R Z5505 u91 91) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u20 Z2675 20),Z6734,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z268,Z3886,(R Z7691 u28 28),Z268⟩,⟨Z1109,(R Z4857 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6850,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4109 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5015,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2246,Z5838,Z2246,Z2246⟩,⟨(R u126 Z3302 126),Z6988,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4412 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,(R (R Z5304 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨Z3505,Z7141,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7535,(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u100 Z1863 100),(R Z5553 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2780 62),Z6760,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3996 u76 76),(R Z7735 u28 28),(R u7 Z302 7)⟩,⟨Z1129,(R Z4884 u76 76),Z1129,Z1129⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3079,Z6888,Z3079,Z3079⟩⟩,⟨⟨(R u26 Z460 26),Z4236,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1472 u30 30),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2332 109),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3339,Z7023,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4530,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5430 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,Z6406,Z2573,Z2573⟩,⟨Z3566,(R Z7205 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨Z1030,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1030,Z1030⟩,⟨Z1924,(R (R Z5584 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2868,Z6806,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4035 u76 76) u117 117),(R Z7754 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5774,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6906,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4335 u91 91) u107 107),Z519,Z519⟩,⟨(R u126 Z1546 126),Z5234,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z5966,Z2407,Z2407⟩,⟨Z3386,Z7050,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z799 80),Z4570,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1735 u36 36),(R Z5462 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2612,Z6506,Z2612,Z2612⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,Z7628,(R Z163 u36 36)⟩,⟨Z1077,(R (R Z4812 u76 76) u91 91),Z1077,Z1077⟩,⟨Z1960,(R Z5623 u107 107),Z1960,Z1960⟩,⟨(R u57 Z2947 57),Z6830,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4068,Z7822,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1232 u120 120),Z4972,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2177,(R (R Z5798 u107 107) u117 117),Z2177,Z2177⟩,⟨(R Z3234 u64 64),Z6953,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4366 u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1583,(R Z5278 u107 107),Z1583,Z1583⟩,⟨Z2455,Z6050,Z2455,Z2455⟩,⟨Z3439,Z7105,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z843 65),(R Z4604 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5488 u91 91),Z1756,Z1756⟩,⟨Z2651,Z6638,Z2651,Z2651⟩,⟨Z3649,Z7316,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z7338,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5493 u91 91),Z1779,Z1779⟩,⟨Z2658,Z6694,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z7641,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z4825 u76 76),Z1092,Z1092⟩,⟨(R Z1972 u110 110),Z5636,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2953 121),Z6838,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4083,Z7842,(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4980,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2191,(R (R Z5803 u107 107) u117 117),Z2191,Z2191⟩,⟨Z3255,(R Z6961 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u109 Z632 109),Z4382,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1600 u91 91),(R Z5283 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6094,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,Z7520,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z4671,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1852 100),Z5515,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2706 100),Z6745,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z288,(R Z3974 u76 76),(R Z7696 u28 28),Z288⟩,⟨Z1115,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z5720 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5020,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2255,(R Z5843 u117 117),Z2255,Z2255⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z683,Z4428,Z683,Z683⟩,⟨(R u80 Z1640 80),(R (R Z5311 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2522 57),Z6358,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z7155,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7560,(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R (R Z4724 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1868 100),(R (R Z5569 u56 56) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2815 126),Z6770,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4011 u76 76),(R Z7740 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R Z4889 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),(R Z5754 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3105,Z6893,Z3105,Z3105⟩⟩,⟨⟨(R Z488 u76 76),Z4246,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1490,(R Z5211 u91 91),Z1490,Z1490⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3355,Z7036,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4543 u56 56) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5437 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),Z6422,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,Z7219,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R Z7593 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4777 u76 76),Z1046,Z1046⟩,⟨Z1935,Z5606,Z1935,Z1935⟩,⟨(R (R Z2875 u117 117) u120 120),Z6812,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4046 u76 76),(R Z7761 u28 28),(R u71 Z331 71)⟩,⟨Z1177,(R Z4952 u91 91),Z1177,Z1177⟩,⟨Z2149,(R Z5779 u117 117),Z2149,Z2149⟩,⟨(R u126 Z3200 126),Z6918,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z548,(R Z4346 u91 91),Z548,Z548⟩,⟨Z1559,Z5245,Z1559,Z1559⟩,⟨Z2426,(R Z5990 u28 28),Z2426,Z2426⟩,⟨Z3415,(R Z7085 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4580 u56 56) u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1741 100),(R (R Z5469 u91 91) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2629,Z6526,Z2629,Z2629⟩,⟨Z3618,(R Z7253 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7490,(R u1 Z13 1)⟩,⟨Z864,(R Z4619 u107 107),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5497 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2662,Z6718,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z7650 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4834 u76 76) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5646,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4088 u107 107),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2204,Z2204⟩,⟨(R Z3259 u125 125),Z6975,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4387 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1604 u91 91),(R (R Z5295 u56 56) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u80 Z2487 80),Z6126,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3454,(R Z7130 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R Z7524 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z921 20),Z4690,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1856 100),(R (R Z5539 u56 56) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2740,Z6752,Z2740,Z2740⟩⟩,⟨⟨Z292,(R Z3983 u76 76),Z7719,Z292⟩,⟨Z1121,(R (R Z4870 u76 76) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6878,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4215,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5027 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2266 u36 36),(R Z5848 u117 117),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3323,(R Z7000 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z695,(R (R Z4458 u56 56) u120 120),Z695,Z695⟩,⟨(R u80 Z1646 80),(R (R Z5422 u91 91) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),Z6370,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7167,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7566,(R u1 Z45 1)⟩,⟨(R u20 Z982 20),(R Z4734 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1893 u45 45),Z5575,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,Z6795,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4022 u76 76),(R Z7746 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,Z6897,Z3118,Z3118⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4315 u91 91),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2360 62),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z7041,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4552,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5454 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,Z6438,Z2599,Z2599⟩,⟨Z3591,Z7224,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,Z7614,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R Z4782 u76 76),Z1060,Z1060⟩,⟨Z1948,(R Z5613 u117 117),Z1948,Z1948⟩,⟨(R u57 Z2939 57),Z6816,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R Z7765 u28 28),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R (R Z4957 u91 91) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2159 u58 58),(R Z5784 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3206 126),Z6923,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4354 u91 91) u117 117),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1565,Z5266,Z1565,Z1565⟩,⟨(R u109 Z2431 109),Z6010,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3424,Z7092,Z3424,Z3424⟩⟩,⟨⟨Z811,Z4587,Z811,Z811⟩,⟨(R u100 Z1749 100),(R (R Z5474 u91 91) u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2637,(R Z6550 u28 28),Z2637,Z2637⟩,⟨Z3633,Z7258,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z7497,(R u1 Z17 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4658 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1817 u107 107),(R Z5502 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2666,Z6722,Z2666,Z2666⟩⟩,⟨⟨Z261,Z3882,(R Z7688 u28 28),Z261⟩,⟨Z1105,(R Z4854 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4106 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5011,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,(R (R Z5812 u107 107) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3291 126),Z6980,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z674 u16 16),Z4399,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5300 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),Z6178,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3500,(R Z7134 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7528 u28 28),(R u65 Z33 65)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨(R u100 Z1860 100),(R (R Z5548 u56 56) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2745,Z6757,Z2745,Z2745⟩⟩,⟨⟨Z296,(R (R Z3992 u76 76) u91 91),Z7732,Z296⟩,⟨Z1126,(R (R Z4874 u76 76) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6884,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 Z454 26),Z4228,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R Z1469 u30 30),(R (R Z5044 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u100 Z2282 100),Z5852,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3328,Z7016,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4515,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R (R Z5427 u91 91) u117 117),Z1654,Z1654⟩,⟨Z2563,Z6394,Z2563,Z2563⟩,⟨Z3550,Z7202,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7583,(R u65 Z65 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4745 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u109 Z1902 109),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2848 u56 56),Z6802,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4030 u76 76),(R Z7751 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4900 u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5769,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3123,Z6903,Z3123,Z3123⟩⟩,⟨⟨Z503,(R Z4331 u91 91),Z503,Z503⟩,⟨(R u126 Z1536 126),(R Z5231 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2367 62),Z5899,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,Z7046,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z788 80),Z4564,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,(R Z5459 u91 91),Z1712,Z1712⟩,⟨Z2608,(R Z6494 u28 28),Z2608,Z2608⟩,⟨Z3596,Z7237,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7623,Z141⟩,⟨(R Z1074 u117 117),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,(R Z5618 u107 107),Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z6820,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4064 u91 91),Z7779,(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z4965 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨Z3231,Z6930,Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R (R Z4360 u56 56) u91 91) u120 120),Z599,Z599⟩,⟨Z1577,(R (R Z5274 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u109 Z2443 109),Z6026,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3430,Z7098,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z825 1),(R Z4598 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1753 100),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2645,(R Z6566 u28 28),Z2645,Z2645⟩,⟨Z3644,Z7288,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7510,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4663 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u20 Z2681 20),Z6735,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z269,(R Z3895 u76 76),(R Z7692 u28 28),Z269⟩,⟨Z1110,(R (R Z4859 u76 76) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6852,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4111 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5016,Z1358,Z1358⟩,⟨Z2248,(R Z5839 u117 117),Z2248,Z2248⟩,⟨(R u126 Z3303 126),Z6990,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4414,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2509 57),(R Z6195 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z7146,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7545,(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4714 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u100 Z1864 100),(R (R Z5555 u107 107) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2781 62),Z6761,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4000 u76 76),(R Z7736 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5748 u117 117),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6889,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4239 u117 117),Z462,Z462⟩,⟨Z1476,(R Z5052 u117 117),Z1476,Z1476⟩,⟨(R u109 Z2334 109),(R Z5858 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3341,Z7024,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z4531,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R Z5432 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,(R Z6410 u28 28),Z2576,Z2576⟩,⟨Z3568,Z7211,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨Z1032,(R Z4750 u76 76),Z1032,Z1032⟩,⟨Z1925,(R (R Z5585 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2869,Z6807,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4036 u76 76) u117 117),(R Z7755 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z4931,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5775 u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 Z3181 62),(R Z6907 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4336 u91 91) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1547 u90 90),Z5237,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2408,Z5974,Z2408,Z2408⟩,⟨Z3388,(R Z7058 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z800 80),(R Z4575 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1736 u36 36),(R (R Z5464 u91 91) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,⟨Z3614,(R Z7248 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3864,Z7630,(R u100 Z180 100)⟩,⟨Z1079,(R Z4813 u76 76),Z1079,Z1079⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u58 58),Z6832,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z4071,Z7824,(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4973,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2183 u110 110),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3235 u64 64),Z6955,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z626,(R Z4368 u91 91),Z626,Z626⟩,⟨Z1588,(R Z5279 u107 107),Z1588,Z1588⟩,⟨Z2459,Z6058,Z2459,Z2459⟩,⟨Z3441,Z7107,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4607 u107 107) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5489 u91 91),Z1757,Z1757⟩,⟨Z2652,Z6646,Z2652,Z2652⟩,⟨Z3651,(R Z7322 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7357 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4614 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R Z5494 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2659,Z6698,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7643 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z4828 u76 76),Z1095,Z1095⟩,⟨(R Z1974 u110 110),(R (R Z5640 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2955 121),(R Z6839 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4084,Z7848,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4981,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2194,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2194,Z2194⟩,⟨Z3256,Z6965,Z3256,Z3256⟩⟩,⟨⟨(R u109 Z635 109),Z4383,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1601 u91 91),(R Z5284 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6103,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3449,Z7126,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,Z7521,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4678 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),Z5516,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6746,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R Z3975 u76 76),Z7715,Z289⟩,⟨Z1116,(R Z4866 u76 76),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6870,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5023 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2258,(R (R Z5844 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z689 80),Z4431,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1641,Z5312,Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6359,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7156,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7561,(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R (R Z4726 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1869 100),Z5570,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2816 126),Z6772,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4012 u76 76),(R Z7742 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),(R Z5755 u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3106,Z6894,Z3106,Z3106⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4248,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R Z5215 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5866 u56 56) u120 120),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),Z4546,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5438 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),Z6426,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z4778 u76 76),Z1049,Z1049⟩,⟨Z1937,(R Z5608 u107 107),Z1937,Z1937⟩,⟨(R Z2876 u120 120),Z6813,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4047 u76 76),(R Z7762 u28 28),(R u71 Z332 71)⟩,⟨Z1182,(R Z4953 u91 91),Z1182,Z1182⟩,⟨Z2151,(R (R Z5780 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6919,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z550,(R Z4347 u91 91),Z550,Z550⟩,⟨Z1560,Z5262,Z1560,Z1560⟩,⟨(R Z2427 u45 45),Z5994,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z808 80),Z4582,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1743,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1743,Z1743⟩,⟨Z2632,Z6530,Z2632,Z2632⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨(R u26 Z869 26),(R Z4620 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1791,(R Z5498 u91 91),Z1791,Z1791⟩,⟨Z2663,Z6719,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R Z7651 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4095,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5005,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5809 u107 107),Z2207,Z2207⟩,⟨(R Z3260 u125 125),Z6976,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z646,(R Z4388 u107 107),Z646,Z646⟩,⟨(R Z1605 u91 91),Z5296,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u80 Z2489 80),(R Z6130 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3455,(R Z7131 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7525 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z924 20),(R (R Z4698 u56 56) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1857 100),Z5544,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2741,Z6753,Z2741,Z2741⟩⟩,⟨⟨Z293,(R Z3984 u76 76),Z7723,Z293⟩,⟨Z1123,(R (R Z4871 u76 76) u107 107),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R (R Z5735 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6879,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4216,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5036,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2267 u36 36),(R Z5849 u117 117),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3324,Z7003,Z3324,Z3324⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4459 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u80 Z1649 80),(R Z5424 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7168,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z983 20),(R (R Z4736 u76 76) u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1894,Z5576,Z1894,Z1894⟩,⟨Z2836,(R Z6796 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R Z4023 u76 76),(R Z7747 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5759 u107 107),Z2083,Z2083⟩,⟨Z3119,Z6898,Z3119,Z3119⟩⟩,⟨⟨Z497,(R Z4316 u91 91),Z497,Z497⟩,⟨(R Z1499 u125 125),(R Z5220 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2362 62),(R Z5871 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z7042,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z4554 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5455 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,⟨Z3593,Z7225,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7615,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z4799 u76 76) u91 91),Z1070,Z1070⟩,⟨Z1950,(R (R Z5614 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R Z7766 u28 28),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z4959 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2160 u58 58),(R Z5785 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4356 u91 91) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1566,(R Z5268 u107 107),Z1566,Z1566⟩,⟨Z2435,Z6014,Z2435,Z2435⟩,⟨Z3425,Z7093,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4588,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R (R Z5475 u91 91) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2640,(R Z6554 u28 28),Z2640,Z2640⟩,⟨Z3635,Z7279,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7499,(R u1 Z18 1)⟩,⟨(R u26 Z882 26),(R Z4660 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1845 100),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2668,Z6725,Z2668,Z2668⟩⟩,⟨⟨Z265,Z3883,(R Z7689 u28 28),Z265⟩,⟨Z1106,(R (R Z4855 u76 76) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z5652,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4107 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5012 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2243,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2243,Z2243⟩,⟨(R u126 Z3293 126),(R Z6982 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4410 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),Z6182,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3501,(R Z7135 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7529 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4706,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u100 Z1861 100),Z5549,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2772,Z6758,Z2772,Z2772⟩⟩,⟨⟨Z297,(R Z3994 u76 76),(R Z7733 u28 28),Z297⟩,⟨Z1127,(R (R Z4875 u76 76) u107 107),Z1127,Z1127⟩,⟨Z2030,(R (R Z5744 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z3069 u91 91) u107 107),Z6885,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u26 Z456 26),Z4230,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1470 u30 30),Z5045,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2285 100),(R (R Z5854 u56 56) u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3333,Z7021,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R Z4518 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1659,Z1659⟩,⟨Z2564,Z6398,Z2564,Z2564⟩,⟨Z3563,Z7203,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7584,(R u65 Z66 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4746 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u109 Z1908 109),(R Z5582 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2850 u56 56),Z6804,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4032 u76 76),(R Z7752 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6904,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z514,(R Z4332 u91 91),Z514,Z514⟩,⟨(R u126 Z1541 126),(R (R Z5232 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2368 62),Z5939,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z7048,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z794 80),Z4566,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1729,(R (R Z5460 u91 91) u117 117),Z1729,Z1729⟩,⟨Z2610,Z6498,Z2610,Z2610⟩,⟨Z3606,(R Z7238 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3861,Z7625,(R u20 Z155 20)⟩,⟨(R Z1075 u117 117),(R (R Z4806 u76 76) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1956,(R Z5619 u107 107),Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z6822,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4066,Z7808,(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4966,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2166,(R Z5796 u107 107),Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z6931,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z620,(R Z4362 u91 91),Z620,Z620⟩,⟨Z1581,Z5275,Z1581,Z1581⟩,⟨(R Z2452 u107 107),Z6030,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3433,Z7103,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z827 1),(R Z4599 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),(R (R Z5479 u91 91) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2646,Z6598,Z2646,Z2646⟩,⟨Z3645,Z7290,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4664 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1849 100),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2694,Z6737,Z2694,Z2694⟩⟩,⟨⟨Z270,(R Z3915 u91 91),(R Z7693 u28 28),Z270⟩,⟨Z1112,(R Z4862 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6864,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4112 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5017 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2249,(R (R Z5840 u56 56) u120 120),Z2249,Z2249⟩,⟨(R u126 Z3306 126),Z6991,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4416,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1637,(R Z5308 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,Z7147,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7548,(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R Z4716 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1865 100),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2789 62),Z6762,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4006 u76 76),(R Z7737 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),(R (R Z5750 u56 56) u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4240 u117 117),Z473,Z473⟩,⟨Z1484,(R (R Z5054 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u109 Z2336 109),(R Z5859 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3351,Z7025,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4538 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1669 1),(R Z5433 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2579,(R Z6411 u28 28),Z2579,Z2579⟩,⟨Z3569,Z7214,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z4769 u76 76) u91 91),Z1038,Z1038⟩,⟨Z1928,Z5586,Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6808 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7758 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4933 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R (R Z5776 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z6911,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4342 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨Z2411,Z5978,Z2411,Z2411⟩,⟨Z3390,Z7082,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z804 80),(R Z4576 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1738 u36 36),(R Z5466 u91 91),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2619,Z6514,Z2619,Z2619⟩,⟨Z3615,(R Z7249 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3866,Z7631,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R Z4820 u76 76),Z1082,Z1082⟩,⟨Z1966,Z5633,Z1966,Z1966⟩,⟨(R u121 Z2949 121),Z6835,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4078,Z7827,(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4976 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2185 u110 110),(R Z5800 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3243,Z6957,Z3243,Z3243⟩⟩,⟨⟨Z628,Z4371,Z628,Z628⟩,⟨Z1589,(R Z5280 u107 107),Z1589,Z1589⟩,⟨(R Z2475 u64 64),Z6059,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3443,(R Z7108 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4608 u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5490 u91 91) u117 117),Z1758,Z1758⟩,⟨Z2655,Z6674,Z2655,Z2655⟩,⟨Z3661,(R Z7333 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37519 ok37519)
