import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s20873 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 134701181263908) (lf 548899) (lf 548899)) (node (lf 4362477613) (lf 891813892295540772) (lf 4362477613) (lf 4362477613)) (lf 16711885013) (lf 3424565)) (node (node (lf 14026940557) (lf 1103512766159634536) (lf 14026940557) (lf 14026940557)) (node (lf 106115691421857) (lf 1071984267011932264) (lf 106115691421857) (lf 106115691421857)) (lf 6913024067) (lf 3416479)) (node (node (lf 103914654638221) (lf 8191020978444014092300) (lf 103914654638221) (lf 103914654638221)) (lf 14564253893) (lf 1957999) (lf 9150539918246993887276)) (node (node (lf 126455515504802) (lf 747687700647411734) (lf 126455515504802) (lf 126455515504802)) (lf 14027448519) (lf 1007709) (lf 123157785346106))) (node (node (node (lf 10000343173) (lf 1103463281961631756) (lf 10000343173) (lf 10000343173)) (node (lf 20669939732) (lf 891813892429758502) (lf 20669939732) (lf 20669939732)) (lf 6510321755) (lf 3293511)) (node (node (lf 172051) (lf 792708304429301768) (lf 172051) (lf 172051)) (lf 9445602264933595545760) (lf 13134568226422339960868) (lf 116558702215196)) (node (node (lf 6509830175) (lf 738671705165316116) (lf 6509830175) (lf 6509830175)) (lf 14564335753) (lf 974899) (lf 123157785346106)) (node (node (lf 102815948431523) (lf 114361557975062) (lf 102815948431523) (lf 102815948431523)) (lf 15101206735) (lf 140204310388959) (lf 8412697194487219961932))) (node (node (node (lf 9887797112474236461060) (lf 1103478676735262756) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015911211163) (lf 972878686393663536) (lf 105015911211163) (lf 105015911211163)) (lf 8523603999) (lf 3391835)) (node (node (lf 5972877333) (lf 7969741112153366380552) (lf 5972877333) (lf 5972877333)) (lf 15235375299) (lf 128108608643239) (lf 8265096193911231774748)) (node (node (lf 2886000675) (lf 8560027921910960783380) (lf 2886000675) (lf 2886000675)) (lf 120410282221763) (lf 1108019663920054450) (lf 1671244)) (node (node (lf 103915460059277) (lf 8560027928508030550048) (lf 103915460059277) (lf 103915460059277)) (lf 1744981) (lf 3162371) (lf 9150566961834990714964))) (node (node (node (lf 1695889) (lf 134703329247300) (lf 1695889) (lf 1695889)) (node (lf 11732417495893935505438) (lf 909835988728627270) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 12986944728738600517664) (lf 3342703)) (node (node (lf 120409073868947) (lf 8191327221019652587528) (lf 120409073868947) (lf 120409073868947)) (lf 15369674949) (lf 8121032805) (lf 125355869110316)) (node (node (lf 827429) (lf 1044936278552674324) (lf 827429) (lf 827429)) (lf 114912724082829) (lf 1693419988264484952) (lf 126459138850916)) (node (node (lf 4228243495) (lf 1044936279357980704) (lf 4228243495) (lf 4228243495)) (lf 6376071191) (lf 3408153) (lf 139652607492186)))) (node (node (node (node (lf 1597573) (lf 1103472077786349576) (lf 1597573) (lf 1597573)) (node (lf 864788446912544912) (lf 1044936279626416164) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232909840411) (lf 3309887)) (node (node (lf 11879587985) (lf 7674476113383164837896) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 8781560015069509140550) (lf 106115691323553) (lf 106115691323553)) (lf 15369789635) (lf 3539325)) (node (node (lf 846763051944411276) (lf 6493974566855176880140) (lf 846763051944411276) (lf 846763051944411276)) (lf 15638077639) (lf 13503584176538181550126) (lf 9371927868729675431980)) (node (node (lf 3288653833) (lf 792724797103849494) (lf 3288653833) (lf 3288653833)) (lf 14966972619) (lf 2105533) (lf 139650460008506))) (node (node (node (lf 11074117765) (lf 1103469879568367636) (lf 11074117765) (lf 11074117765)) (node (lf 16644571321) (lf 999900283486847014) (lf 16644571321) (lf 16644571321)) (lf 6510321749) (lf 3244363)) (node (node (lf 117108525670547) (lf 6051252706886319079432) (lf 117108525670547) (lf 117108525670547)) (lf 1597507) (lf 1099005867797004452) (lf 1277980)) (node (node (lf 6510092321) (lf 1044916484389912596) (lf 6510092321) (lf 6510092321)) (lf 972891882010476680) (lf 679987) (lf 136351925076026)) (node (node (lf 12550791339) (lf 891817184522125334) (lf 12550791339) (lf 12550791339)) (lf 15101206673) (lf 1153061708850118878) (lf 8486511192379956658252))) (node (node (node (lf 112710479126669) (lf 1103500666968145956) (lf 112710479126669) (lf 112710479126669)) (node (lf 855787295844155546) (lf 8191246178216592326704) (lf 855787295844155546) (lf 855787295844155546)) (lf 140202699612367) (lf 3408225)) (node (node (lf 2214764553) (lf 7969786148149640167432) (lf 2214764553) (lf 2214764553)) (lf 11953868503918561476612) (lf 128108608413863) (lf 8412697168098940895260)) (node (node (lf 11476967587) (lf 8560036929110215540756) (lf 11476967587) (lf 11476967587)) (lf 14698537163) (lf 2023543) (lf 125358553464916)) (node (node (lf 792728653582860428) (lf 8560036935707285307424) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544200348022960848916) (lf 3350935) (lf 9150593983432754987092))) (node (node (node (lf 1140957193) (lf 118759604838488) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117039) (lf 1071965575314260038) (lf 140200686117039) (lf 140200686117039)) (lf 123710025179297) (lf 3252619)) (node (node (lf 119859250946194) (lf 5903624713299868942348) (lf 119859250946194) (lf 119859250946194)) (lf 117111747289221) (lf 16712016101) (lf 8264979109117012951084)) (node (node (lf 94569074278532) (lf 7969885233938512265236) (lf 94569074278532) (lf 94569074278532)) (lf 112713499443340) (lf 141303956300009) (lf 136354877866086)) (node (node (lf 11879702695) (lf 8560262115688654241824) (lf 11879702695) (lf 11879702695)) (lf 6510288981) (lf 3326235) (lf 9150612004428334268512)))) (node (node (node (node (lf 106663500726404) (lf 1103486371437723656) (lf 106663500726404) (lf 106663500726404)) (node (lf 105564995960976) (lf 8191327236412815376420) (lf 105564995960976) (lf 105564995960976)) (lf 104576584825607806998102042) (lf 3547567)) (node (node (lf 1204243) (lf 6124985639985762959368) (lf 1204243) (lf 1204243)) (lf 106115557171361) (lf 1859779) (lf 3441023)) (node (node (lf 6375612447) (lf 7674638245168773726220) (lf 6375612447) (lf 6375612447)) (lf 15637995657) (lf 17114718415) (lf 9371954890327439704108)) (node (node (lf 7046832165) (lf 101166881308694) (lf 7046832165) (lf 7046832165)) (lf 16040845519) (lf 69826438225983) (lf 136352327729216))) (node (node (node (lf 13221798021) (lf 134701314785302) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 7969930279830390702118) (lf 16644571321) (lf 16644571321)) (lf 6241820701) (lf 3211601)) (node (node (lf 116558702747794) (lf 6493992579054663139336) (lf 116558702747794) (lf 116558702747794)) (lf 13356277955) (lf 1892455) (lf 9371783744745506291740)) (node (node (lf 123708011454621) (lf 828750302298767380) (lf 123708011454621) (lf 123708011454621)) (lf 1044953874766004360) (lf 2007251) (lf 126456722931776)) (node (node (lf 26941055131685) (lf 999917870841004054) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 1148553160883421374) (lf 9150611993433217990732))) (node (node (node (lf 112711552835717) (lf 134702523793446) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107357) (lf 936853188446388286) (lf 12685107357) (lf 12685107357)) (lf 139653010940110) (lf 3391845)) (node (node (lf 1261056276323008520) (lf 891813890416492552) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 14295802051) (lf 8781695141208057757862) (lf 9150593952646429409308)) (node (node (lf 12013854883) (lf 7010555462912068419604) (lf 12013854883) (lf 12013854883)) (lf 44535388921925) (lf 8523800679) (lf 123159932829786)) (node (node (lf 1433647) (lf 7969786161343779700768) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 3244301) (lf 9371981933915436531796))) (node (node (node (lf 3288473609) (lf 134706147819630) (lf 3288473609) (lf 3288473609)) (node (lf 139650863194286) (lf 972891881070067792) (lf 139650863194286) (lf 139650863194286)) (lf 141302345441441) (lf 3449251)) (node (node (lf 18143888187405) (lf 6493920523659648335884) (lf 18143888187405) (lf 18143888187405)) (lf 1630279) (lf 15235375275) (lf 8043699245025388494892)) (node (node (lf 125355869642884) (lf 7969930269934786052116) (lf 125355869642884) (lf 125355869642884)) (lf 5436465223) (lf 9445854497302812360888) (lf 139654620758136)) (node (node (lf 12819226795) (lf 7305658340891777351716) (lf 12819226795) (lf 12819226795)) (lf 794713) (lf 3309863) (lf 139653010145376)))) (node (node (node (node (lf 2483134469) (lf 1103500665089097736) (lf 2483134469) (lf 2483134469)) (node (lf 12550824099) (lf 7969786164642314584102) (lf 12550824099) (lf 12550824099)) (lf 122060489244874) (lf 3342661)) (node (node (lf 12013756563) (lf 8559955857719852957704) (lf 12013756563) (lf 12013756563)) (lf 141300197695649) (lf 59930162274341) (lf 8412490002516081475612)) (node (node (lf 4228112407) (lf 936849886958714892) (lf 4228112407) (lf 4228112407)) (lf 15638143173) (lf 1144045712428351662) (lf 126455380754476)) (node (node (lf 10994520702001000833058) (lf 972874282441244694) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1513262256791076880) (lf 141304358953199) (lf 8412670172889455689804))) (node (node (node (lf 9664798852) (lf 1103478676466827296) (lf 9664798852) (lf 9664798852)) (node (lf 11585104751532957909018) (lf 855785096081817648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825498701915) (lf 3391829)) (node (node (lf 188435) (lf 8560027915313891016712) (lf 188435) (lf 188435)) (lf 13624729795) (lf 61029808365639) (lf 8412634117704157593628)) (node (node (lf 123158188531868) (lf 6493992585651732906004) (lf 123158188531868) (lf 123158188531868)) (lf 1486237360290627659) (lf 2023603) (lf 119860458373196)) (node (node (lf 11068532857727317475340) (lf 6125057710773940551712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295916691) (lf 17249018081) (lf 139651667968076))) (node (node (node (lf 918828891648401540) (lf 1103496269726875696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 864795044787617948) (lf 909834889216999492) (lf 864795044787617948) (lf 864795044787617948)) (lf 53332690018337) (lf 3457383)) (node (node (lf 10404369013426501148690) (lf 1044936277747367944) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125908377182403) (lf 1908841) (lf 139648446742556)) (node (node (lf 8338730055520019054755) (lf 891813891221798932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 51132727140421) (lf 16712130791) (lf 126458870415456)) (node (node (lf 7449485359) (lf 909828290536620064) (lf 7449485359) (lf 7449485359)) (lf 1098995421161226388) (lf 3211535) (lf 123159932829786))) (node (node (node (lf 5436219409) (lf 1103509466014089296) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028272) (lf 1044953873154637912) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214564909216) (lf 3187075)) (node (node (lf 103914386186389) (lf 7305577262904345001996) (lf 103914386186389) (lf 103914386186389)) (lf 15503777987) (lf 15168258218) (lf 8043735273822407524396)) (node (node (lf 11678310562) (lf 8560289130689348747284) (lf 11678310562) (lf 11678310562)) (lf 6375989319) (lf 1040507) (lf 116560715481146)) (node (node (lf 16040583343) (lf 7305703376888051138596) (lf 16040583343) (lf 16040583343)) (lf 8120901717) (lf 3457325) (lf 139653278580836))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1103463281693196296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11215908654132681342992) (lf 936849888569327652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16711950553) (lf 3473717)) (node (node (lf 10805715081) (lf 5460866824533992112136) (lf 10805715081) (lf 10805715081)) (node (lf 106115691389105) (lf 7969885257028256448574) (lf 106115691389105) (lf 106115691389105)) (lf 6913024035) (lf 3441021)) (node (node (lf 103914386137229) (lf 8559955859918876213260) (lf 103914386137229) (lf 103914386137229)) (lf 15637995717) (lf 1648378493358686254) (lf 9371900847131911159852)) (node (node (lf 3288653861) (lf 792723697592205334) (lf 3288653861) (lf 3288653861)) (lf 14966989007) (lf 893021) (lf 125356808634426))) (node (node (node (lf 11074084997) (lf 1103478675124649996) (lf 11074084997) (lf 11074084997)) (node (lf 169328146415636) (lf 909828290939273254) (lf 169328146415636) (lf 169328146415636)) (lf 6241869909) (lf 3342663)) (node (node (lf 237589) (lf 101164196741128) (lf 237589) (lf 237589)) (lf 9445602264933595480224) (lf 128108474425541) (lf 119857237147676)) (node (node (lf 4362346525) (lf 747678904554274836) (lf 4362346525) (lf 4362346525)) (lf 15638077577) (lf 1007715) (lf 125356808634426)) (node (node (lf 11611234467) (lf 118759604551702) (lf 11611234467) (lf 11611234467)) (lf 15101206733) (lf 140204310388927) (lf 119860458373196))) (node (node (node (lf 9887797121270329483268) (lf 134702523777060) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102816351084699) (lf 999900284157935664) (lf 102816351084699) (lf 102816351084699)) (lf 123710025195727) (lf 3490139)) (node (node (lf 2214780937) (lf 8560036922513145774088) (lf 2214780937) (lf 2214780937)) (lf 8338874188302428700867) (lf 135805726957799) (lf 8412670146501176623132)) (node (node (lf 3422871587) (lf 6494001592850987663380) (lf 3422871587) (lf 3422871587)) (lf 13758980291) (lf 2040053) (lf 139651667968076)) (node (node (lf 97318390243469) (lf 6494001599448057430048) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 3187075) (lf 8412724220483030745172))) (node (node (node (lf 1695919) (lf 134703463465030) (lf 1695919) (lf 1695919)) (node (lf 11732696719620923834398) (lf 972886383511928902) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 12986944727638820388896) (lf 3482023)) (node (node (lf 102265051635858) (lf 8560262102494514708488) (lf 102265051635858) (lf 102265051635858)) (lf 14295801989) (lf 136904835916005) (lf 1409068)) (node (node (lf 6778363941) (lf 1071957876316946452) (lf 6778363941) (lf 6778363941)) (lf 112713566560397) (lf 206716307161192) (lf 1867876)) (node (node (lf 7449468967) (lf 7969903254934091546656) (lf 7449468967) (lf 7449468967)) (lf 5973270551) (lf 3522841) (lf 9372063002007264231514)))) (node (node (node (node (lf 1335443) (lf 1103473177297993736) (lf 1335443) (lf 1335443)) (node (lf 105564995961004) (lf 1071957877390688292) (lf 105564995961004) (lf 105564995961004)) (lf 104576584825608357357961290) (lf 3350935)) (node (node (lf 14027071633) (lf 666607513118081032) (lf 14027071633) (lf 14027071633)) (node (lf 141300197744817) (lf 8560262142076933308496) (lf 141300197744817) (lf 141300197744817)) (lf 15369789603) (lf 3359103)) (node (node (lf 846764701413179532) (lf 828753600296828940) (lf 846764701413179532) (lf 846764701413179532)) (lf 14027382921) (lf 17114718439) (lf 8412724198492798189612)) (node (node (lf 7046832167) (lf 101166210138134) (lf 7046832167) (lf 7046832167)) (lf 16040714443) (lf 2007229) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 1103473178103300116) (lf 13221601413) (lf 13221601413)) (node (lf 16644571321) (lf 1044936279760633894) (lf 16644571321) (lf 16644571321)) (lf 6510321741) (lf 3342667)) (node (node (lf 117108525670533) (lf 828750301493461000) (lf 117108525670533) (lf 117108525670533)) (lf 4765294659) (lf 9003056068993060733092) (lf 8043618171436002656284)) (node (node (lf 87046201075363972919820304) (lf 6493947549655459119124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1044949476048404616) (lf 13651140118577370775602) (lf 112163071557696)) (node (node (lf 12550758563) (lf 972881979022753814) (lf 12550758563) (lf 12550758563)) (lf 1008921229322190992) (lf 1153061708850118846) (lf 123158993305676))) (node (node (node (lf 112711552868493) (lf 1103509463061299236) (lf 112711552868493) (lf 112711552868493)) (node (lf 846779546229620890) (lf 8191327243009885143088) (lf 846779546229620890) (lf 846779546229620890)) (lf 123160269373646) (lf 3440993)) (node (node (lf 5972959253) (lf 8560081958509419560968) (lf 5972959253) (lf 5972959253)) (lf 11953940561512599404548) (lf 131407143297191) (lf 119857237147676)) (node (node (lf 12013838499) (lf 6494019607249497178132) (lf 12013838499) (lf 12013838499)) (lf 14698504387) (lf 8523817079) (lf 126458065109076)) (node (node (lf 846773498580123788) (lf 7231916398394055458848) (lf 846773498580123788) (lf 846773498580123788)) (lf 119311307530437) (lf 3514795) (lf 125358553464916))) (node (node (node (lf 2214731789) (lf 134705074077790) (lf 2214731789) (lf 2214731789)) (node (lf 140200551866543) (lf 936859785516154954) (lf 140200551866543) (lf 140200551866543)) (lf 123710025113761) (lf 3375481)) (node (node (lf 1286173) (lf 6051198665889813790732) (lf 1286173) (lf 1286173)) (lf 125907840311429) (lf 136355080093924) (lf 102266124582956)) (node (node (lf 125355869642914) (lf 8560181044298291658772) (lf 125355869642914) (lf 125355869642914)) (lf 114362968211596) (lf 136905775456441) (lf 139653412798566)) (node (node (lf 12819243183) (lf 8560289137286418513952) (lf 12819243183) (lf 12819243183)) (lf 8120901717) (lf 3277089) (lf 9371972933313251541088)))) (node (node (node (node (lf 1089541) (lf 1103489669972656136) (lf 1089541) (lf 1089541)) (node (lf 105564995944592) (lf 828755801064947750) (lf 105564995944592) (lf 105564995944592)) (lf 122610245066955) (lf 3178821)) (node (node (lf 10403094675) (lf 6493920521460625080328) (lf 10403094675) (lf 10403094675)) (lf 106115557105825) (lf 1859747) (lf 3506559)) (node (node (lf 2080595991) (lf 855785093665898508) (lf 2080595991) (lf 2080595991)) (lf 14564335813) (lf 17114718383) (lf 125355869110316)) (node (node (lf 7046733833) (lf 882802288551657494) (lf 7046733833) (lf 7046733833)) (lf 1712209) (lf 14093884496544902529118) (lf 139650862661696))) (node (node (node (lf 1122313) (lf 16443179030) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 8191327237512327004198) (lf 1531963) (lf 1531963)) (lf 6241755165) (lf 3244369)) (node (node (lf 116558232961156) (lf 828752500516749320) (lf 116558232961156) (lf 116558232961156)) (lf 13624713411) (lf 61029942616135) (lf 105563585773596)) (node (node (lf 123708011454609) (lf 7969714097152671875092) (lf 123708011454609) (lf 123708011454609)) (lf 1663051) (lf 2007219) (lf 1572928)) (node (node (lf 26941055131661) (lf 1044953867785797654) (lf 26941055131661) (lf 26941055131661)) (lf 745555) (lf 17249067257) (lf 9371972922318135263308))) (node (node (node (lf 112711552966797) (lf 134702523875376) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559213) (lf 972881985465417790) (lf 12953559213) (lf 12953559213)) (lf 139652943790286) (lf 3457381)) (node (node (lf 1269787) (lf 936849886690279432) (lf 1269787) (lf 1269787)) (lf 15369543875) (lf 9076843046387410583718) (lf 125354795368476)) (node (node (lf 15235080355) (lf 7969786154746709934100) (lf 15235080355) (lf 15235080355)) (lf 44535388921869) (lf 1040503) (lf 1785946)) (node (node (lf 3288719403) (lf 8560081971703559094304) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109380) (lf 3293453) (lf 136353669906516))) (node (node (node (lf 5435957257) (lf 1103500669249847366) (lf 5435957257) (lf 5435957257)) (node (lf 139650796044462) (lf 999913478834339920) (lf 139650796044462) (lf 139650796044462)) (lf 141302345375905) (lf 3473785)) (node (node (lf 88521223397525) (lf 828743704692031500) (lf 88521223397525) (lf 88521223397525)) (lf 6912794691) (lf 15973761226) (lf 8412634126500250615852)) (node (node (lf 6912532515) (lf 8191327227616722354196) (lf 6912532515) (lf 6912532515)) (lf 6376005711) (lf 9445854497302812229816) (lf 112162668904506)) (node (node (lf 16040452267) (lf 7969741127546529169444) (lf 16040452267) (lf 16040452267)) (lf 991321) (lf 3195179) (lf 9372063005305799114848)))) (node (node (node (node (lf 4630618117) (lf 1103503963624030216) (lf 4630618117) (lf 4630618117)) (node (lf 12550824083) (lf 8560081975002093977638) (lf 12550824083) (lf 12550824083)) (lf 122060489244826) (lf 3162439)) (node (node (lf 14161240211) (lf 720650709317632008) (lf 14161240211) (lf 14161240211)) (lf 141300197630113) (lf 13134568226422340206660) (lf 94568469331996)) (node (node (lf 6375596055) (lf 999900281742016524) (lf 6375596055) (lf 6375596055)) (lf 14564237449) (lf 1007735) (lf 136350985551916)) (node (node (lf 1342097980676988962) (lf 999895880608120854) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1513262256791060496) (lf 141304358953151) (lf 116561923440716))) (node (node (node (lf 1155085) (lf 134702523744288) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 891813893100847152) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8523620447) (lf 3490133)) (node (node (lf 253975) (lf 6494001586253917896712) (lf 253975) (lf 253975)) (lf 14161600707) (lf 61029808136231) (lf 112160655638556)) (node (node (lf 1008911880453062800) (lf 828752501322055700) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1486237360290619458) (lf 1859795) (lf 123158993305676)) (node (node (lf 97318390292645) (lf 6493992592248802672672) (lf 97318390292645) (lf 97318390292645)) (lf 14698569923) (lf 17249018049) (lf 8265123246295321624660))) (node (node (node (lf 647215) (lf 1103500667773452336) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 936856486981271620) (lf 1564735) (lf 1564735)) (lf 53332689952801) (lf 3211631)) (node (node (lf 102814874558611) (lf 7453367386077380771848) (lf 102814874558611) (lf 102814874558611)) (lf 14295867589) (lf 66527500755045) (lf 116559775957036)) (node (node (lf 1351717) (lf 936849887495585812) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 17114783975) (lf 1835104)) (node (node (lf 3154468903) (lf 936849888300892192) (lf 3154468903) (lf 3154468903)) (lf 1098997070629994644) (lf 3244303) (lf 9150593986731289870426))) (node (node (node (lf 9731940489) (lf 1103503968992739416) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028256) (lf 1071975470918910040) (lf 175926223028256) (lf 175926223028256)) (lf 1153045214564843680) (lf 3219847)) (node (node (lf 103914386186381) (lf 7453151215494289850380) (lf 103914386186381) (lf 103914386186381)) (lf 15503843527) (lf 7315693645) (lf 8265096202707324796972)) (node (node (lf 126455515504802) (lf 738678302235164694) (lf 126455515504802) (lf 126455515504802)) (lf 7449731143) (lf 1007707) (lf 9371900854828492554298)) (node (node (lf 8781505959783715651750) (lf 7969786163542802956324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8120967257) (lf 3309873) (lf 136354877866086))))) (node (node (node (node (node (lf 1204357) (lf 134699301388296) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 972878685588357156) (lf 106114751783085) (lf 106114751783085)) (lf 136354476007636) (lf 3522869)) (node (node (lf 11879456905) (lf 7231754255613330292744) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389089) (lf 8191246185913173721150) (lf 106115691389089) (lf 106115691389089)) (lf 15504023779) (lf 3473789)) (node (node (lf 846764701413228692) (lf 8781316788803793485836) (lf 846764701413228692) (lf 846764701413228692)) (lf 13356277897) (lf 1648386740299874350) (lf 8265123224305089069100)) (node (node (lf 2617548809) (lf 101166075904022) (lf 2617548809) (lf 2617548809)) (lf 16040730831) (lf 208915397443676) (lf 126456320278586))) (node (node (node (lf 13221568645) (lf 134702523580428) (lf 13221568645) (lf 13221568645)) (node (lf 20669825044) (lf 936849888703545382) (lf 20669825044) (lf 20669825044)) (lf 6241869901) (lf 3162443)) (node (node (lf 696341) (lf 972852292208476168) (lf 696341) (lf 696341)) (lf 9445602264933327044768) (lf 128108474179749) (lf 123155772080156)) (node (node (lf 6509830173) (lf 101165002047508) (lf 6509830173) (lf 6509830173)) (lf 15638143113) (lf 1007667) (lf 126456320278586)) (node (node (lf 12550774955) (lf 122058139484182) (lf 12550774955) (lf 12550774955)) (lf 14027432081) (lf 140204310257855) (lf 9150566957436944203852))) (node (node (node (lf 112709673787525) (lf 1103489671851704356) (lf 112709673787525) (lf 112709673787525)) (node (lf 855787295844221098) (lf 1044936280431722544) (lf 855787295844221098) (lf 855787295844221098)) (lf 140202833862875) (lf 3318163)) (node (node (lf 5972959255) (lf 828759097586614280) (lf 5972959255) (lf 5972959255)) (lf 1613893) (lf 131407277777095) (lf 116558702215196)) (node (node (lf 6644097059) (lf 828753600833699860) (lf 6644097059) (lf 6644097059)) (lf 14698520779) (lf 2007269) (lf 119860995244116)) (node (node (lf 103915460010125) (lf 828753601639006240) (lf 103915460010125) (lf 103915460010125)) (lf 12544200349672429731908) (lf 3195139) (lf 8486511196778003169364))) (node (node (node (lf 13825851536) (lf 134704134553680) (lf 13825851536) (lf 13825851536)) (node (lf 106115691405487) (lf 999907981276201030) (lf 106115691405487) (lf 106115691405487)) (lf 123710025179345) (lf 3359091)) (node (node (lf 119857237680274) (lf 666609712141336588) (lf 119857237680274) (lf 119857237680274)) (lf 15369543813) (lf 15638257893) (lf 7822257251347178405932)) (node (node (lf 125905692565667) (lf 7969849205141493235732) (lf 125905692565667) (lf 125905692565667)) (lf 114362968260804) (lf 206716307161176) (lf 139653278580836)) (node (node (lf 7449600047) (lf 8560226086891635212320) (lf 7449600047) (lf 7449600047)) (lf 6375923735) (lf 3195163) (lf 8486529217773582450784)))) (node (node (node (node (lf 1597587) (lf 1103478674856214536) (lf 1597587) (lf 1597587)) (node (lf 97318457409680) (lf 7969885242734605287460) (lf 97318457409680) (lf 97318457409680)) (lf 104576584825608357357961242) (lf 3408193)) (node (node (lf 14027202705) (lf 5903624711100845686792) (lf 14027202705) (lf 14027202705)) (node (lf 141300197744801) (lf 8560289163674697580624) (lf 141300197744801) (lf 141300197744801)) (lf 1892579) (lf 3383707)) (node (node (lf 2214846487) (lf 7674593209172499939340) (lf 2214846487) (lf 2214846487)) (lf 15638143175) (lf 16040911055) (lf 123156845821996)) (node (node (lf 7046750217) (lf 891803990382395414) (lf 7046750217) (lf 7046750217)) (lf 14966972615) (lf 17181868220) (lf 125357211287616))) (node (node (node (lf 11074183301) (lf 134702523645972) (lf 11074183301) (lf 11074183301)) (node (lf 2031801) (lf 1071957877524906022) (lf 2031801) (lf 2031801)) (lf 6510321693) (lf 3490125)) (node (node (lf 85771907383428) (lf 7969714090555602108424) (lf 85771907383428) (lf 85771907383428)) (lf 5033730115) (lf 1099004218327990436) (lf 8412553052910864777244)) (node (node (lf 106113677893777) (lf 6051252713483388846100) (lf 106113677893777) (lf 106113677893777)) (lf 1044953874094915720) (lf 2023669) (lf 123158187999296)) (node (node (lf 837765199746654370) (lf 999903577189629974) (lf 837765199746654370) (lf 837765199746654370)) (lf 1728595) (lf 1153061708849987774) (lf 9150593979034708475980))) (node (node (node (lf 95118293049477) (lf 1103512761596231716) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559227) (lf 882809992917844030) (lf 12953559227) (lf 12953559227)) (lf 139653010940122) (lf 3490145)) (node (node (lf 5972860937) (lf 855785093397463048) (lf 5972860937) (lf 5972860937)) (lf 11953940565911115702276) (lf 9076870068535266394310) (lf 8412724189696705167388)) (node (node (lf 15235063971) (lf 828755799856988180) (lf 15235063971) (lf 15235063971)) (lf 981897982156300482) (lf 8121147495) (lf 1736788)) (node (node (lf 846771849111306380) (lf 7305703374689027883040) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311307530389) (lf 3178765) (lf 9150611997831264501844))) (node (node (node (lf 3288473613) (lf 134705745166440) (lf 3288473613) (lf 3288473613)) (node (lf 105565935583406) (lf 999910180299456586) (lf 105565935583406) (lf 105565935583406)) (lf 141302345490593) (lf 3408249)) (node (node (lf 18143888236565) (lf 6124985642184786214924) (lf 18143888236565) (lf 18143888236565)) (lf 125908377182341) (lf 16040878283) (lf 9371783753541599313964)) (node (node (lf 1026915284114751620) (lf 7674755343157132083220) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1695823) (lf 136904835801273) (lf 2031736)) (node (node (lf 16040468655) (lf 6494001601647080685604) (lf 16040468655) (lf 16040468655)) (lf 729173) (lf 3211559) (lf 126458870415456)))) (node (node (node (node (lf 872488965) (lf 1103490769484300296) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 828759099599880230) (lf 1466419) (lf 1466419)) (lf 122610245001371) (lf 3195205)) (node (node (lf 12013707411) (lf 828743704423596040) (lf 12013707411) (lf 12013707411)) (lf 106115288670369) (lf 1876069) (lf 94568469331996)) (node (node (lf 4228112411) (lf 882806691430170636) (lf 4228112411) (lf 4228112411)) (lf 15638077637) (lf 140203773452495) (lf 9150611975841031946284)) (node (node (lf 7046832137) (lf 891809487940616214) (lf 7046832137) (lf 7046832137)) (lf 12396644407632502292496) (lf 14093884496544902529086) (lf 8043735291414593568844))) (node (node (node (lf 73733) (lf 134704670638102) (lf 73733) (lf 73733)) (node (lf 34638576050203) (lf 972878685991010346) (lf 34638576050203) (lf 34638576050203)) (lf 1826911) (lf 3293521)) (node (node (lf 954848892909928580) (lf 7305649318299359805448) (lf 954848892909928580) (lf 954848892909928580)) (lf 14161584323) (lf 61029942616103) (lf 7822338307344378200092)) (node (node (lf 105563922071696) (lf 8560009907512451268628) (lf 105563922071696) (lf 105563922071696)) (lf 12175256455500821782594) (lf 2023651) (lf 136352327729216)) (node (node (lf 59926403964965) (lf 828753601236353050) (lf 59926403964965) (lf 59926403964965)) (lf 14698586323) (lf 17249067233) (lf 126457528238156))) (node (node (node (lf 774704907479523460) (lf 1103489672657010736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953559197) (lf 999903583229689918) (lf 12953559197) (lf 12953559197)) (lf 1843297) (lf 3506533)) (node (node (lf 50031738724379) (lf 972878683709308936) (lf 50031738724379) (lf 50031738724379)) (lf 117111747289283) (lf 9076870068535266164902) (lf 126454307012636)) (node (node (lf 12013887651) (lf 8560081965106489327636) (lf 12013887651) (lf 12013887651)) (lf 59928551710789) (lf 974951) (lf 136354072559706)) (node (node (lf 3288719399) (lf 855785095008075808) (lf 3288719399) (lf 3288719399)) (lf 1098997070630109332) (lf 3326221) (lf 139652204838996))) (node (node (node (lf 3288604689) (lf 1103509465343000646) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 1044949475108126800) (lf 1581121) (lf 1581121)) (lf 1153045214564909264) (lf 3506553)) (node (node (lf 88521223397517) (lf 7010429357724455305228) (lf 88521223397517) (lf 88521223397517)) (lf 1468229558850871362) (lf 15973761194) (lf 112161729380396)) (node (node (lf 6912598055) (lf 8560262109091584475156) (lf 6912598055) (lf 6912598055)) (lf 7449747535) (lf 9187586568371679461560) (lf 8043735281518988918842)) (node (node (lf 12819226791) (lf 8560036937906308562980) (lf 12819226791) (lf 12819226791)) (lf 66526963769429) (lf 3260715) (lf 126459138850916)))) (node (node (node (node (lf 4630683653) (lf 1103509461182251016) (lf 4630683653) (lf 4630683653)) (node (lf 102266595197074) (lf 855785095410728998) (lf 102266595197074) (lf 102266595197074)) (lf 122060489179290) (lf 3211591)) (node (node (lf 945853788618653843) (lf 738665108095549448) (lf 945853788618653843) (lf 945853788618653843)) (lf 7121298999747529801888) (lf 13134568226422340206628) (lf 102265050841116)) (node (node (lf 6375858207) (lf 1044936278015803404) (lf 6375858207) (lf 6375858207)) (lf 15637979273) (lf 974947) (lf 139649520484396)) (node (node (lf 1342104577880981547) (lf 104465953177622) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14027448525) (lf 141304358887647) (lf 9150539935839179931724))) (node (node (node (lf 42334217805837) (lf 1103509462792863776) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015911276715) (lf 909828291610361904) (lf 105015911276715) (lf 105015911276715)) (lf 69825498701855) (lf 3539285)) (node (node (lf 2214780949) (lf 828753600028393480) (lf 2214780949) (lf 2214780949)) (lf 15235342531) (lf 108203214782563847118798918) (lf 9150503880653881835548)) (node (node (lf 123158188531856) (lf 7305649324896429572116) (lf 123158188531856) (lf 123158188531856)) (lf 120410416455883) (lf 1859763) (lf 125358016593996)) (node (node (lf 97318390292621) (lf 7969732118148251156512) (lf 97318390292621) (lf 97318390292621)) (lf 14698569875) (lf 17248821441) (lf 8412697198885266473044))) (node (node (node (lf 1216014783430770704) (lf 1103503966308384816) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 69823350956091) (lf 999906881764573252) (lf 69823350956091) (lf 69823350956091)) (lf 53332287299617) (lf 3285391)) (node (node (lf 120407060603027) (lf 7674728314962298044424) (lf 120407060603027) (lf 120407060603027)) (lf 15369609413) (lf 7047274597) (lf 119858310889516)) (node (node (lf 368677) (lf 972878684514615316) (lf 368677) (lf 368677)) (lf 100344827939107644646129676) (lf 139654621749478) (lf 136354475212896)) (node (node (lf 4228243499) (lf 972878685319921696) (lf 4228243499) (lf 4228243499)) (lf 5973368903) (lf 3293455) (lf 9371972930014716657754))) (node (node (node (lf 10805715085) (lf 1103509466550960216) (lf 10805715085) (lf 10805715085)) (node (lf 175926222913568) (lf 1044957171689521246) (lf 175926222913568) (lf 175926222913568)) (lf 1153045214162190496) (lf 3375485)) (node (node (lf 88521223348365) (lf 7674512144379207122956) (lf 88521223348365) (lf 88521223348365)) (lf 126457663250626) (lf 7315693613) (lf 8412670155297269645356)) (node (node (lf 15436406946) (lf 101165807435798) (lf 15436406946) (lf 15436406946)) (lf 7449862223) (lf 1007675) (lf 119859250413626)) (node (node (lf 1450033) (lf 8560081973902582349860) (lf 1450033) (lf 1450033)) (lf 15101272277) (lf 3375413) (lf 139653412798566))))) (node (node (node (node (node (lf 1335429) (lf 1103469878763061256) (lf 1335429) (lf 1335429)) (node (lf 106114751766673) (lf 999900283352629284) (lf 106114751766673) (lf 106114751766673)) (lf 1794139) (lf 3391803)) (node (node (lf 14026940553) (lf 7453115184498247565320) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744825) (lf 8191327250706466537534) (lf 141300197744825) (lf 141300197744825)) (lf 1876195) (lf 3506557)) (node (node (lf 846764701413228684) (lf 792710503452557324) (lf 846764701413228684) (lf 846764701413228684)) (lf 14564335815) (lf 13503584176538181550126) (lf 119858310889516)) (node (node (lf 7046750245) (lf 972867685371379734) (lf 7046750245) (lf 7046750245)) (lf 13893198023) (lf 2105589) (lf 136351925076026))) (node (node (node (lf 10000375941) (lf 134700106694676) (lf 10000375941) (lf 10000375941)) (node (lf 1573049) (lf 972878685722574886) (lf 1573049) (lf 1573049)) (lf 6241869853) (lf 3195211)) (node (node (lf 5704491029) (lf 1044909887320145928) (lf 5704491029) (lf 5704491029)) (lf 9445602263833815416992) (lf 1099005867797004484) (lf 125354795368476)) (node (node (lf 53330676293661) (lf 972858889278242836) (lf 53330676293661) (lf 53330676293661)) (lf 1044953874766020804) (lf 811059) (lf 1523770)) (node (node (lf 11745452195) (lf 127555697704982) (lf 11745452195) (lf 11745452195)) (lf 123709085556881) (lf 140203773386943) (lf 8412724216084984234060))) (node (node (node (lf 95118293082253) (lf 1103490771363348516) (lf 95118293082253) (lf 95118293082253)) (node (lf 855787295844221082) (lf 7969849220534656024624) (lf 855787295844221082) (lf 855787295844221082)) (lf 140202833862863) (lf 3375457)) (node (node (lf 5972877321) (lf 7305703361494888349704) (lf 5972877321) (lf 5972877321)) (lf 55531042086981) (lf 131407277777063) (lf 9150539909450900865052)) (node (node (lf 11208532131) (lf 7969741118750436147220) (lf 11208532131) (lf 11208532131)) (lf 13893198019) (lf 2007253) (lf 123159530176596)) (node (node (lf 846773498580123812) (lf 7969741125347505913888) (lf 846773498580123812) (lf 846773498580123812)) (lf 12544200349672429731860) (lf 3318163) (lf 123159530176596))) (node (node (node (lf 1187857) (lf 134704671424600) (lf 1187857) (lf 1187857)) (node (lf 140200686117051) (lf 1044943977549987910) (lf 140200686117051) (lf 140200686117051)) (lf 141302345490649) (lf 3424627)) (node (node (lf 119859250954395) (lf 5682263784414951669772) (lf 119859250954395) (lf 119859250954395)) (lf 125908377247941) (lf 16712016103) (lf 8043618180232095678508)) (node (node (lf 125905692565637) (lf 7969876226739257507860) (lf 125905692565637) (lf 125905692565637)) (lf 114362968260748) (lf 206716307046488) (lf 1884262)) (node (node (lf 11879702699) (lf 8191327234213792120864) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3293467) (lf 125359358771296)))) (node (node (node (node (lf 1597603) (lf 134702523547656) (lf 1597603) (lf 1597603)) (node (lf 864788446912544912) (lf 8191291207615796346916) (lf 864788446912544912) (lf 864788446912544912)) (lf 104576584816600607743361050) (lf 3522881)) (node (node (lf 7674638256168252833928) (lf 6051198663690790535176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115557171377) (lf 8560289168072744091736) (lf 106115557171377) (lf 106115557171377)) (lf 15504007331) (lf 3408255)) (node (node (lf 4228128799) (lf 828759097855049740) (lf 4228128799) (lf 4228128799)) (lf 14564253833) (lf 16040911023) (lf 9150593961442522431532)) (node (node (lf 3288637449) (lf 972868784883023894) (lf 3288637449) (lf 3288637449)) (lf 16040714439) (lf 2089087) (lf 126456722931776))) (node (node (node (lf 13221666949) (lf 1103509461987557396) (lf 13221666949) (lf 13221666949)) (node (lf 16644571321) (lf 7969885243834116915238) (lf 16644571321) (lf 16644571321)) (lf 6241820749) (lf 3178833)) (node (node (lf 954848892909928580) (lf 6125057697579801018376) (lf 954848892909928580) (lf 954848892909928580)) (lf 5033746499) (lf 1099005867796758692) (lf 102265050841116)) (node (node (lf 123705863938193) (lf 6493974571253223391252) (lf 123705863938193) (lf 123705863938193)) (lf 1044953874766020744) (lf 2007267) (lf 125357211287616)) (node (node (lf 1417261) (lf 972888576092618774) (lf 1417261) (lf 1417261)) (lf 696403) (lf 1153061708313116862) (lf 125358016593996))) (node (node (node (lf 112710479093893) (lf 1103478676869480486) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685107373) (lf 891817192172601406) (lf 12685107373) (lf 12685107373)) (lf 1144037465621479630) (lf 3514795)) (node (node (lf 5972959241) (lf 882806691161735176) (lf 5972959241) (lf 5972959241)) (lf 13758931139) (lf 9076870068535266394278) (lf 123155772080156)) (node (node (lf 11476983971) (lf 828759098391920660) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 991351) (lf 139652204838996)) (node (node (lf 846773498580074636) (lf 7674638256163890004000) (lf 846773498580074636) (lf 846773498580074636)) (lf 117112149942421) (lf 3195149) (lf 126458065109076))) (node (node (node (lf 5435957261) (lf 127555697860712) (lf 5435957261) (lf 5435957261)) (node (lf 139650863194298) (lf 1071967774337515594) (lf 139650863194298) (lf 139650863194298)) (lf 123709622460577) (lf 3424633)) (node (node (lf 18143888236557) (lf 6272559594774731063308) (lf 18143888236557) (lf 18143888236557)) (lf 8412670172895966150788) (lf 16040681643) (lf 7822338316140471222316)) (node (node (lf 125355399856260) (lf 7969903248337021779988) (lf 125355399856260) (lf 125355399856260)) (lf 5436465227) (lf 9445854497302812360920) (lf 2080894)) (node (node (lf 11745452199) (lf 828753601907441700) (lf 11745452199) (lf 11745452199)) (lf 8120967257) (lf 3227943) (lf 136354475212896)))) (node (node (node (node (lf 1409392645) (lf 1103496267042521096) (lf 1409392645) (lf 1409392645)) (node (lf 483379) (lf 7305703377987562766374) (lf 483379) (lf 483379)) (lf 120410684874907) (lf 3227973)) (node (node (lf 14161191059) (lf 7969660047360073564168) (lf 14161191059) (lf 14161191059)) (lf 141300197695665) (lf 57731139018789) (lf 7822194192156302082076)) (node (node (lf 6375596059) (lf 909828289194442764) (lf 6375596059) (lf 6375596059)) (lf 14027366537) (lf 140203773452463) (lf 9371972904725949218860)) (node (node (lf 1400875) (lf 936845484885409814) (lf 1400875) (lf 1400875)) (lf 1513254010252525584) (lf 14093884496544902398014) (lf 8265096220299510841420))) (node (node (node (lf 9731907717) (lf 134705744510998) (lf 9731907717) (lf 9731907717)) (node (lf 11585104751532957909034) (lf 1044936280029069354) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6510338139) (lf 3342673)) (node (node (lf 116558702747780) (lf 7969732104954111623176) (lf 116558702747780) (lf 116558702747780)) (lf 15235326147) (lf 57731273252903) (lf 8043699236229295472668)) (node (node (lf 123156108116112) (lf 6125057704176870785044) (lf 123156108116112) (lf 123156108116112)) (lf 1486230763086635074) (lf 2023635) (lf 116561923440716)) (node (node (lf 26941055082509) (lf 936849887898239002) (lf 26941055082509) (lf 26941055082509)) (lf 14295916739) (lf 17249067201) (lf 136353133035596))) (node (node (node (lf 918820095555379332) (lf 1103490772168654896) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992669) (lf 1044939579503476798) (lf 12684992669) (lf 12684992669)) (lf 53332690018385) (lf 3408231)) (node (node (lf 10404224882845128286226) (lf 999900281473581064) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 125907840311491) (lf 9076870067985174806694) (lf 136349911810076)) (node (node (lf 15235113123) (lf 882806691967041556) (lf 15235113123) (lf 15235113123)) (lf 42336231399437) (lf 17114800375) (lf 125359358771296)) (node (node (lf 4228259887) (lf 891813892027105312) (lf 4228259887) (lf 4228259887)) (lf 9002984002601856041108) (lf 3162383) (lf 8412724223781565628506))) (node (node (node (lf 5436088337) (lf 1103500669920936016) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 999917876880851032) (lf 35738356162593) (lf 35738356162593)) (lf 1013431976446263456) (lf 3539321)) (node (node (lf 86322065875085) (lf 7231790286609372577804) (lf 86322065875085) (lf 86322065875085)) (lf 13893165251) (lf 15973564586) (lf 9371864818334892130348)) (node (node (lf 1324114368627269666) (lf 8781623037976501747732) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5302214727) (lf 9445854496202495295672) (lf 8412670162993851039802)) (node (node (lf 16040452263) (lf 828759099465662500) (lf 16040452263) (lf 16040452263)) (lf 6510288981) (lf 3309867) (lf 136354743648356)))) (node (node (node (node (lf 9463472261) (lf 1103512759717183496) (lf 9463472261) (lf 9463472261)) (node (lf 20669939748) (lf 882806693175001126) (lf 20669939748) (lf 20669939748)) (lf 120410617757850) (lf 3227975)) (node (node (lf 1220629) (lf 747672307484508168) (lf 1220629) (lf 1220629)) (lf 9445602264933595545776) (lf 13134550210374361710628) (lf 112160655638556)) (node (node (lf 1318945) (lf 720657306387398676) (lf 1318945) (lf 1318945)) (lf 15638143185) (lf 974931) (lf 116560715481146)) (node (node (lf 11745468587) (lf 107764488110102) (lf 11745468587) (lf 11745468587)) (lf 123709085573325) (lf 141304358887615) (lf 8265123241897275113548))) (node (node (node (lf 9887652997286160605188) (lf 1103473179177041956) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015911276699) (lf 936849889374634032) (lf 105015911276699) (lf 105015911276699)) (lf 8523604059) (lf 3359067)) (node (node (lf 1543675913) (lf 7305658325498614562824) (lf 1543675913) (lf 1543675913)) (lf 14161633475) (lf 108203214782563847118798886) (lf 8043735265026314502172)) (node (node (lf 2885984291) (lf 7969732111551181389844) (lf 2885984291) (lf 2885984291)) (lf 13893214411) (lf 1728691) (lf 126457528238156)) (node (node (lf 95119232770189) (lf 8191093047033168429088) (lf 95119232770189) (lf 95119232770189)) (lf 981901281160872082) (lf 1157564758855778496) (lf 119860995244116))) (node (node (node (lf 1433745) (lf 1103509463866605616) (lf 1433745) (lf 1433745)) (node (lf 69823350956063) (lf 1044942878038360132) (lf 69823350956063) (lf 69823350956063)) (lf 12986944728738600517712) (lf 3309935)) (node (node (lf 120409073885339) (lf 7674755336560062316552) (lf 120409073885339) (lf 120409073885339)) (lf 13758931077) (lf 8121032807) (lf 123156845821996)) (node (node (lf 6778363941) (lf 999900282278887444) (lf 6778363941) (lf 6778363941)) (lf 114912724082885) (lf 2039929) (lf 139653010145376)) (node (node (lf 7449468971) (lf 999900283084193824) (lf 7449468971) (lf 7449468971)) (lf 6376071239) (lf 3326223) (lf 136354072559706))) (node (node (node (lf 11879456909) (lf 1103512765085892696) (lf 11879456909) (lf 11879456909)) (node (lf 106115691421881) (lf 1071978769453793374) (lf 106115691421881) (lf 106115691421881)) (lf 6913040483) (lf 3391869)) (node (node (lf 103914654638229) (lf 7969660049559096819724) (lf 103914654638229) (lf 103914654638229)) (lf 14027382981) (lf 7315497005) (lf 116559775957036)) (node (node (lf 15436464295) (lf 972865486348091414) (lf 15436464295) (lf 15436464295)) (lf 14027448523) (lf 1007725) (lf 9371927876426256826426)) (node (node (lf 4362477615) (lf 855785095276511268) (lf 4362477615) (lf 4362477615)) (lf 136904298930389) (lf 3391797) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p20873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f560f5820e97a716e42c64bd1857a0aec2a04bcf85360a4c2c64bcd811a08425e5c3730c492f2632f8bc7801602b2147c28f0b192f1628885a89787121c2534bc188421712104c1ed04112efe0f6820c977b0a245ddc1eb1699035e11a811501ad2ee614181eb04212ede0f58b7c8003000417a4baf87222eba5dac38d05f92ece0fc8ac69763121c27c4baf8b4e2e8a2e9c01500d2174a5d6c35b00812eae02f826c9753021c01c4ba7883e114a5d2c1c50b190a1e143858c974707e428c4ba195c605a25cfc6450a092da65b4826c973b0ac417e4b9b89620bf25ccc4710b192e5e011803896d307e42d44b63896e2b6e15582f495930e0417e4ab9805201f40e2810100a92a862d381f904e11a360fc80648ba700fc2e9819a856f0adc15a85408d130dd41cb468783f2167c13846858b662ae2340c021007119fe03c83968cf701cc1ca467986e62d8a338c5791541199e2a18ac88cc700b456d466186e20bd232fc02d02d110462bd8410881715ec20545938af2164a11bc57d046d103e2bd840e881b15ec206423b8afa08ea11cc57d047116562bc85948cbb19c4333464f8d0219fa312c67916d1170633c85c08c2319e4312460f8c22183a302c6110c09178e30885e28c9b193c32646438c9e190a31dc64f0c7518b6327862c8cb3198c32c46538cc6194a295c68d0a55182e30586608c6f182c31b46198c161862322c6450cbd17ae32e85ea800719ec00146158cf618522c2c6890b091a0e34385848cff19fc2c246658d0a16122e2c6830b0914ae332852a8007171400145c18b82000a5cac235022a07741304b558af62d52585c55916152b962a18ae48aef150c2bb4ac18a862b02561c543158512a62a284a88adf150c2b743d58a8e0f52253c545094d12be2a284ae8957151425544ad8a8a12b21edc54707b50f5e2a383d687a7151c1e943d98a8e0f622b8c5430ae115d62a185748ae7150c2b94b938b6a16325c8c1f9166d2e3e2488010971b16fc2c641fb8a2607ea5c5c5bd15a52e262348138970f11a4228460995a21142152c6450c110a761528589053918ae305862a970b00341774b83828e05ba5c0c06108a52c5e0118ade803f007c58b4b7f80462af25bec08d07060192593cb270085175e0f682108b8707ac139405d80ba170c2eb4b7b80c609ca5bcc2af06752dde0468b748c4f19ec3134b7583ce01925b9c07f16e307a40324b6f80c2018c1064b6d802a010a5b5c0610421177e2ef805c96d3175c02e4b678c5e0e525b2c02d01592d8e22d83989633000c02e8b190b8917de32285f68cd318bc1cc46178cd2185a5b0c1490395188e3058622964f2c9c02e4b5f805206fc5aec14902d117662ec805c96b70a541184ab780ba0e6455b85d696b308b41504b578abe08b20ccc23503312d5621083b3086e10325a9c4370fd5181e340860696a3008455e4b4f80422b7a5a3c07f168d2d360448210969718dc30585d48ba717dc32285d2969302240f48210965b01fc0e18b2c968f070c1064b4583d205e25a1c5631683161433686810cfd2cfe0f48b10967b192c2304b3b8a96158a347c68f0c831a04320466f8ce219ba2eec5dd00b918e634086389673085c1104b1f842e087a582c07d163d1a2e346868b16092cde1c28064966b0e442274b2580f62c922f9c19b00ba2c642f94b33828212ec0bb45ef8cd217ba598c21f165f2c0c2b145cf8cf6173a596c02900a92cae33d85f2965304c41534b278bae19e42e64b25803e01522e4c62300ba17242ef45db8bb60172591c05d05ea176c30fc6690c3d17ee1bf80648b8f171c2fd4b21805205a258fc0fd16292c760fa81788bcb19ec2f24b1b8712114a30dc6790c352c6633d85d8962f01ec01c45f18b8e17c20b8c5f100ba171c2ee416b82d6001c0b84b15804e0152589c1f51623051c0bc4a9f953e1582587c009001e05a2586c08504192a862a58aa082a7151c16d83d282a305440a9854095ef095457b4b0b8a861004273856e8b970f1c31d85650b9619d2584c5470b192c1e024836a960b152c2cb4b038cda17fe34085fe84f307f413c45c38b862c06317839695ff018c2284acf959a00422cbc5790b2d18061108585159e1802333c6670a552bf62ab85aa8c7f1a3431f4afb826211f257cc6710c012bde0968049020d2bd62978aaa95e707c40d64af185ce0d92577c2c90006184c33c85c095db0d141b24aeb8ac22ba622f864b8cde19c43254ae78a8a0f4a572c5b30ae12b8e0a5814904952b86133824695bf021401c4ab385722aca56ec4df0f0915de2dc857695b702b4005816e95b3093c1254ad780c2112a56ac5b715a7094c2c64ad180c204da567c6710d052b360a5814d0a812b2e2ab844c959315bc2ac82fc958f0e440324ac5812e0efa561c5bb0aed2b062ac8574957f020c09b4abd810600e255dc5430aed2ae62a185570ae52ade33c862e956b07b428c4ab3870e0d32239c4730b190d7e159835f15630dfc1a64aaf84ae1632556c531155709542c6467d8816161431f868d0cf92aa60a781ac954f158c24e866d0ca31a0432845f98b0a17e43318684954b14c42c64aa387420ea40324aa18ac6165454fc66b153b1a343454a9b8136039254cc3ef07d61f1a54bc3b70772004254ac5651527148410f4181829e07bc0c04a91884215ec21b83b30815) (ReplayFast.packedGroup 6 0x356e2bc8d5a828b193c2e2866d15f205142b1429789c60a5a6bcc4d50cd935de018816e9aeb01e402e45cb875e172a323c63f0c8d35ce004816e9ae314b42c64d6f840e073a6a9c5b71aa535b61d1840308e9172e05385ca9ad70b7425645cb8a9e172a6b4c3a51acf0b7c1b54d6585d6358e0b384ac9ac319bc59d4d5f8dae029c3e94d5d85d60daa6adc64f0cda2cea6acc1e70421355e64785649aab31fc1124d51863e35426a9c4ef0b5d354618384d09a9f155c2d64d4d829205ba6a5c93312e2116c4b94cdd878e14a6294822096832d042b34be580622f925f3c37b17cd19fe1ba867e836f00640db4cdb88523372664c1e919b5045e08b8cc8975b01bc5d64d4983d631aa208c3b3082106660ee81988cf301dc33c4d1386ee2de2599c1df16650cd61b78334802f005c6894c5583ee315261ec42918792db60348b6c95c3093457048df8b66237a57ec5b315f92aa60f78aa89a8f037c20e4d45883614fc1254d43872235060f980649a7f14e41224d3d813e089269dc13108f534e60528c849a6f154c2c94d3583d205fa699c00b000a05ba698c14702f934be1a68bb09a5b121c2544cc182823302695c5b50b5934a601680b48d6f108c218842f0d6d349e04282109a4b11741cc416d829205b254fc54b153e164a19ac2ad06a20cd268ac27304e2093412549f193e2062468a4d23871210542274d2189220d0c279469982ba058434c4d1f834a071a30ac37105560d6c00d806f07da0fc4164861507291f261f683f107e61f22593c37106b6006c05d8b269a3b04dc5c581349a37108c1d883c497b711945ed4d19882a039268bc3bf0a810406080858c807f173c01f4d15830a27e2689c0f100d60102688c4a7090b14ec1ec41b7836e010a14bc485094d0a3e14b828e9a1f153c2b24d0d8ac62c0c110468b8d162cea46fc5570add222646f8357111114ae2118c88828b14841104143828a050c29548cb890a12a2461c8cb1185342e31385ec89ab17fc11244d189aa14d42684d098a96164a683c34509e53416029836a9a070abc19a4d018cda33fe2ff821e99fb10a42304ae58aae2b9250bc3af078926061f1898093e327c40c78a1699f7060c0c288c899f3180c10f4cf7930e22dc06189bc99eb0624066893899e72284060889299e31564677c4e70add33b646a80c5114533ae05e88a299d333a406180c9124933a649880bf12f9339e06189de99cb235c4d280bf12bd232e0c188ca9887095c6214ce385221632670c955112606344a14cdf831206144fb4cdd814a30f266dc039000e05e266cc53b0a7e056266bc099012a041266ac3d301650f5e004800f152e0f5a669c6170c513346030813c999f0d8c666c2b30699332e128858c9993102406c4cc780fa03d402a4cc585821502661c2b3005e0042660c1db02ed32fe6488502997b0bb401684ac997704cc1d3847a9973095c65bc1070216024c0744cb5980611ea659c0a3014a1b0a49ec93d127e0f8c4904cb1849a1632657c55b0b512b261968ac9066132b620081529907147c2908c8299570d141b44c9f890a327a654c487033e13d2653c33f06cd329621084390815328e12b805303950b9616982e500212e160028b84994315642b8c5bb0ae1327e27284a6993b08742a04c5198a2118264dc3a308f9326622585ae992f088464ac6050cee1592649c3fd07a5180e3298602992319142ee4c8f8cda32362ff8b1e99170954643c5bb190d32261d883c6990f150c2c64c85875e0fb41e34c83878e32061108c7f8c0a18f263ec3b5083d31ee3328653093531e62be864e8cbb19743484c2998520f1263bc6510c9e148c24e4c7583d231c20abc58702ab05540ab854098e7074c2ee4c71828e05ea637c08d075531b60ca8a2a98d702240324c6983ce0832633c1e7037631960a481ac98c707ac144826c8d171a2c3354c6186a60d4447b4c5f91fe317606388e48d1f1a3c2064c5b844e15ca62cc08b00fa23f262bc02d01653156265817a98a707ac1364c518c9a1a0a627c1f100c9313601884a502dd312e2da85a89893081c129804b039506c60e9813f0362066a623c37b09660bd2622c24103e209b2109c24115e5082e109805f0415310e029810a976f2edc1534c4187222ad25dbcbb708f930fe23f849c987b0ebc1f483c6816302dc00280b098770b6c1ed4c398a76129a61bc3b502a530d60f8827098670ed41e94c3187221462617c081075530b60408058985715bc29a84a8985318ec3414c2788723096210846098470ed41ea4411887e1042610c3b507b1307e2de8474983b0b9c2564c1b834a2b622e5c3eb0b95306624384f2982f04c41504c15868a1062609c0df08352b9e1708ae69823152c2b24c0f85ba0daa30ac6150c6130362a2858c981702ac1ec4c09891612240084c07876a1062602c24f0b192fce2118bf2980704bc0324c0187d62fda5ffc1a509e92ff62c2851b0ac92fee5a0856097f30694122423b842e08ea5fbcb410ac92fd62d2824697e70ec42074bf183e209041394bef80fa01925f6c00502d12fae57b806497d31234279426183ae09dc2ee82a504c12f9e259850297cb1294177831907a92f8e04980f301c52f86037801b06b6010a5efc0e301ce026c20c4bdd811a08325c7c493171d2f6e203844a97b30e0c2284bd781fa009c05b8547179d)) (q (ReplayFast.packedGroup 6 0x151424381a509ea13e41c583b3069a0afc15984ad02560ccc12b84111c3a2a7c0238215039602240ad858d020e042c2d980d3013e37443ef82230bfa18fc6c1441187ae0a2c2a28487034a13d427c838b07660d3415984a704ae163427485be87af151424381a509ea13e41c583b3069a0acc256815b02560a2c199825717a616341eb85b5042a1f7c2ca81c303da300c0858107013e034c11185fd0c7e10443ff459585160ecc0958487034a13e427a838b069a0acc2568545057e095c5e9858d07ae08542da815b0a02072c02385eb07b2027c07b8223049217f412d8a9d0ffe154c2ca45eb8fbe1e943ff80650a0207e412480d30d1d0ece1458487034a13e427a825700a635946518343039a07b40b282110112004406d81068257121c0d284f509f20e2c12b8545069a0acc25383b30b1a16d409584e5156906763488d088257069424384f50516151427c838b069a0acc2538257076616341eb8215095a157c114815b035e072c0ce812a87af095c3438244833b13641f38d00825711541f98233148228d40e9819d0bea17ac34380eb0492294c07a89dd04ee01d4087812a8767121c0d284f909ea0e2c1a682b3095a0a2c25384d902b60afc559833304ae15141eb805f008e072c6378d2701120ecc19483e70ace19b42ff86410ea62a7c10a869307b2027c11146938f2e1a4a54fc2450ea3168c2a04693820e034c6c143b38abe15141d943d78abe0a2c24381a509ea13e41c585451c3a0ece2df8c048517121c0d284f517662a7c2a28b8b034a121c27c84f507160f5c12b83330a020a2c70e8ae70492034c6c88dd10fbe0ecc20786430d261d443ff4a9f834a121c27c84f507160f5c70d8d65068637b2145c28b034a121c27c84f507160f5c70d853f04ae0ccc2a2834d0566129c573824900ca08140e580f707b2069412b83d71c3a2b9c124854f09b21584336864101a62e2c28087971b06153c2b0866d0c821f646f2843b153d2ece1eb825701be35145d9824885170a2c2a28b8b1531387628980649c37095c1228ae784ca01921ebc257008e081c0e5428b87ce121c0d284f509f20e2c12b85450b1a0a2c29f8ae68517095c56c824501be0a2c65181cb069a03dc66783d69c330fb43e94e17865e368c01c4e158a961dba6ecc1631bb1384e06f841e9c23017c1384739884610bc39c4cef83d609c23dfc7bf084a1e6a62dc5b90806316a64dc5590b72100c677468f8aa610fc1d9868f0b251f062dc840319351e963d28423084a1e723d2c7c1085e1e92707c3a7073e019267cccf90939383616a83d89c0f381c5aa4e0b96960e52600c0d318013826027810a9c0f034c0824e05817e26626f2cb550fc1362e2148dc69b030e746c54c7d81be31f25e8c1630e0d278e2ab8de4935f2f4417e496f935e25ba250cd81094126be4d780bd13c532060528c809c07129c01881689933018c0f985b7193138062ad85aa9bff022c09e4dfd805604226fdc2e5094d30d66f6824b186a091a6efc00b001e0efa6dac0a51b6937060078dde9b6701842284c01813e04125fec565192e19dc04f860f1b660412574c3f91b8117062e0861305951e7e2a78c0084fb04a413e47978f3e1e5a3ddcae90ac91e5e3cb842b08421e523cbc797084a1eea290cbfd0c0a087c292852117ed2a5616b84ac8c770f1431e863b0c0a19d454a4df98a9a1d2a6aec04f1ab937de1c1833d06c92a2e06d80b293d32a2c4f4845b151d377e00583bf1bbd37d66f682449be7268c46a80bf12b937c61c48450987330e41e94de984a237a26f7c2471bdb086410d80109bd7099c1504de9820a042403e813c97fb19dc5fe4de78856108439c4de58b66316a6f1c063089537862db82670b59377e2a28219091615026eec4e30ae9376e1f383da879714dc1e5856e9a6f057410f4751887e34da39dc751084a1cea6ddcacd02d136c62d98db09aa709346a985b71b75376659d8cff954e19b42938cfe99f3148467c4dd7813e0f9c6eacd790acd374e1d9840a9ba3374421284210f5937463ed842b0f49373e512818911a5373629e82448f4f1e9c215842d0d711e9e3d384330d99372e1da8dc9806200b41ec4dc78df2108437d4dc589fa193a6cecd9d0ac11e86211842f0f41370e3228620952718145494d3d95f234f23cfc423085e10a43cf4dc1814a35f26dfc07d00a936f6296852f099933260428cc89b77099c69f4db988521a9213cc25b04f1180e3018224882f105c2a04db78c7634e26dacc811a7136ce08f827c9b63155c2d44da78a9a369a662c2bf198918b61268c868bf30e2c03241b98bf206e21aec03d0d0618b41ae4daf87ea36b60538d7c9b5700a402b4da987ea35f66418d7c9b2f029c6418d96987f058461f4da789b6158a294c529079136961f487e89b470c9c012832e9a7f34fc2d64da181ca2b626cfc5ff1b35367633686411521366e59c87229b3310dc2bd8c509b2f35e42b24d95952e0f4c1ea82b301520042581cb030acd192e230864b0ac1364e1748c0a9b23094c6434d4f8b66353a6c7c00d001202ca6c6c00b01d1362e1d2806497a7150c5e94d898462210a6c3c5b5195d36162db85a89b070ecc2074d818c7619526b0c55b09ad0b0616082b3094d1a466b086909aff0b7464f4d7d8aca35ee3368cdd8bfe18e466e4d019a02159a6a9c2671aa5) (q (ReplayFast.packedGroup 6 0x6340ca819313d93ade2f4862b06753ad630f82f49d67100461d4eb189c205846bc8b3a9d5f003c006821c890b0b9c2428c1c9d5b07ac0324e798b062b662708e78867b08146f58e0f067a0d9a070c487001a069410d8bff17622b641c580e10699358e1768d6280af06941278d1f039a01fc02b4eab8916059460e4e978a8a3a5a754c33f06c93a9e58b82a69d4b07e427a4ea387162e8a750c33f09e53a7e20a844a9d3b01cc03888589d3705843e64e9982c205743854e97838605aa74ac527043d3a4e432861510c53a462a2854702c21f0a73ec4fd1cf9186e09884788c27186c3094e8f86c60bba746c089039d3a2e2a1822b10c1136e3e584db0f9d3a2624684f49d0f058414b4e85891a142c27a4e838a8e2aba740c09500212c0e04f8b3907ce2c0a73fc267053d39f60b18cf89cf7068456c4e7982c233e26c6c2e707a5286e1c88d8c93fb0d146a349f587220e245f448c38ab6142c26748b993ea230c45c49f593ea06240c289fc93eb27d40c78a1a9bb3152c27e8dd89a1310e46844aeb8a9e10dc5754cd3855a0cdc66982ca9cef00bc1e94417882e092a73ac1a50492091429e80991a3213e2739c093012e106a738c1f31bc939be7378a09148a060c5154e6f9cde06440c38a149cdf27dc0c589ee9cdb16dc6c185ac9cd711d404584789cd316e41ff856e8ff71fd43fd4e6782c2057437047f589be13843fa47fb8fee13743fd4ced99da033c4d1c0c3134538d673380cf1c69399e45b80c51139399604a80ac9cc7143c0d384f49cc30954083415582aa06b272fc24117bd25e61c48ccc91170314445496b92f20f944b54e5d82aa2bca72dc1e10c49130e007800d0985396618b847c8c3318642ea4e578046129c0b74e5584ae2f4a729c14f03de05e2728cb110046017c01c4e4f804202ca726c0830279392e1c382b905f92ad60f68b6b1569370e6e185029c93111420d4cff83ee05fa67cccff0a3a33e267fccff0ac5391e05384311af9309621b8c249c8b0dbc1cb4e43813e0f5232ec65d0b2d1c3e1c4834c8e031c041fb870e8df70fec1fc86fa9c832a5c1e94e3f86961062617c4331ab50d861b08c2e9c7b12ec25a8a669c77022c2fd415182a205f271cc2fd001e05f2140c28d0502163271bc48709e938d6061898698ff2ce463f8c3c9c67151c5554e31891a2ffa6d4c4291b512fd629c853701be304c1288bf49c5f298c25b8a269c5b037c12882469c570ccc2794e29868a107a713c5b70b19389616d83d89c4703545aa4e218b6e35c26a9c5371aa6106270fc2551ae108e610b823897f3093c5fc4e1b97fe06946e64e0385c2327a6a2c5b71a8937be02983689a7716f469d4d1f849e347a0dbc06d036d1dfe2bc877e84c3043c1304cf5830a33d26f5c207040a01926b7c5b51add320669c8217190137a60538b389bcb022c59b4dd18266360a64bc2170146325a6c6c1ed18d5360e13480649adf111423d4d45849a37aa693c0471add33ae27a8aa909ad33a651a820c891314dc29c809c85b3122416c84a699cf0954098810a99bf0ed41dc80e88efb1df40084cd7891605942544cb980be04f25fec10b020e024c62b4bed8022036c6f74bb399d222ac6758894953f085c54f4bad85ce0daa3bfc57b0afa1dfa4ffc59113fd2e362c4810a954336340d64a9f84ba08e22f5c0dd0bd528d60f381ed09e91a3e24384a90d1e25fe01884a69267006c5d648a58a7a052c701489780162fb2064c0c91266225c0618926819322b445280c912fd22b605e80bf11591ffe15f834c8517121c14547db887e10ec3ed47a591aa29040c48a2682f707d40bd427b84ba09ea3cbca5314ee164453d477d8152036c6f4441188221cd22a8c5511166337c4f7468f890e13e45ae84a88aa31a3c2a8428b851613d23bac1f702f51a4e46b8ce713491a465138a05030a2352347c18f030622f231fc8d9148a062451545fd93c2236406189a68beb2a5c00880a907a9164e02983668aa3285466f88c48987087415b446d805e02ca208c25d0e510f5e21f8774812b025404b85408767164c50a818d11890a5e6478b3a85170ecc24384f90516129c254803102ca0a5c15984c30716004406e8410852f0acc1c58257069a333c65181ed042202240088c430126041a145c3d70766095c2a284a505160a5c5c6428b82ce05941d9848709f20e2c280828b0696004406e83bd0823114420d428b89b204ac274815b08da1ffc3f787df0f0e1fec21c8b1f0aa20a2a1d9c48709f204ac1eb8411076517ae1de841a8b2b153c2b1446d9c2a158c33685ff163e1df43c4843f033910460298ca3068a07b4108812f19710f5e12b81cd038e011c2eb43b38256151412b858d17a6121c27c838b02ca059c1d984a705660d3426183d708da143c20885490eda0b84399874d0e4e00441f5821701ba2ff2236c25703fa072c023848709f20e2c0958bd30a8a16340b281670766129c159834d04520f5c2878179007211b42c9c18b032a22f2236ca2b03122362208c54508210ece1d9834b08da130e1de801088db0d2c1c584870a8a0f5c28784c30823150410e8c0319ad0f5e00880dd083611b42ae8cd70a810ece1c584870a8a0d3400682bf043a1504261855c851717f43028a9d0cee164c2b187fe8257095c24381a509ea0a2c09580df1a8a2a84124412b87ae) (ReplayFast.packedGroup 6 0x17a40f0c1b1120a239426588f9072218aa0ccc4ef04e637b468a40d7813a01c40d8890511ca044c26588f900b606642ec85dd01ae189c15283e507c623bc48088ff03c2019427788fb055e0cec2038b810896163c234826304ee23a20ccc4cb11f223941b6837100ca23f40438c590bcd027603881b1120a027447688e50226132c47c809100c607e40f988f511de08d40cc80d701b20de420389010a26114a0d8c09d11da132c47c81b116ee018c26588f9013a23b447281130122079c0f588ef11ea08d41f283e31666188c48088ff0bda3bac2f288fd17b603625bbcb770c4506c60d888f08c47132c47c837b11ca044c02d85df0c4617742f8809d11da12ec000c00102ed2dde26588f911ca019c775806511fa0e0c315c3e51201027604e84c1801605f2130c5a71701027604e8903098e130431540d7899623e447281130122016c1f188ff07ca24042ee82a50bb2179406b8235172a03ac1308275171223a2315ce5309e9027626580d309b202740fb8116813b122475c84cd0a760272265c8e500b6132c1b6838d070e0e0448088fb11fa046c77585df0c6e0f8447f83011c8a23da281c18911d9132e472862b1106317c0618307061a23a447e89030996140c0ca88f08c573b7476f450391ca016c006862b03d207ac0f388ed11ea23bc08c85030bb63bac47e83070616317c441462b91ca17a60328edb0112179e77388828a0717bc5cd8cc0867312c428141998bce0a942fb8141033208045ca41e186da0e3c1c8838b11f2240447d840916f107560c5818d11e23b6c441405b83a2002c0bc805a822f002c0bc405b91da076c47781e111ea3be41208eb703c6241402d89010b4e2e9c1de845280b723b40ed88ef03c6241427788fb03c223d477c824111ce08cc0ea88f103a23adc76d88831a9223a45bb88fd00b6024420481170bd218ac19d8339055e318447c83011dc53be647681d511e2074475b81e111ea01940ed88ef00162bcc103826c9d6f23b40f088f503a23be413981e3120a0e2c47d838f11f20abc1c8890103b623bc0f088f500b60244119824111ce102475b81169df3078c288890496ef078c482838516ed3a462d4896d8a6a13ca156c375072623ec4b68ef9055a3a4277dc37503ca176a692cd2511e93b3606788e88cf323e433c84b31d9a240a33cc8f905560dc417a861f0c6619e25a6c8f711f20aac1b88eeb07122d344828efd11d23bec0428edb16e22dd40f588ed11de23d425d810f1d6a077277dcefd1df623a277ec3931dba022419484691d9e04f25a6c1ed1dfa2d344744efd871207b476d8efb9106030c4724ef99dd60e4c47d896d06de0e5277bc38f166f07b476d41df83da2cda0cdc1df03353bd62588ef51a6a23b277ac4bb120a0e44779c1ed00c93bc60e881d91db623c2775c07300ee3baa5b1c883064a0c6c4818b6311ed3bbe18f88fe9ddb123427784ce80e301d40388eeb91d23b744414ee983760832773c0c311d13b9659f88ea9dc30dbc15683369dbb3b74639890316fe23ac0c88cc911e13b764768c73120632fc4788b17030e23aa65fcc730316240a639c3111d9a23e20f7c4b1197e23f40f788ef03d223c40fb890503a231cc322850700c6163c2c8890108a211ac2328edd11d132fe0f488f103ee24140e8807906ea32fa047c1fd0726047c0478ee111c93b8e06788fe97cb2f942814ba78b4e13bc5d34ee181063b7e474830f1dbb031447f4edb810a01920eec1dd0bb5132e1b8836f06e60dd447c88fb120224147258a1b099623c25bbc1d503b623c45bb88ee9db3046c4724ed7850623ca76ac8eb1da706444784ed1810a23c4188819112052d365a68ecf852a23ca766c32511fe3b2e1f188e49d9301e41cc4d2582322392282cb1111d506c60c581830312240c475888303620c8c47e41b189760dec03c8be712060624441832516fe23fc4748d250c66187c17a850503612f9632286348997131448184cb0c17062c4764505821a23920d8c2af11f60aac47b82a917ce240c0ec807906e2177c2ee805d0c6e182c2fb834f0a06141425884bb11da3b24480897908262f9447581b1030223ba764c0790732115c2c888ff11ea0c6c0fa888318e2063c4754be783b201e41b881950316064444188ed11d62dfc58988e911ea043c2ef860b17cd3b1e12b8047021526fe22e8457137d22ae27e84fb0ded1f0e1fc83fb0f851cc6397825d0e451c96398825d0e491dc64ee88ab018e25f2208c4110ee1247e06380cd019e247a380c6fb0e011a5e05180a50d2d25b6763896d06ae23f2763c35b06a223ea623c2ab188d2e0e2a28b829a4b0dc46924ec5880a219a761c5430a8e1012760c03105dd3aee2a18231104936262a18d88816b009c05a4e8f805615142a38e8e9d370d447228e918c62189c19b4e8f85663a3a722c3511c891fa62a285431d363a441f581610fd13a6e2a285430a8e0fa41f78e9a99c30e3c17e49ed96960e5a4a4c5430462203a45dc543045221b2459c8b3141228ac0c288d8916722ec0c68187116522ee4f78193117918fe1d9863e8e43097439048b199c222c444c8189129122e604c80e291633aec0c58890915f22e445d89ed115e22e445d89ed116122ee45c81910326061c45d48af831622ba75fc25501613af617f84a69d7706340ca89429d7314e429e84cc93db)))) (q (q (ReplayFast.packedGroup 6 0x236a2d3cb690b59148e5598ab10651141608380270209140e01680290211126e2e28523093513460d280e102563682265c09301c9130627c81cd0716333a232c7db0fe50e1e2968b8a86f3003c0d681f31a410d761fa8bfa8677311c1bd85c8857b069412781cc855b148c55342a9801a002405642a5814a028c362428983ee17e2131c38900c908ce1d1836a83df1f6421d87e083d7095408541e99be607a449280cd114507a606380c11129079e3ba84f483c316f412a8c1683bf095412680e283bb33b43b841b989fe0d7201ec4ff007a10cc0dc41d583560b945e141b1982637c4709419b834a13e20bbc34509f105c602a808115d904fe1b28369022f020402a40d781622eca04ec0750361026612a82a2811f01dc5e540718a320e2c27c403584a200d202dc07f037a31a201ac04f17d9000647280350002220c02d88f101123b9a02dc0011106140c01a805f00e100d601a805b11da00040c4888280b700044418035032a240c02d88f901ae23dc0008883006a023c0c788eb013223f41558d310962198430f809d11c9035e0008883031e23ac0a38c4c8133026401a8001032a220a047c03500e30004441818f0a0900d647880711206035c01a88ed099234d201ac08f11fa23c409f803506ea3bcc482403591e200d408b88ef03b6023c47e8eeb02e223cc4788bb91a4904fe08b88ef0282076c04788fd1dd623c406b806306da0e341c78901120a3b642ee85f70335045e0008883030a077a047c08f11e1035e038809911f223f41b88eeb022e2dc447680d716ea23bc10885d703d6241447a8d2503ba17bc599411d9ca62cfc0e640d79042035a08bc0631042084406bc28f11e5023e0388098806b023c47680350bae241425d88f900e2240c01a85d7120a0c24186830311ee23fc2588e4b11fa0ab422a845d027a23a201ac08f11da035c5df8905097623e403889030002220c18688ff019e00d206bc0711206035c47c805b861a23fc000805a81af01c404788ed013223f40d7800111060dc477a80d711de06ec0c288ea81af240477581db02823b5c47a811d0be5023e2588d3480e30004441818d03263b944764001822e12c409f800102ee23c2000c13f000224146398903011e23f41c28070811f04fc08b84b1011e23e4000890506e207840fb80650716035c47d8633055e3ad209fcc731206017c04288f1027e23b40c88504827f31cc0ea8902822f31cc481813f11da045c0eac05f00c2075208bc08f11f231cc481813f11da12dc00089051dba23a40f0811711e1078665f88ec82ef023c47c8001120a3b744748117800607b408b88fd00ca23ec775837107220abc48082f508b6187c319839518c204ee0128038811f00044828ef711e204ec04388fd1dba023c474413b8002241477b88f1071e31cc481807180ca07dc305400198e6240c0008071096a12cc47688f9061623f47758375027623ac011814700220aa415882b911ee3a6c47d413b98e6240c03884b311f23b44639890300e212cc47c830b11fa12d44768edd11d20c1418788f711fe1174156838716e23b4a038c17711fa04ec47c837b062e23dc15582f50c4217c403888ed010e31cc4818cc10316061c47781df91e223ac0f38ee880e301c409fcc73120634d46988ed480e304ec47c837b18e605dc47e831711ee0aac17a861f0a023b7447484d1027e239459f8e531626043447888ef11ea01c40ee413f8a0231cc09d84d11ca604fa0d8c1d90bb504fe639890302ee23f418b88eb027623e41bd88f705560bd430e8b2b010e23bc76a813f03d2066e10681af033505de0d888ff027623e4639890317ce23c47758edd11d20c6c47b80d90cf2187c4808633169a05da0d8c13b1d9623e20bbce4511f504ee09d82fb02760e0447e8edd11d20e34480845b0fda0c3c23b413b98e6240c000813b11e2062c0c888ed11d6008c0a3801105620af472b413b9de23b74474808516ea3b6c5b888ef03d623b40a088f5021e0c2c47e81771dd617bc77d411787162cda06cc37115b5035e76e88e906e20e44480845b1d91027677581f503ee23d448281191df5026e24384ac8133240c77789030646220c766831f11fe3b7402dcc5d110500d676788e8800702340ef40019042003426588f9013a239c04c809b00020db41bd837906ee0dc4482890111f623f420a834d09da15042d083a31a45000608b88ed01ae240426588f911ca0f8c47f80011dd601c406c88fd11e2018c23281ed03ce112c48288ef0976330468581b08003132c47c88e507c623fc08b88ed01ae240404e88e70002043408c88e911ea3b742348883000606244788c6b05123342001c46900be018c5c3844b04d2037409d4001899623e447283e311fe016c2ed85d90c3e0004179811711da132c47c809102e6000c01a8b628003016c2ed85ef0c3e045c47684cb000223e20b8c1711981045e08b84c103d223c403888e503ea23d408c81ee8363027447384cb11f2101c20a8d1311f506661c48e9e81b3019c7758065070623f206bc8e509960f9447c409d899623e4472862b01ae23d413188f1013a06c448280d3099623e400680050b4e03641bb819911f503660d8890501ae23d42d3826311e2027403881e100ca2394089805b012217642f28273046603642038b8081af098c06b88f084c706c448288e503da) (q (ReplayFast.packedGroup 6 0x2e4c0e282329cef137c3e74e75805200b40854c5985ce129a410c4d918b212bc05488209cd316f45554e6396a211f41d486809cbf025c2364e4589be1c6271fc4df0ff90a1e02f8063075509fe13f82869c3700141768e1b1043136416c8545094e14ec29a882083cf06040f347c587d60fbc26f87c48d830fac3604e359aba2c1c01c4dab9b56072a70dc4d9095e12a41768c08914b14f445284a89bef37dc22842d185a217d2702c4330f31016600280588fd71fac3eb45058a0a016473046bf884a1afa523c1e503b2291a355c43f0d5538064d080c311a537f60e38b9b039537ee73b83d49bd310bc574482190420f623ecc4210fb1302e1718c0a9bb70b3c1b245cb8862172a52dc43108461b22221c4430692106252cc0a917f5088e04f8222937b093c70d497b80fe2ca248ccae71be9245e02981068ee316f409880988c3704c43b8861a8a1b143428780648fb30fbc3ec4915858a027c6ed47f39ce61fca454c0610269222671a8889137a031c4bd48899c6a22a2443c919110e0d4c1a88914910f29641ad89168b931724444835106b6221a48cc91914d60d5c52d4985932226140c788a29b9b03a40844daf845a0a9a6d6c0e91cc136861168b2898fb0d1463e4aeb88422baa6c5c2571b15355673c85f69a4f11146934d399aaa34e26cbcb8f17fd1f6621b87d892d7111460a492992d624a25efcbdf083930a6614851f17ed33ae2468cea9b17014c0e64bc58a6e1ffc2098bc498bb093c62e4d75834a37340cd4baf975e09047144baf868a05dc27b848d175d35b660a89fd0a7635826b4c39108a135861a281771cbe10725edcbdb1c7e00426acc4450a7614d420c84ed1895354e5c7854091ef111447b8c4a9a83142c7184c4b888a312a694c26b0a2616aa693cd531bc134962858cae9a470ef40714d15888a16d423c467d8af619f205ac0b500222a5c689c2d507a5039e12080e6910b02246ac45c98b922212164c2ab059134465318a27097629ea594c5bd04aa2ca2470ca1111c206145194d0b8306202a681c22d053933f61168d44881b10a421c840c99af15145c549439286224c0c28938999f151c5c94cc19c0a254a65fc89f030622724c4c18513110ffe73483ff0a6e0f52541c407069926b654189ac99770fbc3ec4ca184ae014c0e74c998b6a3802647c423081932262ac8572990b28044f784bb141531ce2858d6098db341c29d8c14890712042414c69831e23024d5ca83135531860d5824a98bf00bc6fe4c5d834a306c12485330a7a16343438bfe8c17093430545d99b0617620aac4f309f207cc0aa4c5985ce3442626c2dd094d30e627482e1080230e2623c4e9095d2a3629a84aa921f122c0a384a880db01b448c8079121d01b6036806f147d27ae4f5845d1519305e1368d8504e5184e1ad801b0556036430982ca8827104c1c487fe8f271c7410087928a0f0dd40ec85069827093c1224b4b84021c6a021c36f06a60e545a5804297f72a5c1ec4a8785562c8a524c3e307c22922541ca8707ca0f845414a87950a0f8c5434bed97962902591c37b16451af635e844a97cf15045edc3bd0776004235ec4530b6a16aa35ac6b50d7a1adc3cf4bcb94760f8c4c84a8986e20dd41b78a8897730dd41cc4bb7804605ba576c4e915d924be243892f0cc12b161e78ac491ef16d4695847911ee11d25d3c19b07162ffa5cdc02902dd2e566f487ca9723124c0d184f49713060427a48b9849e06940e5423f847e22e224fc47f02c2127a3f5c43f0fd52de6647856096e3093412249e596e2279422b89e896ef00847404b7188b227a25b4ca811c7a28aa5b1c3751ae92d3661a826e967f069471b49a987be0f844d446f589fa13ec37a4b3d84ae1b5a59bc3b90159127e26e849e9667363429d8c1c9657068c2498158962728d45e64aed85ba2f0a56dc54d09be158a465c4e511952b3e5028a410306289a558c2dd01352a861c5834c926b1dcc27d878292032404112492f8a1e2fa2482ccd71bf5240e1848ebc92031ac4053877a91ff24d44468195125d23f6190836a91f71de447cc0a70d5d09ee076827a8fc71b4c3e58dad0fed1cc639887648fb71f6c3f148f781162e4247ac24f1ce923ce2708e8691e3095469348ef831231b21bbc3771a05186e2de861a91871234461448f891e398a1b0c37f06c123b62dc8d6c8a2b16d428a48eb84a22fb2474c4311b2d239e1348c98915b030445648e588aa362a46ec4311b5d236e2de8cba808b01146b4488389e613e41c78d40904300b456747f3815a02c40178c328b83090402f80e91542024c763445f83ea05fa205c45f08160e4c1998364890711fc24185c08fc3125427545d98b6e17623eccb3d1a1d1dd62738ca087ef04a41fb8cfc8ee316f412a8bb703c110361d88c891802103224ec6510c7212742c18c848cf3019422485111b0919962858be88cc313e427981f30a31194e44b8d288c57022409e46239ca605fc0fa82448447085c111461d938a18664c580c3117917662ec85ac8c17099c2ec8de08bef05842f645f18b6e093473f439786e20e5a2f7c01b0592186402045ed8cca161432986050bcd17a627e81630ca217fc2f3ce95093917966478c1082e3121c0bb809b195600a40df81708bb7131c67f45158ab6111c28a85a88bb316dc150829f143616aa2e4c8dd06a6) (ReplayFast.packedGroup 6 0x954116829e9e0b141457380589e073abc6624f0182ba27da021c06f0085170e2e1847c9c571404715441389e6104c2d84e0d8a7638341ec4941800a02ac6e6405981d201646d64505826209542824899928225540c788989b5b04c46c38dac8f6b2f8c3da4eff8b6e38ca77ac42b1ab531ce2438ef518e51ed63da874c9c4f09542a28e26986b0c5418c8474877739a412880df07762e4c62f8c349dbb111476e47078dfe346c3834d7b8abe32d2641c0a7190635ec2b04efd814e051277dc2a51ded3be62a28ad4940b281446a818f14813bde68686b5842e1c9a219c55f0d69015e12781a5086500ae02b802b05793bd62628ab318313a7e2a585791d3e33ec5a14ef389b234b256fc8b315be39ba778cd8106d535d638d841f1aea0fd43e548fd8636007c47e4eef863a0daa776c01f162e072a72cc025157a3962463c4051c2d0e0e1c283830b5d22fe4f888bf0306231a5a5cb4b0f213bae26c88c30fe907ee13581a903f53ba619f80649dbf156c2858ede9dcf144c2888064813334d404c4edd8b6e34ec1d483a11b061dc42d7851304191eb66928edd08951e6e3cd84ff0dfd1e765a0854d16850fa63d683e90f393a262858e531d113b9670787629dc71b8c27f87409dbf38dc60c84e51ca63bb276ec3890cc93b661a28e29083a14ec2ce8d069c1f13ec3a047698aaa1da25f1c2e1013523de68a8be311ed1b462bd857d0dcd1b1e36883e90d8d36964b089a7017e23621d5c327065a0dfc1d546cd89b22f0a216c42d0d99239e4738c649933142c7448c99033e09b220fc41f0fcd345e70783668cfb0ec433e4bd597aa16ba579c38b0b511f3627c84f30a26319235ecda50f9911e62c4847908f506b60d68af300c6144c35e85b088f30c7c23c42e385c630824d9c4f509ee12441a647ab8fce13ec3d542b7856e345a387c5a10e1e13ca455c40513651ece45587b286f32e3c1bc80109daf0c741e944bf88fe12fa75cceb906c92f8e29b8be31c913b5627e86e29aeb0fbc20f47118f0613f4375454d8a9a1c423a4c749085e1cf26b0c4451ab225ac6b08d748e5b10d460347218ebe1c8439647b38f6613fc38b4ed385ae004270cc02f004e08ca554c48d09ea2aa4267427184e209123edc3f31c311c6e3ed871a883f13f4386420f946a083a167c2cf06860e8c1b243bb81be0eec1a5841e9da3018c13843ab810e0eaa3dbc7b70fed1e66248837986f23b2a377c05f00c2146217bc79909f613f437742b985720bdc33047b789f61eda161c2c305ee0be433047998dfa13fc3cc44db89b61f4a767c4f903e613ca740ce8114a53b362be878896a71eac1fa879a8fbb2d4c3ee4de7889a379a765c34309f1379e2328a7699f71bd438984ff0f5d1f6e27e87f688cb119421b87da92eb2e3c54f48e386862ec2351c9750d46238a448c88f03062242674c38f1b09330672985db1c6d32262dd8c8898d3289c063898a97032e0425a84b714d12e0651084b314592d1653a8a5f06b6247254fc07109e9296e0448ce883e707cc0d64a19971e13d24f9cb45163a0a8a45bc9f319f622dc0c489fa93e7286463489f2931f263c0c48cc0931f251c05f898e8f7b017c09b45c3870611e20f7c5c30fe210fc0f745c3886e07ba150c2a70b860a8223bcb8108ed1b0e52d87bd084e1b0a3dfc2db184109ee54f827b16711ce639c87be80ab2c1402a83a708f91cee6f3873a9d7b38542b1449b8ac619b4337865109353aae24282e71d56059c5fd4b4d88562d0a35ac5830d691f5e4758b4d00211b363eb84270d9908fe11f85409d73392c19441a1849e08640d084cb04952c6e20a8b1a9d6f10dc20546f98df21bba091c1230d65221665088851b153ad672981c69cbf13ac53c4e0d815602a46044b4d81b62d326bac5371a552ee60c48a388d9f39f436d46b38d6604a43674b6380f22ee2156c51b05592bae1f78aea847f14e411f4afb8b7a2bea562c3cf1cbd19761278d74856b0ad456244c1876e3832205c421081510ce26084f4885315e432e41b9886606e21aec42906b92c9e0ec8b628aff01bc59342ad8afe0ab2047c111011d386e05186a68d830fbc36049b38f9229e211fc53f047e3922177c02f05dd1d16707847a8d931d6c214874c8d4702fc4d9442d884210b436444318e8a10c421186a28e8b1d1421386a08d2b1a5421686de94b309ac03242d989b20b8416c8e1b14b20042753c18b148137a65bf8ea69b0f04c467380931cc132d61fe822d0c35145e2c481c68a2b14542da8d870a2e32d23dacde90e811e5626f87b48d7f0fd43a646b58d6e1ad421984270f291ad62c086b70d7e1ad274fc73d08661a9a36ac4df0da93a6e27087629d2b0fec3f34e8789be1d9a740c99d018e23324bec9df13ae0f944be4e0585b60daa6e3c2e3005a0f6a3f5c43b0fd536e62a687609b572c7c391476b89be1c96392876a8f430c1c16144258f421e6421287bc92330fd43bb46b98d72381436147118eb20fd43a546f78dee10ac38847479b721d1c21686a08d7310c421786b88e6f093448c469f8d3e1cdc21986a08d3f10c4217869e904313843a447a385ce2082365cdab038d1aee3d186bb084a1b2a3d1c433084e1e8a11fc445047e34aa6dcc4311b711be621784250df1239612b8c0c8e0b23946e384230e0939fe71b8bb10a220d320e2c54505ba))) (q (ReplayFast.packedGroup 6 0x3a9224dc3a31a75070e02585051dfe00140ad81c30936159c33685ff000a056c3288e0f0bcd070e282804b1dfe012c24a827b000a157c0e14505800a056c282851d1c1e2a9c2a587428a3b13ec70a8aa68a0b14742938b30893717b467c4427801e35ca0e1c13104aa08b45fe81c3165108e659c8c0104710af636888ea80b30164282427b82d60012110cee71d41065e1f7875e828b30dc1fe823a8097138473e82211aaa192c354819719f2056c0a2804b0dba15ec2138efd04f5012e12781a5057a014402582ad1bea2964773833f09ed09ee73e86db0dba15ec33241459cfa35546b081450a1e1a520a2ce7d028a126c04f80a7058a308428786da832f065c73e86a91aaa160c39986e304f6093c6a087530ece369c33685ff0c7214a43a68ccf0eb6049c3ec464b8a9e1aa435a80a31a1909ee3548d61068a1d6c2a788dd024e0fbc3a6872d0c9508863b7819704f639f43548733167619b433b85ff0c1e1b8c0518221044a08540ad827884f73af438586a90e4e09ec3b7470b832e1cca138c1a504e11b6636f8ca50db91b460d58df4832f13840cb87490da2151c56a876e8da31d2412986d10b6e1c2c2a78efa8da3065c6aa86d10e8e1fc43ea88dd0db11d1e5c585330a5e10e2368c1970faa385436c80a71ded19763278c7702c61b422e0c61116cd165e6848e2b1949143e1a2819b0cba14ec0de4439834a2fe45d38c4915cd08ee1a282db1bee301a0cbc1970a1e08ec59d866b153a19b4320854b0ea61aa43ad8d09087214042cb825b137a388c393423b8476376434a423b967619b42bc85c0832f355459d866b153a19b4303854b068a1d243a383b5180e38a421a80d30b2e067412d8501137a13dc0cb823b0e4d1d1e28787470d521d3454c8c828e9339f437145c19b8a1b8a287c50f17161bd42af822d01620a94416450f967617043364463834a38c4287827087f70fec231471d801a0392379c333032e13e2369c7b51aaa1d8a13dc66d0cee17fc303860f04f51ae62af83f30fc50f2616383c884f32fe413c8d1e8a53029c11284990a5108fe2a383b51ab208fa332c49b028a24545a0465b9a82326224dc49b0a3a146c63d45ed89f62d4a2e0c5e90dc505160a2851b0a4a34322c7c0a51a71142629d84f4855b1244765429f876e344a0f1c58f0ed502d601380b4837b2ebc6b6411180c624ba080c43513c901de2e080e680331fcc61140058f6a1b4c2f682ad000a00644788ee6807f09542db8dae80331b4c00281010b6e006465789f51bd5006636985b70f6a17b41568005053e099c332810118c60a0c13480eb0abe13ac22f8a09145627846f5836d1502078c0d7858f02220e245be838d09ee29d471e81bd00ee142448e865b003200fa088c36d1502078c2c78a7d1d220444559837f1c7a29d42848077192104063da86d30bda0ab4002829f04aa157c2db88f1039e360c35c838909e614bc08046b984aa157c2db8d850a5a04060808dae8ccb1b4c14f8269000a1ed42f682ad11e22b542968678853f00142af86d30f6a17b415685b7053e081c77385b71c3e16aa002c7b50da617b415680050abe142c2898665045a1ab2332c55f0a2609542db829f041a04b45ac40058cca1ed436985ed055a16dc2af844b04d2001411687ad0f6a157c356c45f09d61bcc5868e6e800b099c6d680051a76111c116897b1e0900160408c2d0a0a0014074444b84aa16dc14f85ab0b5e2dbc2968b930895199636985b70f6a17b415682550abe3b743568269045a1ae42d284490cf204b41538edb00fe041c0cc866509d617f2379c4eb11651ae636985b70abe08b43da85ed1a4a36142758537134e29f420c8e4b07ca299a356c55f0da61ed42f685b70b56156c275822d1cce28222f6c55f0ff63a2477542ad8da61bcc35686b902c20ab473c8e0f0bd91ae612985b70f6a2c245ca87e68d5b1ed435686b90a9e158c33681610bfe2c7c49a8ad88d731bcc129871d0da51ab63da86d30de61dcc2a785630cda1bd42ff86b90e9231e4356477384a61c762db870b84ce1bde0d288f51a7d1bce3da8cfb15b21bca356c6ad0eee0fac64146d38da61ed474d46d38dee1b4c56c84fb0f711bde36987b50ff11b4e36986f30f4e1bdc77a87728def1b4c37986f711e61e02379c7b50ec51b4e36986f31a3e0af4478804d0e162b9c5d3853d171e036c60d46f78da635ec37b8c970da61bcc3da8b8b11e214c438e8205088610943d944438886019238ec55f1b411bde36986f3171614bc38e46d38f6a2d3437b86d3192f2b643d3c4fb0ee51b4e3d38d5b0f560fec2a58935192e1b4a37bcb4d0de61bdc6aace0f15b132d60cd8ba706991bde2a585790f6a1e9c5a187b50f5610ec34586f703392e5636988dd0f952d3637986f5169a0a947584b4d8f6a1ae43d9cae90f951dce47987728e9324d45ca86d28e3b23c468f8ba71d5a1c2e32e89bd071637aa37bc25b0a0226f237ac54717151bce3da8e9b0f6a1bcc38586f50f66058473e82ad0dee17b237ac7b50de61c2c37a85791aa91c2e3b2873d0a9615e438584ff169a1d5a385c70b08563c1a379c6f30f6a1fe437ece7d0e391bce379855f196a1bf43da8dd91d3d1bf63da86fd0dc11bce3da86f31bb21cf427f87491ab51bce37986fd8dea2b62379c6fd0de610bc783ccfb1ab522ce22f88b2853f) (q (ReplayFast.packedGroup 6 0x29d4504846700f206de53e8373072a18c42e781b7123a007c2fe42398346362a0e1c0350abe08ac0e1858c84430d9c27984f90092350a0e1c495107620cc061880f0fea0c94436414589c205120cbc3430021051601a804b0abe12540a283f300a608ac0e183451956065c2c941c3837a109c699805304ae08ac1a780eb03860f0474182db0b7e37bc682833f0442350428589411d122e446a88d94844313ac17e8a79123a297c53383210556236403485ee8387095c5fe8c571b9a18ac45c41bd80a6095c4428d8b1942310c083819f03462f34049836719860daa0cbc313062a29e20aac1a511720ab46a48df4828b012c0a2819702aa08ea0cbc04b028a0b6c02283f30abe12540cb81bd09d6123419e41bd806a157c76a849502d608ac4378a0916823a642108bd0832f159c3368ed51cf219720a2c1450b0606f20a2c0350abe112c11581970a9e051467c41bd89fa2ba437f41978ace19b42af864f080a21a20aac547076a31f41a28d931c52305406e8b8f1a0e16840aa40e984a203a45528528828b160424a86cf06ba3a62074c0df1db101de2f58bda808b0e94583403589c200d201fc33f070a0d9201ac03f006a1bd40e1803f05b6012c022812d038600d46f78d0506fe17ec6f5819f194501160e1803f05b6012c01f81c3006a310c054809f04aa08e42a38ad5032e19b46f783430022068c6c5815b09a900d60258035007e151c0e18255092a011414081bd0a7612446c982bc808b00fc0e182db0386012c01a8131044204b401f8255092a01141ec87bf0a760ee46e6804f17f60e9c1b2833f00ca069c50c828902d63362022c1c3009600d40988221032e19b4096803f0a8e095405480ab01fa16341bc836919560dac19985fb0dfa123c0a283ad01d100d62af80350b7a00fc0258547199608842824035809609540e1803f0472088403b8045006a0af41db82d506860b0a11ec2f9057108e60558e0881d319042f486d8808b070c01f82db009609540748045007d03a60e1803f05b603a20abcceb06122aa2074c1c30f3200fc02580ab015200440ab848f044208ec0748d811d522faa0abc1c30f3200fc02580ab015200442a382550b1a08840a283cf0442070c01f8547009609542c680a901562e3c3cc8011028a01dc2af8cdf020e2bdc1d38365067e019451a8d02828b157c2ae81970cda055c50c86fd0a0206742f4852680ef00fc02582210386096c11e8239028a123419e8af700ee13d428086710df908e612d8221009609540cb866d0bfe181c37e868b0bd208e421d86e8847b00fc0258221038609542af855d081a099411e8e09020a2fc406d8974847b151c05480ab171e2a7c0d5823d152e354a206c55f0442157401f804b0a8e070c12a849516f609fc5d1840d17e2397408283cd07e6397a206c54709ea14ec29e8d931aa602a47124045808a0412110c03f1dfe012a102c26315e5011666f83d8807f012c0e18495040a01142db804b038609542af803f025a08b457a8d710442176201fc04b008a10342af803e881b0114206804b0386095420a804915ee0234583810b012611b220ac2690419103602582550abe01142db8b58808b012c0e18045092a08121c3c4eb10d9065e59d81970acd08161c382051bd6360419f8592870f014c6518ca10346067c0b782df1de1016e18c831f1a09011602581c3092a016c02281bd0a5e1244249828111d60b7c29941bd8abe08b4096816b14b6147419e8cff09d639ba022c05b092a05ac0e1804b0abe0114297848d006a09fc13286ac81eb348427a81ab0021011602d855f037a070c0258255092a08b422580f509d60cf40248af7008a2a2c085433d8a1a147207ac16b141229e474c89e10936113c53e845b14ea0c842fe405b837a070c025805b0932112c07a8567081a19b202dc04b082a016a150c34504e701241d2836680b706f40e1804b04aa157c1168273067a0a8414e817700b60e1a01ac2550926124401a88eb0a6600bc08545338926124429e8b71006a13c41b44529868a384a225c55f0895149e21d86de8a3b13d427981a91dd1113e2278b351d41126e6838d6913f910362a78e7d0e0a1bac31c840c81eb14ec1a28c151c5203d45ec83668933012c096855f037a070c24c844b0efe39f43828ed5168112661a28d0702ee3b3c2868d431ce2001c330841d198e329a139c04b04e6105620a8af4867b157c19e4415837a153c2b1866d0096070c12a84150a7638a406e8387009e2e3a19ec33d089739f4380433d8096159c33686390c8239f43828ed518f20cf220aca990a9e012c32086391cfa1c1419e840d96f231e424c8706874f0d8427c8ecf09e6069c1c2850d0a310e1e5c68e61012611b465580e8867b1b9c37486ed081a1b920dec04b038606f41d38053070e105419e87471b590e9e025855f0b7a09542c68aad0a5a25ac20a8447089601241d38b0719ce361c236444b9b063b9c22544159a76236c1cf8e6c837b012c0e1849b03790cf609880531cc20cf420a8ca30ee207c468b449b80a616f457a81311cc2361c3a3827301d20cf43b841bd8386012c0de83e707462bea0dec5670cda17a43208639009604c42de81c304aa157c2c68aad0a0a126c21a81bd0a661dc47168b6f08a514162de8255026208b415041bd84b606f43458703191e1c22139c27303e2) (ReplayFast.packedGroup 6 0xabe02f806108e62894514845b138a2fbc4858083117a022450a8457144e0abc1ad8a1f063223ba157c2af1446017c0308473144a116c4e28bef1216022450a8373066e06cc50984ef145a0764593867f087a2e7c31a433780be01842398a2508b627145f7890b010622f41b9806713da2db2157c473144a116c4e2805f00c22fbc4858373055e11cc512835300ce0cdc3088b0081cf28a40738a2106030f944c541d380661862073ca290602039c5118499117a02140e98a148933039c51181d3142a022430e41d383b2074c24c8a2c8c3b00cc30e40e788e628941b986d90c62189c2e780e70db7285404480850c39039e2398a2503ae074c50e8a1307c2242c0738a1f060623bc18288bc81cf0cd44998407081203ac07389b48db311cc5128067072a0d4c485807f1d922852180c30112160f8603d807d0c390c062398a2514520dcc033898b02361894317839506b6287c1f08301144d1b464a28a230ad303ac07789b50126346224cc4ef142511ce043808b0c390ef6417858c85af2c3c44b83be853f037c62e40dd81ba0ef471442398ab215ba02dc25700b6310c48b80930471016e36882570a8a121c2c684990472025402d828b0b3213d202dc499047211cc2a28487012a1b4405482570b1a1b645bf81bb044e0b745e185691afe016c16f87c90f4908e614f84871aca199411c8010853f0b5c14f449984ae014c75584730a8a16343688aed093210143e4822b1be511ce2a282570da2014c5c984730516329c0cf8c028db32214368c54515aa014c12b84870da231642548d7f17fa2f3c0968ca3033e019419f8ca7092a3062368c4871aca095c3688c43122e024c36c8d8b0136068c76946d9894a0a7c33246d18a8a2f3c0968ca1194612940cf8def0bf63412367c18911291b2e51a86ca8d8f095c0238e8d1d8d1a0e2a28e688c8710dc210868318a2190c08f8e0685a30fc416846c1996601d46af4411882201d439846b383ee060454f46ad961e026a270c4e1116d14a629489aa8d47001c5e34035806a1d8a34ac40708990e46001839108f51a2e73a81688ce302ac54b458582c2057438a45098ab23772084cb5f0211118e175809a8873302454a88ea84cf16145498b4280af121c6b2824f034a2ffc0cd88e31bea37b4751843908c500ae243812b034a026c02b817700550936133824d02561bda225c44b0f190a261fe85470b6a0b6c0a983a308fa30ec2c682330a7e38641b280ff04b201f45d281c1152e14241448b2a86bf25e41af84748ccb059c0b280108cbb1b043634651945e0f844c6464b86b6174430b861f0556036416584b10fc1191e08581070126393a091c6b3024a048c3c545f58b12082c5ba81cc86cf0fbc6ce40e981d20d146f783668be72ec40888c648a1f0b742438d7f0cc200fc60c4271849e15142878487167e06946b282ad1bea37b40fc8c1b04e22a6c3a845ef87fa30ea2f6c3a31c09165e336866b0c822a742cb45e7816224c22eccddf1599164e3f587dc8b07292c524899b07be2652270c4e10b06164c0c188bf07c6227a2c9c8b507c622722c1c9f1031e06244c045818dde04f22a5c0cd19ea031c49140c98192247c2a588ad0196226a2a5c91f11162232293c527132a265c4838615132514ce5088a4b030628ca293c0c50a4d138627083e3130626244504529935226b2293c9cf1212272c30a89cc8a3311a4071841a8a2b018c5b5450d9162143428a80c1019a22840c5889e8a2b263c460818b1191143635180c1019a229a282ce531a6a072227eccc50699138645f89f889ab117c67f8afc89470df41bd8a64893707bc67244999c9a2e3224ac3850a31122e3da82e7095d119e1928ed6889f2a5c5fd831b07a90ad61e682b50651112e1008712874f0f9c30d87c8874b0e9c1d28c92882b1394725823d19c23062206c14103b617ca1e7c2e11c1a129a1d3c48b02ca12b21d2c53b1ac62a5a1b3c48701360d143e6435d890e2a7a19ecb2d05390be60148dbe85d30ed42a38dcb1b750b8e2518e0c85bf051c0f342d5964a3ae2168cb550c8e3092167c2a909810b0e16f804f19550ae605582e2853f0d0c6f74281853e17d417480ab07b509960148116847726fc50740ed81da2d520e1c04d1281014602882df046506f61688e40836f054c59b8c3a82ab0d0c6ed407587e601d20a2c04f1acd01d60a280350096125403a825700a606f41d182330b26329c16d82df1a660d145fe8c5702aa373203ac55f006a08bc10581450096125403a83a3036e04bc0e187fb1cbd070e5388a41069e12c4246850d17d213d453d833f189e291c1ba8be50cfd06de03a855f006a08bc0a284e114f20e8c0db801f1ddd06de4ee89a311a901d60a280350abe082c0258495036e01d40b584e1045e070c5048a4511fa063c46c41c3825e08bc2758325091a143427a8e530aa106de1d1814480eb157c01a822f028a012c270807511fa17f447e822f063208cc0818bb280eb12540b5855f006a08bc105814500960d3c03a83190386013c119407588aa291443689e114ea282403a858d08ce06da0e1c1c3028a012c01a82cf0abe08bc18c8325008a0d9419f823b04ca14543eb848f00c909962af8035045e2ecc2a7809f1ded08ee233858d129220ec0618832838712540b5855f006a08bc105814508aa0d3c27581c3148a))))) (q (q (q (ReplayFast.packedGroup 6 0x16b46228bb080cf111403380590b6a16bc62585371c92311471b4067888a16d41c584ef0a26300c0328e6b0116020c03e84030b6a111473580671ac2016411581330f6a31c400181b307fa0a920d9c92512be046c000895b129a253c4af837303661032099c059045604cc1fe8d5f1696253a099c48703920b7c001808107fa357a040c6cf129d016622285b500b202046e8813300ca144c2d741cb89d61fec6d2408180b211142da8d6f0102072c2d740819ade0ea422280591b06353c6818d6f010207b45ee41cb8752360a02cc081088a349c2da806300c2072c6b7837f073e0e0c1c2805917bd072e2228d2702620d245ef4081888a349c18983011a4610641a484450b6a349c18983011a461064129858d0a5a16b40488c4b0cf2374427782071ade02040e54301888a34ec180826915450c4e2da8e490a622b4a180c5b50ee20e0c6f5422388021f7c18083e7044610846cc4223823e10041f38301024a04a41118b3d06261e4467e8787084215ec10b8601013e190a189c1250dad088e1808129024a047c20086d707ce088c1288313084215ec2e28d3d0c850c4e200815b17c61612111c4210af610041f385c515f2088c0ad822d0b0a0b8470684ab064a2ecc04f8b390e51088e11182550e69088e210857b0b8a2be439482230c850c1e7738d9686030ff420087ee85e730743da42cd871a33a211cc4e304710b2e65583b5184203dc71442c992fe12a2157c9ff140d0a6e5878b5d1a5d0a4e587834c84c32ee4466420d97022da20fec16102ba1c5a0f0cae716e1075e3e4895c83a731641738e0c80b3305c02c85370885074655887b4826f121c0cd816502ce03841a58010822b0b1436640e981d205c2089c3b10b2d040617086cc81ff153c17386cd15d60d9c1c9833315e103de013809301ee02b2078c2f3090212f2077c04d039502de0b580b70e2608c407740b78dc602dc73e8e9b016d03be105844b1e0102de1058b4b02d6161411889f6815f300c048c445189607e4695406999c23abc4d7405d820227ac4f4404186e20d6c020401590421f4a001c0b7117a31a40488a2501de271400a846f026e02445128313143e0c1c51082ab063e28ac07789c5016e22f44778a15000626d4079805d1289000e51080af121602dc45e80690122289407789c5177a28740018115145a2e040f28b22816f0244512832101de271405b8b511289025e05880ad012e0f4a05bca270182262a057c0ef138a03fc07e8945016e03c407789c501fe03f40488a25002a0c5c190832307b602bc51340f181de271407f80fd128a0244512846f144e033407840ff8122289407789c5002a007c45e813708de31a2078c01f1179039e1fe80b08123024400f809101de271405b8945160a03f400a88511a3902de02e88bc8123262c0488a1f016e289c63488bd060a0f8c51040b78122287c073898b01de271400a8851063622f405f8945016e04d431580ff173102de07789c50122287c073898b063622f405f8945177a0f4401780f103c202da078c0e701de271414d8851002a2aac09b40e7802a024450f813b117a039c515831918d1039e00a8091143e04ec1d940af827a2b0c3e4404180de27b402040919216039c04880ef138a03c445e835b015e06bc5f085d50c6e19ec22a862b01de2714149829b10a21632057c0ef138a2ef450e80f100de005405780eb1266044c2e640af81de27145de8a1d01e222f41ad806f002a02bc3178113841a07443128119131502be33d8455026d024607388bd12162854057861701ce22f450a890b012202be1ad85d10c5218cc5b6867f036628b450984ef1dc2288a048ca15117a0d6c00d861f11de06542a8818f00ba25140168091015e28841868c68815f251407789c505560dc417a82c9059615541e0847f015e1274079898b0cae26d40898b27097d02464a280910126262c63489b502262c9c1868a2105560dc417a82c90596155424184bf093a195a073c90b01ce008c01089ef128a074c51584971cde0d6c00d80ef138a03c40eb81fd1442185c18782cd0786289a0fec35b00de03bc4e285d10c6624cc1ca80eb08aa2afa0ebc0ef138a0bc43098b8114360c0451441d3864a0c4451386151441043e2f080d081e30dd41b98a2d143628a2077c01503a622f44c580bd0d022512073c0150071017605f898a802f0d6c7058932802b005c45e801518d1005e00a8a2701ce11cc512806700f6020c48589c508ba005c50f835b00ba03ac07880ef128a26d42b484cb1446101c1b785c10669017603d890b08e6289400b8a1f06b600545138083138a117403389330baa18dc1cd4017802e0c145104017802a289c1f1898a802b039c2398a2500ce07f4510837107c2242c00a8083138a0abc50f835b0036017450e832514560e5c31986310c3e189c2e780d9002e2e04203826080bb020c4e28085142a11cc512806703ae043c02e42af863600561f0890b03fa2884073806100be22f430c89c518d60abc2a889c508e628941b8806713da018402f8c6b142a11a400a806716da01040d781b301d6284c09c8c650be22e1a157c3e1121611cc512835b143e018402f8619138a31ac18c863e802f019c00b804106ee1b420fec6db061a07f4187863e81cf11cc5128a2901ce116c22b89c5144e020c04488bd142a0abc510830d11dd) (ReplayFast.packedGroup 6 0x1741ba832f06620ac4177836680bb08ec0bf8287065d00966c88d2d003234c444b8c5700d1006600c85bb1c65006600c85bb0a86009402e84a50751017600c80250b760f2c02e83d480d306c406482950a1901763518d910cbd009600c8c390cc60f6a00cc02507b600942068c3900ba02b400c8069111202640b082ff0b260e6c47040998d4616ec4f9809904a608e4733405d83621a8c15482ff0b760a543de8ad102f233c417e84e0804b06c42a1828f004a06c42dd805d060615ac67882ff0a8605440bf8ac50f7a0322181c5bb0ade0f2c2ac817d0d460f5211dc4450ab213242b7405d804a22bc18184e0804b01a4056801905fe16ec1828317063a009409d8cf118722af402f808502fe08ec1a5805d03de06442c1434b85fe05843f3423b869602b417f82cd0eb6116411d44679d32049434c4069815a06c42a188df0aae353c6d88de10506176c03484e1063a06c40568d4f0506155c46f8db10bb6150c6f0806909c2104e1ed840d8042025a166c533130e0f945064069859a131403440ad83620bfc2dd8543015a0ed42268ad7081a0a0c57e8ad3177d103617f80ad076a378c22685bb0a6e15bc2098b1102f2103435183da88270bfc05683b5089a16ec29b856f15ae0edc1dc854308ce2b4c20944678b760f2420684e10d020f6a206c5bb063a0c0c20684e0882705ac5b284a507b502b60d882ff0b7637ec1ea82a9015a1a8c6c8889708260f5467883c902fa1384340846711be36ca209c543051d0cd6058833487ff0a941d0c929030e251c1ef865085ff16ec2a183a105fe0ea6569816a85ff0bfc1d085bb0826150c5698e671111026604c86a302f90bfe1d082ff0b76104c23e83a90a86007c7318b9706460ffc6738ad308850e862dd841308fa0ea41d08e5908972e5c62343a18826335c61c83a1112e315c06443a189d234b217fc5bb082611f41d0830b05fe003400482bb19aa0322209c5bb0362104c14884e91ae215ba209c44b08250e8664d85bb0741112e09881b1052a16ec64d8e6305521a8c331817d09c222bc1e48309183d104e2dd8c9b0826111422583a187920bf41d08c1e889706c40048427157a0d9a222c17f00c638e2209c5bb0a862b4c098816b0826110e7338334882716ec0d88c9b07b6104c72c84d506cd104e2dd81b119360f6c1ff8c231cb230d4229836700c605fa206ccf109a90f0e4b989b1017a279a0a9c5bb0362054c2a18ce30f810cd6152893c82a716ec6c88153066a05aa0a9c5bb1b22322c1e181530826399c1f0840c882713a4615440d854a24fa1f6ce531a6a071a1f0c3ed07e21f1a1e4c38d176a139c33343c382a6322c05843a58162007c5a8864682a7322c0a94107803e2d4466f810682a730e40a98d9102d614fc29b8c3b0b762c2c1d286a302fa0f0c733839b19ed0f0e0d88543052a2b444d784e08767094c0e742a384a614d47768b17054624145f88488866b13a419a856e874b02c401081b686cf032414a8366873f13ec3b14383869a060c496893f018a24821b3c367116d026622f809886eb109c7608ac885a7007c5cb81ce83630b4c1ba85bb0ae614dc342839f0ede25741e9874d0162186c1c1875b190210ec3938a7703622b2a1cfc2d30b7615cc29b83d307da1d321cdc3f10eb50e2e6998c5685a70b4c2dd8abb09d21d8a169c2c505a60dd424f81610c050e0e1e986c885a732243b342c7858e12841694377814e1aa21bac375014a1d321bac5bb0ae614dc721425d84ba1c9a1b7cb390f010d9e1b7854b06ce030465f436f928622440c78189126d0d9e2a58cf286bb13a4572435384021c321a6c52713a2266405e895286970d2c1a689c3032227221a6c1870306274a1a5c9bb1372062c4e04349963e1e02156c48709ea0d7437786ca849b036c1568ccb171e37d434384f481db03b46124097812e0f6a02bc057049a06e219bcb330f690cd629a8c4c849b16dc12640678b72019a078c55501e103be12b80ee8627153c1b343019a621412176c2e10749070e12b81c285a710bc1e4426b8a9e1da202ac02700a908fe29b8412847b14d4387422b98e6230a104c7c30d790816248823c8083006c02041f996f21e020dcc05b04e100f601e86f3037107b61698c9e8397121c00482ed1ac639fc04d8c650f9a04ce031834c81f304dc01540f385b60e8c64983fd06d60ed458a8b0508ed039e6198dd7184102be3e386c90b1d019e2d985bb0e41016602c84450b6a349202cc05900ce100c68a4091895202da02cc0590456019c6b780911a2a0c845d9409180ce345407385b5012214dc72480f91ae102460338d6f01222a8a033c4450b6a019c099812f01e6392420e8537012208140574133888a019c73980590b6a04cc2d388f70a6e1462099c4450b6a04cc29b8419039611d47358e3b04d63b9c2d741cb81ce019a099c067047e02c200bc06f002d019e22285b5026616bc7738133088a353c0338059010608ac0e541b39abe012c659413380ce04cc02c84450b6a06cc735807d1756100c02c88b9016d06ce02c844503661a340fc838b04da351c09a41b380b2312c29b85351c92311427a413380b22eec04484450b6a34ac2d7853703da17e420c406780b211142da8067011204cc606824f18c616bc0f688e511520192099c20917a9019e02c84450b6a019c20e84190a6e)) (q (ReplayFast.packedGroup 6 0x176416b8c9c80ff01f45ab860a80fb00d403f87b5161e00d403f87b50a6a001c03e82c916ba39fa03ec1df006a01fc3da807d000e157c11681f31a8a319c73f41f38b6e0a7415385a508f1077e03e803500fe1ed40988539000e16dc587889701ca2b8473f8c65029207cc134823c80ff00d403e85351c4e01fc16e84ad05f208ca03fc07d006a389c29a855f00fe077c2568233045a0cf215bc66d0bfe08820efc2dd006901fe2db82690b4a1d1203ece21006a074400381df11ce38dc7738535161e39fc15d85a30abe01f403f80851a0501fe116829d011a01fc1b584a50bf901f601a81d1000e077c4738e371dce2c3c73f8513056e14dc2af8abf052201f46f282bd175a101215ecd8d0ca62a646f942bb89b231320efc0350a722b840e8889703bd08ee3a9857b04750ade713803485630ac42b2423d847a16ba158cd9f0cd9001e0038034820b0664082809f1b3505361588521029a15f448c878085630e7c39e4007856201645ab8e270162157c152800685630ac43da82e701d10ac66e58ef90b6e0ac46118e3317910ac615882e118410ac615883d117850ac66e58ef90b6e12947198bc918410ab658f890081ab049406a82d08553122c17182f2854715ec5e0419b890e066a142c07906e61772141c2510579066e1278545034a2e9c0cd8057082e13f20b3c1671aca1ed2133c16b0da5094e133851b0a4a2cc2104c4870a820adc35683be83af313c27a852f155d061e69883ec82773b4422840cb89d20b7425385350ae901ae2438bc3189a333200ac0a519b9001e20281d680033644129801f000237a458b8e51004616f40018151000e005422784050f923a9c4554015874a0b845e14007803e000458b825302a22eda000c01f0766081c01c802102760a0c6c880010642001c03580a507b60052035c9e1019629e2003cd91127620b44ae816117160f6c1044001803e0ecc10380390042001c09d82831b2206bc1428961126224ec4ab800112b61fec0c3849717c201ac1ad84b10006184c2ea89590c6e31543448962850b007c1d982070072008409d82831b220a1470281450d810a166c88005050a28245a281610f610a166c880050f6e1fec25880a50fa61bd46108285061e0f6a142c327044611342328a07123629945398a5d02c2184a141c207162e04ec25741df83be3882124c5570ed908ee771879c84431ad410f416d8eaa10dc3ae40fb9ad61ed2048ca7d096e2992024c0471dcd00be2968e690aae08bc2da8aaf1ae214d423d847d0b42111c11084f500920dac5d9802f181e0c640b680908093040c02480fb06c6019424481a702e900fe19f803f09e500ae015815b044a087c04f82151d5603e607c84d08473069402b82ac8347068c60d41e5880600620e1c53b07720ed41db80bb196a070c00841b1836207920f5c55f016d079603a8740836313ec56c41a384360c1a0bac36506d6013c0cb4173929e264405f88c482bf394400141539bea1c74124415196c2073a05dc00f017505363fa8b428177124c05d40c982de053405dc1a3013102e60088ded1cf502b66e4816e813313d455084f880df28ec527827713ad01a62c4850280bb00c40118328808732cc0af8696806f20b42c640258c962f8200cc5bb19e2006200dc1471735006600c80250192009401b88df06220c8c18e84d505fe00641f0801f02a6010c1528001124e25c44a3896712d202ec05c806f06b6006c1b882ab0e7e05cc0ba8b18808706c4012803700860a140418ee715f9010e12a801f021500de0d88025003e00dc14a8b4f03d600940d88037010a00e400482ff00320f8402e813b05062d3c6648b17052a007c2dd80690786010c185832307fe0cd2021c5bb03620bfc00c8025003e0f8401b8283162e2d3c042813b00ba00e4004806900260a5404c8e4b05fa25bc5b781af054a00044b88d4b008502662dd81b102a60bfc00c8025003e0f8401b8283162e2d3c042813b00ba00e40048069052a08e46d1406987922f646208443054a25dc0d78001124e25c44b3896912ca07942bf403785fe00641f08025003e16ec01b8681007204ec5cb8007001205f403483c917b2322c55f82a50706251a034c025006e00e4003817d05fe00641f08b970b7614cc05685bb02a60bfc012801907c200dc09d8039000e05f45cb853300ba02646d184d900d210ec3b7409986160c8c2b783ab013102b61888e4b0ade026629b8098806f0bfc012801907c2007c2dd805f00c2021c01b80831b661bbc0bf80ad02a207ac11d84e90ade0a8c5ae8e3684770bfc00c83e102a6109c76082fd064e08e615284d91a9601a20a8c0b11c9e34cc2f584e903de2a3c519818b149502b60128019015a032675f83a4815b017c0bf82ff00320f846d98533004a020c00f80ad060a0c7416683a103d60a92056c05f02fe0bfc00c83e11b6614cc0128083010e01840568e4b05fa0aec04c40ad988e0bfc00c83e10a66009400f8153064e0b341a684d9030601a44e3845b1461017609d844a804b0094274815305fe006401284d90ece1d8c0568e0f00b902b600c874c80d31f1c3d583af00d21f943d48161014a0b1a034c7ab0eae01763648c3f1b6e1952012c01905fe054c0d885bb004a01741ba88af00d231bc1c0832d170a11b41b34099883207ba034c5bb0362054c17f8019004a) (q (ReplayFast.packedGroup 6 0x197203bc48701f6056c02c85450d9200bc26c84a51532225c2b3866d0bfe01d6166821f01d2085410440699dbe017e02c80490d92012c3e18248809f0864630404d8aca1b24336866f0c720f143e3879b05450126024804704a2001c2af802f016e082c2a2804d198207ec02f8ccb00d2036c027824d035609045ae8438809f0bac0278ef080d3001c2af80b704a201d4034846280eb001c2af80b7090e2e8407d405f800e0124023855f016e09443da8b0f112e017c06f8ae30a06004202fc00700b20124023855f016e00bc0268cc109b21b24115823a809b121c2a28251178634b416488a50d1e225c5ae8a190496105c288824d1999011e12880eb000e157c0d7812b053e06946a080471172073463a84eb0fea08a445d84271a6628dc48e800303b605042e988d90046032412680b8808f011c02681a301b60c1a024c0bb04ae01d42a781a700be025403b80590362001c03a802f0aca19b42ff80dd020a3a14077810902b601240e6410983621b240a640ef8bd616c450c8c5301dd0416277819f04da16c206ec4190a7613cc7738dab01ba366a04ac059036201d403b854f0f86159433685ff0cea19343648435020a118408f80951b36027c76380ba81bb056c04f86c6812b01d402c81b100be1f0c2a785650d9201dc33681050892025477380dc812b025403241058f021eac63c40dd80b206c403a854f0f86159433a864d0cda17fc21a86c908c2047c05d8257020a13da05dc07504d102560d8854f0f86159433686c9033e33ec63c878280ef017c017834501ba01dc150809509e614ec29e852f0586354a04ac4491c3901de1a28c6d04e63b9a03ac05f00b200bc243807500ee0d143e68ab080ef017c017805900ea1ed40ad855f0f92016436482cc80eb121c2a2825711ca016c0b387b502ca01dc5f3859d043a38dc60c8199012a042202fc0590d92017c03a82a700b61ed405d817902b608ac0ab81ad056e159c2b286cd0a3e0b1431d41ad8ef237e46ab41578f8a15340ab8562834f01640d887c280eb157c00380b700ea016454c41578cda17fc35f834880eb121c2a2805f005e01d426c8ef30d9a31942618c4d1cfd01d63a685670ea619b431c8d1b058a026c0178545090e077a02fc02f0a26017c03a81571c6e069c0d64157800e144c02f81eb00eb018c5c8819f195226cc6828d771b15017e2898059000e0a1c02f858900ea014c65c8cb680eb1d4c1c98059005e055c03a84871c6e306407d814906c2197c44b8dcc80eb01640d887e700b206c46dc857b0d9200bc03a85650f762fdc33684350e2217fc30385b1163e085c12d86e1036a08da03ac6c90abe071202fc05f00b2018c3a9857b0726144c2af800703621b2401785ab0b4e1eb40f881d7086a38dc27b8db9066601d43dd81c59aea0fd426d879c80eb1b243e3841f0cf901660e2805900ea16d455780070cb623942af822f070d01d62da80070cb623943fa405980ea01643a940758af6016401782590e9a108c03a8545090e077c0e840758e9a01d43b14259838a0a7412c8423057901d603a8cfb0f3d0af60e2829d15d209662a787cb00b201d4410856304b219b214ec545057909a600381ea84b30bdc12c82d70c9d096621285e90df107ce37f85cb0d3507160258059038a07ca124c55f0fc5071600381c50b6a0924606825900b200bc0e882dd046637045904249849207143a683eb0da6056c166424980b210ca0e2c1c5009601640f9c6c30d710716003865b02c707440ad81630c0a19dc56d876682c72c7c112821f11f6085402b80f8805f09a40b1829d038a14b45c9853505ba35ac1d182331c6a2ae401741c5838a0a740b182690ab614d412483e705ba35ac0f98232849309a402c874d049210c41bb8d7c838b09a414e8163049207140e8429d8492058c03a876282c709243a683f905a2092413485b50a9214b40b1829d155e012c369815b192a36aa0b1c2d104921d3413480590a9233ec16a82e3084a10bc21181630de10b8e2b2866f19f6171416bc57b0ea50b5639c852085a3092413485b500b20b4447282d50f6a056c39c82cc85ab092413485b505a2239429682bd0f6a14d43e6815b0e9a01641f3835f0ea61b3421182539dc6094a168c24904d21d3402c855b0a9214e41f586b70f6a056c16687b502b603e447486d516f21a72166cee30a410af61288b9284d31d341d7826904920a9e0d8876284d31b24134824903620a9c15e85490aca19b431c83c5058a391c3da86cd02b61d4c3548b7917ea1c9a15ec5490a7215ec15e87b502b6159433685ff163e2fdc39380f91dc50af61d885490aca19b431c8641078a1f9c2bd854917ee1ebc1aa8a90854f09240d882690d92152415383b1057a159433686750c72190432683c5058a0b1e75b87e6857b1b241348249054e0ec42a485650cda19d42ff86390c8219341e283c7058a029c75b82bc854f0a9c3a942bd8a6a14b4256815b06921a9466580450b32147214ec5350a720a72153c5350a6e341c2d08c14853b2fe42d18bfe84d3155c3e4426596a60fa201ac2230809001e01a8ef9000d01fe46e871e800f01fc01a81d1006a121c00382bb047b056c2a78b2f044107ce13282d480fb0f6c18f88fd045a2ecc17c836a800f01f401a8545000e16dc3da807f090e1f345e28f03159a06b473f41df912e) (ReplayFast.packedGroup 6 0x150c2a383250f92219a01bc03710ca0014020886d06220c9418e886310ce218430a801f1049010600b8853006e219403c8455000a15142a18041061e0c6c431886106e2062c1cc80030c66394430f884301b2125c25880db0fed010600b8853006e00142c3847d08ea020c56381f70077062c0014037800a1514297852d0a860c8c185886d01920014191886d002e214c018ce510322210a012c0a501422bba002c005004a00c401b806b101d00de2a2854703120e2c41580bf106100c600b806b10a50096012803101ba2022018c18f1a15009600b880d013a2102002c0170a8a150c00284eb0ff6060440e885f0176005c2a2858b028e01d2002c545006200940b580051cce2022002c0690062009400280370a8a05ac01d84c7017500ee2a2816b0a5e14b42668319031e022442440378a8615140188025016e09d40b5800500be0cac263803b002e017c74e84b106520f9c01b818f109900de0ec818f108e200442280d9150e188430f85c70c8a18cc10185070cfe2d8c27f8359087a04846284031800a01a4264881d031e01fc4254025800a01a4258805f002e14bc2c58025103a131c40f8037006201dc0e74037902e076440a83711026370c06c4025800a00940c7807f108d009602f8025007600142a2858b0b0e063c035884310c2006c02c8825006e028c020403b8a8608b44324025802e162c0188eb4800b01a402f80170b16217c42c84c910ae009475a801700be12c4034880d10be132442b84c710b200ec4118025108215142978543016e1614002834f00e6215403bce8f09e501ce03980d90c3e18cc1cb403b802e217c42c8025108215142c585430076073c05b8585000a0dac18c83f310b5009600b85450a8600c45c1801b02d621540098823035e0092034c0170a8a162c03b801700d20254406403180622e0a034c195002e15142c5819100ee202202fc01700d2017c066880d0322202206dc52f0a8e00bc3598b88819b017c0ca806900be005c04ac1931081017e02f831f01d1017e29780cd00d2017c07d884880bf017c0348017012a036c42080dd831220fa06dc017031e02760c2884e812b01a404e805f01d602540a78b1c812b07d418a80170b16071c06e80cf002e15142a1818f10722fbc2c28095016d03361bf838509e5017e0348809002e203468580691012005c2a2858b0a8603341d1880f1ca6071c02f8228819b01a440487e91031027604e80cd063e2072066c09d002e033418f80ee819b0274034831f1095027603480dd01b60334258801701f60414406881d1022205418a88130556060c40584c7103e0dec17a861f013a0f7c40d409d802e2034084809d100e11ac3f4410982322012082c0db002e04140c78856820b03ec00b818f019e20e43f4846b07be217207dc0171032063c42d40db80d20c2406d40eb81f6212a066c069002e03ac06640fb802e03be0c7885e81d715142a184ea81d301a406dc017019b207442f80bb831e212a044c5430a8e1f6a03fc0170a8a162c03bc1471ca601d66fe816a80d3150c116801710a6203c034886d063e219c03a8189000501d62c5858700b2033401b4069802e0654429405f84f6161202cc02d1705005e2c585870a8e017c00b80b100b20a54152803680b3022409a401780be016403a806901d602242a18231129204f42eb8871002e209474b8d89030a2d2400140178a8608c400b807710cd005e22a830d063e0c6423484a310ca005c4304077818e20ca03ac5430a8e0a5403a40698a86151c18e832506220c8c00f8069052a0e9c43340698a8608c47458ebb1d26219a02fc58b0a8e01a402f801f0c8d017e2a1822d00bd01a62a380b10b16161c2a18069045a00da034c547054901662a1806916b601a403f85430a8e016405d807582620e9c762406980d201fc2a2852f00d621b451a806501b61fd2035c543045901a62a1807f0a8a01ac2c2806900ca084403a822d00ed036e03f85870a86151c17d8dbd070a0e4446340778002017a03ac5430a8a14bc296858b0b0e151c14a886d0ff61f4c17d80a509a600dc5eb811c80d7150c03f85450b16161c2a38069042201ac14a88430fa634cc03a406b80fe01a403285430b0e151c03583e70b861f22035c54300fe15142c5854700ca036c5a38d33172e315c5fe806b1abe01da06dc5450b0e150c2a3884b10921fec20282fb072236f203fc06101b6081c03f85451cce03762a1822d1085036e04480850a8608c402f40c989a61fea05dc52f146a084204acef1000901fe2a28deb02d5017e02f883280ef200c061882880b315142c585870a86151c058805880eb315c052803680d715142a185470366209a034c52f1469017e40780c3107501660d980368093093c11c403d855e282a017c05f00b20124017803d0f0201fc34e403d80b201a4017803d03a2056c10b8e871a0100f60e8815b02ad00be01e81ab005e08640cd8059090e1b246e081770da601360ad8a99059900f6243802f0a8a00f471b8bb10a22013416482c11bda2f9c035404d89b200f471b84870a8a012400380fb094a01340b38271026e093c2c6859f02a501360ad80590a9e158c33685ff0a8a1b240178897153201d201ec54f009206942af8059090e151401780fb02b601dc16484a7189a0754162821b0a822f9c1d687530af6013437d8265007a)))) (q (q (ReplayFast.packedGroup 6 0x2e82020c0410f69003e0058dc7037a003c249807480fb002c133407384ae2ff2002c0050499016600283ba80ab001413f4053800a2dda027c0051995012e002828e806b001456a402d800a2b32013c0050b19005e00285408017002c2008019004e278c00b40278016100400c8cad0a6e316a00bc00b08020064113800b0802006400b802704de0b6c75980ab195a14dc2ba804509ce00e475c830903ba3a0465c85810e421c940bf83f11a21009e0058eb30156100400c8cad076e013c3be4017800a002c7598cad0a6e14ec732802d0772100435180b505b6104c00c8e05002e139c1138ac0802f00640f3822716261542005c01700a60f9c02581011afe09ac2b0866d0bfe009c00580890ea60b6c050809b06ca056c19983130691005e013804b0362005c0058e1b0069014e00b82db07a630ec04b853b1979012e0138017001602243a987870dae03543f7403583620272014c04b0ec5009e2f785ed004e0ff40db801780160b6c00b83fd0bde0e8c57d8233045e03f4144826f005210444ea899d018a294a014c5ef05b608cc0818c9307460ff46bf81071d71005e16d808900520f6c00b81d3045a0c9401a844d093500d616d802907b214ec00b8c1d07b6074c11683251afe016c0ad826b0f460f9c00580890ea6389c1058173169603fc0fc401785b600a41ec83ad07b60f9c0448753002e06c42a785650cda19d4320864d058d005e00b82db00520f641dc83db0016022401a805304ae1c6a029cdcd00a61c6a00bc08900160b6c01483d90772113400b807d04aa373402983ad07b60f9c3a98055036201cc33686750c821934205875680ab1d4c38d875d0af6190a014c029000a0164044844d00aa027c16d800b0ea635fc3d18e0d183a09ac2ae8045045a2e5c0a58541079a3ae41c9890300fe11946f38095934a0f8c532407f8ac619b433a85ff0c9a0dbc676842107f500a60448059002e113402a82db045a26940558045005200e446b80c313be03f42478ef080fb09bc03e40599dfe015405580a9171e0b6c02c80531a0a095c03f405985b63bfc117804500aa02ac0548b8f00b2003c1078095017602dc6bf82fd16962fb205dc00b013e06c405d809d9d2a027205dc09f1afe1e8c154826b0ac6056c6bc40958016027c1f38095036202743d182a902b6375204ec54f056102560448095000a0f3416d80451dfe0154055822f0112074c04d8039063e05245668e051c6e05b407e85a10d25015605580a905b6027402a4017802e119204ec0ab0152002c029837880fb08bc2088a54802f06c42c9400b8016005c03e800505b6011466583d9098214ec1dc809d00b20a0c07a8ae70d0d027616d83d90a7e011412881451c120e74032813d0352078203ec2db001602a4055804f050219c4008834302aa2e3c3d04055832e0da2027c00501560b6c0228251001e016414181ab009e2b9c12640178016094416d85ef074608cc054817501ee013a005c08905b6015400583fd0bde005c649823303420ee405a402989d61fec1168a7c80171db400282db00aa02240d8800b180a32c4014809b178604042ca815b0cda17fc112809f00f900a621685930d4e1d5c39781271975002e02a858903620b6c044800b013a35fc04d8049178605a46e38029063e381204ece150ea610b42c98e9500e619b43208e950eae1eec1c983650666374a02ac76d000e06c402a81b90ec5015602a876d013a381400382db045e04e4050841303b902860d880ba813b0014050858905b601543b68007164a0274167822f02722ecc1e6802701ee37b409f824b048e13c42cd8540814301543b6800705b60284117813901922c945d986a3016e197c04d40c983620b6c70280bb863e2f0c3b140a185b60f4c29b8d291de2027616d83d3077214ec61d8027022e2c9407a850b1d71015600282db07fa17bc5c985b50466093c02a40958e36088a044c2db059501fe589815080ef29dc46b80cf13bd01d60a4809880e730443b2406b856e1592034c4870132319409985f280bf121c5d8809905660d1c004829b013501661ce8ea88087003c0d58e7e80833bcc19b8b03090900de00a864880630b74366401781e617ba005c493001606ac027817701c900162a380050a861f6a002c031006e005c00285450a5e14b42c5854300820c4427584d71ca22124729815d02c2071c3894041806e150c43e85450ff600c400b885b10fa0014297852d099e39440c88848806f00dc01880050a8a150c02080431b7a0c84761845508d21fec0188017110220dc42f887910ea20f408681d916c601e41b886370bbd010e192800480830c3c0024037800a00dc1908005006e20d443d830b07ca21ca01bc005006e01041928031000a15142a1830f10ea36f43fd4041806e00c400b85870a5a16a4298887f10b620d423a887b10ee21cc0ec837d02360a1432281ef08320ce472540378082150c2a38405000a0bc418d803100b236f400b85870a8a162c2a1854708f6020c02f8b7f16a21fec01b82d3077a010c425405f8062005c438883310d62194436886110a6076408d8079067501660028325008320d41f2887a806f00142a1801f19ce08c2018c06b000a00dc0208059061e21b400b8853000a1514297852d0a861fec01884d280b30104436801710a6001443387e90316057c4214041800a) (q (ReplayFast.packedGroup 6 0x13c058805700b2016c3c0812511fd016e02c804f016222c402d805d113206540c8888e80bb34c40b58897028e0b9464f405b9162394c4aa889312a2252c0c98235127224ac44b80e280af015c02cc04f0549015e02786a10d3a31fc352404f800a100400c404d8272048c2f34049814a0054087404794c6010e06789d680830974399403f91460f8c4684031840a3382017c4dd0e6100b600280190272048c4be402b876e0f4a013cdfd028e145a00bc01706c90076307827c801f009c535400b801e094400e8007001614ec15f80b90cca317c256401d801e0072014c9a1017a276a013ca73081226da012c40708a5007620e8752802f0d143a9401386821d4a007c0df0ea50016002876c8017106c3a940078bd61d4a002c2a7001600a402d87b502ca056c0038013000a0b6414b4005800a013456e800e800f0a9c005802900b61ed40ad8007000a1e2458f86050cee005c153800b0052016c3da8165000e01342ca8adb05b21f4200bc3c100270a9c014800b00b61ed40ad8007000a013400986830136003a009c01309be003e00582a70052016c3da85950cda17fc007401380160a9c243804d0052016c3da82df0abe08a40018007051606fc0dd800504de06c439282611472244c0c58a57094a0c8c1888a4d14a2184c527400b8016001c0d887650016001402681b10e46399c3b084df052d002e243800b0576165433685ff03a2056c0028b1f0d6a34dc375400b809a157c00381d1000a002c587855d05d201a2005c02900161a0c36480130a9e3b8c00380051ab63b345a140138052002c3418005009a137c722879502021f143c287cf0fda13fc215857d00fd003e0ad80050441002e003855f03a2056c105800504de08a43b7800b00d628e2005c005009a078c14b8726800f003c0178007000a00a42af800b00260ae40e580b6802700bc005855f000e003c05b848703a20404170815b161e2d740738098801f00a40178007000a01342af82571d0608a400581870386302c00781d1020208f2007c4eb15be02b45c88599005900160148005008e005c0148251000a00bc003804d0abe02dc1058487053a074408082e1079e0b7c0448b0f112e003c03a859504621d4c021809900220c7c19282130ce619ac001854f0af6197c3458b5f0026302c32c817319a20eb411f809d03121ffc0a1850101e2225446785c90049005e002800b005d001601482a703a2005c12880270256121c0448b0f112e001402f81ab03522d7434582e51546008c097847100ba148c4414005825601d4341825105ba0e8c1198d5d16be001200bc2a703a200a400e8753002e0f9c0078a98803b0a9c0e880290256022200bc04d0abe00a4153812b1a1e19b431c801d0a56101c01581d102b6121c16f80750062002c00783cf00be10542ae831f064a08b41218017056a02040014031809a1d2c26f8dd4803b00c40268029054e04ac687866d0c7200ac0e8848705be06c40208d1b06660b1400e8bb1183204443308b5f16ba12541b6802319a617241ab835100b100c604f804d0abe00a4153812b03a2121c12881b100620ccc5d88c1902221a3c3308b5f16ba1254252836d0026008c01f80270b7e0a644438cd3133e02fc467403f854e027c01883330a1e0122018c031007e047c203855f00520a9c095802b03a2013424382df04a2034c0138b0f0b7e0a3414c812d0506153c5cb82c90aca1e943368675063e19043268d5d009e302c1d6873b081d013e3e38c270e9d00fe2af8029054e04ac0e8848704a22c3c024804f05ba042c704803f008a16fc5af8736809300a420382a703a204ac128805f03561a2a020c2a71a360b1436685950cda19045f980d300630a9c0e88029025601d2015c2a703a200a40958b6f090e28d4032808d168e303c044804d05261982014c031005200ac1768031009a058c014402b805200c4024810105c2165433685ff0056015c369815b0b2a19b42ff8b1f0cea19343208049078200a40738753044a01043c083ef01d9012602b86d302b600a4018804d005e012403e80a10b2a19b42ff8b1f012d0286018804d005200bc02480570da6056c04dce3f15ba1f142f2407d80620134014802f0092015c369815b1cee16543368c8d0ef1015e014848700620744626800b05ba056c26c8057005e05c43a9807d0b2a19b42ff8b1f0f02026c089877880fb00a40e88031001600bc16e8171090e015c62684d902b608cc0df85951c6e19b428085ff163e0ab4112819d07ae029c3554031806205ac03e80a102ba06c42af80b1196608b449d40a183e601f603e803181420574018802f0016040417080e70d76094a018c04d015200c40518e3e815302840ae85950d521dbc33680a30bfe002c11280a70e99028e0268e870d521d047718c2e814301340e887190d36056c56d866d0bfe028c112409d8e3208043c7406b8dc60804399404d809a0a9a02cc90d03122442026c8cb02b612346bf8e0309ca07b464f802f1c2a01341f9806b0592056c6f680f916ba026402c869f059901367018a9909ca123402689051afe038470186c9005e232c70a8c9f058a056c2b2866d0bfe18e458f8a170ef1013670186c9119635fc026409b8d6223743bd409791f236a43c040418d5e0104362408981be01d2020cb1f02b6010203fcb41022a30a203ac2510a06) (ReplayFast.packedGroup 6 0x3c0c58a66801f0024003830b0c7d003602285350012015404f8a3b1c9600c4279400980020132003c05500020134003808900b605ac3b1816113ee013c10086e2800f001c0068001009a002402d80b9001e0ccc3474009801a0024000816b009a027c3b18161140e27dc57f80bb013a05fc642400d80020134222800d05fa2c3c73783110aa100361c7838d013e029c7258001001a016c347400d8002010c0b58e6700790026000816b006a115c74c83df1401000600880550036027c00080a70042000c3d2801705fa00fc0c48bca8003004402a809f0002002405581dc8013000404f80550146004400d80890142016c0f486630aa1000600880550002004c01582fd001a002405981e8802f18fc2a8805b084d004e000801100c2004c02b81dc80270e341c0805e800326f40004011813e0044056808500422dd400f80130002304c29c82190066011405a805b176d004e00f8011010a02b402a8b9d06220c2c03e80390169000602180010059004600d809f0046009c191831d002e01d401985390a6a01040498099012e01441b58b5106ca070458d838902b2122401280130021010600b807508aa009c191831d0622008c04f801f00da072423e84750106350c023802d000e006c0018043033e098c5448887072a01043174047814e313a020ce5b04be019200bc02700b6136402180530d92005c7728046802f009c191831d0622008c68f8007013e010434a80168083027c01a804108ae0252029c027063a008c00d83d307b614dc29d853f076e2cac02940278046006c737402380462ea402a802700fa00e41828089006a011429c809f1c2e1bbc04d8db30a520fc40334039808a14d402a83271cae392c0a484f8804f008c02d816f0292009c2c48eec804f008c0138038805b294c52783e31339009e18e80330a6e0f4c1918311013e018403d808300e611f4228802c8037009c729805900ba01ac05480330036145a02ec17d19fe2e4202cc0ad16e5009e729830100d602a40198589023a009a023c5790bee1d8a021c09f0edd003e04f8043001e2f641438a6d0bf6021c0458076801f027c02a800f0086011c02c805d017637c4537405d94fe29b427684ef00e1016604f803515fe0f8c4d24047813e003c021804700aa1d9c003805900ba12ec0018055016e05fa02ec09f13be37c44ec40598a02015404f803508ba1fc401487ed0aa60f7413b8353097212ec5c884290006085410b817b17f21e02023ca3d1be2290a021c00f07be00d2007c035001e001c143804714c217ec043808b00862342023c05506660a1c04f8495008e25b40224047864623440588046801f00d404f800f08ba115c02c89d6801f28ec03c809f0fe200a40ff800f13ae01741b98441156d017604f805994ca0234228400f947600a40ff8079013e047c0378059001e299202cc373011e19a201ac03500ab0154040403b8f4a34c45024035813e00d453b8db315fe016405d803b183213dc0c087a5159e008c6a6403b813e37c201ac09f006a01743fe4035807629e401a809f0bb61bbc05187a5172e2b3a01ac43500c6344401a845f0f2d00d601d8a7900b6027c0c08035006614d427a40358b12060401a83ed18ea009a031c435007629e404f844500c6029c3cb876e80c70bf402d8311084e1a4201dc03b00c629ec25984b514c638e40014063813e33fc0188e2e8077018c056817f00762902033c25b0b12019c3ac82450302083205dcaff186102965348591149d017e03a84748083017c052852880570bf45ce802a80030004020402f800200ba04ec001013900161ae80048173032c00240b7800232e2033c067000902d600085f4816300046ff40ad80021452055c0010b0102a62848004814f000476840a580021c82051c0011569028672a8004813f1a14002409b8002384204cc7c10009025e5e98004812723b4002408d80023342044c57700090206560800480ff100c002407d9576001203ac5b9000901ae2ac800480d31004002406580021caa02fc00104dd0166000821080af000409e405589ce0012027c0010e650136000820a808b15d400240338ae60012014c0010f1500860008cee801f000409d4007800e00cc4694007809e276c0038a71018a2682003c005009a013c18d8401064a2b94014895b0042393c6c780b10072024c03080451b66003c003404f800a00045a8895b1342030453884031c9900ce000803313b6013465c862b009e28fa019c0331c01013e0198dcf031e2c44501404d800a100c538804d12b6268406280c711a62d444ed404d81822682025c001044d00d6000816b03fa1e4c10589fa80330004152804c8003001400c80010066015c1f3804f009600d41528c3d0c7a178c02a80570d51012e027874c80030014000805703ca012a01ac00503ca1d6a000c057009e0a94032800500ae013c058805f12b200640f2803507ca257c6d986091262035c192831b172e000402c84671275019602b804f0162249202fc0050032017c02b804f01620c3c186889512c206540c6894f1a6a000a02fc775000900d60028035009e2b9402b80190eea0d7419280b1054a13540b588950006061449d405d88761fb202dc4e9000901660028a8d0ae1015e645800480ab0494068400f9506003a025c005003215b40028055009618b46c88c870522))) (q (ReplayFast.packedGroup 3 0x2400286c90f8e10d421f80af190205740b087810dbe002c3ab4005800201a405781610ebe00143ab4009809e000c00080690d920004034874d07ce04a466d858f009218f40c7801c800f00040348019000701fc000c0010006022402d816b000e0c8c184800900aa399c01d8a0107c62612001c09f000e000401a800300b60c240b58e6714020f7c5ec8a06800700d4003809f001a0bc41ef800f00062f6400480550002024404e8a42801f00d400683df07c6015404f817f15fe2692006c0450a7201f42c480550002010c04f800d013a003c0bf817d08be111467f862315fe243c0528a85005e299a007c00d0006) (q (ReplayFast.packedGroup 1 0xc0028007000201a436483e7006e0fda003c00100d21b241f387c7005202bc64080151b6a056c0ae87810c1a085413c86de800b000c0008069000e) (ReplayFast.packedGroup 0 0x25804f00060004034874c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20873 : (runProg 6 (evenMask 217) (s20873,get4 s20873 0) p20873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h26 h27 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h107 h110 h117 h118 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20873 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z5899,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z1193 20),(R Z7524 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u100 Z2282 100),Z3566⟩,⟨⟨(R u71 Z364 71),Z6710,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1635,(R Z7768 u28 28),Z1635,Z1635⟩,(R u57 Z2521 57),Z3875⟩,⟨⟨Z692,Z6898,Z692,Z692⟩,(R u100 Z1846 100),Z2825,Z5275⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7202 u75 75),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2010 71),(R u62 Z3182 62),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7590 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2351 62),Z3649⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z6753 u75 75),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,Z1655,(R Z2586 u58 58),(R (R Z4956 u27 27) u91 91)⟩,⟨⟨(R u12 Z765 12),(R Z7039 u75 75),(R u12 Z765 12),(R u12 Z765 12)⟩,(R u100 Z1862 100),(R u57 Z2941 57),(R (R Z5424 u27 27) u91 91)⟩,⟨⟨Z1054,(R (R Z7252 u28 28) u75 75),Z1054,Z1054⟩,(R u100 Z2061 100),Z3254,Z5726⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6358,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1487,(R Z7693 u28 28),Z1487,Z1487⟩,(R u43 Z2420 43),Z3735⟩,⟨⟨(R u12 Z550 12),Z6814,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u65 Z1704 65),Z2643,Z5014⟩,⟨⟨(R u1 Z823 1),Z7093,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1902,(R (R u121 Z2964 121) u125 125),(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z1110,Z7409,Z1110,Z1110⟩,Z2136,Z3317,Z5766⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6538 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1574 u27 27),(R Z7748 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2477 u64 64),Z3825⟩,⟨⟨Z644,Z6878,Z644,Z644⟩,(R u100 Z1752 100),(R u20 Z2681 20),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7135 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1954,(R (R Z3092 u58 58) u64 64),(R (R Z5494 u27 27) u91 91)⟩,⟨⟨(R u7 Z1146 7),(R Z7451 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2196 43),Z3433,(R (R Z5836 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5974,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1229 u84 84),(R Z7529 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2310,Z3611⟩,⟨⟨(R u71 Z368 71),Z6726,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,Z7822,Z1640,Z1640⟩,(R u121 Z2541 121),Z3879⟩,⟨⟨(R Z703 u110 110),Z6935,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u100 Z1850 100),(R Z2851 u53 53),Z5291⟩,⟨⟨(R u20 Z976 20),(R Z7216 u75 75),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2018 71),(R u126 Z3203 126),(R (R Z5585 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6110,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7594 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u62 Z2360 62),Z3665⟩,⟨⟨Z473,Z6779,Z473,Z473⟩,Z1659,(R Z2608 u118 118),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u12 Z777 12),(R Z7051 u75 75),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u100 Z1866 100),(R u57 Z2947 57),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u117 Z1064 117),(R Z7258 u75 75),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u100 Z2074 100),(R Z3258 u125 125),Z5733⟩⟩,⟨⟨⟨Z288,Z6386,Z288,Z288⟩,⟨(R Z1497 u125 125),Z7715,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2441,Z3759⟩,⟨⟨(R u12 Z557 12),Z6835,(R u12 Z557 12),(R u12 Z557 12)⟩,(R Z1734 u36 36),Z2649,Z5030⟩,⟨⟨(R u65 Z843 65),Z7105,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1911 117),Z3018,(R (R Z5467 u27 27) u91 91)⟩,⟨⟨(R Z1125 u118 118),Z7421,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2161 u58 58),Z3328,Z5772⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6555 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1588,(R Z7753 u28 28),Z1588,Z1588⟩,Z2487,Z3854⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6886,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z1756,(R u100 Z2706 100),Z5228⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7154,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z1975 u110 110) u118 118),Z3102,(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u71 Z1161 71),Z7484,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2243 43),Z3449,Z5841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5994,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7561,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2321,Z3620⟩,⟨⟨Z387,Z6735,Z387,Z387⟩,Z1644,(R u121 (R u117 Z2550 117) 121),Z3883⟩,⟨⟨(R u7 Z714 7),Z6987,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1854 100),(R u117 Z2865 117),Z5297⟩,⟨⟨(R u20 Z983 20),(R (R Z7238 u28 28) u75 75),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2023 71),Z3231,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6182 u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7623,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u62 Z2367 62),Z3690⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6795,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u65 Z1689 65),Z2613,Z4978⟩,⟨⟨Z800,(R Z7072 u28 28),Z800,Z800⟩,(R u100 Z1870 100),(R u121 Z2952 121),(R (R Z5438 u27 27) u91 91)⟩,⟨⟨Z1077,(R Z7287 u75 75),Z1077,Z1077⟩,(R u57 Z2089 57),(R Z3263 u125 125),Z5741⟩⟩,⟨⟨⟨Z292,(R Z6410 u28 28),Z292,Z292⟩,⟨(R u126 Z1536 126),(R Z7736 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2452 u79 79) u107 107),Z3776⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6841 u28 28),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u100 Z1740 100),Z2662,Z5040⟩,⟨⟨(R u65 Z851 65),Z7119,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1925,(R u57 Z3029 57),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨Z1129,Z7440,Z1129,Z1129⟩,Z2177,Z3375,Z5782⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6566 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z7759 u28 28),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,Z2499,Z3861⟩,⟨⟨Z663,Z6890,Z663,Z663⟩,Z1765,(R u117 Z2764 117),Z5260⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7163,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1984 7),Z3119,(R (R Z5508 u27 27) u91 91)⟩,⟨⟨(R u71 Z1169 71),Z7494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 (R u12 Z2249 12) 43),Z3505,(R (R Z5851 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1279 121),Z7584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2342 u110 110) u125 125),Z3641⟩,⟨⟨(R u65 Z430 65),Z6746,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1651,Z2579,Z4931⟩,⟨⟨(R u7 Z722 7),(R Z6996 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1858 100),(R Z2876 u120 120),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R Z7244 u75 75),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2055 u36 36) u56 56),Z3242,Z5711⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6306,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1470 u30 30),(R Z7688 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2404,Z3708⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z6804,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,(R u65 Z1698 65),Z2625,Z5006⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z7084,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R (R Z1895 u5 5) u53 53),(R u121 Z2957 121),(R (R Z5456 u27 27) u91 91)⟩,⟨⟨(R Z1101 u30 30),Z7398,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2119 121),(R u126 Z3302 126),(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6514,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1547 u90 90),(R Z7742 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2461,Z3789⟩,⟨⟨(R Z625 u5 5),(R Z6846 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1746,Z2666,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z859,(R Z7130 u28 28),Z859,Z859⟩,Z1935,(R u121 Z3046 121),(R (R Z5489 u27 27) u91 91)⟩,⟨⟨(R u7 Z1139 7),(R Z7447 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2187 u110 110),Z3384,(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6682,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7764 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2503 u110 110),Z3866⟩,⟨⟨Z684,Z6894,Z684,Z684⟩,(R u100 Z1794 100),(R (R (R u117 Z2770 117) u118 118) u125 125),Z5269⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7170,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u7 Z1995 7),(R u62 (R u57 Z3125 57) 62),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u71 Z1175 71),Z7515,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2258 12),Z3531,(R (R Z5861 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5958,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1206 u56 56),(R Z7526 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u100 Z2285 100),Z3568⟩,⟨⟨(R u71 Z365 71),Z6713,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1637,Z7778,Z1637,Z1637⟩,(R u57 Z2522 57),Z3876⟩,⟨⟨Z695,Z6899,Z695,Z695⟩,(R u100 Z1847 100),(R (R Z2848 u53 53) u56 56),Z5276⟩,⟨⟨(R u20 Z971 20),(R Z7204 u75 75),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2012 71),(R u62 Z3191 62),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6058,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7591 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u62 Z2354 62),Z3651⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z6754 u28 28) u75 75),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1656,Z2589,(R (R Z4958 u27 27) u91 91)⟩,⟨⟨(R u12 Z770 12),(R Z7040 u75 75),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u100 Z1863 100),(R u57 Z2942 57),(R (R Z5425 u27 27) u91 91)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7253 u28 28) u75 75),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u100 Z2067 100),Z3255,(R (R Z5729 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6362 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1490,(R Z7694 u28 28),Z1490,Z1490⟩,Z2429,Z3739⟩,⟨⟨(R u12 Z551 12),Z6816,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1706,Z2644,Z5015⟩,⟨⟨(R u1 Z825 1),Z7096,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u117 Z1903 117),(R u126 (R u121 Z2992 121) 126),(R (R Z5463 u27 27) u91 91)⟩,⟨⟨Z1114,Z7412,Z1114,Z1114⟩,Z2151,Z3318,Z5768⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6542 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1578 u27 27),(R Z7750 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R Z2480 u64 64),Z3830⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6879,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u100 Z1753 100),Z2694,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z7136 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,Z1957,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z1148 7),Z7475,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2198 43),Z3439,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5978,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7530 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2316,Z3613⟩,⟨⟨(R u71 Z369 71),(R Z6731 u75 75),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1641,Z7844,Z1641,Z1641⟩,(R u121 Z2542 121),Z3880⟩,⟨⟨(R Z704 u110 110),(R Z6961 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u100 Z1851 100),(R u117 Z2862 117),Z5292⟩,⟨⟨(R u20 Z977 20),(R (R Z7217 u28 28) u75 75),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2019 71),(R u126 Z3206 126),(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z7595 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,(R u62 Z2362 62),Z3670⟩,⟨⟨Z484,(R Z6783 u28 28),Z484,Z484⟩,(R u1 Z1663 1),Z2610,Z4971⟩,⟨⟨Z782,Z7057,Z782,Z782⟩,(R u100 Z1867 100),(R (R u57 Z2948 57) u58 58),(R (R Z5432 u27 27) u91 91)⟩,⟨⟨(R u117 Z1067 117),(R Z7261 u75 75),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2080 u120 120),(R Z3259 u125 125),(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨Z289,Z6394,Z289,Z289⟩,⟨(R Z1498 u125 125),Z7727,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2449 u79 79) u107 107),Z3760⟩,⟨⟨(R u12 Z559 12),Z6837,(R u12 Z559 12),(R u12 Z559 12)⟩,(R Z1735 u36 36),Z2658,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),Z7107,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1914 117),(R u57 Z3019 57),(R (R Z5468 u27 27) u91 91)⟩,⟨⟨(R Z1126 u118 118),Z7436,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2164,Z3337,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6558 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1594,(R Z7754 u28 28),Z1594,Z1594⟩,Z2489,Z3858⟩,⟨⟨Z652,Z6887,Z652,Z652⟩,Z1757,(R (R Z2714 u84 84) u120 120),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7156,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z1976 u110 110) u118 118),Z3106,(R (R Z5502 u27 27) u91 91)⟩,⟨⟨(R u71 Z1163 71),Z7486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2245 43),Z3472,Z5842⟩⟩⟩,⟨⟨⟨⟨Z35,Z5998,Z35,Z35⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7568 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2332,Z3632⟩,⟨⟨(R u65 Z418 65),Z6737,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1646,(R u121 (R u117 Z2551 117) 121),Z3885⟩,⟨⟨(R u7 Z716 7),(R Z6992 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1855 100),(R u117 Z2866 117),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R Z7240 u75 75),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2030,(R Z3232 u64 64),(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z6194 u28 28) u75 75),Z141,Z141⟩,⟨Z1447,Z7627,Z1447,Z1447⟩,(R u62 Z2368 62),Z3691⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6796 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1692 65),Z2619,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z804,Z7078,Z804,Z804⟩,Z1871,(R u121 Z2953 121),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z1079,(R Z7288 u75 75),Z1079,Z1079⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3291 126),Z5742⟩⟩,⟨⟨⟨Z293,(R Z6494 u28 28),Z293,Z293⟩,⟨(R u126 Z1541 126),(R Z7737 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2453 u79 79) u107 107),Z3780⟩,⟨⟨Z599,(R Z6843 u28 28),Z599,Z599⟩,(R u100 Z1741 100),Z2663,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z7124,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1928,(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z1132 7),Z7442,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u110 110),Z3378,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6638,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z7760 u28 28),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2500,Z3862⟩,⟨⟨Z679,(R Z6891 u28 28),Z679,Z679⟩,(R u43 Z1779 43),(R (R (R u117 Z2766 117) u118 118) u125 125),Z5262⟩,⟨⟨(R u20 Z921 20),Z7167,(R u20 Z921 20),(R u20 Z921 20)⟩,(R u7 Z1986 7),Z3120,(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),Z7497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 (R u12 Z2252 12) 43),Z3519,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1280 121),Z7586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2344 u110 110) u125 125),Z3642⟩,⟨⟨(R u65 Z431 65),(R Z6749 u75 75),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1652,(R Z2581 u58 58),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z6998 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1859 100),(R u57 Z2938 57),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7245 u75 75),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R (R Z2056 u36 36) u56 56),Z3244,(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6310 u28 28),Z247,Z247⟩,⟨(R Z1472 u30 30),(R Z7690 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u43 Z2407 43),Z3713⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z6807,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,(R u65 Z1700 65),Z2632,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z808 u79 79),(R Z7085 u28 28),(R Z808 u79 79),(R Z808 u79 79)⟩,(R (R Z1897 u5 5) u53 53),(R u121 Z2961 121),(R (R Z5457 u27 27) u91 91)⟩,⟨⟨Z1103,Z7400,Z1103,Z1103⟩,(R u121 Z2126 121),(R u126 Z3303 126),Z5761⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6518,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,(R Z7743 u28 28),Z1553,Z1553⟩,Z2463,Z3820⟩,⟨⟨Z631,Z6857,Z631,Z631⟩,(R u100 Z1749 100),Z2668,(R (R Z5212 u27 27) u91 91)⟩,⟨⟨Z864,(R Z7132 u28 28),Z864,Z864⟩,Z1937,(R u121 Z3055 121),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z1141 7),(R Z7448 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2188 u110 110),Z3385,Z5821⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6690,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7765 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2504 u110 110),Z3868⟩,⟨⟨Z686,Z6895,Z686,Z686⟩,(R u100 Z1797 100),(R u62 Z2789 62),Z5270⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7188 u75 75),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1996 7),(R u62 (R u57 Z3130 57) 62),Z5550⟩,⟨⟨Z1177,Z7518,Z1177,Z1177⟩,(R u12 Z2261 12),Z3550,(R (R Z5866 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5962 u75 75),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R Z7527 u28 28),Z1210,Z1210⟩,(R (R Z2291 u76 76) u107 107),Z3570⟩,⟨⟨(R u71 Z366 71),Z6723,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1638,Z7779,Z1638,Z1638⟩,(R u121 Z2535 121),Z3877⟩,⟨⟨(R Z701 u110 110),Z6900,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u100 Z1848 100),(R (R Z2849 u53 53) u56 56),Z5285⟩,⟨⟨(R u20 Z973 20),(R (R Z7205 u28 28) u75 75),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2013 71),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6062 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7592 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2356 62),Z3661⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z6760 u75 75),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1657,Z2602,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R u12 Z771 12),(R (R Z7043 u28 28) u75 75),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u100 Z1864 100),(R u57 Z2944 57),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7254 u28 28) u75 75),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u100 Z2069 100),Z3256,Z5730⟩⟩,⟨⟨⟨Z286,Z6370,Z286,Z286⟩,⟨(R Z1495 u125 125),(R Z7695 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2430,Z3756⟩,⟨⟨(R u12 Z553 12),(R Z6829 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1712,Z2645,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z7097 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u117 Z1905 117),(R u126 (R u121 Z2996 121) 126),(R (R Z5465 u27 27) u91 91)⟩,⟨⟨Z1119,(R Z7413 u28 28),Z1119,Z1119⟩,(R Z2157 u58 58),Z3319,Z5769⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z6550 u28 28),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1581,(R Z7751 u28 28),Z1581,Z1581⟩,Z2485,Z3833⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6884 u75 75),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u100 Z1754 100),(R u100 Z2695 100),Z5225⟩,⟨⟨Z897,Z7141,Z897,Z897⟩,(R (R Z1971 u110 110) u118 118),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5498 u27 27) u91 91)⟩,⟨⟨(R u7 Z1149 7),Z7481,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2207 43),Z3443,Z5838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7548,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2318,Z3615⟩,⟨⟨(R u71 Z370 71),Z6733,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1642,Z7846,Z1642,Z1642⟩,(R u121 (R u117 Z2544 117) 121),Z3881⟩,⟨⟨(R u7 Z710 7),Z6966,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1852 100),(R u117 Z2863 117),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R Z7220 u75 75),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u71 Z2021 71),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6130 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z7596 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R u62 Z2364 62),Z3677⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6789,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u1 Z1666 1),(R Z2611 u118 118),Z4973⟩,⟨⟨Z798,Z7068,Z798,Z798⟩,(R u100 Z1868 100),(R u121 Z2949 121),(R (R Z5436 u27 27) u91 91)⟩,⟨⟨(R Z1070 u69 69),(R Z7262 u75 75),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2083,(R Z3260 u125 125),Z5736⟩⟩,⟨⟨⟨Z290,Z6398,Z290,Z290⟩,⟨(R u126 Z1530 126),(R Z7733 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2450 u79 79) u107 107),Z3762⟩,⟨⟨(R u12 Z561 12),(R Z6839 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,(R Z1738 u36 36),Z2660,Z5036⟩,⟨⟨(R u65 Z847 65),(R Z7108 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1919 u69 69),(R u57 Z3020 57),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z1127 u118 118),Z7437,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2166,Z3372,Z5777⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6562 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z7756 u28 28),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,Z2490,Z3859⟩,⟨⟨Z653,Z6888,Z653,Z653⟩,Z1758,(R u117 Z2757 117),Z5234⟩,⟨⟨(R Z913 u84 84),Z7158,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1977,Z3117,(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z1165 71),Z7490,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 (R u12 Z2246 12) 43),Z3500,(R (R Z5844 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R Z7578 u28 28),Z1235,Z1235⟩,Z2336,Z3633⟩,⟨⟨(R u65 Z421 65),(R Z6738 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1649,Z2560,(R (R Z4922 u27 27) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z6993 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1856 100),Z2868,Z5301⟩,⟨⟨(R u20 Z989 20),(R Z7241 u75 75),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2052 u36 36),(R Z3233 u64 64),Z5709⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z6218 u75 75),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1461,(R Z7648 u28 28),Z1461,Z1461⟩,Z2401,Z3694⟩,⟨⟨(R Z491 u90 90),Z6799,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1694 65),Z2620,Z5002⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z7080,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,(R Z1893 u5 5),(R u121 Z2955 121),(R (R Z5441 u27 27) u91 91)⟩,⟨⟨Z1083,(R Z7322 u28 28),Z1083,Z1083⟩,(R u121 Z2115 121),(R u126 Z3293 126),(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6502,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1542 126),(R Z7738 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2454,Z3782⟩,⟨⟨Z609,(R Z6844 u28 28),Z609,Z609⟩,Z1743,Z2664,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),Z7126,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1930,(R u57 (R u43 Z3032 43) 57),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u7 Z1135 7),(R Z7444 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2185 u110 110),Z3380,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6646,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,(R Z7761 u28 28),Z1606,Z1606⟩,(R Z2501 u110 110),Z3863⟩,⟨⟨Z680,Z6892,Z680,Z680⟩,(R (R Z1788 u3 3) u36 36),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u20 Z924 20),Z7168,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u7 Z1987 7),Z3121,Z5543⟩,⟨⟨(R u71 Z1172 71),Z7499,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2254,Z3522,(R (R Z5854 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6022,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z7588 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2345 u110 110) u125 125),Z3644⟩,⟨⟨(R Z436 u75 75),(R Z6750 u75 75),(R Z436 u75 75),(R Z436 u75 75)⟩,Z1653,(R Z2582 u58 58),(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z6999 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1860 100),(R u57 Z2939 57),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R (R Z1047 u5 5) u53 53),(R (R Z7248 u28 28) u75 75),(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,(R u100 Z2057 100),Z3245,Z5715⟩⟩,⟨⟨⟨Z267,Z6342,Z267,Z267⟩,⟨Z1484,(R Z7691 u28 28),Z1484,Z1484⟩,Z2411,Z3715⟩,⟨⟨(R u12 Z547 12),(R Z6808 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u65 Z1701 65),Z2634,Z5010⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z7088,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z1899,(R u121 Z2962 121),(R (R Z5458 u27 27) u91 91)⟩,⟨⟨Z1105,Z7407,Z1105,Z1105⟩,(R u121 Z2128 121),(R u126 Z3306 126),Z5762⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6522,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1557,(R Z7745 u28 28),Z1557,Z1557⟩,Z2472,Z3823⟩,⟨⟨Z632,Z6858,Z632,Z632⟩,(R u100 Z1750 100),(R u20 Z2670 20),(R (R Z5214 u27 27) u91 91)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7133 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1949,(R (R Z3069 u91 91) u107 107),(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u7 Z1143 7),(R Z7449 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2191 43),Z3388,Z5827⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6694,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7766 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2506 u110 110),Z3873⟩,⟨⟨Z689,Z6896,Z689,Z689⟩,(R (R Z1817 u67 67) u107 107),(R u62 Z2790 62),Z5271⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z7192 u28 28) u75 75),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u7 Z1997 7),(R u62 (R u57 Z3131 57) 62),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨Z1182,Z7520,Z1182,Z1182⟩,(R u100 Z2279 100),Z3563,(R (R Z5867 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5970,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1222,(R Z7528 u28 28),Z1222,Z1222⟩,Z2295,Z3591⟩,⟨⟨(R u71 Z367 71),Z6725,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1639,Z7791,Z1639,Z1639⟩,(R u121 (R u117 Z2538 117) 121),Z3878⟩,⟨⟨(R Z702 u110 110),(R Z6906 u75 75),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u100 Z1849 100),(R Z2850 u56 56),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),(R Z7211 u75 75),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2016 71),(R u126 Z3200 126),(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6102 u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z7593 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u62 Z2358 62),Z3663⟩,⟨⟨(R u26 Z459 26),(R Z6762 u75 75),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1658,(R Z2607 u118 118),(R (R Z4960 u27 27) u91 91)⟩,⟨⟨Z774,(R Z7049 u75 75),Z774,Z774⟩,(R u100 Z1865 100),(R u57 Z2946 57),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7255 u28 28) u75 75),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2071,Z3257,Z5732⟩⟩,⟨⟨⟨Z287,Z6374,Z287,Z287⟩,⟨(R Z1496 u125 125),Z7701,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2435,Z3758⟩,⟨⟨(R u12 Z555 12),Z6832,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1729,Z2646,Z5019⟩,⟨⟨(R u65 Z840 65),Z7103,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1909 117),(R u126 (R u121 Z2997 121) 126),(R (R Z5466 u27 27) u91 91)⟩,⟨⟨(R Z1124 u118 118),Z7419,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2159 u58 58),Z3326,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R Z6554 u28 28),Z334,Z334⟩,⟨Z1583,(R Z7752 u28 28),Z1583,Z1583⟩,Z2486,Z3837⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6885,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1755,(R u100 Z2700 100),Z5227⟩,⟨⟨Z909,Z7148,Z909,Z909⟩,(R (R Z1974 u110 110) u118 118),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z1158 71),Z7483,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3447,(R (R Z5840 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5990 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1232 u120 120),Z7558,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2320,Z3619⟩,⟨⟨Z386,Z6734,Z386,Z386⟩,⟨Z1643,Z7849,Z1643,Z1643⟩,(R u121 Z2548 121),Z3882⟩,⟨⟨(R u7 Z713 7),(R Z6982 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1853 100),(R u117 Z2864 117),Z5296⟩,⟨⟨(R u20 Z982 20),(R Z7223 u75 75),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u71 Z2022 71),Z3211,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6162,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7614,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u62 Z2365 62),Z3689⟩,⟨⟨(R Z488 u76 76),Z6793,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u1 Z1672 1),(R Z2612 u118 118),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z799,Z7071,Z799,Z799⟩,(R u100 Z1869 100),(R u121 Z2951 121),(R (R Z5437 u27 27) u91 91)⟩,⟨⟨Z1076,(R Z7279 u75 75),Z1076,Z1076⟩,(R u57 (R u43 Z2086 43) 57),(R Z3261 u125 125),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨Z291,Z6406,Z291,Z291⟩,⟨(R u126 Z1535 126),(R Z7734 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2451 u79 79),Z3763⟩,⟨⟨(R u12 Z564 12),(R Z6840 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u100 Z1739 100),Z2661,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7118 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1924,(R u57 (R u43 Z3021 43) 57),(R (R Z5472 u27 27) u91 91)⟩,⟨⟨(R Z1128 u118 118),Z7439,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2171,Z3373,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6563 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z7758 u28 28),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,Z2498,Z3860⟩,⟨⟨Z654,Z6889,Z654,Z654⟩,Z1763,(R u117 Z2761 117),Z5258⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7159,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1981 7),Z3118,(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z1167 71),(R Z7491 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2248 43),Z3501,(R (R Z5850 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7581,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2339,Z3635⟩,⟨⟨(R u65 Z422 65),Z6744,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1650,Z2576,Z4927⟩,⟨⟨(R u7 Z720 7),(R Z6995 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1857 100),Z2869,Z5302⟩,⟨⟨Z1023,(R Z7243 u75 75),Z1023,Z1023⟩,(R (R Z2053 u36 36) u56 56),(R Z3234 u64 64),Z5710⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z6226 u75 75),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1469 u30 30),(R Z7650 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u43 Z2402 43),Z3696⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6802,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u65 Z1695 65),Z2623,Z5004⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z7082,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R (R Z1894 u5 5) u53 53),(R u121 Z2956 121),(R (R Z5454 u27 27) u91 91)⟩,⟨⟨Z1088,(R Z7357 u28 28),Z1088,Z1088⟩,(R u121 Z2117 121),(R u126 Z3294 126),(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6506,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1546 126),(R Z7739 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2459,Z3786⟩,⟨⟨(R Z620 u5 5),(R Z6845 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1744,Z2665,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7129 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1931,(R u121 Z3045 121),(R (R Z5488 u27 27) u91 91)⟩,⟨⟨(R u7 Z1137 7),(R Z7446 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2186,Z3382,Z5817⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6674,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,(R Z7763 u28 28),Z1614,Z1614⟩,(R Z2502 u110 110),Z3864⟩,⟨⟨Z683,Z6893,Z683,Z683⟩,(R u100 Z1792 100),(R (R (R u117 Z2769 117) u118 118) u125 125),Z5267⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7169,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u7 Z1990 7),Z3123,Z5545⟩,⟨⟨(R u71 Z1174 71),(R Z7512 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u12 Z2255 12),Z3524,(R (R Z5860 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6026,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7589 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2346 u110 110) u125 125),Z3645⟩,⟨⟨Z440,(R Z6751 u75 75),Z440,Z440⟩,Z1654,(R Z2584 u58 58),(R (R Z4955 u27 27) u91 91)⟩,⟨⟨Z758,(R Z7038 u75 75),Z758,Z758⟩,(R u100 Z1861 100),(R u57 Z2940 57),(R (R Z5421 u27 27) u91 91)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7249 u28 28) u75 75),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2058,Z3246,Z5725⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6350,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1485,(R Z7692 u28 28),Z1485,Z1485⟩,(R u43 Z2413 43),Z3733⟩,⟨⟨(R u12 Z548 12),Z6811,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u65 Z1703 65),Z2635,Z5013⟩,⟨⟨(R u1 Z817 1),Z7091,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u117 Z1900 117),(R u121 Z2963 121),(R (R Z5459 u27 27) u91 91)⟩,⟨⟨Z1108,Z7408,Z1108,Z1108⟩,(R Z2131 u107 107),(R Z3315 u120 120),(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6526,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1563,(R Z7746 u28 28),Z1563,Z1563⟩,(R Z2475 u64 64),Z3824⟩,⟨⟨Z635,Z6869,Z635,Z635⟩,(R u100 Z1751 100),(R u20 Z2675 20),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨(R u20 Z877 20),(R Z7134 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1951,Z3071,(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R u7 Z1145 7),(R Z7450 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2194 43),Z3390,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6698,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1633,(R Z7767 u28 28),Z1633,Z1633⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨Z690,Z6897,Z690,Z690⟩,(R u100 Z1845 100),(R u62 Z2792 62),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7198 u75 75),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u71 Z2007 71),(R u62 Z3181 62),Z5565⟩,⟨⟨(R u20 Z1187 20),(R Z7522 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2280,Z3564,(R (R Z5872 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20873 ok20873)
