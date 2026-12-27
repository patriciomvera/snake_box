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
private def s32367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981896874993221643) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 918839882200645686) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1103475376589717516) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 6051252714582900473878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9961593105863934033926) (lf 7822284264148849655836) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1573049) (lf 112162668904506) (lf 1573049) (lf 1573049)) (node (lf 6510321741) (lf 1103500667773452336) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 7674638256163890004000) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 918836583665713192) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 139650862661696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134568226422339960868) (lf 7969714090555602108424) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391821) (lf 1071961177267748926) (lf 3391821) (lf 3391821))) (node (node (lf 11476967587) (lf 7822257251347178405932) (lf 11476967587) (lf 11476967587)) (node (lf 15638077637) (lf 15033172054) (lf 15638077637) (lf 15638077637)) (node (lf 1007715) (lf 8560027917512914272268) (lf 1007715) (lf 1007715)) (lf 3441021))) (node (node (node (lf 1089541) (lf 1144034160575987723) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 1144026463994478646) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098997070630109380) (lf 101165137092630) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1148553160883421374) (lf 828759098526138390) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013707411) (lf 8486457122796149047324) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 8486484160886587736122) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114603743) (lf 1103503967650562116) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 7969741127546529169444) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 954875276826345512) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 8560081958509419560968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424599) (lf 1044953873154637912) (lf 3424599) (lf 3424599))) (node (node (lf 6778298373) (lf 918828887755554860) (lf 6778298373) (lf 6778298373)) (node (lf 99739700883462732043010058) (lf 125358956118106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 6124994653782087483412) (lf 1728691) (lf 1728691)) (lf 85767678558219))) (node (node (node (lf 13221601413) (lf 85767678656540) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 1008926169741606966) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 101166076616740) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 8191327228716233981974) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 7822338327135587500096) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 5903588682303826657288) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 704552) (lf 1319067) (lf 1319067)) (node (lf 14295867589) (lf 1008922871206690900) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 88858040197222780681601030) (lf 1026915279752052780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114800375) (lf 828752501322055700) (lf 17114800375) (lf 17114800375)) (lf 837764092583575563))) (node (node (node (lf 42334217805837) (lf 864776894657511452) (lf 42334217805837) (lf 42334217805837)) (node (lf 417811) (lf 16643981366) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961290) (lf 1103500667102363686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 8191120065332397817882) (lf 3211535) (lf 3211535))) (node (node (lf 2214780937) (lf 1008900880973791272) (lf 2214780937) (lf 2214780937)) (node (lf 106115691421873) (lf 12885606464) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 8559955857719852957704) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 1044936280029069354) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 16643981352) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504384708614) (lf 125358553464916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15973564586) (lf 6124994649384040972300) (lf 15973564586) (lf 15973564586)) (lf 3391859)) (node (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 9187586568371679461560) (lf 972878684514615316) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 442379)))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 286731) (lf 286731)) (node (lf 59926672416781) (lf 1008911876090232886) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 1103490769752735756) (lf 14698569923) (lf 14698569923)) (node (lf 141304358953151) (lf 8560009908611962896406) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5435957261) (lf 9371810766343270563868) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 8043735281518988918842) (lf 16644571321) (lf 16644571321)) (node (lf 6241755165) (lf 134703329247300) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 891813892027105312) (lf 3309861) (lf 3309861))) (node (node (lf 120407060603027) (lf 1008908577555300392) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 828752500516749320) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178833) (lf 1044942878038360132) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 15637979273) (lf 15301640278) (lf 15637979273) (lf 15637979273)) (node (lf 811059) (lf 7453250294686092181516) (lf 811059) (lf 811059)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 1144037459110920203) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123788) (lf 1026937269984591926) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775721031) (lf 1103473178908606496) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 7969786155846221561878) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1008892084881113116) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 8412724206189379584058) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 1103503967784779846) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 7969786163542802956324) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 13690830888) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 123158993305676) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 936849886690279432) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 1071984267011932264) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698520779) (lf 9150621008329054142554) (lf 14698520779) (lf 14698520779)) (node (lf 2007253) (lf 7674521155976508391444) (lf 2007253) (lf 2007253)) (lf 10469212171))) (node (node (node (lf 73735) (lf 1035913683047612444) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 1026943867054456886) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288981) (lf 1103496268921569316) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 9371972895929856196636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719070832541742) (lf 8486421113790339317824) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1013431976446263456) (lf 7231754255613330292744) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035))) (node (node (lf 1269911) (lf 14630469672) (lf 1269911) (lf 1269911)) (node (lf 14295801989) (lf 1117009263874195540) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 6272559594774731063308) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506533)) (node (node (lf 88859811120685952352403462) (lf 8265123224305089069100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 136354743648356) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 8560027921910960783380) (lf 2039929) (lf 2039929)) (lf 981879282806915083))) (node (node (node (lf 95118293049477) (lf 981870486713974812) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266595197074) (lf 7822284280641524072506) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825607806998102042) (lf 1103478677137915946) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7453340374375221149722) (lf 3326223) (lf 3326223))) (node (node (lf 5972959253) (lf 1116987273641295912) (lf 5972959253) (lf 5972959253)) (node (lf 141300197744825) (lf 119859653066816) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264549) (lf 6124994647185017716744) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205))) (node (node (lf 12953329821) (lf 864785690750533676) (lf 12953329821) (lf 12953329821)) (node (lf 15436669122) (lf 9371981933915436531796) (lf 15436669122) (lf 15436669122)) (node (lf 7315497005) (lf 7969669056758351577100) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 10920940892388331929636) (lf 139649520484396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 7969849205141493235732) (lf 1007675) (lf 1007675)) (lf 102260353220619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1116998268757737526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1103472078591655956) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310388959) (lf 7969732112650693017622) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288604689) (lf 8265060165114212745244) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 9150539925943575281722) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001999) (lf 134704671424600) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 1044936279357980704) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 1144016568389681192) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644392003) (lf 1008918473160179788) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143113) (lf 1117019159478976598) (lf 15638143113) (lf 15638143113)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267)) (lf 3506559))) (node (node (node (lf 4630683653) (lf 16643981323) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 1144030862041055286) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1103490771094913056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371))) (node (node (lf 1946329107) (lf 1116978477548617756) (lf 1946329107) (lf 1946329107)) (node (lf 12953559213) (lf 125356808634426) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1103509465611436106) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 936849888569327652) (lf 3260721) (lf 3260721))) (node (node (lf 103914654638229) (lf 981901273039798312) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 125358016593996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 8560262132181328658494) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 8043735273822407524396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 8486529217773582450784) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479)) (lf 116553870016523))) (node (node (node (lf 1122313) (lf 774704901438930972) (lf 1122313) (lf 1122313)) (node (lf 12886352044) (lf 1144037459110920246) (lf 12886352044) (lf 12886352044)) (node (lf 136904298930389) (lf 1103512761596231716) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 6272640667264605274138) (lf 3326217) (lf 3326217))) (node (node (lf 5838659603) (lf 9372062967922403770396) (lf 5838659603) (lf 5838659603)) (node (lf 17114325179) (lf 8043735284817523802176) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 5534689829625983565832) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875))) (node (node (lf 1826967) (lf 15033172008) (lf 1826967) (lf 1826967)) (node (lf 125907840311429) (lf 119860995244116) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016101) (lf 7231790286609372577804) (lf 16712016101) (lf 16712016101)) (lf 3457383)) (node (node (lf 1884327) (lf 9371927868729675431980) (lf 1884327) (lf 1884327)) (node (lf 114362968260804) (lf 139653412798566) (lf 114362968260804) (lf 114362968260804)) (node (lf 206716307161176) (lf 8560036929110215540756) (lf 206716307161176) (lf 206716307161176)) (lf 102258474139655))) (node (node (node (lf 94568470126724) (lf 1116978477548355612) (lf 94568470126724) (lf 94568470126724)) (node (lf 169328146415636) (lf 8486367067296275890234) (lf 169328146415636) (lf 169328146415636)) (node (lf 122060489244826) (lf 1103503965905731626) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408153) (lf 8560199061995336056858) (lf 3408153) (lf 3408153))) (node (node (lf 1261056276323024916) (lf 116553870131240) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115557171361) (lf 9150593972437638709312) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971973) (lf 7969669054559328321544) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211591) (lf 1071957878195994672) (lf 3211591) (lf 3211591))) (node (node (lf 123158188531868) (lf 981879282806997036) (lf 123158188531868) (lf 123158188531868)) (node (lf 13356277897) (lf 1008926169741606998) (lf 13356277897) (lf 13356277897)) (node (lf 1648378493358686254) (lf 828747003226963980) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3473785)) (node (node (lf 102815948431523) (lf 954865381221548086) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 1103492968507588616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 208915397443676) (lf 7674755343157132083220) (lf 208915397443676) (lf 208915397443676)) (lf 12482723851)))) (node (node (node (node (lf 1335443) (lf 1008926169741606919) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 1008918473160097846) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200349672429617172) (lf 1103490770289606676) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153061708850118878) (lf 7305658333195195957270) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1812111379) (lf 954848888681562140) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 12482953274) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913153249393756520526) (lf 1103489673596534846) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3457321) (lf 6494001601647080685604) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 1035933474257109032) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1144026463994560588) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8560036922513145774088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 972891881070067792) (lf 3490133) (lf 3490133))) (node (node (lf 3020234789) (lf 105564659515436) (lf 3020234789) (lf 3020234789)) (node (lf 1044953874094915720) (lf 1144050653250650198) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2023635) (lf 7453376395475658784780) (lf 2023635) (lf 2023635)) (lf 837755296490422283))) (node (node (node (lf 11074084997) (lf 837755296490520604) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 126450683002934) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1103475378200330276) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1071957876451164182) (lf 3293443) (lf 3293443))) (node (node (lf 696341) (lf 119857237147676) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 9371981919621785370682) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 1103509466953613406) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 1071957877390688292) (lf 3424565) (lf 3424565))) (node (node (lf 846764701413228692) (lf 1117009263874179112) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369543875) (lf 136353133035596) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 7674755336560062316552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 8781695132953935151192) (lf 3440993) (lf 3440993))) (node (node (lf 56627600613411) (lf 9150539918246993887276) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 126458870415456) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 828750302298767380) (lf 8523800631) (lf 8523800631)) (lf 125351036780555))) (node (node (node (lf 221195) (lf 8412490002516081475612) (lf 221195) (lf 221195)) (node (lf 12886352044) (lf 1144039658134208566) (lf 12886352044) (lf 12886352044)) (node (lf 1794139) (lf 1103486373450989606) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7010528444612839030810) (lf 3260685) (lf 3260685))) (node (node (lf 1237138) (lf 918828887084204072) (lf 1237138) (lf 1237138)) (node (lf 175926223028272) (lf 9371900858127027437632) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 6124985639985762959368) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 1044936279760633894) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 1117018059967332392) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883331) (lf 8486511196778003169364) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643)) (lf 3309935)) (node (node (lf 57727112241189) (lf 9150593961442522431532) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 1103458883646619656) (lf 5436465227) (lf 5436465227)) (node (lf 136904835801273) (lf 855785094202769428) (lf 136904835801273) (lf 136904835801273)) (lf 5771804683))) (node (node (node (lf 918828892453707908) (lf 8043618171436002656284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11437512784544503578662) (lf 918836584336949306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 1103489672657010736) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 7969741125347505913888) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 126450682740776) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 9371972915721065496640) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134568226422340206660) (lf 7969687068957837836296) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3342663) (lf 936853188446388286) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 1116987273641377836) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 1117012562409111638) (lf 15638143175) (lf 15638143175)) (node (lf 1007735) (lf 8781343810401557757964) (lf 1007735) (lf 1007735)) (lf 3219847)) (node (node (lf 102266125508770) (lf 1026922976333217846) (lf 102266125508770) (lf 102266125508770)) (node (lf 15034097868) (lf 1103509461182251016) (lf 15034097868) (lf 15034097868)) (node (lf 17181868220) (lf 8781623037976501747732) (lf 17181868220) (lf 17181868220)) (lf 1008911876090232843))))) (node (node (node (node (node (lf 286725) (lf 1008918473160097803) (lf 286725) (lf 286725)) (node (lf 59926403964965) (lf 954868679756480566) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902398014) (lf 6125039690877872898070) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1140957193) (lf 8412580074508629049372) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 9150503897146556252218) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 1103503966308384816) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7969786161343779700768) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 954865381221548072) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595480224) (lf 9372062987713613070400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 8560009900915381501960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457357) (lf 936856486981271620) (lf 3457357) (lf 3457357))) (node (node (lf 12013838499) (lf 8043618180232095678508) (lf 12013838499) (lf 12013838499)) (node (lf 14027366537) (lf 1117015860944044118) (lf 14027366537) (lf 14027366537)) (node (lf 1007699) (lf 6494001588452941152268) (lf 1007699) (lf 1007699)) (lf 3473789))) (node (node (node (lf 872488965) (lf 1026943867054456843) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 116554004594742) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109332) (lf 1103490770423824406) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249067257) (lf 7231916392896497319958) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 119859250413626) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587355) (lf 1103509465208782916) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 8560036937906308562980) (lf 3260715) (lf 3260715))) (node (node (lf 10478164980977407000588) (lf 112155958018088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 9371927886321861476428) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 855785093397463048) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 1071975470918910040) (lf 3490135) (lf 3490135))) (node (node (lf 88255274378863047984037892) (lf 8043699245025388494892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175202411205714526218) (lf 9150612001129799385178) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 6493929535256949604372) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 981870486713761803))) (node (node (node (lf 11074183301) (lf 981870486713860124) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1026940568519524406) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 1103489671851704356) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 8560262110191096102934) (lf 3514795) (lf 3514795))) (node (node (lf 85771907383428) (lf 9150593952646429409308) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 918839882871832640) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 6051162634893771505672) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408183) (lf 828759099599880230) (lf 3408183) (lf 3408183))) (node (node (lf 1319063) (lf 136347495612456) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 1026937269984608340) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665)) (lf 3391845)) (node (node (lf 88859811084653856798556166) (lf 1035922479141011500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 9372063005305799114848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712130791) (lf 7010501419716539875348) (lf 16712130791) (lf 16712130791)) (lf 918828887084204043))) (node (node (node (lf 80999653353768227677749252) (lf 918820090991263772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 17046683702) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1103503965637296166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 8781415875692177211418) (lf 3244303) (lf 3244303))) (node (node (lf 5972959255) (lf 1026915279751708712) (lf 5972959255) (lf 5972959255)) (node (lf 106115691421857) (lf 1116998268757917760) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 5682272789415183171592) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 855785096081817648) (lf 3522881) (lf 3522881))) (node (node (lf 6510092321) (lf 17046683688) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511622) (lf 9150611997831264501844) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15168258218) (lf 6493929530858903093260) (lf 15168258218) (lf 15168258218)) (lf 3424627)) (node (node (lf 57727649128485) (lf 9371972904725949218860) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 9445854496202495295672) (lf 999900282278887444) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 864793387331960843)))) (node (node (node (node (lf 548875) (lf 116554004594699) (lf 548875) (lf 548875)) (node (lf 59926403915789) (lf 1026926274868150326) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 1103492968776024076) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887647) (lf 6125057705276382412822) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214731785) (lf 7822338307344378200092) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 8265096210403906191418) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 936849888300892192) (lf 3162407) (lf 3162407))) (node (node (lf 120409073885339) (lf 1026922976333217832) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 7305649318299359805448) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211601) (lf 1071964475802632260) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 15638143185) (lf 1117018059967332438) (lf 15638143185) (lf 15638143185)) (node (lf 679987) (lf 7453277316283856453644) (lf 679987) (lf 679987)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 15301640199) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 1035944469373550646) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232775720983) (lf 1103478676466827296) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 855785094336987158) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 1026906483659030556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 123157785346106) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018337) (lf 1103509465343000646) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 8560081973902582349860) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186389) (lf 1117004865827602472) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 972878683709308936) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 7969885257028256448574) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698504387) (lf 136354072559706) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7969669061156398088212) (lf 2023543) (lf 2023543)) (lf 1144000075715018763))) (node (node (node (lf 188423) (lf 10469310492) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 1035951066443415606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747780) (lf 126454307012636) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575611) (lf 112163071557696) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564909216) (lf 7453115184498247565320) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391803) (lf 855785095410728998) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 1117012562409111592) (lf 1564827) (lf 1564827)) (node (lf 15369543813) (lf 8265123246295321624660) (lf 15369543813) (lf 15369543813)) (node (lf 136904835916005) (lf 6493920523659648335884) (lf 136904835916005) (lf 136904835916005)) (lf 3539301)) (node (node (lf 1368226) (lf 8412697176895033917484) (lf 1368226) (lf 1368226)) (node (lf 114912724082829) (lf 139653278580836) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440295513) (lf 6494001592850987663380) (lf 66528440295513) (lf 66528440295513)) (lf 1008900880973791243))) (node (node (node (lf 112710479093893) (lf 1008892084880850972) (lf 112710479093893) (lf 112710479093893)) (node (lf 3422855189) (lf 864793388808405050) (lf 3422855189) (lf 3422855189)) (node (lf 122610245066955) (lf 134702523826218) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927))) (node (node (lf 5972860937) (lf 1144008871808172072) (lf 5972860937) (lf 5972860937)) (node (lf 106115691323553) (lf 8412724209487914467392) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 6493929528659879837704) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227973) (lf 972878686393663536) (lf 3227973) (lf 3227973))) (node (node (lf 15100813469) (lf 918828887084285996) (lf 15100813469) (lf 15100813469)) (node (lf 14027382981) (lf 136353669906516) (lf 14027382981) (lf 14027382981)) (node (lf 1639370194458083372) (lf 6051225687487578062860) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3408249)) (node (node (lf 10920940888539839889416) (lf 9372062976718496792620) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1712209) (lf 1103486371437723656) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 7969876226739257507860) (lf 1007725) (lf 1007725)) (lf 981886979388424203)))) (node (node (node (node (lf 1204357) (lf 1144030862041055243) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786243596) (lf 954875276826345526) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429731908) (lf 1103473178103300116) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310388927) (lf 6494001593950499291158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5436088337) (lf 8412634117704157593628) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909018) (lf 9371900854828492554298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 118759604838488) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 954868679756480552) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1026932871938097228) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 828753600028393480) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 1044943977549987910) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 864785692227010604) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020804) (lf 1144040757645852758) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251)) (lf 3539327))) (node (node (node (lf 4630814725) (lf 17046683659) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 119852807929910) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1103492970118201376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 972878684648833046) (lf 3187075) (lf 3187075))) (node (node (lf 237589) (lf 1144000075715493916) (lf 237589) (lf 237589)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517664) (lf 1103509466014089296) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 972878685588357156) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638221) (lf 1008922871206674472) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565911115702276) (lf 9150611993433217990732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870068535266394310) (lf 7453367386077380771848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8191327254005001420868) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 8265096202707324796972) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162635) (lf 125359358771296) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147447) (lf 7969687075554907602964) (lf 8121147447) (lf 8121147447)) (lf 5771689995))) (node (node (node (lf 9740061023700435124228) (lf 7527046286976412385308) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450156) (lf 1035953265466703926) (lf 1450156) (lf 1450156)) (node (lf 16711885013) (lf 1103475378334548006) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 94561624227880) (lf 5838921751) (lf 5838921751)) (node (lf 139650863194298) (lf 8265096213702441074752) (lf 139650863194298) (lf 139650863194298)) (node (lf 6913040483) (lf 5682263782215928414216) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 936849888703545382) (lf 3277119) (lf 3277119))) (node (node (lf 1827007) (lf 1117015860944044072) (lf 1827007) (lf 1827007)) (node (lf 125908377182341) (lf 9150566961834990714964) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093924) (lf 7305577262904345001996) (lf 136355080093924) (lf 136355080093924)) (lf 3342697)) (node (node (lf 15436406946) (lf 8412724198492798189612) (lf 15436406946) (lf 15436406946)) (node (lf 936861435992506508) (lf 139654620758136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307046488) (lf 828759098391920660) (lf 206716307046488) (lf 206716307046488)) (lf 102258474139659))) (node (node (node (lf 112160656171140) (lf 1144000075715231772) (lf 112160656171140) (lf 112160656171140)) (node (lf 20669825044) (lf 105565599039546) (lf 20669825044) (lf 20669825044)) (node (lf 122060489179290) (lf 1103509463463952426) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490073) (lf 828752502127362080) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275651919880) (lf 5771804712) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115557105825) (lf 9371954901322555981888) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930430971941) (lf 8559964864919107715080) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227975) (lf 8191327243009885143088) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 1008900880973873196) (lf 2617548835) (lf 2617548835)) (node (lf 14564335815) (lf 1026940568519524438) (lf 14564335815) (lf 14564335815)) (node (lf 13503584176538181550126) (lf 7305604284502109274124) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506553)) (node (node (lf 11611234467) (lf 102260353220662) (lf 11611234467) (lf 11611234467)) (node (lf 1513254010252525584) (lf 1103496267042521096) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2105589) (lf 7969930269934786052116) (lf 2105589) (lf 2105589)) (lf 1144016568389681163)))) (node (node (node (node (lf 1597587) (lf 1008926169741606923) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1026932871938015286) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1103509461987557396) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061708850118846) (lf 7674593214670058078230) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1812127763) (lf 8043735265026314502172) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 1116994970223034426) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357932668993614) (lf 1103490773108179006) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3522857) (lf 828753601907441700) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 12885426216) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 8265123241897275113548) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 828759097586614280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 999913478834339920) (lf 3539285) (lf 3539285))) (node (node (lf 55528357437477) (lf 9150449846254446313516) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044953874766020744) (lf 8412724223781565628506) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2023603) (lf 8191264172823892541452) (lf 2023603) (lf 2023603)) (lf 864776894657298443))) (node (node (node (lf 13221568645) (lf 864776894657396764) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 704566) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 1103478676735262756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 5704491029) (lf 9150566931048665137180) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244535) (lf 136351925076026) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179297) (lf 1103512766159634536) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 8191237164420267802660) (lf 3473717) (lf 3473717))) (node (node (lf 846764701413228684) (lf 1144030862041055272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111747289283) (lf 139651667968076) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 8191327221019652587528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 56628003282983) (lf 9371900847131911159852) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 9150621011627589025888) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679)) (lf 327687))) (node (node (node (lf 352267) (lf 94568469331996) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 15435874358) (lf 1466419) (lf 1466419)) (node (lf 52233044189267) (lf 1103489671985922086) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293453) (lf 7305676349792728727578) (lf 3293453) (lf 3293453))) (node (node (lf 2214780949) (lf 954857684640038952) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028256) (lf 981890277923536960) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876195) (lf 6493920521460625080328) (lf 1876195) (lf 1876195)) (node (lf 3408193) (lf 1071957877524906022) (lf 3408193) (lf 3408193))) (node (node (lf 4362346525) (lf 1144039658134208552) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 123159530176596) (lf 56630687948871) (lf 56630687948871)) (node (lf 15235375275) (lf 8191020978444014092300) (lf 15235375275) (lf 15235375275)) (lf 3342703)) (node (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1103463281693196296) (lf 5436465223) (lf 5436465223)) (node (lf 9445854497302812360920) (lf 882806691967041556) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 119852807667723))) (node (node (node (lf 139275) (lf 8412553052910864777244) (lf 139275) (lf 139275)) (node (lf 11437512784544503578646) (lf 8043699252721969889338) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 1103490772168654896) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 828759099197227040) (lf 3375389) (lf 3375389))) (node (node (lf 10404224881745549475850) (lf 442408) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 141300197630113) (lf 126456722931776) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134568226422340206628) (lf 6051252706886319079432) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162443) (lf 972881985465417790) (lf 3162443) (lf 3162443))) (node (node (lf 3422871587) (lf 1144008871808253996) (lf 3422871587) (lf 3422871587)) (node (lf 14564253833) (lf 1144034160575987798) (lf 14564253833) (lf 14564253833)) (node (lf 974947) (lf 6051252709085342334988) (lf 974947) (lf 974947)) (lf 3375485)) (node (node (lf 1417261) (lf 1035930175722176566) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1103512759717183496) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 8560289130689348747284) (lf 2089087) (lf 2089087)) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 1026932871938015243) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 105558888153142) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 792710508485935116) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544365527102) (lf 828750302432985110) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 9371864826031473524794) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 1103509463866605616) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 855785095008075808) (lf 3277089) (lf 3277089))) (node (node (lf 14698127515) (lf 102260353220648) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933327044768) (lf 8043735291414593568844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474179749) (lf 6125057697579801018376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 972885284000301124) (lf 3490125) (lf 3490125))) (node (node (lf 15235063971) (lf 8264979109117012951084) (lf 15235063971) (lf 15235063971)) (node (lf 15638143173) (lf 1144037459110920278) (lf 15638143173) (lf 15638143173)) (node (lf 1007667) (lf 828753600296828940) (lf 1007667) (lf 1007667)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 15033171975) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 981901273039798326) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1098995421161226388) (lf 1103509462121775126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067233) (lf 7305703369191469744150) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844155546) (lf 9150566947541339553850) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139653010940122) (lf 1103512763743715396) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326251) (lf 828759099465662500) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875768844) (lf 1008918473160097832) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 882806691161735176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 1044957171689521246) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 9371972930014716657754) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 828744804740546580) (lf 2040053) (lf 2040053)) (lf 1008892084880637963))) (node (node (node (lf 13221666949) (lf 1008892084880736284) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 14630469686) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901719) (lf 1103490771363348516) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 125354795368476) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732696719620923932718) (lf 8043699256020504772672) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 141302345375905) (lf 6124949611188743929864) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7305703377987562766374) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 1008926169741606952) (lf 1564833) (lf 1564833)) (node (lf 13758931077) (lf 1035944469373567060) (lf 13758931077) (lf 13758931077)) (node (lf 66527500754985) (lf 6051198665889813790732) (lf 66527500754985) (lf 66527500754985)) (lf 3424613)) (node (node (lf 88859811120682653817520134) (lf 11543429164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 126459138850916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783975) (lf 7305649324896429572116) (lf 17114783975) (lf 17114783975)) (lf 954857684640038919))) (node (node (node (lf 81000833945388945089052676) (lf 954848888547098652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1144050653250650166) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 1103509463195516966) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 7453277323980437848090) (lf 3260687) (lf 3260687))) (node (node (lf 5972877321) (lf 1035922479140667432) (lf 5972877321) (lf 5972877321)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 5903633718300100444168) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 1144050653250650152) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 9371972926716181774420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 828744804203675660) (lf 7315693645) (lf 7315693645)) (lf 3539315)) (node (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1103475376321282056) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 1044936278552674324) (lf 1040507) (lf 1040507)) (lf 918836583665713163)))) (node (node (node (node (lf 286739) (lf 981901273039798283) (lf 286739) (lf 286739)) (node (lf 11068262641749675245580) (lf 1035933474257109046) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 981901281160872082) (lf 1103500665357533196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141304358887615) (lf 6493992586751244533782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288473609) (lf 918820091662532636) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 134703731900490) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 972878685319921696) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 12482723880) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 9371900864724097204300) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 7969732104954111623176) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 936857586492899398) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 9371783753541599313964) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 1144039658134208598) (lf 14564335753) (lf 14564335753)) (node (lf 13651140118577370775602) (lf 8560081960708442816524) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 14227767350) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106488855) (lf 134702523744288) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 882806692101259286) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 1035913683047989276) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 9150593969139103825978) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 1103512763877933126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 855785095276511268) (lf 3178801) (lf 3178801))) (node (node (lf 103914386186381) (lf 1144026463994478632) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953868503918561476612) (lf 9371954907919625748556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805324288199) (lf 999900281473581064) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 8191246185913173721150) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284114751620) (lf 9371864818334892130348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 139652607492186) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523817079) (lf 8559964871516177481748) (lf 8523817079) (lf 8523817079)) (lf 3624206347))) (node (node (node (lf 319495) (lf 1116978477548240924) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 15033172022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967257) (lf 1103503965503078436) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 9371864829330008408128) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564843680) (lf 7674476113383164837896) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 882806693175001126) (lf 3440955) (lf 3440955))) (node (node (lf 1826971) (lf 1144034160575987752) (lf 1826971) (lf 1826971)) (node (lf 125908377247941) (lf 8412697198885266473044) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 828743704692031500) (lf 15638257893) (lf 15638257893)) (lf 3359079)) (node (node (lf 15436406946) (lf 8486484153190006341676) (lf 15436406946) (lf 15436406946)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264484952) (lf 828753600833699860) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1026915279751708683))) (node (node (node (lf 112711552835717) (lf 1026906483658768412) (lf 112711552835717) (lf 112711552835717)) (node (lf 20669939748) (lf 8265006138411358617658) (lf 20669939748) (lf 20669939748)) (node (lf 120410684874907) (lf 1103489672254357546) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7969903251635556663322) (lf 3277079) (lf 3277079))) (node (node (lf 5972959241) (lf 102258474139688) (lf 5972959241) (lf 5972959241)) (node (lf 141300197744817) (lf 8486511185782886891584) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520101) (lf 828744803935240200) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342661) (lf 999900284157935664) (lf 3342661) (lf 3342661))) (node (node (lf 15101075617) (lf 954857684640120876) (lf 15101075617) (lf 15101075617)) (node (lf 14564253893) (lf 139652204838996) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 1400875) (lf 864793387331960886) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1103489669972656136) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007709) (lf 7969885233938512265236) (lf 1007709) (lf 1007709)) (lf 1026922976333217803)))) (node (node (node (node (lf 1335429) (lf 704523) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 112155958018102) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731860) (lf 1103478675661520916) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310257855) (lf 828753600967917590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5436219409) (lf 112160655638556) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 1008908577555529786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 134705745166440) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 8191327234213792120864) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1008911876090232872) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 13690912844) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 7305658325498614562824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 1071965575314260038) (lf 3391829) (lf 3391829))) (node (node (lf 2751766563) (lf 8043645201829859950636) (lf 2751766563) (lf 2751766563)) (node (lf 972891882010476680) (lf 16643981398) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2007219) (lf 999900281742016524) (lf 2007219) (lf 2007219)) (lf 774704900767711243))) (node (node (node (lf 9463472261) (lf 774704900767809564) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 123151745466422) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 1103509462792863776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 8265123215508996046876) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 9371972912422530613306) (lf 12684992669) (lf 12684992669)) (node (lf 12986944727638820388896) (lf 1103509466550960216) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375413) (lf 999900283352629284) (lf 3375413) (lf 3375413))) (node (node (lf 103914386137229) (lf 1026937269984591912) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758931139) (lf 9371972922318135263308) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 7674728314962298044424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 8781623064364780814404) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9150612004428334268512) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 6051252713483388846100) (lf 8523800679) (lf 8523800679)) (lf 119852807553035))) (node (node (node (lf 1122436) (lf 7822194192156302082076) (lf 1122436) (lf 1122436)) (node (lf 12886352044) (lf 15301640246) (lf 12886352044) (lf 12886352044)) (node (lf 16711950553) (lf 1103478676869480486) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 47832446984211) (lf 837764092583575592) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 5903624711100845686792) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 972878685722574886) (lf 3309887) (lf 3309887))) (node (node (lf 999903581619568790) (lf 1035953265466703912) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412670172895966150788) (lf 9371927890719907987540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283)) (lf 3178861)) (node (node (lf 26940786663461) (lf 8486511174787770613804) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 16443179131) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303956300009) (lf 7969786154746709934100) (lf 141303956300009) (lf 141303956300009)) (lf 112155286749195))) (node (node (node (lf 112161729912964) (lf 7084387479601361141788) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638307581975) (lf 9150449853951027707962) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 134702523875376) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522841) (lf 7969732118148251156512) (lf 3522841) (lf 3522841))) (node (node (lf 1261056276323008520) (lf 119852807667752) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 882809992917844030) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 1026915279751790636) (lf 2885984291) (lf 2885984291)) (node (lf 15638077639) (lf 1035947767908483158) (lf 15638077639) (lf 15638077639)) (node (lf 17114718439) (lf 7453178237092054122508) (lf 17114718439) (lf 17114718439)) (lf 3539321)) (node (node (lf 12550774955) (lf 981886979388424246) (lf 12550774955) (lf 12550774955)) (node (lf 1513262256791076880) (lf 1103500665089097736) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105533) (lf 8191327227616722354196) (lf 2105533) (lf 2105533)) (lf 918839882200645643)))) (node (node (node (node (lf 1597603) (lf 1026940568519524363) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 1035940071326974006) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 1103478675795738646) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153061708849987774) (lf 7969741119849947774998) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 8265123232001670463546) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862875) (lf 1103509464806129726) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7010510435711887654948) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 1116998268757737512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 7305703361494888349704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 1044949475108126800) (lf 3359063) (lf 3359063))) (node (node (lf 6778331173) (lf 9371810775139363586092) (lf 6778331173) (lf 6778331173)) (node (lf 1044953874766004360) (lf 123159932829786) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795)) (lf 918820090991050763))) (node (node (node (lf 10000375941) (lf 918820090991149084) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 136347495612470) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 792723702625468452) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 7969849206241004863510) (lf 3326211) (lf 3326211))) (node (node (lf 5704425477) (lf 8412724189696705167388) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956091) (lf 139650460008506) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 5460866824533992112136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 7969885242734605287460) (lf 3506485) (lf 3506485))) (node (node (lf 846763051944411276) (lf 123151745466408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840311491) (lf 9372062994310682837068) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 8560262102494514708488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 56628540153895) (lf 981879282807259180) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 9371981940512506298464) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798647) (lf 6125057704176870785044) (lf 7986798647) (lf 7986798647)) (lf 327691))) (node (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 450611) (lf 1117019159478976566) (lf 450611) (lf 450611)) (node (lf 52233044189211) (lf 1103490771497566246) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 7453250302382673575962) (lf 3326221) (lf 3326221))) (node (node (lf 1543675913) (lf 94563771711528) (lf 1543675913) (lf 1543675913)) (node (lf 175926222913568) (lf 1008911876090413120) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7969885243834116915238) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 15435874344) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 9150593983432754987092) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15973761226) (lf 8559955859918876213260) (lf 15973761226) (lf 15973761226)) (lf 3482023)) (node (node (lf 57727649128487) (lf 8486529189186280128556) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 1103466580228128776) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812360888) (lf 891813891221798932) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 123151745204235))) (node (node (node (lf 385035) (lf 102265050841116) (lf 385035) (lf 385035)) (node (lf 11437512780695877238806) (lf 8265060181606887161914) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 1103492971191943216) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 7231916398394055458848) (lf 3391773) (lf 3391773))) (node (node (lf 10404368996933625331722) (lf 139646432886824) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7121298999747529801888) (lf 9371981922920320254016) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134550210374361710628) (lf 6125039683181291503624) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211))) (node (node (lf 6644097059) (lf 7084387488397454164012) (lf 6644097059) (lf 6644097059)) (node (lf 15637995657) (lf 1026943867054456918) (lf 15637995657) (lf 15637995657)) (node (lf 974931) (lf 6125039685380314759180) (lf 974931) (lf 974931)) (lf 3391869)) (node (node (lf 26941055131685) (lf 12482723894) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 7453178242589612261398) (lf 69826438225983) (lf 69826438225983)) (lf 1144019866924613643))))) (node (node (node (node (node (lf 155659) (lf 13690830855) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 981890277923356726) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 141304358953199) (lf 7969714098252183502870) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3288473613) (lf 9150449837458353291292) (lf 3288473613) (lf 3288473613)) (node (lf 2031801) (lf 954865381355978810) (lf 2031801) (lf 2031801)) (node (lf 6241820701) (lf 1103512762401538096) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 882806692772347936) (lf 3227941) (lf 3227941))) (node (node (lf 102814874558611) (lf 981886979388424232) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602263833815416992) (lf 8412670172889455689804) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004484) (lf 6493992579054663139336) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539277) (lf 999906881764573252) (lf 3539277) (lf 3539277))) (node (node (lf 11476983971) (lf 8412553061706957799468) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 1035953265466703958) (lf 14564237449) (lf 14564237449)) (node (lf 811091) (lf 8560036924712169029644) (lf 811091) (lf 811091)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1008922871206674486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070629994644) (lf 1103472079396962336) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249067201) (lf 7674638250666331865110) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161207443) (lf 981870486714236956) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 9371927876426256826426) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 1103500669249847366) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7305703376888051138596) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397517) (lf 1026932871938015272) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 891813890416492552) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 1071978769453793374) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 126458467762266) (lf 13758980291) (lf 13758980291)) (node (lf 2007269) (lf 7305586274501646270484) (lf 2007269) (lf 2007269)) (lf 1026906483658555403))) (node (node (node (lf 13221798021) (lf 1026906483658653724) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1117012562409111606) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 1103492970386636836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 9150611967044938924060) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719620923899950) (lf 8265060184905422045248) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153045214564909264) (lf 6493884492663606050824) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522871) (lf 7969786164642314584102) (lf 3522871) (lf 3522871))) (node (node (lf 1826977) (lf 1026940568519524392) (lf 1826977) (lf 1826977)) (node (lf 15369674949) (lf 14227783764) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738601) (lf 6124985642184786214924) (lf 66527500738601) (lf 66527500738601)) (lf 3457381)) (node (node (lf 88859811120685952419553286) (lf 1116987273641639980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114897932) (lf 9371981942711529554020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654621749478) (lf 7969732111551181389844) (lf 139654621749478) (lf 139654621749478)) (lf 954857684640038923))) (node (node (node (lf 81000834017446539126980612) (lf 85767678771228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 1103512761730449446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 909828290133966874) (lf 3293455) (lf 3293455))) (node (node (lf 2214764553) (lf 11543085096) (lf 2214764553) (lf 2214764553)) (node (lf 106115691389089) (lf 8412697187890150195264) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516209168) (lf 837764092583657516) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15503777987) (lf 126458065109076) (lf 15503777987) (lf 15503777987)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 57727649128457) (lf 136350985551916) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1103478674856214536) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 1071957876316946452) (lf 1007707) (lf 1007707)) (lf 954865381221548043)))) (node (node (node (node (lf 548899) (lf 1026937269984591883) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 12885426230) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 1103509461450686476) (lf 1744981) (lf 1744981)) (node (lf 141304358756543) (lf 828752501456273430) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5435957257) (lf 8043699236229295472668) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 134704134553680) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943))) (node (node (lf 14698373275) (lf 1116994970222805032) (lf 14698373275) (lf 14698373275)) (node (lf 5033746499) (lf 981896874993303628) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867796758692) (lf 8560027915313891016712) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260753) (lf 972886383511928902) (lf 3260753) (lf 3260753))) (node (node (lf 15235113123) (lf 7527136367765052981292) (lf 15235113123) (lf 15235113123)) (node (lf 15638077577) (lf 15435874390) (lf 15638077577) (lf 15638077577)) (node (lf 2023669) (lf 855785093665898508) (lf 2023669) (lf 2023669)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 1117009263874179126) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 1103489671583268896) (lf 47834326425623) (lf 47834326425623)) (node (lf 1157564758855778496) (lf 891813891356016662) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 172051) (lf 10469687324) (lf 172051) (lf 172051)) (node (lf 12685107357) (lf 9371954898024021098554) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 1103500669518282826) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 891813892295540772) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 116554004594728) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 8486529206778466173004) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 1044936277747367944) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211615) (lf 8191327250706466537534) (lf 3211615) (lf 3211615))) (node (node (lf 125355399856260) (lf 954857684774584364) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495)) (lf 105557411561483))) (node (node (node (lf 581639) (lf 1144000075715117084) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 1117015860944044086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 1103509463061299236) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449))) (node (node (lf 3691175955) (lf 139648446742556) (lf 3691175955) (lf 3691175955)) (node (lf 17114341567) (lf 954868679890862144) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214162190496) (lf 8559919828922833928200) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 1026943867054456872) (lf 1564823) (lf 1564823)) (node (lf 117111747289221) (lf 8486484175180238897236) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 7010429357724455305228) (lf 16712016103) (lf 16712016103)) (lf 3408231)) (node (node (lf 15436406946) (lf 119858310889516) (lf 15436406946) (lf 15436406946)) (node (lf 114912724033677) (lf 136354877866086) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 7969741118750436147220) (lf 206716307161192) (lf 206716307161192)) (lf 11543085067))) (node (node (node (lf 112711552966797) (lf 10469425180) (lf 112711552966797) (lf 112711552966797)) (node (lf 20669939732) (lf 8412580091001303466042) (lf 20669939732) (lf 20669939732)) (node (lf 122060489244874) (lf 1103490771766001706) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 8191264180520473935898) (lf 3293463) (lf 3293463))) (node (node (lf 1261025489326342152) (lf 105557411676200) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 106115557171377) (lf 123158187999296) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 7305586267904576503816) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 1044936280431722544) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454621) (lf 94563771793452) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995717) (lf 9372062998708729348180) (lf 15637995717) (lf 15637995717)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)) (node (node (lf 10994466657705893576714) (lf 918836583665713206) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395921) (lf 1103490769484300296) (lf 53331750395921) (lf 53331750395921)) (node (lf 893021) (lf 8560181044298291658772) (lf 893021) (lf 893021)) (lf 12482723847)))) (node (node (node (node (lf 1597573) (lf 139646433148939) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 981896874993221686) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 134702523645972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203773386943) (lf 7231871356900223533078) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 9150503880653881835548) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1026922976333447226) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 127555697860712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408169) (lf 8560262115688654241824) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 1026926274868150312) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1117004865827684428) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7969741112153366380552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 972888582535184458) (lf 3424597) (lf 3424597))) (node (node (lf 6778298403) (lf 8265006130714777223212) (lf 6778298403) (lf 6778298403)) (node (lf 1044949476048404616) (lf 17046683734) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2023651) (lf 1044936278015803404) (lf 2023651) (lf 2023651)) (lf 85765531074571))) (node (node (node (lf 10000343173) (lf 85765531172892) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 125351037157430) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 1103473179177041956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 1044936278686892054) (lf 3260675) (lf 3260675))) (node (node (lf 172037) (lf 8412697168098940895260) (lf 172037) (lf 172037)) (node (lf 864795044787617948) (lf 126456320278586) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 1103512765085892696) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 1044936279626416164) (lf 3391797) (lf 3391797))) (node (node (lf 720662262378037388) (lf 14227767336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295802051) (lf 126457528238156) (lf 14295802051) (lf 14295802051)) (node (lf 8781695141208057757862) (lf 7969885227341442498568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 8560289168072744091736) (lf 3408225) (lf 3408225))) (node (node (lf 30239321546787) (lf 116559775957036) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928551710789) (lf 9371972933313251541088) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523800663) (lf 6125039689778361270292) (lf 8523800663) (lf 8523800663)) (lf 123151745089547))) (node (node (node (lf 106507) (lf 8043555121041219354652) (lf 106507) (lf 106507)) (node (lf 1573041) (lf 1117018059967332406) (lf 1573041) (lf 1573041)) (node (lf 136354476007636) (lf 134702523793446) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 6494019610548032061466) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 864785690750451752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356162593) (lf 9150539929242110165056) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 15301640232) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251)) (lf 3285391)) (node (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968211596) (lf 134705744666728) (lf 114362968211596) (lf 114362968211596)) (node (lf 136905775456441) (lf 8560081965106489327636) (lf 136905775456441) (lf 136905775456441)) (lf 116553870131211))) (node (node (node (lf 112161730035853) (lf 837755298369716252) (lf 112161730035853) (lf 112161730035853)) (node (lf 11437260579116744491030) (lf 7822338323837052616762) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321755) (lf 1103486374122078256) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 828753601639006240) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 125351036895272) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 125357211287616) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162274341) (lf 7453178234893030866952) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511))) (node (node (lf 6644080675) (lf 11543167020) (lf 6644080675) (lf 6644080675)) (node (lf 14027382921) (lf 14630469718) (lf 14027382921) (lf 14027382921)) (node (lf 17047609574) (lf 8559982881516640485388) (lf 17047609574) (lf 17047609574)) (lf 3187075)) (node (node (lf 12550758563) (lf 1008908577555300406) (lf 12550758563) (lf 12550758563)) (node (lf 15101206733) (lf 1103503963624030216) (lf 15101206733) (lf 15101206733)) (node (lf 2007229) (lf 8560262109091584475156) (lf 2007229) (lf 2007229)) (lf 954868679756480523)))) (node (node (node (node (lf 106663500726404) (lf 14630469643) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390243469) (lf 13690830902) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 134702523662358) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153061708313116862) (lf 828755799991205910) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 1103500669115629636) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 7305658340891777351716) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875818004) (lf 1144019866924613672) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 119860458373196) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 7969786148149640167432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408215) (lf 999917876880851032) (lf 3408215) (lf 3408215))) (node (node (lf 6778363941) (lf 7822338316140471222316) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 6051207677487115059220) (lf 1859763) (lf 1859763)) (lf 954848888546885643))) (node (node (node (lf 11074117765) (lf 954848888546983964) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 139646433148982) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 134702523777060) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 8486511165991677591580) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211759) (lf 9372062984415078187066) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490593) (lf 5682227753418909384712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522869) (lf 8191327236412815376420) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413179532) (lf 125351037157416) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125908377182403) (lf 981901273039814740) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 56628540137507) (lf 1008900880974135340) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 136354475212896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 6493992585651732906004) (lf 7986667575) (lf 7986667575)) (lf 94561624227851))) (node (node (node (lf 1155085) (lf 837755296490635292) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1144040757645852726) (lf 483379) (lf 483379)) (node (lf 52232909840411) (lf 1103496269055787046) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7674611231267590848538) (lf 3162383) (lf 3162383))) (node (node (lf 5972877333) (lf 981879282806915112) (lf 5972877333) (lf 5972877333)) (node (lf 106115691421881) (lf 1026926274868330560) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 8191327237512327004198) (lf 3473729) (lf 3473729))) (node (node (lf 35736342732817) (lf 1144040757645852712) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106338197510) (lf 9371954912317672259668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15973761194) (lf 8781316788803793485836) (lf 15973761194) (lf 15973761194)) (lf 3359091)) (node (node (lf 57727112241161) (lf 125355869110316) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 1103469878763061256) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812229816) (lf 936849887495585812) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 125351036895243))) (node (node (node (lf 647215) (lf 9371783744745506291740) (lf 647215) (lf 647215)) (node (lf 11437512784544503480342) (lf 8412634134196832010298) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 1103496269726875696) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 7305703374689027883040) (lf 3440925) (lf 3440925))) (node (node (lf 10404369013426299748362) (lf 864793387331960872) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9445602264933595545776) (lf 136352327729216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134568224772871192612) (lf 828750301493461000) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244363) (lf 1044939579503476798) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 7527109346167288709164) (lf 11208532131) (lf 11208532131)) (node (lf 14564335813) (lf 1035951066443415638) (lf 14564335813) (lf 14564335813)) (node (lf 974899) (lf 6493974566855176880140) (lf 974899) (lf 974899)) (lf 3416479)) (node (node (lf 26941055131661) (lf 1116994970222805046) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 7969687076654419230742) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 954875276826345483))))))
set_option maxRecDepth 524288 in
private def p32367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c38846ed8dae1bb2399c7330eb11a2639986888e631d5c39846858eae1a12374c7790dd117c63c385f08efb1e142f847658efa17c23afc7830be11d563c085f08b1b1d942c6463d8ebe16322b5c7550ad5004631e80108c7318e400846378c6e0042829c5e720a5180e2f286029fd3170c7f44f998b4a3e622f1c5a50bc53dd62d28f749f1f010c7c745098b4e14222edc5a50bb5108e2d484228a0f169c283450f8b4e143a285c5a70a1514362d3850c884f16a421344218b521082212c5a9084917762d285dc8bc316942f045df8b4a177a844c6250bf1421e26e8324a10b138c00f50838c5e17e2840c6bb0d531d7435450498466024416b824a8dab18b42964679a09219e2182c7330da90bf618285f505f941fe24989bca083015c04382050056018a349c01120821a4a83ec01b06a941ee0ce8f58a0f300741aa466582fe06ba0d6c17f035902063328080a0ef00d402a50758072015280bc01500a93f6680b806690eb217c16088748cbf02047ec865ea0e71bbc324466181021bf43304ffd9ffa020237ec7790df941c602480810cbe1ddc3248053000606ca837c059013609d4335506d8046019a334c669010141ae2fe82c8a0d3197c04050678102197c3bb864900a506ce0d981c28ec31dfc3b0858ca0cb0af4476500b8086030a163c5fd058e0b5412b4ffda016071a369c7570da518d600880811ffa18d2831c70907e91bae3b386eaa0c3060411446f98dae1be280bd0170101417e01f821b20bb06040d4505b85822af282cc2870601415e2e48286a0ab193432b505388ee10042468462a0a312345db41e983d21a643b8504f848e0b72826c2bd05b1412e3c686cb8efe1b2a824c7570d45411e38886d70cb9411610f901ca0871db436e50418e6618e281fc5cf207b17c43b5877f0ef91a663ae8698a077027406c503987fe112c23c8fe6a06f3e6c25950358b5a173a819c78d0e4f1dfc393476d8ede1db2333c667010140c6391873d0f211c563bf8714a05f036c1374fd584be09ba364c2d91faa1b22301c5b70926180a816c25f04d940ae13182c305251e263c587891fbd40a612f82930d921e2c3b485cea04f097c813469f83de02047fe869e8d3b1ddc34e468f8ece1a3a326c7670c9919ae02580810cd6035a813c26d1f860a4a812c78b0d91408e13686af9fba173a126c69f0d5e093232ac7790ca91ab6356824c9ebb16342f88f5d0ebd40863238602a03f191c7ef501d807e01c2808c05b009a05e480881ef0d1a1de434f500ba0161a3a80dc16f060d40660269010a02f197c3bb86528d17021c102824c8c7f00d4038463b806a00dc09e46338df2020431f8668800b1a2c34986330c76192437b80048cc7198c0404005800a014a80ac08106be198c379c7670de5404e34987330ded40460bc81c2a01f018c12586550d5f1de4357500d806e0152335c66b20171d9c33150098102199c127c24f0d6718ec3594005800a0d7a803c03f035140160978ff6a0071d5c33c5001833a2df27fdcffb0d153ffe3bb868a8cef1de433b46ef8eee1bba7fec7790cc119b633687570d213fee3bb86489ff318ec34941b38d26020431d8666835706ac00a81b28d5b020435687770cbd3fde01e80709feb05fc0e54ff38b5a18047f8cf4f0b993fbe00b801d03513fb630086478f12191c3bdc77b0be13d462d68f508d8f16a41a084208c8b19143634fc39f861b220c5c1890316168a7f5c1b504f13fa62d284530a9e176a7f3c4150c871c642e886430ee53f962d485f89fc7120c0ae84b29fc303e408f4fdf8b5a3f1a7d9cfb30d913f763b586b78efe1ada320c76d0c821b7416c4fdb84860b627ecc6330e120fca7ebcf7f003d3f5632386d89fa716e43014fd182c60b6a7e7c6d90d831e2c3604fcd89623f2e38a877f0e6d3f260b082da9f8f179430146b98d720b6c32086dc9f8b1e247e1c78b0d693f061378f818be23e0435c4fbf81a609ea7dec25d037a09e23b1c7630b193eee33f87178ede1c5a392c7250f1619ea7dcc5c10c3519ce32186729f6f1cac39e86ce9f6b1e2c3924fb38f161da27d8c16f099d3ebe32086c504f53eb6389871d8f161c727d5c67f1f531dbc35c4fa78b7e110c7d2c0d308693e8e1a683d08c630cb400886e70eee18c27d0c3a907a13e7e2e68f9d89623e6e3b6876f0e713e6631185dc9f2f16e416082789f2b060c0c082a69f27060410c81f89f230b341514f8f8142030a7c6c31b07593e2e55b85451219178e31485e29f13030c00c81ae9f0f093434587770d593e1615682a69f07189c296c2b10bf11496292852d0b451d162f887451f031dbc3c04f7f830606142d14f7d8b8212927bdc5db0b860da27bcc9e7055a2aea7bbc0a308193dd62e185e09ee716942f14f718b4a17042ef4f6f85ea095a262c4c50bf13db631685f89ed70c541e483ac9ed317c416c877d0efe1b6a7b3c5b3089a17427b2c2b50bf13d8e15985f89ec311847afc5f10e4a3d763c5877a9eb7061c0fc4f598b9e13ec3b587438efe1d0a7abc5f10d521d743c14f558b2617e27a9c47708c53d462e786011e9f1da47a6c78b0f113d2e2d884450ba13d1e7a38b5b1e9310f45c04f478882111c5a34f458b6617427a1c405080e007a7a0c5d11e7f15fc1364f3d8bd2098c15d829083a7061c0e94f3b88ee179c246840108c1) (ReplayFast.packedGroup 6 0x16b42e651c79f26422a8e2c3a907a946ae26c91aaa38711dc2478460a3830ad40378228a37f0ce41a5801ea0fb004c83e51bd8ace066c1238212a3770b0416d51b9808201e28dbc1bd1db146d62e191b38c5617728d8c7551f5209b27fdcffb00a546be389871d086946b624380b522ed46ae2a68506a35309a42d15139a27212ca8d3c3f7099d469638c8412a347121486551a1833e40b28cfc76b1e8946762b68600a33709bc8ccc6bf0eea17428cbc44f0841465627d91938e8e1aea8c8c25d016609ba8c7c25d04dd46363998666a31736d408b8d44a3130b0c3c051879f0240b28c2c76b23071adc8165181856645ee315917aa2ff11248bec3ff082945ee2d285f8a2f3114c88a4fbf8b7e3efa8bbc3fd087e10528bac4870b7e034c21f80b5086a3eb420a5173882a45c6137916f8d7e1c6a8b6c40308e9148e29185a2a2d71d7c3a384f8a16b0f8485a516984f6459e8ae85cea2cb17a439e515f8b66457a8b1c6cb0d853ebe7d7878ea2c3457413d515f84f617448aec6450ee9456e12f8fc0a2b3123c23151578b66098c1378ff304f545563ab878ea1e343c43aa5153a236104a8a8c7430e7a160427d420b8d6e1cf41058272a29f17cc8a6c18d031e168a8a5c7270e6e12ca8a4c17f0399451e28c8362a28b079c76c51438952126a8a0c215227f06040fc47898f121da289ecd5901ca34fa858d03308c5117e14085de84ff0f6c858836284ef09dc2bf827e8743117c1d0513b8086031a298c531039944e639d877ca26f025c04d8d40a26b011c00f51338c4a1862898c29f03f144be7d486dca25b0b0c7a28f4f1f8d44ae037813ea253134c27d40cb87fa10ec20a40c58196004c06251278682109a892c59d0a0d448e20186c6a243100c210511f88a2445288ec25d0d7e09b288dc7190ef944660ab84caa22f11dc25951158806108a2c3c7150e8613e42c38412a227121419583c4a223100c212510f857a0a52886c62d098d442e12e82c104f544261a6850ca20f1b347d48fd4a20b07d47c25103891611c27f3c43d1fcd440626d855ca1ff05bc18050fd85720a8a87dc3a908dd43e60858470a1ef123c23250f58ee61742879c72921e31c5c20a50ef8b5a1742876c34307ad43ae374870aa1d31dac2e850e78b4e17e2872c1630969438e0608424a1c3137c26e801ea18f120c86350df880611ba86ec2ad0bf142fe23c90bea1b7410c16d50d98176048a86bc43d21954356812867aa1a707d42af50d18be215e42e850cfa07a1732866c1f505410a5e12f8296a19740f42e850c98c2a0a8a863c05900ae43160b08120a187414c39490c18eda174285fc3ff08cd42f602686f70de63fe43318009038542ee00981a8a173010403942c9851e0b2285bc1e7216b0c3c859c35f216341cc02950af8b4e06ba856c029011a079c02950ab89c21572854c5130ae11316044802d077e019a110d0a1200a04bc01e822102e2032c2d484c4a14f10ac06b50a5804e014a842c4e521094286097803d019616a485050a38c5217e218fc31f063a168a7fdcffb0385428617d82f30bf10bae1758250a0270ffc23041c5a026071284fc3dd0df542763b1909b8032030a177c2ef0bf142667e782d8a12f004c02a509589b6141a849c4770ea91a1e0ba81ef0d0e068a848c57709c2158a847c30b06b942360e1800f06bd422e26d8562a027404c1b1506f8c2e15da67bc0e119ed41b612f82909f0f010c06180cb00320d1c0d84753877e0192346c26d0d6e1b6c16c42e985d217e22a4cf8703850cc60e1868d0d2a1ba437c875306620d8421e8548a0d30244126502b9f2a06a2189c31306d140a63268052a04f145c810c30b06bd06160d481850ac5088e01f8223026601c227fc74509fd0936117824ca03f0f3c03a50118be20c6637182da862f0c6418b85a2a01f0f7c1f94f718c463dc27fec2791fe71b0435a46a1845e07f40ba824d849a07ba343c6870d413f6611881d51f13021c01582051f113f4e0e3901306bd3e2602b900e9ef7015c7ec41b3809a06ca7a9c04d1ff93d462f290208f1716cc8144787812a0fca002c04f00091e1611e906e8f07179480f47818bca3d423bfc5a51ef51de60218f888eef015c836476f846e40423b3c5e9204d1d962f4902a8ec7010c0d4475d8bca3fca3adc5e51fa5014e024805288d3179c23444658bce1192230c5e708c103ee02c80fa838301340e0406780ae019a0f7c05b03dd03f602c80fc81ff016407f4361809e0d821afc04f06bd018e02b8062874701741d1435d809e0d721b2c04f06c90d8e0278362838b01340e241c9809a07220e1c04d0385071e02681c681af012c06b43a180ba0e82032c05700c917fe2f285fe852317a414844678bce119a231c5e708c51d662f38f52853317a414c42978bd20a5a14ac5e905290a4e2f482928c03179430046058bca18123abc76f0ec51c863b787208d8b1dbc362473d8efe1d92380c77f0e011a9e3bf86a68cfb1dfc33e46878ece1a1a37dc77720d11b963bb86fa8dc71b9437146d18dca1b4235fc6e50d7d1aae37286aa8d371b9434d46838dca1a0a33ac6e50ce91cee39e873a8e571cf439547238e7a1c8a38cc73d0e311c1639e87048d031cf434047518eba1d42381c75d0e051d1e3ae87468c7b1e2c31e474d8f161d3236bc6d70eb51d4e36b87528e23)) (q (ReplayFast.packedGroup 6 0x220a7cdc4b31f3617329a5c49316e54d2639b8fe2a18316b48605347856245ea9a2c09f01854d0e15d92dca57f188c95f534185824b7299fc34101861092930c5b124c14cf607b8296a677006c00b80c6a67302b4137533784ba09c299ac0b904dd428e2d290a2a07302e481c533388762e2a998c58b04d94cbe2dc82c10c014cb605680f702794cae1fe8b76a5734ae48364fc39f8641b2994c5e922b54c9e15e90351f6641b2992c7190e914c8e7ea8fdd20694c862e2853c86470c8c18a8506a5af4b5c3c7531fa31e4c767e28600a6370d0c8d55319864e141a98bc5d1262b1dac95ac6b70e2a4ad2989c58b08294c468b78414a61f064c193850ca61b48f42e9530b8d72463a961c2cd25854b3e2f292cea6131dac2e952478e7a1d543b58fa9248e173a983c16102494c169628414a4bf152c92f511ba236105a981c5c30a654c0635a826ca5ff123c2498b3ea5fb14ec3b552fb817605848c7912f05b9197e04a865ea0f7151c83d52f985ba410c2e74fe787fa3f9a39acfb50e694bde7d48728a5eb02d481c52f3802e06ba978c58f0bf14bbe0a08302a5db111c20c52c38c4e4b0a975c2971f8640b2974c7890ba14b9e15e8a989fcf02ec7f352e5868614327f3c5b11fcd4b8e02383d6a5c30d141eb5257887a495a0bec17d1e894b7e38d86bf231d495e12e80bb24ae3d1296ed0db1e894b6e1a892d9834e14326eccdd91bce17f46f152d78eda40d296ac8cd01762daa969cfa904dd4b467d4918ea59f1cf43b59034a59b0af43b352cb8ed61732964d1850ba14b1e20c92c5a2de09ca960c38b25814b0e2ac861ea5830dcc29b52bf8b82187295ec16115fd4aee16187652573412c30052b79b7637cc2568df4a56b1054959c58b04dd4ac62f285ad21954abe81e85d2a4c3110486551ef811e47ba896c5b9225942de1f090b68f1717a43c5463387ca18ca8ebc54123ad46de2a291b6a2870f748a1427f811e09fa164c239059142a61f390a88f0f0f7c3c3402b805649828ffc47f23fd45fe23c917ea28f0f9c8a3475381121d4a8bac3fd22e943de23b90f6a55b0b043ad40cb88fe032a3bbc0830eed3e461558f90a49b188c9264fb98c463ee2955c51900054aa608592a788e2168415352a580b2016c14b52a39f5609ba950c59b05414a7e0cf8210a53b02b4139529b8eda173a94cc10b24cd4a5e7da8466a52b02e48bb52938b6e17fa948c2cd0c354a3e2a1819b0ace44a2946c1eb22521d0c34b528b8032004c0d75289875a422a943c4db0a114a16046800286c30c2c1b0400583fa4122001c00300094a0e312861ca503010c064527f88f2121c242888ea4fb05cc11e81c0a4cf100c2384fe188fa3f827f8c5ad1fe217fa74fce9f03b6499a93dc52b03a149e627183a70ab949de93b8199033a216293bc835033e211a875c1f504491bc61df802d01120f6c18590eb211e1bc437986e90e1a0cb422483f0a1d70efc0168089087e110c19690eb07e149d602c809b0c6949ce21f8443088a2d72319c059009e10a4319908e9ef70f6c1df802d1ef549c62b284f8a3af16bc26991d70b9d3d7612e8f5ca4df15947ac526d88f20ffc209526b8bfe3d3c2e8524f82e6493a934cff903850a6e14d8f92a1eb10342d14133826617e2391c5b108661c8c87a526783ae3a9a932c50724c716742125261840a019a92fc4d90a0d0bbe17b82eea4bb1afc139525b8b62174292cc5cf24af3f74137525582f206ca929c567033e09cc8c98500a03308dc80c52518f1240d2927c1d523f549362e085da9a731abc8c74ccd9a720ee4666524b88f245f2924d1991fa9491e2bf826e82fb1dac35b918e82f705f40bd863c9a4313642844d199a42346229dc6b704e514de29d85970a6d49162d685fea4870ea42ae524180de0f5a91fc2bd1fbd48f63b58cf58d6e09b2660c19d205932fe65f8cd5197a045c6694cbf997e330408c8cf4997f046c08a8cbea477067c2b38500a4731ae47ea52378e2a1cdc859c47f0965000e007800321653e662e08f98a4230abc908523588ee3d42919c0b9083148c61fe84128d1b09743464ec5885a382a74fce9f03c23b12917c1d503ae347a916d19304d948ae7088d0d01c239d2914c1db01d636fa913cceb01be336a912ce1d01c239e2911c5c32443153c2ed521f9a56038c676521d81b633b2336c66d01c2039c6d2466d9b72037470240d7839219b406b521b81c23a3a90ccd2d1c6a03746f14fad88fe3eb290bc2c10eb6485616c92138dc61e4a690c1d51a4144ae15a912aa423042c09c520f8d6e09ba906c2cd24170aac181520985e217e2903cdd719b6077c6e55205a2de3f52901c1db03ae3a92900c1db1dcd3eb61fe91ff1f5a3e9a8ffc0b9019547f602a8015039547ee11881b2800b00140e151f99f9e0b6a8fbc0a9014204e28fac2ad054547ce0b9823f038547c621080c680ff0d7c03f81c2a3df0fc4814d0290e1947b637586fea3d70f348f4c3150759062e0c581caa3cf0abc2fc506b848241aa8f2c04b0ccd478e19185a2a3c301141aa841f07351a960f786a50dae15c28efd18d0ae147761a980430a19476e2d885b31475476605980b9113d37166e28dc7085a367a8ebc76b0e8613e28eac7250241474e15585f8a3a3171430c51cf86d20e628e6c4530d8d472e2c48270a2e715f42bf9172a393) (ReplayFast.packedGroup 6 0x180c860878ea9ab110422389aea187110486154d38a8e258aa68c54711d54f0e82383f0a613111c23f857f0e7a4f0c27a9308a99f151c47850e98b6643a2a66c43d26c151ee07b947aa9971daca2453b58b7e4ed2a64d48f0d694ed606993b508c5528ea51924ca83709bca0d8434a98f075c07954c581021cc424c54c38b6e100424b90b11f8d53065ce847916b552fe035813ea66b097499a53af833e4eba3abc25d0b7e1d5aa5ec48d172d52ee07b8138a97315f43ac54b781ba38a28a5c44308ee414c2468163229552d65d69053172d52ce23f93d4a0ff123c83f54b1a55a3f167e29390a95f11fc4db547f88fe51faa56c47f08ee2d32a55c19d11cd52a67e894a7a25e09baa52c6b70ce14ed69da8434a94709b429f9194a2db042c8b654a1a726267aa4fc19f139d510e2e09442863f0c7c1b45325a64a14028b8c0b922e1527609c813b293700f406354998a0e011c0d451af87fa46baa4bc551249952562e88f4f0c01430e2d890c2878712b41e15493814e0362a48c5c50c35523e7da8462a91b058c89c4fcd9f9a49b2a45c48b29130ae495f5487a8d65216020813c9f4f10042468fa6a2ff02e48b8917ea90746fc283548184b64dc2a3fc47716a151f600c801d08194e7605c939ca87f0074a1f46058e7a1e34302547b815a04e29ccc5d123361dd405686e3273204e2a3cc485165151de2408b08a85703dca155475817245faa39c25d1f814efe22593bea8e3136428550d78b62435aa37c48b0c3951b612e827a81f7058c16e4099813203eaa26c461289a119a07dc0fb200618da7cecf9d0ba151ae03a813c8aff434435f826d0b0a15fc865515987fe45627a0c4130e361c6435f87731e8151a62d985af14552d7e2268b5ea8cf09742d98278a8cb11fc23c8b9ea8c7091c16c52ed88fe4bb2a1fc019081a50faa30d44b0541517e23b8b52a8bb124c7d6545b9c6634ac06e8de0a8b316b45c954578926123c5bb544d81ee5132892d1250841515615782a328a7051409c5451a8960a8aa27c443138d5136245936ca8970994133801ea8931744502c5b30b6228129b6d36d2881511e1668300a1a31dd48685445890211dc50b54438c46117aa20c627059a1872a1fc5a704ca137c2d1543d8a961782a1dc439084d4ce61fd858b267150e62cc841b0bb5485690a8600a86f1dd47a55435833209b2949c49725253fc624984411fe14ce699c8424a8674dc42865431948211ec50c542f9efe06a2a16c0f708cd50ae0ab8138a85306649c854278b66432a9e1c5e72785509639e94238db60b72a10c1612822049291bc43b246d507e2498fe2a83b0814139541b8d6e1c7a9dac7210e5118663118618a5870aac961862727694b4e96985790b0a466aa0cd03519eb3d643b5858919e948b62bf922ca82f02b421c9415a5fa174aa09c15d023d504633f86831f5217c4a07c58504dd50368c99128a7ff159c9ff540b880211829a5c48f2695502624084771639501e1608602a80b067c0ce88e0a80702cc0ad930aa8033ea48e553ff833e44729fec19f033a23a29fdc497091e2e0a45dc8bb173e11f446148bb88ee120c45d53f980d60d3c1eb53f79da6076c69453f5a7ea2b1c23d8ae4a7eb11dc2408ac4a7e72c9423d8b9aa7e311dc4214b938b5e16c45c952f982c24be29f7c59f05414a8e12e80b32546048a9f6c0ad231d4b4e86587550afe4b4a9f5c199129d4fa619393e7815a10929f2d19504e54f8e9f188970902230a9f1c48909062caa9efd3df0902120c44953e1891221129efcb25091222f29eec16123754f6e20193d9808e010c21250fd9fbe03dc87e53d79f524e429eac9b108ee26ca320c6410b9d4f4e160868ca7a3090c9cc53cf88022d229e6c5670e7946968d28748a7970ff45bc53c9833e067446b535da6ba17329e3c479090a2c729e2c7330ded3cfe35f8f3ea7870ffc8a950e984ba1d8487453c1892e2df294ecfa925392e1621e8b84a77f02e498b53bd83da08aa9ddc44714914e2e243938aa77310c46ad53b7833224d29dac2cd25414ece8b88418a763097493b826ca75f067447553ad892617fa9d5c47f10d51d363a68768a75309742de863c9fb70ae47ed53a7a32609ca96fd2df01954c461fe9311231d11b623685a2a74b4e7c3be53a3833e4d869b08f44a47b097491e85d0a74317942f8539f8e324a529ced17125294e6e07b811ea733055c16e46198b8218629cbc5bd0a8240fa9b5c5af26d54e5601f8078a727067c9c8c25d04d94aa615792a8a3c70c848f1525da4ba17c29c7c2ab22f54e3621e844716f94e2e9c18bb6a713067c139511da23a17c29c3c6bf04e14e167ab82108e0b01843be870507894e0e223938181764c5a9bfc03f00e54df62208898a6f70b048085379848608929bbc447262f45cc98b537588762c5a985c2c126153f767ee85cca6e702ec8b99356a6e3064c136536f833a44a29b6c59b1f214dae2a085cea6d31af435f87190be2160c20b52b3a566105a91bc493246e032a999d33317694d9e1c9803b07354a86950861c915310f445453659f0a4d8e0a582a08e8b1d1427d536184ba48f286ad0d525494d7e35b935aa6bb1dac3938f3aa6b73f54137825d13f14d6624685e722714d5e97e85d0a6ab3d0c2108423062a4d4e05f801ea6a33f742e9534f8b6e125c7a8534d82ba))) (q (q (ReplayFast.packedGroup 6 0x145c76a55a989021cf2ad3c09505b9569678085191ded568e1cf855cab4307b42af559f8d965632acec3a908e9566e15995998c4e17e2acbc0f920a5565631392f0ab27163c7c155918c4e163c8e9558f8176463a961c599258611baac6c25f0525562e2269564ab131594967558784c609e2ac2c3fd0865560e2b6926aab0317a412f863caaff1adc2f4825f267218f2abecd130a32349aabdc385084955e613182bb04f155de3b595758e2a48c2866c2ad219955ce931850ca88f434c0fa93eea4fb0d1c8d5469382e61a4c93e54238c4e511aa0ec06f07a943ae15690ea8057021c0154aa78bca2a9a7bdc04b1ef50b1e12082c6a453075c914420ba83a08262f582090416508aa0ec73d0eaa1b6c7d4941d05b955c623d8754aac71894ab15171a52a097c8b8556f889e132aab6c0bb1fa955ae25084cc9fc33f84ab4cfab1fa9436e86d85ceaacf097cab2c0b323353eee23e83ff016a10547dd8fe0aac7127426654478556511aa53d4a72a6947260b0848309651e263c491c8aac3123c3ad555f8abe3d6c29e555d89ba0cfc283555b856605bc09f5517a896545aaacc48124c1545ea8b801eaaaf137c0d28508aaab04fc09d809f227554dea9b8b02aaa7051409b5551803e041ca28531d857a4c74816554f8916446688c82daa89f122c7e3521da89e2762336c66d19fe487466e554184be5502a99c1992a6555360fe82d8954f179c2f48aa6aa970cfc2028424aa9317f475655478bea04fa785cef51e0e17f4785554582a60a8aaa1c2bb0525259e16082bd12cd550615e8292aa7f24042428902aa7b264423f89969e6b11fc25a4f339e6617f479a539982124e62a8ec4db0a125474a9dc0470a0d1d4e0168752a933167c0c19498a177006485d4e07862a007a6ddce071b76337c0708daa9c0f340467880e71c0d340606d80dd1a012e7e19083ac8153136c0544b79a7f62de42498b9e8d731ae413655399a563bac0ed8ed48203040409c81430155442e2dc910aaa6f2afc15d8a64aa6b0af416d5533a8c644bc81653cb9df63c7c2fe8f2296a74f3c9e58b52aa634e447f9910aaa5f04142385517817e041ca2a51618b5a458487752ffaa2e4bfaa96c5690425480e47e89110576247a832d52920ca23ba79bcf371a12480c74d552b848e0832a93c1992059547626d856320ba142280fd45921953ce6020901e9e6f549ca8e40a98152157a798cf391e6217f479b552985820b0c47f54958b5a5252935c5ad24d5486e696921b1c694bfe53a82c314212d2e97f8b4aa0973b5475981d71a550a5615e8fc720960a52a93c1e103aa344aa92cd2f1dde076c76c4e379d2234bc0708e36aa473d0c00f80bf0845548677d8eeb05ae3a32a8fc2bd05212d2e5a084971695547676192031a35546e1348316aa3301140634a0394d20b0c501551785820af44ff5515820a11d2543ca87092e2a22a73c6c50f1d028605080a30b4553362d694e6a46f02e491b523daa363b0c0ef8d1aa107097c12e89f69f8b461481a4ee19f8a4cba054c4db210614240d28507008e158c18a8ee1056a169c91e951d0bf218bc2bb84db0b4e170c2d1801f23ee02a40a38470a47b0c54a8c83aca10748f477082b50b4e14142bb925f21052eee4a981bd17753b8691e95191dc14e6620584709727173c81a8b92a47b0ad482dc25704493b8695382b52146136c2b18193034a069ca8a8507062a0eb4a8e8ee12a2e16ac82d468d85761a3282dd23d068e416a91eca6117a64f4c57f505ba47a4e6434682bb20b54e665168a3b13fa007c21e825f02124e6291ecae1141e533456a4ee1856a136c2b181fb254e428c0d281a72a2a141c14181930aee14440e595170b560154770951b068e258447d8937128210f491e551b83ba079c6894ee19db23b8469781db0edd468e21e91a2aa2f169ca8b5515aa2a0eaca8d951d8816007aa8dc4db0b4e15dc29395178b4609a40b591f6aa2b136c2d383ad00360c8413485a30a4e171a953c2b503ea4a9c0fa82b52a2a545ca8985a709b607d42b1951b075a0c5428382b50bf215443175517aa36136c0fa85630abe0eb418a85a70a0e0ad4a8b551baa2607d4a8cc25723814b5e96b9244aa2f17e4312854d0aed5456168950caa2707d415a951185965432953c10b254e543e0a982a4aa1b040c152550baa1a542a9f2c19f27c9543621e8b76aa17111459f550996d610fc5ca55078a8e239aa82c44b088a2d1aa81c3ff08f2523aa80d3a314c553fe9b38054a9fb16b42d98a62a833067ca0c54fb821611d2a7cc16b099d3e9624b8fa4a6570ffc99554f788f2121450b54f581a638caa79c48b255953c65a8847b161153be16082d8a9db151c48d4fa588023e92a75d1db0ba153a6157810b2939117e314845508bd116e0cf85b9223a4e4ca58825d0d7e116c2c653318d7e4cc2a47d48f0ef5539e2db85b9147948862e19220a76b10049da52218c52115491050b18b6e125c20090b10bfd53963148455234d2c86590847908f62c2a590cb53090a2c82a71c2af05a2040c15154e188aa510a9e7c3ff279d536e12e94db284d537e0698c20a9b710e4a6d8422a9bb0ae48af54db815a3f02916d22d09f5536623c83ff092e43f2a6bc33b084940c62db80d3255a40c421a50fd8ed61da43938f4d21fa118aa5dd4bb20a54ba62d692e8a183) (ReplayFast.packedGroup 6 0x468aa53c0bb2c3d3ece7a28fb31e793fb62d68feca427484c956518b83be079c6e54fb79f6e119a1e3c061078d391612f94a69b5f462c6d74d7b9af6391408c8db49d33077c0f381e51d3135f608c8d7cac9b351427a8d50ac970b0c7a8564985560a92b09c5c509c2584ab23c453224d59162a3819d25fa40d2b17c01d003609a2931c34d24c64422b15c4092c31584615682172bfb052c15354058bde3e162a396108223006c0fa826721163e1408883aca5b30d4c96c53eb83ea0ab4039822a84c30984058826ea00314442a94c498aca33d25f2c08f011a31fa5eecb63033a24e244cc5b30d5e4e4232dd40527d6274a093d001127902de2c4826c810f16940748087050e30b2043d62b010e112c22680eb01d202b405b8127049e226483b85a502de592c1458c95180e0e3c1be8c8f0de2322a127c5a70b522d5c0ce8932824f312412740b7ac56021c225844d01d603a405685a50b522fa414588992c922d02043c0eb01d2037c05685a70b4a16a4b1780b912722d8c0ce80b72c9a049c043964505ea093c5f68be10356011c0d7801d030247041aa424f80aa41d401d8c42824f17dcb23813e810f0b542d485a50b4e2d8c49c819d0bee31245f48be105ce0bd45f58087024e417c5ee95fd17c9021e5f382330b4e16a42d28b63127206745f081ab03f6044c5ec808700c6093c32d4c49a0ee41d45fe8c4f071e0df462486f1188959362d2828b183e050c616562f817258bab25c5a52c920a2cb22564982de556cb23d07717bd591664a8c8907122fa2b21d03d26d54b2e2b392caac6b05bc26548998b5258d422580b3113149a637b8173046249a2b20c1730462070ab1fc6ef0dcd58f61e68354ac770e641cd90b9879e42e2b1cc36b06ea328ab1bc5a70b4a02ec46356358b4a16a45a480bb116158ce2d990daac630b0c7d7562f8b4a16a405988a4ac5b2d842a08b66ac5725042d28b950b4e58a62a38b88ac4f10b42158ca8ac4b13842af5623833a3f129b6c14702824db2b10c4e10aea157a9bcc2bb1e7a0b640f69378ac3f121c7e0561d8b523d92b0dc0a1003d4d460568fd508724d4217fc2cd05fd586623a9617829a11ba965c19f19e9161e2c392caac2b07c47c256138aea14ca8d0cfa9234158460ce8cf4ac1f0d3421055878aea1862aa2c2c30b66151468c915d20693b260a695449d571714751c5750a6934660de95869a1f3a8c68c8d0e9d473a8c0ed81d71d553a8e75181e11d915836024804b009e33ba0b3c4ad02cd3e2616b82331f1150662d685672831582e24792449f3f16c42468f9ea3db0e8c8f6832eac1300d403a5607808a1082b02c2c304c60a42236c46d054d580e0fa814d0549580604f80a308e13f4e08d81151ad929c628b823d1fa5283657e8a7105862832955c3e7255557fe0418052abfb07b407b828f054a2a42afdc5bd037a55e2364cf3d05761b22afcd5f91d6e3bbc0ea8ed8abf357e40f181d91d8557e675281dd1d3552e62478f4d1f6a52e42ff55ef8c4e4b9e167861ca427484c8dd521f8c5211442ed4db195c24b9c5cb41179a8e36c408b8db69b0f3e1c6c389609f0f3e1c90f8956abd706740cc8974a43f15044ae4f878a8a151c5e24d879792150c5e74cdf83b6361a20dc62d0b523d8c2d486d508351ac60b386850d61196690f80ed01c238ca20dc2532bde337c20f841b2bd60b5425395f91f0e1964ae04f879f0e337aafcd5f901da038471455f9abf633aaae0d5f901da570232cc085208219643428166abf7038c68f55f99a1a038c67355f78046018aafac547109557ce05080c2abdf18b40ab8cdf083e4d160a884ca9bff0acc09d4cdfabd6055c3168cdf01d2113c26581511b7537ee00c80d899bf055c31695ef0c5a57ac0ab8cdf2ade038425b815101da36aa66fc1572ade12dc0a88cdf19a3038c6684def9bf610c46f74cf9808a030a0d8c5050361338e8a681f88837106c20f8045022657ac9a28045022e044c061809d19c633e26d9c30f07c20d7a671c0ed01c6338a67cccf901c237fa20dc41b19a7113c211441b82ae57ac08d81170c5a106c265814d19a603b46d955f184c60a4aaf7c44f099d57b602d80591add546e00e801b2a3557ae0ab862d07060e1c26746ed8dda1972af4c2b5214522fe4358845037a22faaf3c1870395031e01b80c6abcb0c6c1b450bda17a0d7c005800f03654f169e28570abc70fa41ef84b0abc3012c026827c8a3f150428f55df893a11c2907c0b9241d33d667a922d8af648b267accf50b9d577605d8487262d445e2469116abb711dc9b084f3284d57661ec83f28363011c0d850c1888243028aac0ad084527668aa8fc68e5f26e422489d88cef113422589b28933126407e86770e5d575e55482c3149157567a18420aba70eac23755d189124b3aae7c0471c0d57361e583f8a913122ca4482daab9710f4abb90eeaa6316e4a9855c98a321454789528584624a127d7c5b91f5e1d6a833c04920cd571e1f2908eab8b0f6c216908e831f07e40c7855c8a43136c2af442f8a4210bc13e55c3ab3e1b6aae0c0e11c2156fe76a82751df556f67ea95bba2de032aa37c2b928dd56e60468052ab6f16a47b1442f885e18f2adac237040613b434355b389c2434aad8c5b71f5e180aad7c5a1054556b623f9376a193166c2cc810b21f20abc86455ab9e1e)) (q (ReplayFast.packedGroup 6 0x51465e8d411a9e023c3c2400f82b2351c0078cbd038a357457c800f197a035c6a185731ab2070c0718d3e8387003c65e8331038a35740ac8d47029e41d46a78d45047a05cc14781c28ae7003c1c68cbc86631a5437c81c51aba003c65e81591a8e0e341bb83831ab2354c6a8851706c210a42168ffb1ab50a3e28b9536838b003c1c78cbc801f003c6ae838b0391003e0ac8d470ae60a3c0458d43028634fc0a38d5b028a353c198827503be145c2188a71001e0712147c57302b2351c0ef828f1aa6145c85e81c7847a353c0a2814f038d18ce27085590a6915ce8548d5b07ca0cc66a9828f86e607220e3c66f1a7d06ceaf28d548313350c06b8cbc82b30cc40ac4187838e32f20acc1cb002a01540ac965d1a7d05660bf81871a9206240ac8d43028205146a082a91a9e35341478f6f03650b1e04783dd20cd06ce6a48d451a96089c0fe88d482b3072c00a817f00aa32f40e38d5f1a8a07940f08d5d0dee352a01dc1c9197a015400a803b0396351a01dcd59039232f406b8d4301c634fc0a48d4100b204dc02a80391a8a00ec11e8173058e3574b2681d90ae606cc0ac884728e221222b9c1c9197a356402a80d71a86038c69f81491a8208f41638d5d002e144428b83691aa50f6621495c709361cc437a42c781da32f41c48d5106fa0e3c6a98d57012618ca0e3c1c70393356489e80ed0286350a0e3c1c70392350a0e3c0e11a7e071c1988d46838f0b1c0e38d5d01c234fc1bc8d53011601240a78d4f048205246a080590cc61bcc1ec83852cbe0d7a1ecc5190ae5072616381c71aba050c0a08147028a34fc6a08d5b1a9e0f646a68d4703921e14218857386f2354a0e3c5731a86050c0e3913c8ae703b40e38d58858f0fa41638d5b02a244f20e3c2c7038e351c1ec83311a7d0b1e1f383df1aa60dcc6ab41c78a2a077c11f81c71a7e050c6a1808b17b9071e11f80e11a8605040a381451a82356c6a7805904ea071c7a98691011a1b4c1638d4a87b303846a18d4d00960f640e4c08d03910f660a28d4f0482051c6ad85fd07d205046a080590cd21b5c1ec857285930b246a446f78a56094c12b81d3056208aa358c21504a51a9604790668cdf03846a143d98a220742198cdfb039507061ec830d0745035e8fe800b9a8e59646a5800b01ae354a005c1c11aba07740058d5929fe355c1c18d510616145c118805520ea00846a2964d02e60cc2005c1c11aba0e346ab837b0016354a0e0c37d1aa619ac37b93b88017002ca7f86a481af05146a78143047a051c0a08d3f1ab609d489b80d70cde3fe4358817303820754335cd4d03933dbc6a540d7a14e00361bd8d58800f012c13a80070cc619ac347800d0391001e003800901ad59860708d3eacbb038465e55c58a220d8a93ac37b01c635628f9c2330df544d602d82390cc5405e18b91348def405c6a38231009e0e441c48d591aa20c2c83a80551a8a00841c7817303aa355c1ed80952b8a49d437b8d411ff2070413a814b1a9d405e8f98d5f0a56405c0e651f3acb2352c1c48d512cba0f9c1c88d59071e423c6ab86f3012a1c341fa84a9028e356a1b2c1d506ca146437b8ff923e5597e1858d50acbb0e446ac842d2773050c69f400b86160f6c005835d028634fc0a393b8801759640058d4aacb7023c029400b8de60f6c02780950016051433182331a9d59667b78d4ca9ff14fc1ab83eb087253fab2bc03b00a9595604a83f4aca70e446ae46a59ab20e1c6a8400b80ba355402d8d49001615646af423b84761a9292ac05b24a959460ea81fd0edd54de1bb8d5297bb14540008bdca31b3d1c4b050a9828e350c0708ffb82a234fa000c00100123fea005c513046a0f6c005835f0dee1ccc854400b801608d404a83db009e46348544af983b21ac683a8d4486cb146418583e706c9149e82482d70d61148e29385229573518c8979434956b159c2b289ac8e9b112c2268b568a3f4dac3a6851e941b283455c82bb14bd29be52c8af905762ad24fdc9fb14160b0c53749fb85820af44fc499d941a0b0415e89fa92cf259c4b4897d058626724b3c96712f60aec4c64cff9d1a33fc0728e04a5ff4bfca9b563d9e8a2962536ca09058629b228fc4d30a3d367607280eb01da3672823c2ad26c91cbe33b872e90ab02cc05c88549be3411c6f883b91aad411e1df83b11aa940a60479029208d19962d38664ac4f115c64855d9997632ac28c8c64819300f406450798082169c2d49078aa4b1c2c37e83a2a40f01140645079862a58f2823c3b12bb136362d385a9002a41e25eec23f03be41c24a9c087049f169c2d28bdd049e10f45da819d12a52f762d385a50b5210ec2208bdc9b0724d44ac843d127d308e6118ca71832589c0434c6798ce145428b8cac98cf319c2898c5c9a13411c1f94cdf8b4a0a2c5f44ccf998e3adc76c81d71a5d331e66381df03b23422663ce9b03ca344a450c0b9114133166678cdf198e07746624cdf83be079c6c14ccf9b1a337c667518ba47a5492879c973033e292214ec5a3053a158a74cc19321d537461ff90f308c1344615e82c113ed343e23f8483107d341e9038d0719c2076c6e84d07a316077466c4d059a1e344474c8d051a1e344474c8d0695b328c454982bb15b14f269e489169a23343c0f181e503b23442682c1dd1a09593e2b48210ac3f0dac28351a38b62) (q (ReplayFast.packedGroup 6 0x32f600d801701852f7605c80b311452d0605c80b311352be69398af9089611345a04b5d81662332025c04b009e369a57cd27315f22e0a5a4c3f707ad2be6939844916912b3e58f856517412aa65ce945717591e2e159813e8e0b18b415990fe8cf308dc92a466f8cb233fa24cc25d2ac90a662b4870484f715a403084892709049e106908104d9033e2b68520813729345c0866f0b56111487787690e3a3e942cc859b01361a3c5ce409b819e293433781130b56166413d8a9504c60b0c14c80ad2492455c21c84210d8e0d1c5888b7d0aca049c2f2902d0ece1ad404d8f4d1fbe18041f4849908ba461a14cc5ab0b32108c212843906da0e1487794950ed215b43608feb0a6d09ee5558a4d14e219ba067ca4d0cde16ac2cd859917021e2c34780cf1516098c161829904f61d6c928878d0f1e1adc362827912660764816427b8586098c2d58599091610ac238827b01ee567c361429985862b3a067c5990b3619bc5268b810f161a3c21e90ef0ed23d3406782990eb5033e33785990b3629343c5868f0916033c14cc2c31555033e3c5859908e203dc3378b810b362934067868f155219e42cb8299263629f424293192b950a6621e94950ada43bc3b586cb04c60a640f6852095532d5c55495d7271a2b3e87792e90ed6122c365847101ee56323c5cb81019e19bc2cd8acf16ae2e6c9c6849721de4ba4aeb82af0f152b3e33c8b81149a165c2848193088a4d82484c76b0d6e50a2424cf8128511cc62b691008cf32e040678a4d0cde2b3c4248679128a16642cd868f0cf2033c5c08acf0cde14fc81a876b0d96293439889088cf316642cd866f149a2e040678acf109219e4347853f206a1dac365873115551a3e157868e959f10f42a68b56909314fc81a87690e3a16ac7d246798cf219bc29f90350ed61adc5269429139119e6337853f206a166c2cc8b81019e0ad433c868f0a9a1e2e5ab94d9173519e6337853f1702033c526859915560b0c928848b092e15345cd847101ee1e2a07ec1f7237e4252067c5ab019e1dac2e78547127a16ac2e8843d1265035613d842b0eb5033e526866f0bca044c2d586cb10922d6c56782630586033c21e83fd21de458497494950ec21da406a849709aa1b0413c823f2c0a1d940f7867901f9033e5678b5b0d9616ac81c8a4d0cde0b0c13181131e9245849749495019e0fa424c8764959f21245ad859b0b322be456789bf152a0ad43474af98b562b3c81c8b70959f1a245264a718586098c069844522c1212635b939314991cc63b282c301ee440c97447098582518a37dc43d0d211bde211837f08491bd62cc8695820a5672348c3fd06561214209468f9d9243e2344c25d241e1dac7a5466f8b8a2f02335c1f50ac515ce1d4856289375194a2f8b5c86e301c41ea433180d60d3c1ea42c9855e3f92147c5e72a0508c6062866c8103024404041c982363e220e3c14b2aa50716049909e8387010470341a3855e068a0d9c3cb00ed068e0359550831311042238ace830f00a48144159abce3fd411540d783ae05cc013965b03461a243274081846a198a01dc23107b6145cb2a870d0de61a3c846400f87b64082006c4db0a190006000907080171ef4833400783b656e2001c00f1aae001c1ee8d5b000642a465e40038006354c006800f1aae001c1ee8d5b02a234fc0a380e31a85001e0058d43000e32f401d8d4f029e020469f403b800e32f40058d430006354c0408d3f06f6054401d8d5a8103000c93a8d52800f002c6a1800700b235040a49660800f003c6ab8081000e05646a380d71aba077c0e3907081af000c6a983790391002e0078d570102001c0ac8d47001605040a28cbd1a82353c02c823d20e2076c3354081811e024c0c440078a22000c6a9800f1aae001c65e80d71a860dc41bd8d511ab212bc0018d532bca003c6ab8d551be20c34a9283f0800f001c0ac81c71a8d001e28881c90006354c0ac8d4706f20db46ae8d5103be00a4833805d0365000e0078d5702b2351c02683db000e34fc0a7814902a2050c6a78d411ab6350c11e8059095a024c33180810df61bcc3698709038a32f41f881c3085235640c38d5f0006144428b85771aba17ec1c28d51005237c48338559037a0b22001c00306be077c1858d5d070a35420c3c1c5030d070e0ac8d47000e34fc0a78d4f047a05246a08059001e355c0a18d43012605446ad804d07b6020439886630de612b40e1849a838b003c6ab83db000e34fc0a48d4100b205646a3804d0286350c049814f1a9e08f404087310cc61bcc0a88d5b051e3564214914303870d8c8a385fb0a2215dc6af4007801e355c1ed81591a8e01340e18d59038a350c04980070862356c0a9814d1a9e350411e80590cc61bcc0708cbd051f0e441c38d5d204e3542003c00f1aae07146a1809307b605646a3804d000e353c0a58d4100b20a3c19886630de60d8a198c28f001e355c0e28d43000e353c0a98d5b095a0f6c04980e1197a070c6ac81591a8e08fc11b8d5f1a920e1c1b18d510de61c341f885591be10a3e0e28d4301c232f40e18d5902b20a3c6a34007801e355c0e28d4307b6024c0708cbd038635640ac8d47047a001c147c5172ca507160078d5707b605646a3800b0282051c0a28cbd1a82356c6a7808f08621e120e1c00f1aae0f6c0ac8d47085a038c6a1800b0282) (ReplayFast.packedGroup 6 0x3cac71f56b988820e6ab3ac25d2ce95ade15a806f0459524631294908b0f15942c355bfab7e38cab5ac41f2a315ace2e185dead633abc74d85191d715abe27093218aea4c82b56d2430b3a43eab55c1e11a2d38f67958e3cad53168444b950f83ee0a9aa42c045290949960fa950ea11b0aac8464d33859e34ca0c5c59f0b3616840c5853899c7338c2b1515d869a4992892c3430a0d446e9b4826f0b0a162c88d4daf8aa20d1c22991249af71544287450b8b2e142a6b5c4df02fe142268cc2bb1a324574b39411b823636ba055c5930b2a02aa08dcd7b023604546b556a795d22bbc2468ae0ac7f0efc016830b001e58fc1974d7580ae01746ba56a588d62e7ab51c0f929855a864f4824716010d8e1f38362ad3f091c4f354ed8b9253b2b4ec44f084d40567a184249e5f0c2c80a4f2d9182515c4674f2b9e5a10c42158f2a9e5b3cb42168f2ead375a547755015809e0f9c80a56998b46225e2058409003d22365308aff05762aea445c88b112e223493f90d6ad2f10f4223893cad2b3b9c2168e20a9db2bdca768afead27133c0a384c6ad231894941814509955a3e01f81ae9d33090c74c53e189024f82b31cb5d15762bfcb318bd2ad1b55b45b0568b8bca17a455f568997662e242498bcaad0f55945b65685883e03120f7c179046e07bab41c4e503e6157a73cc0e51cf1586e15681f504514aae24380bb24b921ce04192aa90c321cc430887e89fb134c0ce84fca7834f045db5185a30a1732ae4c2ab05413d3e7a28f4f265d3ca601b961a8cbf3ca4ae48ed887bf0f7c32f5681828e1872b3fd36904dd38ee214842b1c7526a62b38565135150360ce8cc10a865032b3ec2b5119959ee20380c289fb150c27e5679ac1e167488455c381ee570a0c8c1f309ca06428b7d16f24953eee0ae84491f750a4e36587270526162c3ac5677857652a2b3ac5b324b159ce2d785450b9d34862a68d20a0870af4821546f8e6e1b6c0b1946f1fa159c67598eeb03aa3b52a37d46f0965570eae182daacdf0d0c00654f3891659ba8abc2bb04c6455c13786b70db6038c16d530ba616463c0ab86b509963d34a79566f82ae484a821c2db208640d2b36ca810aca2ac243ac87504e5555e8ed9258a4ab03e405d9254a907555ca41561f86ea587aa64c0f929923f52444c85f017627c243ac87f01762a4a439c87510c321cc44482c310c14816902924aacd70fa411a815f0d59147e2d7851eacd3120c8b25667857657c2439c2bd057621ca8adc4870176456ab32cb6d08fe2f02b31c15b1c8955a61c683d6a4ab55a492a5661951e597e05d887cacbb14341b78508a5a34b4433f56598b66288211ec23d04723b0295ecbbf257a2332b2ac19325994e2e1f4823aa7030454a9a4b65a2de09c2537c8c516c24e045e448c996ca4e2c46449fb93f629ba98fc2c3263d594e0a681410991593620084970865592e1618602ac6b0b0c3ad562ba99a16fc5324baf96f22eba01dc1dd00754eb62db93ac9ba311e46e843a5874a58aab01c2ad2c05588e2a39622abff121c86c50c5890643128a2c1db228957de1d881c0abdb18b4b1a508f87b6423a755c4e11d55575e01195feab8f10a4ae3559f825e3552abfc0572bd94dee2f2937a88b7179422d5551855e5542984c5e726114dce2439372a53f159c94f50b7811a42da680c0df1a0152ce25394b2a2b311e48ac5565890e4e0aaa9c2ab28a13f5e0218fd6aa6f030c062804522414fa60ff95f685c30b8417685f8a5a7174c3b587430eda4b4c9f48d5a8b0f120419584470b0d5496258846107d60e7c1e855038576517aa7fc6c504f153d615c8fbea9b3139c2a954a58ef64094af84d338c4e34caa38c5bd1a3151960e6914909be142281bc4932c950e6e81b925a86270e74189839aa36b153c8da546382c2484a859c163089242caa2fc2631f7d4ee62288422814f02740538422a71b054c382538588fa03e4a47517d87fe45f4a3d8462a6cb13648845319857657c408a92dca5031114a7a52758d821c4a939d5790ede3cf227dc7430e2a13ec2f79176a4ab02ec243811ea3af475c193936b0ed655fc3b451eb975a03e44674e939d2638e40708d309eaf128caf7421380c212247ab8212a39715d4855519d8aee157234fc05b0d3d458685d9280a28f12247c05143837a44f6069827c9aa7034c6a9513783ee0642881c25f04e143fe9d39128a15339dc70a80e11a25429e0698e2a9a6734cc30e509f8b6640fa846c2cd1a665102840c19d204d0bfe31382ab05fd41c62f482630ec140a61ed83f28ddb00b419686ed00c9409e3af85f10e8e1afc7fd50218ace067c3a186b71ff702dc27d4ff989a215ec7f5d19d0abd3e962b9859d2b393e2622690ee9edf46148774f538882496a7a5c43b0d213d2615e86029c0f3a6c75682751c1d220605980b91101163626985bb0b1937ee2018df18752586269ac4db0ae600348e2803f043601c2699c627028e0c021dacd35076a34ca450c0b31141369e31691d287430f8c1d04d5f827600f409c4d5d808600fc09e4d5b8eaa160427c4d59855a355e0fa93649aab00f40394d53816603c4a52918e9aa3158c8f5822a9a9f2de45e14d4d893e54ba6a5c58f0da9352600e81f89a8f111c8674d4583ea0ab41154d438e861adc8e584fa9a830cac9384d3f8b023d6267fc2b50271))))) (q (q (q (ReplayFast.packedGroup 6 0x3e52b96c34107ad5cae1a48043084d4f069a593c09fa716cc2d78a52970b40b49c889f896bf2d7c2238b849c8f043c72384730b423b22723c10f08e928364ce854520c926764ce8a0c831716540c54d7d86e60c9208bc1171fa635f472353c7a78e2c1c23d8b4c9233111c546489391262462b84c5af2eb94f86b84972d16492466b95889e922f245c2a08547123128ae525844714552d664d6848113b5218e43184830912286244bc897144e120c432483da7c22494241883c9127121c2428892952b05b45ac486b888a2a52431c863090221aab9cd739142612244325739890e12144315737ae72121cb9b4d0fae8e343c499567f84ba02ec195967ea99f533c514575d8b6216cc51c4ad3869a2b4a114c22904494ece24380bb27655c6e12e94a6a7072d9c5dc971b2706232abadc28721195d66bac889508f622e2bacc48908fa2c7ababc49d2ead47ae8f58abcaeaf052c9415755916e11ec4494b1d88fa2c72ba9c5ad0c015d462d39088ae9f06649b0574d818a000aba5c6b50d823e5aba4ca2508f6284aba3c48708fe21129d5d0650c01225e24393aa821b225c0868474a33716cc12e80b90896466aba2c33f2a455d0e242847b136152ce15a90e6a7ab52cc9ea847913915d0619e8506ae7f5984139573d926e15145b350d1807e010c09f4319863243428aec34d0a0d2b4e29f915d0a1e02fc56946478902191c9d654798c5a3d8aa3bd47928ee2d6aa3cc47f28f15cee2428b1eae732484244883eae6f121441e57298a8a2792b91c54517a15c6e5b3847f17715a5e4a8847f126d0ba6b4b972285bf0b7c1744b7fae5224da5acc49f09992d1600983532e6e2b4e29f955d0b4e141c2ce85972e3522a65a288a908822b4a5a2c447087a2dfc2a2893c95a72d642a2893291532d142a2892e8313062456e843d15a52276454889c84534dfc11457378a7e143c284973586a64382a4cc59f2931560e2459582a93352642845733968611e45b95731888a112c5a1572f866e548aad4c5652b51245e57a8545122d5cae2448b0692bf257cb9553c1a7822e6ab96c48516ad5cae4ad8545178d257e2a0854712bd063e0c78560ac33100cb0c572988fe1214492572788f6226a89ac6f322695c9669181e51d590e761a4839d006e109ab91c92f088224caa68d4d113c55c860a6847490f321dc24b8878ae3f0894b478228ac0f581c211571d890a4efab8dcfd708495c6624393beae2f4e64a4e439b88ee0e6a871c34921c55c56226844517015c4e11986aca9931004a645711866a0f42109c5690425532623e94c8ae1f11f4b514fe7890e3f9ab86c48708f222da897d02d225e413287ec497080210f423c90fd24b55c2e05f9014ae13120423f8b06a7374e6c8fa5103815a440a5b2c3fd01762d9420a57078926110493557058e763f8aa23c2ad288d4ef60c993bc85270b0cab0848f01f20a4c3c6441b8d423cf208fc11f0836048ab81c3ab0ab95c0615a96ff80de04eab66c44b2d9957c60698263058657c47df4f4f85863d348128f4f0eb556c606995b0abe31b0c7d786cb1e9f122c7a795f0a46b123c91a55ed81a6125c7d74f4f81ee499a3b3c2c301f23d3c2798766a687055c67f4f4f81f211f4af646798586098c2d68f4f1e8a4d0c3b587690eea44b436586c10dc60fa4b028279209a024433c55ed8ef640943b2538da71a57b2b7ec483207d0e6e220839aa3af134c2d791d6a3ab4754233543b82c64d0a6a9c15d0886354a73ac327015a50ea67dc1b51d553336b00953699970ab47f243b5ab820ed473a80e51c010ed6ae08cfa87630ed466683b1077e332a707ce211c1e07846764705850e1c12b7dd6db02795be61438306adef0a1c80d56f588f6432a9e8d391231e064c05693d0ade71144a21541b8b7e506ab78c5c12d2147e615d816323f2517ab3bc25f2ced3e7e23b8f9ea7a344ac9e896b684570ad411554538296514ab77d40521014b0e24e92c2a58b4b1494a56ed82b60b721cdc48d07355bae24e90faa9f31894a7c523982b602cc91c4def9bde36b2b74c06f225649c60a0813ca34b0b640f682432381454e8a9857d2195161e242832b0b0e15ec2be91a524e14c060ce84d304ba4ea4980528fa3264a3ab73c4f709e24c32b72c2b500de507409e839f2859557e270955e845701bc11556e3ac263e348e55265855a4992969c5ed0bd6150496953ef83ea4fbc335516d855e042c8b683ab28a146e61a991dd084901e603c91b9007e003214fd6e3053e5672b71c3a90ae61584270906eaba70ea40a58472a267225cae9801e8aab12742ce859708de155489956e18aea56ca899c49d2265033e0f680cea5874b0ca2056df8aea4742b6ec49d0c4a132ab6dc141027d3d862f38f608193032400f8f432db30cec2104cc9ab3e04bc06180c501461b1a1dac3b519915b5e15990a290e708fc43956d586160cb2b69c19326c15b467878ed50a323c8ab67c5651e55406e31682b320355b3605c92489a773afc69d81d71dbd5b2e0ea8be2ad930a1c17e56c7850e508a8bec47f091e45f2b62c5a70da95b0e2f3903e9b97372c66d81d71b7d5b062d49088a837034c12e941aa96f52dc6ea56bf99d2075467356bd83ae384a90fd21f08a2166421156bb88b20eb26fec05d00b237f2ab8c25d2739553615d954d1e793cae2f395709c7f) (ReplayFast.packedGroup 6 0x2d8ac08d111070a4452c07c5f5099a0e2c265580d86924442c05c55f0ac2138c1d65809829e054430e5807829660160a6861cb00715a459c552f894654ba53cca7914f560069f5803d1a895ffe9368b08a1eb2ecc2b28b28862f0c5c87a4b358c220eb42ae4ab5956a2cd26a4d0851a92007ab81d0852e06007abfec57b0e895fee269851caff3159c4f25573aae6121c23c88b8af675ecc1e857f788c2502c1ff8b42afeb3d6cb1057f38ace25dabf8d7df0ace5352b33cab10ace26227d2d6671f4a3cf27d0c38b070a3e82515c5af0b6628aabf7ca29090a286a8afc2630576457ab75c49d2dd6574cbd154c1955611fc547547fa8fe5302bf6c9990ace2bdabf5c16302b6230aaf1c48b21bd3446af1849524d52abe2b285f094db2abc6888a6cafd315942b389a49f4b07b407b8fa4966b2cd42b489e2afcf0cf400f56ad891615b4b5657e58292053c15157e3808a00f45a457e189c2157c7ad8534abfb57f41505509aa0a54225d7cbaf13cd5f7e2b389d6afbb0e0426757db81d6348a4f7c9ef05860b0453349ef93de0af450057d9866a0e9c1fb83d0afaf042c20483ab08e952d6a5a8bc0a777427c9dd57d5afa22f22be9c4e31a9335249124aaf955e2bcc15d8a50a9ff16e430094ff0f1d2d562f285e716a95f36be685650ace267a18dc31b23395f462b28b38af9f0c941b3919caf9b26d42b48b06ac5b58b45b54a0394060af416089f0af873d6c29b575daeba3beabdac5e915795e5e0698b94ad672c6450a82c115855aae2418b1a8a031404894832b166d2a962f385e9154954b62f385e9153d52de2f385e9154548be5948447161141468288ba4a0cf12948335225874e158a833cb791e3d3c561958b6a9e1f0bec6ff4d4f9352277c2b48b30975f159c5e44b7996f2353c5d7848d17313b1e2d98d469bef38c477c82751da534f66fb97971a7932fe030952c822f045c65f4e2fa456075c9124cd999ae075466c411b95622f2c52a8a711711045e08d81d7022d364eaf3927b0a41359631596b290e736446c980e51c5e35944398e389b27364c78788731e45364676a80e51c291a96352906701063642289c5130a2a145c78a45139d9e144c76d4ea99e3a3c241df8d969d4315dc2af4e97a10a157a721ce971a7a03847214d0d9d4248bc68681db1d513a8676396ab1d41515ea2b81db296d515e6e780dd1c392aa6a2b8aa8ae93053c0a89282a97b034c5274aa997022f0424b8aa8a8af515ca5e8aa8ae77094c183557396a211f445154f1ae7653c245ac48108f6122445a4a7994f2123453e485782d6357a429c853091211ec42b485390a611f44d14a7f94fe122443d5541ae1a2d3423e889e912311f423d8890908b211423e8944a70355049c08fd49ab75ed46ad54f7a9ee5d22a22d7c32ae550c6a22943093ef27c44fb89f90b0e27ba9ddd3bb14515f2ea7e85ceaf935df495757c78b9e356e3b5876d0e86356abe2c5e9213d5f0e0d39014adcb492c93680ad2dc95f060c997a6a95b120481f488b8bde222a5cdc19326f12d5e5ab94ad08f22e6abdfd4532aa15ef65cd847d11795eee4dd942912755ee620093a8af6f0aecb3381152c655ed61939110aeaf1714bab85a2af6757941ca41f184ca07c482357b1a37e1432bd7c48d2a495d0eba1899ea71706dc9c557ad833a4e42bd5c15b28115ea612389c4af4f095cb5b57a5abce0892870c0c1017e4382bd1c59925055e860ed8ee2a68703dc9a1502fa68240bc885579fa59625b2b93c481213d040606c80a50201223eb93888ea81322140b188c0a69b50240ad934d15d5161e22385869a3316bc68c562b8b6258aab26c5b72c994fa604193e89a7f15e469f4f9f88823e7a0b3c09302cd5d5e2cd97569f6318b47d853ef855a4fbaba0c4dd2e8135d602c8d74a9af1014a6b552588ee549206ac5b701a91a4e0268692abb7179caed49d98bca276214cc4890531351e23f8d4687bf08d41ef445b8ace116a7bdc0891ef534fe2f58d3e893316cc24c51f3812247ca1ecc3e507b1149e0488526a50b076c94251878bd2461aa04c88302c622f29bec0b310d9227644e844726f94fcea0493f2aeaf1684bab95deaf3b01141aa579b82d604e2bccca4d08fe28b2bcbc0dd1c855e5623b8483116d5c2e428848312e52d5ea568b56aabb0b0ca2f4b458a7e0d1caae8b452e16007a8cdc5c92f1e466abc9cab70a822ac2bc8c90d0a8e2ac2bc7c44f2f1b0a1c9c656e5864e5b92bc5c1432501537606994dc89d313a413657898bea0892b9dc4792e755c8eb918962a3375d548cd9772ae3b5c7450f57879252151459b5729ae52239ab14d6291281029e05380d8af0b053c0a18300af072e242a08b8ea70b100424b9384af03112c516575596c2151c49b48f38b6623ca58ed75509122c72bbfcb8f0a8a2502bbeca4d088e28b2582c8cb0a822312445d27f1116122423e8b04aef729542a08a5aae4f11dc448488b8bda49fcb93888aaef32924241886c908f211c2448926aeef286c244886caeeb212c2a288caaec35d8447d577394aa5dc62a388faaa6f027ca9b576f92a25db62208940aed7113c2e284a12d215da62268bb2aecf5d9c451848316b55d9e23f848711815d9621e8b88aec716c42d98a36aec3151452d4ad9951e2b6415e8a02aebf09744fe575d9c56039469157478296)) (q (ReplayFast.packedGroup 6 0x5f72067d827019d244631395b685d31204967419586960ce4aa840d789b63ab499040cf819e5c7451640cfb04e244406781951366172417480d693674da4488985b0b66173c95381950b4e3e0c4d94a8992a212044944911801a0d1cc2d85b31222033c2e7876d001a4a1c0ca85c9050660a45bf8755070a0ba46494911a6d224444a6c2b30b4e5662488c91130b616cc2e7876d032a60a44a64911b0b64da40ca89110b66173c4d9c76b0d964bb2488c2b3001a042cbeb948528965aa434740cf819e169c9b482b5211206542d9985b0b924a9c36a85cf19fe244248fd2d92e8924463b48f4d05a6136c006928703f6139c1418d93122254a49d5856d0aba3dac1c4891e929b25247958928819f4da4943800d203e4da42d3947919fe26cc0ca985b151209742d985cf0ed21b047a6876b0d961db4c14894d2a52033c06a89049513616c9b48cff032a2a242d985cf0eda60a44a694f1259d33fe943800d19fe616c0ca85b326d2173c3b586cb001a275c97649b39366169c9b485c928f2035a976c963019e2432817c2870cd926ce9b49287001a26cc80fc381070a53e24d9d3690b4e51e4c2d89b3151216cc2e687750dc61da4360876b0d961adc81792ed27212a260068353067e0abc54497bf083e548a544c4db30bd26ce544800d064e4a1cc2d85b30b9a1dac38a89b305f25144a7885e50ad2153480f4a89801a4a1c5448cff8c4a127467f4d11a4622a62544d85b0b6617343b586b726d2169ca3c800d13ae1dd437187690d962a249c886c1205e3d3c688502f84ba29cc8178abc95134da4c2d85b30b9a1dac35b800d13ae0c9c365819530522a24a9f80cf2f76121449652ed819e3446580954d13d1033e8c480cf2c0933fe1c08385098d275e157810b290a5aa46a64195b04e06524d9d7ff163d0be65d6926d16d90b7e551926d151d06560ca82df1e8e00349b48195250e364cc2d85b3056a439c2e7876b0d6e169c2e480d707120be44d993ed19fd26ce1c483850292343417b82e12b7d0be617d82f91e6d0b7e2d385c90daa5414c3a41958b924a1c6c98195050661620cac2df0b924da4c3d800d30b60acc2d985a70bf2189c2e7876b0d6e1b2c38a942913ae26cca6a819493af0c9c4cf89a512fe26b497680ad0eca03dca4341958b66173c3b586b728521dcc39d86cb136612044f489891a223f148c49605032a551411d49b393ae26cc242987885bf17249b4987b001a0c9c9438d9330b6169c7a3987d05be61cac3ec5b30b9a3f743b5871528a326dc93689ce85bf0abcbeb810b290a514416f82e107123cdac3dc5a728f261cac3cd2cf13b561de2e4978eb0eb035cc39c283250e364cc2c5315858655828b9c0bb22e64c542e6540f8176491a9b4d87330b60034c139739145a4a1c2a68a5b0b5e21bc05d832726d261a40209756a6d3491c9b4940eb0e7616c2d985cf0ed61adc006982704ba61b4a1a986f008261c65ee9868b0df26dcac7885ab0db24dcac7884ab0d7169c7c14fdd8b663f74a1448638b9e1dac35b9429286a218c2c2903e93af5d5ca1489d69dd73acc69581e11dd561a692c8d3904be27f2989d18f04de4c4c516488b8b92222ac33c2ad03ea3542020d3eb0082351206bc1fb250e0034273838507020e241418d931d663b5478c80d71a55617e132985e929b24b4795894cb0cb066444c529b8af24a6ac31c3a92339618642d919112ed3ab62948f8d2201247e6918ecb1df2035c75649118eea1b8c3b586cb11fa24449bc891eb0bf4a1c6c9913694ff15942b3896a935340d43b485ad0bca26a46a7903e93532c7453f88931e9e5dda471c9a911c561762d685e5206a40fc3b588e3279a159446c585b8a7e4a1ac2cd287001a0e2412c8f36a83f110ca0f585786562702471c8e30ad2249ac2ac055199d611ec238988b0a707cc6a854afa95e275ab4fd69f12c155a62f48a8e92570e1c495521da19e487268ec5750a4124ae83b956891d30e241eb484d909a24ac03088e89a2b3a7c68a81d51a395a7eb4f8afeb0a314fc7558f868c6717142ba8632b09f25244a090c312a1613658a85691389612eaf38e1ca3a317142ba91d102a6186ac24cb090ad226dac23c5691501611627085c50aea58948e58f8d0a79610ec2192aeb07f61040de983e97232e444ab5843945640fa9bacb2b26ea2c2a8b4c5b304c645a2c20cb370aca2f12b12c5752bce5892c1fd83114a960f60de8aa0b07707b4c1cc39f21155d5e4bb8569143d155620185552ead21ae226886a91e716c447946338a4244042a695e70c6560de0cd8744b06b0ea4ace84730b3a182c92158338e261b0413e58318aca287ac17c16107352e462b2892894bb2e4451e85bb14b92e462de85bf172160b64e38061162d2c4e2b38569162560ae0e78d931ad560a647385691251609e1a3800ca19f113422289be9a83111449f4a898b9a433c3b585e90b061c54209890294f7179c2f489828b03173c81f876b0bce16042f4952d0e862a246a08a7a918725044a48f3b12a1229646188a5087622c2c12c3f90725608e29f9094af7b600c4f35795af2a5ef2c10c3f70759607e312981d89425b7abfad7f51d555f7ebef8bb2b03723342418bbeaa872aac5779543149960660a995209e2b3c5459c5817a27e158ac0ad289062a422ac09c9b9161601844525333a666) (q (ReplayFast.packedGroup 6 0x211e148807705d216042c3c19d113116061588627019e3f9491d8bb285d301dc14880cf05d22e4441a82b10c4e29fcb9b88f30b921604423849d2dbe154a174c0cf05d2161c8ed85cf0ed6067435b902d2cda3e12423d03f17ae17e22c3c0770562161c14842e9819e0a4403b88352ec6173c3b58a7f0d6e224c6a1916505d120d615885878c4e155616682ff83ea580c950407780ee033c17f8d4f1f0a20f496588e111a623642d98d390b0e173c42380ad1ab6236a17fc0770522033c17f8d4f106a218c46f85a90aaa4b2c42988d491bf5cdc96588d591aa5f144694835819e353c17f807710c64b2c46a88e511b220d42f484892c85218e0678d4f1f0a01da42cc25d04be23b2423d2cb207e179c46f42ff8b920a4412982fe80ef033c03b976312ae353c43189de85ff0a1c17f4077819e353c42c80771216211c2f4903f0b6224fa03bc2910c4e607406785c90aa6033c4ef8b31118a066403080771b0121660678d4f05220b349618b1d11d63f4c42c96c3128d216614882ab019e5b0442c48eb8aea524242cca5513be5cc47ee42e990f62a3454b843d22e50a46067885905d20a4449385e51242151c475951327622494544893091d70ba44908547019e216449385e505221724475883d27622494498d26112812486067885905d2249c14889312a262482498c5c9019e216417488eb052224865d98ab12ee60b0c860962891d707d49f580171b0e13849a582cb021e5922148c2e910b2033c2e48a7f11d6249c2f282910a8e5dcc49b884b17225c6a475c53f0daa5bdc2c9858f0b22361c5898d4d0ac63e341d68539003a072a148c85905d229fc067889311d6253c5c885ad14fe07ec2a28ab11a865dcc5b088c504be1ad416180bb1e9a1b048128fdf0522519c9c5931e836f06dc11d48eb90b20ba453f862d0a7e033c2e493eb3002005c6c384e12a0a47641438d592696378454a837303150ba647582e912423e144b149218aca2cea475c2e9019e2f2a174c931019e24849d888eb05d23d3c49448eb9262248447589259556588c4a84921819e2cc44928481124224c447590350ed2033c49a92ce924b23ac0678bb2924324c447585ad0bca033c53b93b114fa24846a3892494fb033c9d885ad0bca52b42f290350ed62ad4ac49405126529de47580cf27c22ecc59885ad16c2111c967968917123e741de95ca926329dca89885891d729dcc3b80cf14fa35049d88a770b5a2164498892111d65b3448048eba06a1dac0ce88ea92631b542c990350eda1dac2f28ab51a9a24c26a0ca7710b2033c36a85931a9a4f1c8a34a7d94ee29f442c49319f0a3cac4984a7d8daa16546a0492594fa588c4924ab5890a468a53bc0cf14ee2ad49b49315276315947a78b90a6d34f7c96790f5089a16b4b36956711894bd60fa93eb0082600400b91112696167c8234ab594ee40d43b586b710b2033c55a92f526294d2e1d6866aa62b4b3c7c2883ca5eb2e44bd69830956b16b42f280cf27be4bd481f80cf21ea0104c0091112696494455a92d6a5eb4f7c2d685e5207e43d491dc8c52aca2d8253bc85914fe29da8c9c489109529de067919314ee2f74b2251a38aca1cf28c9c0cf1126451e9df8b609e9f588c5404d43acda5a344624a779722350a490ca772c4624826a1cf852e6e4b3a518c5b3146135068758d452c222c925acc5ad15462a3c97a887c964b07d40819648962705bc158821702761c160a58704956b0ae42b6944694ff16a436a49359e9a43d4b368a551e9e295498a8ba091c734fcbfe903e90b3033c42c88e3124f534c5e548e38bca24b44718547124e2a249ff9772924f151c2e4977312524ffc24284892eaa5e3c42548e3926a238cbb48d43256229fc240892694ff43bc6a192b10ed6120435b94f891c7238c2b48b1314362c944d3c4412e9d24d62f285c91a9e269cbc78a7f126a249c8d1893e94ff0664bb9973126c1269e2f289a711ee211c6a09426934f5dcc4628b31228e50a24a7d731256124b6a8389de90b32164067892d129e238ca9494190bca238446c972711a5253e0678859125a253c55a819d259634fc5ac9026929f033c42c892d206a1dac35b8a7f0bca5bba496c92d129e54a2496d581206a1dac35b892d29f2269a496d0350ed61adc2d685e5125a15a4a56865b272229226a1c65b26c22922496c9d3090254fa475c0b91a85216642c80cf11d654a42e4978f276123aeacc893b11d6256c49688fd06564da48c9923aab33238c2f290350ed65664a0c88d911b6121439e5599924e24d4242985cab032964c3289e290b321640678bcb13534b2c4f44859ab021724bc78859019e50642d489a890b340d43b586b7019e566481a87690d8218b42e48975134e09746a78859056605bc14389c129ea0c0242cd5d110b156060679581283240d43b586b729f215a496794292fdd560681a876b0d6e5604accca7f1f0956064da89a7090a54fe6a792ceaa5323ac965895a929f253c493848130b953e6a148a1aa763238c81a876b0d6e4ec481088352322234a4d4cda713514ec681a876b0d6e4b3cbbb919127614eae4ba9545130d4da6475939312b529febd68a7ea64358bc8f152ed83323a92870c56d2b45407e1fe95809d5b1574b5286209b931674870842499ff0304b7d4ce19b92375c0f08ce096ff15a44f449b3870a) (ReplayFast.packedGroup 6 0xbe62e486370aaa0e7443482931bf623e42528aa9154e0b7c17c8bad23d62f048618b9685f30d04b8a84e1219649ac97484f109e615b47998ebb0abe086c1eb8ff525810b7e2a08bd114b62e9c55b876711950a4e2e486370aaa151c1ce886911aa043414981f50596592407b984e85275d9c2a382df2efa2d7c425829312910b7e55385d121961dac27884f30e2a0be47b782de821b138446d83a9074a15cc0f9810d003d23562a0938290d30ac43168a7f10d217e21cec555073a139c31385c923a2361a427c4e707523d1c8e58a76873b0e744278bc1172e1104506484f873a155431b884f1bf623e4b8a90ef25621dac2b384f30d6e4e444bb484f8aaa151c46a88f3109d23562aa85470bca5d9c46a97f12efa1d547d4986c91e75a1c5e048d5a1de4ac43b585670d6e61bc4bb439d8c6e155429f88d507ee0d042278b49073a01c246ac5550a8e23cc489884f13d2298c5b69505172e067c12e88d4922718dc49295730bca244c3b5950521dd24966d385910b2643ec92195052b0523ce4799505141923ce31b83f70bca23ccab98b5912261dac3c690ef08725e0488682c3289d244e35b93cd30c1210e2d885b3122625ba2aac843124a15542d48f8314c622640ce89628aab249415889290c4e15548ed98709253210c494893317822db4ab288ce92671b542ca88449253210c5b694fd119e02ecc344925a59625dca558898924316cc0598d38849b27544b989bf049a2722489c19f0ace48b2480c62d055617e42c7859511ff3e440a6944091fb4b2c4bd48ef8e7a45440cf8a7a91b701b41a291c4912f582c87091c2853f0ea433593ef0b3a0a7a422c2cb2199210e42190350ed61adc44b88db11de5eb4422848327e123e647c847708fa230247ccb9d090622e2477c8db112e40d43b586b70b5a1794967889904ba5eb427688ef0ec123c62008a9891df2524200894085272494149890c91b7225c42188db206a1da47a6876b0e4e16b4522886f149a582c247856d1f8e0ae4a238a3b2b2e27f246dc8db28325c2a46dd0350ed6179446d48978c6e40d43b48f4d0ed61b2c35b85ad075223bc44b840321be567424580f71f8e4b5c15c856d288e15840f6829713fa5eb4486489791de210c81a876b0d6e225c47897ad1a1d23c644b8637075240d43b587150d6e23c42ce866b10a23d1cb30931291e340d43b48f4d0ed61b2c2d6959d21f603dc24587651f8e4b5c15c856d288e2aac43e9565151d225e44b886f145a5df48b948ef8c6e210c6fd88ef2ece40d43b586b70bca4f34c3748efa06a1dac2f2889711b74f344bb48d79392260cb2589bc9087210c36a8a7f0b9221a614380c517ba305a428d0350ed61b2c8c496050ada568241fc4e7259620fa421d0351083251c3b5483f90a249dc44c463789ce18da41dc44d096920e60c98cf50d172264c1846378d16151c31b89288d1700440c988990022064cc188cf48c6f18dc2c0868b0c6e12242b28011106f064cbb989270bca44723c1c25f2ebd1a2eafa86368c730e7c8e146378022064c624458784ca248224cc39f03da158a06acf4d0d820352194ca3721822922008c0cf00220ca452a84991711147e3b587750d6e1b2c37193808a3b1724b988a6e8653004406788c4860b0cac20b42e98db61b7494d873c84d743347ed90ea84c302ec13984f72565057e55a893f1cea4aba008c0110a8e161c0af41a18d6e5eb20afd8311f0903fe0f6951e8023004449440b1a6f22402008c077019e15940088541232653b442588fb12ba0ba44b187bd0f76057a008c565019e03fc67a80112e6e122441b927725ea20e415d884101a645a2008c56501fe33d40cb81a1259601dc2e48283259e2ad449f832706560ca427780ad04d6098400885b3213e173c2f385e917aa1da436095e101620c14888969d12890c1648189331276236c31290dc802302b40d088fd11e24444b4e9845002223e2130c83f106e444484f85e7108503fe03b88ef00ee20ec24485652596427c54e88d70bd2244c97a88fe816316cc2e787750dc61dac35b867d04c24be48638fc90c7218dc15f86b3200603fc34590c4802302b40cb92cb0b5e4dacb21876b0ee21dd42f385e90cfa1d44371878310d2058405890c71f921a4c28f851d009e0f9c31c8011060a1be483596b906b921a6432911110d11e0e2f485e712e6289c97a8a7c82bf17949bd82c11ed2057c7f68783046a0fa48ef4ab5af8e15ec2bc916a953b12242b2967e849b134cbdc41bf837e093254ac5e50ea92a2e96590ce94fb2a748888a8a94ef1504bbd93a313c922f645e91911491276e96589da941b54044f4494f8aca48ba24cc4450931251e35b902130c124fe92385790b0a496249ac0b9258924c6312956a9243139489b488f916a223a086c0130219242e15a96e8912311dc44848f38c5a2a52476c4e3244923ae20296d88ecf179c3b348e58b6e40da470c5fb1419237e23e91d4819300f406442098bde082246ac48716c9224e01e8cc8853f0a7cae94863999a4452148c2b30c4e5be203bc291059e01da429c2872bf1211e2c78f5680ef172414880cf0b0201dc31382b302d2416241ed3bb255d16062e48d8705d35894c28407780ee0a4406782e90b0220f45c88835108e17a4486484791e640fa2c0c29100ee0ba42c0819d1a7e50144239831204d)))) (q (q (ReplayFast.packedGroup 6 0xdd4bf0486b843e0a440af80c1017e1a54842903b015a13dc46d84211bf6129446a815502520f5c1c5837310d623c62b68aa925ad21aebe1855e8d2b087cbe9829102be030405f801f210a02b42d482b30bf2236c27b85c909ce1a54201841d094a2354435857711e121ae991886a91e3154c79846958b92171c13087690ed6338c8a783a91d2e23542b692d720421a5246dc2cb057213dc0af821f0566054ca2980ad0f1209843b586b70d962354928902109aa41fc4c248d5acea23f227bc2911222057a148c15f043e13dc14881690566189c0378dff02962352148c15f02d2057c27b82530b920a4246ad2f1300913de0af816909ed21862a98c9484c340d42e985cf0b660982382c6371fad13de0af821f09ee1c142e48f4710c121a61c2838b24812186895806f1bfe027ca8c8149018e0a1c9208e3707161964746484f91fa276c76392cb137521160a9814b2e2d13de0af816909ee1724143825305960bf227bc15f02d213da420c297131113de2e4828709ee094c17e483f8566139427181a32aa220fc022813e907f1394271859f2b92068c2ad83d48ebb0ea4a7d472f8b921cba34ac5e520fe09322bdc3a91c8d13de10f870502be0acc27b81532ba617242bd44f78e0a1384a2c85cf0ed6057c10f82b309ee167434a457b8af61cbe965872e8af7057c2e9876b0e2a1c9c96593d50af645943ae478987521d9e082847289ef3d1ca2c815f0e4e1c5496593d50eba46148b284f728a11d764c18985131a45f44c0470582be087c2e4875d00de05bc3828dfe8ebb057c2e4868a8e870a1c64a4723afe65eb4473468b8c5a0acc0b782872e7515ee27396672fe621444f4421f82be15ec48880770326087c39185d30ed61adc03b81930e861a2c7fd421f8af6057c488815f09ce0a4c03b85c9043d15ee03b81930af61d743458f590b5a59623aec56529fa3d622bdc57b0b12408a391c94f19e918de00e92f2843f05bc15982872aaa087c80d44d59faa51ecac6439d873a554222dc10b22da0304a42911085bf0e041c58420852706ac03b426194a2110451f42498ace60da0cbc75d2d5a1e220afc15f09ce065c2e4824904c25b846c3426184c218dc0af819704920a4c29f82df08375884af38eaa85bf15042738b0513ca106c5d3429389ce5bac1d4829f2396213c53b8439224509260af84e7032e151c2a0863729fa0a4c16f826104ba09242aa819327221ad436095e1124e07ec12e82c127a63b84a5886b90ada08d41f480912b6620bc35642498492233c4f48bad0837179c23e93fe8493151c2a084e7049224b416085e504ba4e4c9d193ff0d6a11f406a8b7684930b0412e87a91172216c9c9819f08b61ad49e98ee129621354360824907d247ec13c42df8526057c0cb863707520a7c6fd82df0836233c5b68fe7172d106e12e85e5083642ac2b6932f1dc21e340cf86b730dd106e2a084e7160a5fe4a538b6685bf18dc0af84e71bf6065c14f897710de298ca678567033e1794955429382be139c14994ec832f09842d9815f0a7e18dc149819705be58848e58eab2c2607b41d4981f036a0d5c20d87230ece3cf48b195788ecf2a8c54c982f15551c8e43e88af118211047d9441b95c22ba4b538aef0802110439142df8a82139c48b8b050ece2ada0cbc2610b66057c27382930c6e065c16f84e108365e443b3c2bb2471106e5398b010ece0b0c57492430ae615b40f692b885bf0a4c0cb826102be150431b84e7122e2adc16f8fa507521b34b0c8fa92b1e2d9a130d77102bd065eafa815f8c6e065c0af8899032615542d988410b9d065e0af85b30b9e1dac36581972cea226412e841b05260984a5b883f0ec213b4269903f08fa23e4c0f8ba6907f20fcbdb88f1154520fe574840115c109860af85b30b9e1dcc39d876b0d962264b3a8197083618dc14996eb0752472c130883f2f6e59845558a99156e100cb7e844125a520fe539966915dd098631b96eb0d96067412e85b30bd613b43b083fb21f6567424580f72a86246c22691c8832f057c2d982930b9e4b2c44c876b033a065c36582608a3f59d415d916901b658ca130c5b3110a21f479e82bb2c6641a4320415fa596106c31b883f10de098467a81930a3e15544b885e708fa503c965896d12e2179c0af451fa59618dcb75851f053e5c2a28fd2cb127e2ad405680bb064e444414f896c84c30a4c965886f0c6e17bc50789770a3e0ab4b708a4514b64dac3b586b70e2a098451696c1149a05841cd8a3a907f476c43787830166496228fc86f2dd60ea452691db147655940b08441145a578c7cd441b8c6e106c28f883f1132064c2aa89a8907f106c28f85b30526173c3b486c104ba578496587750dc63d343b586b70c6e2264bd681930aaa20fc4cc87cf255a53bc997966b2375155615681f521d63514476806d28965844a30451f94c60a4c20d92cb10de283c81a876b0eea1adc3718977016609bc139825b032609aa20dc51f12420a4c2d985cf0eea1b8c3b586cb11320674430888505b60b64048841b10f9147ebe5855510de27f428f8a628aab0a4c50744f39a8a09ac036944a874b25cc8e18970873b07dca3042f98b5a16cc47e4293a3b615542e4839d056221a414986271fca474446a42938c6e0e7414985a906820be40fa88ed108a16842cd8267289610940368fd71a89) (ReplayFast.packedGroup 6 0x389c6b186f11c45289e75f8ef303aa3b7a501c0e3140526a64d4842d1c1a5af46754a0d9c7638fa501ce811afe39f43788e7e93d3419490149db92822746bd48ae0939b341c4e689d101be03ac67581dd19d12746a2b8d1703ba347a4e6cd3d01be03ac67949bb828a47d24dcd1e3075926a668a8ea693332aa490c498d8bea49c4aa34985819e0d342874983a4c6033a4c0d57b084525ee76783e51dad25764ab824713bd253e21c938d15f1251e4948925232d1a7e2a6831b06d105e60bc82370d3d24ee1a38dc90a0d24a626f81a50a1924962ce92d91e8524862d286231ec9245e1d4951c92270d1c8cb48fd89b6618a478c32711e123ce2f293a491e3064c00648ef89b600341d4981691d3136c75048d78806235a46dc56d11a9235e2d493db285d235626d9242918717942f38b7a916b17942f38ba491235cd46e445038a0637223c9c7930c05223e7d581248e6b414c39a911690d72efc23f8b6a90bb26e405d885c843f159c10f485181963f2ca0f484f95de11fc56a4843833e52aa420c56711cd20fe65e94d6906f0304a4284248ebb113c89397e305f11d16060980c8e5f2efc2408b388e470e9ca0e470f91d6548c1a780c1084d1bb656b847f15e119e645a8678843f179410f4685822a414a10fc19f043d19e644788912d55148e0f984f6868b01a467f406d80da0d145a444cd973e158a25cd72f2ba90be6363967b224d09861d39710832f1adc36584d48003065c1fb800108720be40cb815f04c20be42e4815502be000414493f90872029c02a866e87e301ac97142f9aa0a00020b3c06b25c100060cb815502be139c00082b500de5e9c5a4834125160be2000c19702be0004227816704c30d04893812f169100060cb815f02d600040b3c5c902aa0a2412c819709ce098479083f702ce41dc474416783563acc7468d2b1dd64f240709521029e38ca000c19702be059c0b5800082cf0fdc0cb40018b920554144819702be098400085f5125613340a88e3712560a241c28b49026a19b2000c4e7035617240aa828904b2065c0af83af02ce0e14000806b1691059e25381131dde32547488f1d1d6e02442fc84b902cd00061f8819702be0554bec85c9051209647d08379070a0e445a48679099a17cc342839d28965f94a2985d30eea1b8c15c851109ce06ac2e481550512526c7bb80190a46072c79b86ed24363a4c85483e900023a9416c93c88003024411a8001217a349a376c1ab1ce60b6c9e446858b920554144815f0d0a04e40a4866c8d0b210c05698688cf3054425c85f919be30b40708c1e87e3139c0d585c902aa0a2412c8197094e057c1d781130aa619e47778e911e3a3adc25c809502cf3c941ee83f10e161c3c32a86850056059c6cb82d720ee3bfc0a78e368d1707cc1154679832e0fdc0aa85c9050a13342fc815109ce30b460f80e117d229dc1c88c94832f05540af84e7032e19e4bb997150e4519e60cb971504c1147e1d3801e832f05540af85c909ce065cb8a97a70c6e4a2c03782b5050a0ebc089851f081e58741a0862f283a490433c857519fe5894b4192c126a919e62a983691e42365c7848f13071a0c2c69780830dd9147e15a82f9a2765bea126d0552bad065e0cb8dfb02aa057c0cb8a8b0b92139c12682af059218bc17c8553239615d4b1085c502060b441d381f70c42051c0d1813a85f305542e485d30ed61adc33c84e703560a1464b8eb7255e196c23b949e849b05542e485d30ed61adc33c84e703561c9c142824d11de144428f92cb280a0be228fc4e104b258948e585750b8a0e7c14896711185065e0cb85ef0eb9065e34581550b921cbc14287450e5e174c3b586cb02be065c34a88430a3e33d2345c1550b921cbc142868b0e8a1d762b393bf136d1d162e9876b0b921cf422b8c928e475f049b046798ace1c8a2f6c5b32ef90be62e987691e9a055417c847713b626144cb867912e50be64e888d712e1065e0aa815f0af60be42f785ed109e065c5018d4714d915ee157857a849b1da43b588ef259617b41268477139a475c4c14695855e1a547aa875c8a3f4b2c0aa953d0bda139c3a28d4721e6147c4c2474593023e94bcf4695821660d2345d2cb27a913de9cc9132852314f41bc853482ab13dc0aa82910a8e139c03b858115122e4441b4291852213de0af815509ce466a148c1550a8e139cbb989511ece5c543b4871d052237ecb1483a59f4e2522148c54712a2139cbb98f670ed61c5435b97552d2e02e491984f5266d09862a384e72ee64e8c473421f8eaa50043a241558522055453f815f02d2087c148834102be0a4410f8155225602fc05682b3074a16a47c182610ed650741d3801f03e608ac0c9853a82ab057c0b485c902aa1a2c0af415582be0acc10f8291074a13dc46d8155107e0e74202833b06cf0e9cbe7431b86ce0c6a1d2c0c1297d0556148821f06821a54270815f0566087c0aa813901ee13dc14882610ed61094213911107f61664420839f10d60e942b6955f06f25f821d2c72725ae40841d2907f10a22612435c7272969210627083d10ac60e2c1b98f5b0a711a5610f82910682057c159821f02aa04e407b94bf09ee0a44130876b202a139475081ed0d9640844204155843e0a441a0821f0522057c34a903b015a13dc46d886b0b32100c25288d502aa04a41eb88f12abe)) (q (ReplayFast.packedGroup 6 0x3b34b2b8d1300463b0c04480dd1b9a01141c2918b2cb6192c32a904127d2018c74d8ec103f64172179c0391d9a595c68982f31db20e1476a8d9101d6373404e8cf885e700e476696571d8600e47668d8500ae0fac3768e771a2648f401182f3028e0db44bd81450d4a08cc76542f39a261bb473b81c182863642032c0891a12019201cc03904ae1bb473b82f305f6315c2fc40398072344c6c28ec303821bac01c8d131d86361419981c1877e195c37f870d0eee1e1c0ff8edb1d8215640e08ed086673b0c6898049077e00b402b86ed1cee1bcc32695d70aae42b40f0833309f63b3c0a183791b2113ee18583db06be5b54847832f0b76134c27d874f07be5fea199c6ed1cee046606e88688073361402a8039006e3a6c6e686f51db213d41df802d0dce046476786eb06f60ccc2088ed482331bb473b86570ea604640a08e528dcf0efc01686ed1cee0c2c19786e7028e1bbc76b908f086221a60a18e148deb0e441be8ed50de23b3a338c67101e91bb637a8d130dda385406d884fa01a3732376c1490dea344c4278dcd01d23b541c38ecd1ca6373408a81511dae0e341bd8ed312f6024c25686ed20ee3612427c6f5201a344a37ac05102ae039c6e6903b21511bb61df93c30ea5155e8a295d6862335ac0e5420f983617e2084d4772ece51fc2bd8109041e5302084d47702125d9ca3f857b2f320c44a60884f10d23e943668fa92725126e2d2862323cd11fe7f790bb0819083eb4b84db28ee0c4408485ef0332549c35d86a928fe15cc0f6820f048e213a188d4770622055423f931b10d111feb4b847f06225014434447faece51fc2bd94c12ece2534b328311021211fc5dc8545206a1dac35b952688ff5d9ca3f894d2cca236c188847f2e7a3fc45a34311aece0acc8bd886a821351dca5797670dda0c441d481090b265452084c2b30af6126c03791c5021217e42ab857303e61bd44778269202d23be03796b71e1e05343c445578b3e165c2728557202e08aa24dc3a924861674b0b959c86231bb4bb39477295e0c44477849b02aa2d5a477d4af268e1bb6376947690e704f40f6933c8133042c0fa80988ddb21cca578e3300025d9c37688ef155a126c2bd97669c675d9c2318868955b2ab4713c2bb1c492ab6548847f155926ee0ab819690e721cca5741098212102cace4873a8fe5d9ca3b89bb2ece51dc49088729377118c15a810b2dfe5e9c4dd86371aba512a291c2b5045a0894034852290e75d9c15a884f298221cc23f8279178121ce15a827916d921a65b0847f17651c8e0c9985a8d172dac57f8a61119a4bec5df4463856a118c89596ff013e1a2a231c311056a169c26d85f91c661a2c05084630152181c2af44639c661a2c0b585a709b602841888463017e027415a85f900de15647139075042a0a041a19241212a175498d886906ea452457c8d2b2a7221ca345c72309b64b6c452868b003d38ce15a806f0b4e26342fc4e2786225e9a391c4630036005cba0833d064221a48f8890a88c70d0ca0e431180de0ad426d831122ba14240b495548623136c96d82b502d244acb7f809f062208ac00681f32fcd0c462828723114905deab686b51f6a409485f983b052d026693292a8805f09742f38f5d0be21dec7e08f6106221afc7da826d08c605dc01780989c4b38940568fd50d6a1adc81286db234a41b2712c06f056a44ac09e81572b8513560ab84d484f30af403782790db61adc3658fd5265a563213cd535209a055c12196ff2d6e03dcb2a41b784f2581424a81b69c4716e41619234911f120c059919102ba223a6ddc5a728f1367624684770efa44e439581572975365e0f6983908cd36063a5825d270d1cd622187349aff476400092d49ac74bfc00089fa9ab7074c7504d479fde00322dac5bd0b6a29924d4c9a91a1928365068e3c9a871154b784d41802a426a69fca6102aa295269ec45909492dfe5bf8b3a9a7306ac4ac8c4e9a6f03047a14959a7fa25624f0c25325dd25664ac819913c1347e2e1943c9a2b417c09e4d0f86a20032685c5f11e7e40fa681cfc31fa934060698fbf1f5e1b1424586dd2231010626d92a703ea0034c33857300811d6e2dc827929ce1d6a67fc25d058252a267ac2c32b6133be0b1923685ff188c16682ab05fd112623f80b908924ad4a374ceb8a8a2262673c19300ed3396059815d1fc1338e161947092bb257457b4cdf939e091c4a4413182620ada66ac44f0c4a33461fb9692999b1b8c35f86d1270122960d381a5003d227644e88a49993348c76581df1dfd325e69b842b19dd247676e842b1c31243e48e890f057a2592624c04f00ba0f843314bd7877e2f5632b86eb0de60c2c007832f0a225362063c13f0276027c0634ba9a8120574bd58aee948f4edc4da494b9752291c0de894a953b2a749e08b8c974b038c0728d0296f711049ae48ef945e11fc52746958d2a0ea4a0e88ee8b1344142cf866a81ff162407f8ff896cb44fc8454b5f89b607d496d88ed2896411a5acc62d21cd2c4e227912695e30fdcb9648978ed61da43938f4d112d2b5e0628db8954f51f47bf4a9da7824142545d09701b126a64d48a8b153a075468a842d19d12a76685842d19cd2a2e74f81e103b63b1253ec145028e4afa53dc0eb245203946d04a779b76367453b8d0101d2339253bcd9d19a23352501ca031c4a) (q (ReplayFast.packedGroup 6 0x24dcb798963280623ea103ce371096056c103890d1c8a49544b1812b1291081e4258e3b0db6121c1038935128138ee4258715235a2502103c84b02b60b7416d82b91282121c8d6939d19f21c6c12d82070d064e6c4734e3792a2212c47d8e339aa625026e6c483040a081ca104845909625840598dcd108a24da70ac0b30906504a6e6c84b2e322582422c8fb02be59d437a8956823f23ec425894101a609748c880b30d6a1af436086810e323efc8d682b9126e11449dc911f014e109c2d089491b4a595c23e8a77023e0bc407b80f90546243210bc941042e24dc6e692ad0f1e1b14069910a842f250410b83fd087e40c210bcdcd091621140ad884b02ae0b0416a85fb1282034c24b8949042e4e641408e2b29d20b4a6e6c48b108a056c4258941092e252494c95f1121921164a082c1108a254422184931b2356c42c59030908b0b04422894904ba57b2422c9411b22243424f88449b2354d47e79502908b364415790f902164a642d082a302d621126c8c9410582212c8dd92130db61b7424587150d8a46b4a2f8937121a043c93349d993b21e34275957481ff0af407f4d858b664f4c160819330b619026b5c4db0cd6573c5af811097772eec5274d43a30a2aaa352c0f91f6e443a24cc7150e4e146a0bcc09102f10a662ba85c505e61a9213dc27b09320a62698c3392355348e26d801706a64b64944913f0019347616194c28e9f1d3c020468bb0364af4345942515fd1a2e57f92bd0bce17a42c28bab15760a7c16e868b0db64bd435b93709a270d041fb8ff707ad34268909417222133f6b50896299f34e742c293a498af2d6c084893491634a3cbd6449d97a60af457f4285a23e1144a9b412b8256315c22a96dc8257211c1428c572ac604acb6e838d042e19b2163d82d116104ae62b96dd058e189424e85992bbe04ac978449d9a9a315c24e84030b3a189430e96dd2c025ad489d8845056a1434423849d1a86155a663d2d502be476262bc49d02820514bd195de908f05b424e82cf257e5b2412986250562211c2fc4ae388a62eac62b843908a62b8c5ca847726b12b8e0ab84530872315c0ae816315c659f46638aff2d8e2aec23b85e704be3f040568d9d1729331e0ae88cc95c7315c0b1815d02ae114c46684530872331c1578cf92d8e11dc2f38ae30eaa4a746ce4cf988a6064cc138958998f114c21c8cc7032625641a38dc90a19331e23b85e70eaa3ea49c88cc705662842663c4770bce1d547d49391147a27fc8818d9c98af113c2298bbe970752f45c14c1ba212033a4c1c193015a260a5abc62724192ab60a1814f060527aea9d850889bb1374286498baa923ad24bdc4890ad21d524add05d251105de07c8176925b0b2c90548f7af42348a32fc98b13d60af44cd45138a26197a469d5eb11a6067c47b48efa75e256c0cc89e291b70b2cae4489792b23ada150c5f90b2a0a82439caf91bc121ae317961c90d340eca498424820340eca49810090b346bc94a484fa2ba0d346e44777a5aa5d321adc5bb06b656120b2c1652b4e3cd2352c5750b8a1a923a9d66f019d1d3e26d866b034a069c08883ab003d1bfe19398228d2b1a5469a46f987fe225a37ac34730451bb62d8834d30463e7c5bd83eb073e3e8a094c03d013e04a406146e7837a00e2352c4d91a3a557c89f965c8a370ffcb72422b856a01bc439822a89af0d6426b851a8cc734c40ed8ef08cc355f469846519cf233f22dac2c12429085e0a48151042d155e0d5855713be0a2c2da45578ca2155c4218661113225da330c557259619462ab81ab125a0a0cbb985b527461114b1445b584b2257497689568aaf0964b4f81ab12b20a2c75244fbaaee3d4a22cc553239d0f8e2c294a287bf216413743a186d258bc18f42f38c4e4a4211ec5af0b690886b9084a4842f524c238406587b60efc03241c188b23daa08cd75516d5018e12e974b231d00e63768e770232344c0e080631b0a046468980830092015c01c8ed30dda39dc0a3814502863b5c7658e1507160dcc1bf8ed91d9e25ec766843106160d7437986f90cc61944119823d2bae3b0c3588cc6823300e4769838d0232213a051c0c50186028c21041198dda085c73b40638dda39dc031812f1b9a04643768e7700c604bc6e680391da60e3410bced501be21a2031d0771a26012401c8ed321723b343768e770282051c0a281431ca63b5c7658e1500b203746e682212b3e3b0c1d783cb011a08cc768830d07c619841d0403980c600e483b86ed1cee050c70a82171a26364406e8dcd058f113c0624063807241dc0318ecf0dda39dc10b81431c2a051c76b84310282394c02c81451d9605c41ed804f0072315c689808f01ba3734acf900521420ebc7c18ec307be08cc76d86630aee1bccae2421780721bb473b812f1b9a046483b803880c700e483b86ed1cee050c01c86ed1cee0bcc6e6900503f604bc68980631d9a00a404780491b22051c1bc8ed707ba05040a28e531d96016410b8ec323165c4a10bd045042e333c11e82c685e71bb473b81198232344a031c0390dda39dc03181191b99018e09781432d0a364201cc6ed1cee13ec1798e1500723b346898d9101ba373420f8063018a05a412b44fb8072595c76643338de60d8a179c6ed028639da031c0391d9a1bb473b96571a2607043768e7710d20bcc0898d850072) (ReplayFast.packedGroup 6 0x10fc51644fd9476110c52642eba51644ea0d8c1b11c66011210fc1bd1c6d06c60d8862b1ee6154452a41b1864e01146e583df09fa06749d340458c563dcc2a8862b0bbe166402281b11196372c6b28f731ee20bac0fd81ab043e297c5e388ef04ba159c6208fc0843f179410f8a4b176209742b38fc0843f17940fd81ab0a7e166410f8b8714a62554249819910923ad47178f7d1be22cba465c42102110bae1ef8d6514b601146e5862b0bbe16ac2cb8d651ee20bac0ce853b266e1e3435a902511962ef44ea89b315560b0c83681ed1fd526ce2bb90d291970bac0ce88cb088635949a389c291973acc9458dcb1bc2010c0d8862b0bbe16648f842eb9aca2f120d8d347064e372c3158f730a7e35942a889e524a62f12022c8cb14fe18ac2ef8599119610847b993b9271a011406180190362029c6b2900d039e0f7c79b89b305d6296c4f281991c0d232e6b28b67271a35945c78a5b1196121cab84e2f8ad22792182c32b264a0c126e5cdcb1c5e359405c8b669c6f074401c4e2f9c5e38ce3158f731aca0f7c0de803924f6074c0e7801500323a5a717cdcb017228b26e5c62b0bbe16648aa4cf59f5a2952672c2bd13f927060cc89c099b33f545554743aef6034cbc1454b8e8633642a594e505e20a0266cc7431626361c2a98cd90bee0ad4a3c85568e871d0c8444cd9850e35fc6f2474399b2361c2a9874299b316948444a7b99b229ec67280df2d7d33666e58cd903c2076c6de4ce594f6489a501c5511f3119465018e831c52036c6ea44ff8ca2380a05bc5f109fe1afc05b4979a05a2aaa4bac97502aa25e208ad58d022a3f525c8c8ed02965182544c25d1ffa463a4b1c4550c5215441408f7292a30d0421383f7126f4034bd946858d0a445a48dc5b30e473ea43b693910e46173a486c4d32f5a06742a191948147028c213460588ee123c30248fb833a0f7a425d679019d21062b28481210108861d4822121f51eee79b83de8e73165c89243df91f60e94672884a840f0e94103411f91f62584017c11f005e02b44a8976d02f90e9601780ad023e25441d2890d11f60f7c35f87751ece2584b3b918112350e9601780ad023e254415783a523ce3f942d2893702124ddc4b043a5805e02b408f8951074a246c39089610936258c47d918f0d6a3d34a0389408e4300bc056811f12a211340be88fa874b189c4b1811f055e45ec4b089511f121dac35b802f015a1c82017c7390b522a245c8802f074a479c315896102aa33d44ab43a5805e1ce45c883a512c22a2431582c8874b00bc47d8e3b2da601da017c941023e254439c8a8917220e94717894908ee23ec089828d0f7a1eec2df8401091a21040174e2f855e100c87c810b0af64994a4348418e722e4454482c90bde246c08f895111f60abc246884112c2188c4b182c1242650aca6148419236047c4a8839b82c60e6a1d2c11f12a223ec5448b91055e1ce42139111084a10e44a483fb0b42179c4a08d9d091a210438f83a499eb047c5448b910af6252439c89510dda2502672c11f1c6625425c8c11f1c6d081e48d820710952a2671f89610e722a248bc8948951324344a0811f12a2097c544896319ea23ea544c11f12a21ce471f8961121a33944258941091a2e447178a890bd2188c722948d12360acc47d93b501ee05a409c4e45ac3a60a2672c11f19ca25425c8c4391c5e38fc4b087391b5e2e444ab91151292047c544890d230e064c4218e4510960d1415a8423084e12e42ce98529c8b38bc71f89610e7236bc5c8811f151224342f489510ef63ed4acb89409c7f38bc4868e3b023e2a242f488fb284e4d845c88193019d38f693185569c77047cbb74e2f8e7238bcb238960874b1ce44a0811f12a244441d24e2f91f61ce4000895724c60d340c99823113121066ac98288e7323ec08f8109108224da390d18f11f51c7e38f87210e4e1ce4a924d1da2de463a5bdc5b328d9135e2dd84d6862349ec1884b358b622dea4a3c347128d0d1615a8344860b1214182445b855e116a1e3c489078d297623c9012922f5c2452e48fdacc62332423c0511c5d21162cc8eac8c8f165c59a462d8bce4e12250c5e50c8d035e06b8eaa878f15a41e3431b8e9a4cca142c4e30635085e4949444840f02cc1034065805a019208fc28512c6047c10b891a850b18943168285126e1284ab74285850a152c4b091db025640e44a4462d8256252414289410a9625848ed9039126e113cbc588fa8a9711547b84285823e0a0210bc21711f5047e08f862d089e24da08fc2852f1a047a142d6d7023f212c142894908fa211408f88fb015a38ec2a59472850b211408f80ad018a23ec8c786b50d8209744a08fbf0572114465e812b22420a144b180450586554c486462d8a9638ec316884712c205544ab85a71b76474c425915b1219211e8c0884b090e23ec420c25d273a25022a5c5ef0a96255c420934714fe25849df89368a9718b42d391d3121a211c2a58962908f5b142d394793052136c425862d23a624342f788471292250407c8177080224dc8848193302e40b446ac39f252e1ad22a5c54b1c7a255a2a5c54b129223ec2f785a728f2212c07c8d1d1281152e47d85fb1c7a255cb629829122e235447e853f0ada152c8c489609c7b0554420934712c138ee2f285e712c6211c4a44207908a212c16a8e37040e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403443b85010bae044c83b82d526ce13fc29f8305092623bc08b80d314c5175e1bb838f304914065138a8b0a020ddc1c784ff115a1dfc4324501944e2a2c83b83a1144e13fc4508ded08621ce21d0c37d2bca176c2cc83a0866b228429f92b706090c4e189855106690ed62df825d22850cd600c83df01de0c7406183130a7e042428085d709a60cd41fe9295076a1c4c2f593a930610cd606183df01de0c4c29f8501066a175e0618b61008a00641ef80ef063a030c189853f060a175c0848cf522e2122c2498ab128822f2a280c3df01de030c189853f0a010c165ad90f507fa19e45d88b27033a02e41824679a1ea04242dd83b514924a5412e80d3037a60ca1dac10926de4e7c3a443a188de2aa2189c31d01de0fe418940c3818618acadb40c3818618ac2d283a1076a141436343b581860e843159439084635049a387628743030c6d78779084d030e35884270d6224746d78847003240ec1ef80c310c60e841da89a9033a02b418e80ef0cf222d454e8d3b0886293487a9472935335040e54847808a350465e801920760f7c31582f50396211a358c0450b4a0bbc31586b1014e595c1ef80191a0a0dbc4d449558cb6057493b43a181860f7c00c80450c56169492685c1257e1864a20980905ca49ec1d089a90712011406192bf05ca006431585c130120f7c926861924f61694a2083a1135224b6213891d806e028a27fca271c2210c475e43a18a520e82061c62b0b4a13fc061862b0b32176c48e8ff5039624b46a08426923b030c31585990bb6101420385a512aa14b448e49558c560064284815107be24b44d4900d084d24b600c815107be18ac1c4836f0d6226a248ec1ab2016141421340c3808a00640a883df0c56581c2118cbd018635049a390bb123a108c9118509039e40344d4491d8b4a0bba450c865114206f40698e1d1c32385c6b086f11c351a5e062869691672f74456cdef03b2373c214891c90ab0b2c151431d8c56169442a831d0d8f14b40d544ff8a5a094a18ed22103a20114363831d0c56006427f83df0b4a0bbc4d446c790aa0c74315816d0996122c267801909fe488407783df0b4a014483b900d20ea0e3c90f955b0a5a14ee6a7853b0d8d215642a8877acae41d46bd48558c5605b4b628daf09fe215485d913b14ed21562a89286863b18ac0b684cf09fe21541bb836b0036005c18e91f114ed21569108368908f14244d4477f81a62f7439ccda303aa3682363cdc510ca22848ec81bd10ed1ac691181d08d3737d472080db1d2903be315804501de169490494e48d2f2f746e2453b833a49dcaf59175148d13fe0a1934481df18ac9a380ef0e7206aa077d34704a618ac9119347230213fc0778019087e0f7c29d819910aa37540ea89b28a772f746e3443f887e110c5ad450986d2153c3bf44ff81de460406240efa30203ba27ec199033a277a077cdaf0d8e4d1c0d585a10b32449c81d80ad0c563fa41ef85091a82073c077853b09fe57ac27e922a89ff006481d8d41039e110c27f453b87be006402285a505ea0c7c4d444ff808a06ac1ef80191a1a0bd4069884719e103be6d781ab0032196c52693370d7a19ccae080d301e20f7c00c80452b82034c70080ef05ea27521b3c5e72f7109d60848d532ae22d6a113ccf301da382208bcd691c52064c7ec984b044d01c6030888e80330f7c00c862b24450066358892d171e045c05686b11496006450a8a370aca06742a190fe8033045c80681bd008a460408b8d41039e01c4358801904ea13fc17a853b06cd09d6ae082751a2e038c674453b80e20ac4116427580a2078413a8d0d05ea211a13ac0e501da380c17a8e12822f01148c080710d62006408b82e704ea0bc44aa88af0a8606740598d9f1b8e14ec07286970d3509d64568a39170e02cc0ce8d9f1b8609d40e88dbc822f460403886b10032045c4568b87016606744e048778a864a3208bd18100e21ac400c8117016622ba08bc9c1033a074451b81bd1b6e373c0718da08033053c0a4903b01b2050c0a88a8b0032004c00d92bf039e554c08b887710ce22b445588b3037a06741618e9c8d63154494391811b5e031452580710d6222bc58a80b3000601844e246b1808a45248c08daf018a154435882f5028641d44e646b18c5636bc1589181018a525c83a8a77155a1ac44744a4b8c56292c39cc5510e72176a525d34706ce2e3a284c0c5006e0be2038d1810c5614240e880708a1315442ed8597224a4dfc284407180e224b69a381aa80e341dc8c08a4b00e224b4893803d05f124b68c08045018a24b453b407181b2004c9a3807094974604525804520ee46046aa8a5f125b0bd44964a5f9aaa29da525c0d9002601ca4eac0e51c16076c70649c38aca2952432c0b301722192328c65103aa27066da8dc701c6367a4aac62b21ce2e22496ca7b1a19232e27085291f1a1572458c2531259140652d8bc516ce61040ce80b91b0214023a5c19d13811a6e0f581bd14750d9e4e28a3b11622e2219ac19d145a2c242de825d037a159489487410e961b0434d86bf04fa07ac06e933683630cd41b34045836201146e5862b0bbe166c2cc8f7107be25544e181bd14c628ec6f08421145a03149c688cb149a45c424989fd1e3e1a3c7be49c39aca38da4d9c1d11b9d25561ef81b1008a18ac2ef85991aca10840e886e71476) (ReplayFast.packedGroup 6 0x12042b28a05057f113486540b18002057c21f80b1057e13fc18c943107362854519896f146a15942f3844d02c6509474c857e87370c64000815f01620afc27f94310b620e6c50c8a410aca179c266439b80020fb41cd8a1687db159452285e724c10c660af80b1057e13fc000843f063212441f689a513925fa4200847b0bce16cc795909f04ba3d747d484e887db12441f68149057e057c18c8155016213fc15780010b9207d414485091636179c200844501a643a49b084d109de064c6a88e2c8a1315947c289450aca16cc2f3847b099b11148654491857e057c18c80b109fe000421f8b1116e226fc2b285e708f607d4a6d859d09990fb618c85b302be02c415f84ff000212441f685650a760c1428484b916e210e42f396f48a77159421f85c91392179c23d921d219514260fa83ef0c8a50da1f6c31902be0afc1578001087e269458881f5220a0a9412d844529b90c660af80b1057e000421f831907da14ec7a9876b0ed21adc36083ef03ea142229dc2af134207d4152844d02c60ae496e43ed8632057c05882bf09fe000421f83ed13422c3c22681632bb64d042ed8b1887db0afc0af80f7063216cc05884ff000210fc27385c91ea6430c3b489a31e9a501c59196e11b0e175a18cc15502be0afc15785c90aca120418c83ec8a130abc24893ed28d5124606090e30b4251521f7c2af054a0a9c15c825b1f7d0fb621f89c5090215942d9815f057e0264b8a8b770bce432a15fc3ed15320fb415f85e907de28d4ad4876b089a53aa1f7c5e9057e159421f85b307de1204ad485f1272e40fc36186d10a8e49ca1f7c3ed057e15947c2893c87db0afc2b283ed0bd25564526844501a6457a1f6c2bf0aca10fc55584811ea611043b987750e761b8c24887d30fa2058c87283ed07de3e147e8971305b9124655582bf090215940af8155092213c60aa84e7096b17242ab44919556172415a8319851204040698c2124c10afe0008b151502287c8fc8b28816300040588547057e48bc491800102122c2492d876b0e2a48c427884f50afd0afe2a385410212159415f831905d22d6c7a9876b2ad21cf218cc92f057e159408485c906560c642f48a98857f057c21f82bf05d2124446e85e70132230cb708b7489230cac2b281090b920c6657c915285d316c437d843d0c850afe2b2810902be10fc5ad82bf24c22d1a15fc5e7136e02645aa96e1169d02c6084815f087e02c42b28ab511c60ba4195819309de2d6c31a85e70af2173c3b9873b0a1241ec49f80ad0a7625b43e287c729aa26bc4d8921102ae0c64b5c84b505ba0afc24883ef0d5914ee2bc853a8a13159455a832b1f0a142231ac109213e5f22284c5e9120505962518522816314240588001245e174c3b587150212139c5098a1513ee48c48b2825f2dcd02c6000922f0ba61dac3b486c10ee61cec3ba86e30a1205940af82b50d961adc9c897ad032602c20b2c6b7000210fc4d2896b133e25fc2d98fb302ca55e4bd6876e8a131424000922f0ba61dac35b843f0bb625acbd688d88bb71724b7089170baf00040af88390a7707d415790eb0486190415c950c8a13000491785d30eea1b8c3b48f4d0ed61c54084815f087e14ec28480990bae2cb45108b0d16322c8c12e92312dce4c222ebc109000248bc2e9876b0eea1b8c21f87691e9a14ec28492cf02be026415a85d30eea1b8c3b580010bae4c3444c825b1426285487e8a168baf1794a7e800102aa064c27690eb04d6090c12d864129de1d84b5983fd142514260af82b529fa1b2c35b800102aa175c4f7878124a2436c16c856d0916055c04882432d06142453c8fc5264e588c35045d794422a145cd93908a7726b44d2896b280e26820dfc0f7073e16220b2c6cb057655e4afd8f3d02ca06fc16c4509856a148c86884f68a03151c39044ff855e100cbeb810b0d1e20dca25443f82aa17240fd84e70aad03766e98e2101ba346a1d0cff5007106be18281ae866b0a240b88e91257a057c9a6431da0c208b2182c01d06090c4e2f8903f0d7e4e44bbd430589ca07cc0dd42e594ae2ed45d18bcd1c462aca124c01f28965852113d3d9035d06ee1d685628373390c5d28226827f3b9c77b82d71d11045e57f8bbf260e2332077c5f51ab9034626985430491030e0aa874c8113305c2fc404ba99a58ac5cc404597ae131200cc62b24460062016c17f2d1d0066189900d00320c4c022924d06fa0e3c1c481d1063a030c21f8a8b20ee03bc1ef81171142000c6d58df31b9e37ac6f6804b00ae034c0688089077e00b41ed830b143a06e40dd8634822f0c4c0b482b320ee04fa022c045062641dc08b82f5201a1e2c1898045022e015400b801907be0c74061843f10ee595c172900d23fa41d417a8a8b20ee0144077862b060a1a6c19a8377071e22cc34b43358626015400b83690c56011400c83df01de0c74061831300a241dc545843f022e0b9483a91fd201a595c43b8055002e0c1417a833526cd0c16245850907f215dc29d88a11bf207ec0018dab1be637ac6f68de904823dea08bc019063a030c21f8313151641dc07783df0c56403402a965720ea005400b81cf022e14241fc9181028e22843288dce822f0c4c02a8015039e00641ef831d018610fc83a862b144e0e84315801907be03bc18e83131516030c21f965700aa00540e79075144e)) (q (ReplayFast.packedGroup 6 0x1a0409180ad277220421e1c8310c5216941e185f887db06fc11cc05900ba015c11c43cb80b201742008057078b056c46f43c3855a1fa21cdc251023a063402c805d00ae0e6c41087fd02c2237c20088168737016402e8135218e19ec7da90f7037f207c0c6c39b1062047402c805707860f140c68623037e1f8c1568fe50fee57fc05d92d0837f0f0c0df8831031a188c1e2839b0b4a431c0b0867f0d061a047d4873f0dc2463cac782db015a0ae495f848b239210e488a90dd0fcd06fe418818d0c4604ac1e283c30736016402b8aab055a464435e86812bfe3f945ad418d878a0f0c0c681bf079620a21e2c18d078a20ca1e5c39b031a1fcc15690a310610f1609587dd1062188c2e083c30736169408e848321ba1fa43f190c70cfa110ca3743c387360634418812d0f561e6431182ad1fca0474096879b031a1eac09587a51062188c2e084490f3d0e6e16b8250863f1e5c9c887a103261c5c1fe843b0eae48c426884ed064e14343d342d7816606d20c6c11d0ff606342f2805900b6094424190c70cf61a0c812910f05ae202455787f10e9e20b216bc05900b6063412890c70cf64094887829f0fe10a563f2874f1009094609687a8831b20c42d2812d023a016402b818d0f361fe431490dd0fc64a9436786812bfe1fdc88f8dfb015a1fd42448122831b1794418812d031a0ab414f874f2146200c41185650f4a122402c805d00ae1d7c2f887030d060f140918327065602b48888b5a831b1fc415e812d24721ea209ac11d0ff504b609688308263113c25c412d823a04c4096849b0ff604d40c688290f961f74160825d15721eda0c6c1350ff6063414a87c90fb6094412e8ab90f690a563f088330582016402e90f720665582128c7db058220820c6c12d055e16940c686230bf1063609681350af61fec27f8109104e1f3c0c68833101217942b4875e831b017402b870310661f8440482c10b7215a47a883c326f504b6096805900b6063441987fb0fe20a542db8814831f0f2c03a418d825a209c4198493102904b602c805b025a06340c792bf0c32156473081451c9255fc02c805b2b9a397c2568826831f0634096813500b2016c0c7825105ae051c72442d780b6016472c805900b6096472b82d70ff50946096818d031e185c02d80591cc6157c02c805b09c2139441795e51cb614640e68e50831f15640a98fb8831b05340a592be825b188c09a85a5073604b409a818f00ba016402d8e5d026a0fb40fc81811c9e06347ad8e550c460e6c2d286170aea39bc09982511c9a39940ea8e67063e39b425587b6863f20bc2e085a500b2017418f85d91cd6145c73843ed826a0e6c31185a500b2017402d83ed1cba39a47ad81f91caa060409982511c9e393473281d505ae1eba1f6c1350736188c2d2812d825a17e21cdcd750736053495f439b8b82015c02e805b1b1235d42d281f9031a05346cd9587063e053c6cc82591ace10c46c589d10f6504d64908134868b07d416882a486334a943f14135826a016402e88270ff620cc40f90f7091e1cac3c892ad0fc104d641388330ff6016402d80990fe2443c15e88150da21e4a098d5e9023a04c422a862921460c640b584cb029a18a422a84cb055e48841a281352c12054453b4345905e016402b805b1ade35d47ad85591ada35e428c85151ae60dd46bb43198c525a4a098c62908aa469c2d280572146479c099813115e2000c05c881085d306643d8411d823a20c4162c45500310afe243805900ae436211cd0bf0e4a57fa0dad1072549062602c805d217e3cec405411d831220c431585a5036a103c0848f63047204743d587a128ba1e5a08ec05900ae057405a811d0cfe1c5c065888f0fb108e602c80570fba4a8c3d241b5904e06d4155862b0b4a3f9402b87d7111e3d8c3cf41b58fe24a9412f86cd1f524d1c3e794350f7906264138831036a08e40c4938f0fa506260da87a900b2062211cc7a9037f015c44741b58b4a566a0c4d0d51c2902c62038403080a0c141a2801e81370554058809b0312042415f8a05000210fca24876b036a06fc4c782e9132106fe393800102be055411c8ac114020ff427d81bf14ce41c427784eb230d06fe04c81bf158908e6393815f02aa1594174916514d202640df8ad0836b026c15f80b10002055456382e916b5026e15f8445057e05540588a050002057ca24876b0ed21adc36082390bde4fd427f82c5090228245558cd9210629c48eb80d3015a09f45798aed302206d4270809b1d450b1611c8155016200040af93f509fe17bca2487690d823d3415f8a05158e2804533817d04ba592c8eb80d3015a09f45668ac9302233ea11cc155016200045658155016251243b486c10ed61c9c15f815f087e159411c89971412034c5bd916505722aac9f7845b03ea0e7c57283ef080250b211cc7690e3a057c15f80b102aa10fc18c84ff047225a47d389948473057c0aa84ff0ed61c9c3b482bf016206fc11c8a06837f430c0df8f3a8473057c2e48155055e0a2408081f5051a1b0415f80b1140a10fc0698e1f04ba2dec13e82b9047207bca2386a30ada1b4cb8382c4863315940af82bf0162055421f85c92ab217a44f6897d056a0a2408094de857f05540588a050002057c21f899315ba2b0c2b2848106322b6c04c8a6b0bd20afa18cc5e70162055456e80011586) (q (ReplayFast.packedGroup 6 0xcc41e183ef041a1d4a108c05704220ba43e34211823a064c3a980570e020fbc16b82110f99015e18c80570f9e08460cf882c80af0c64353805700b60cc4108856710590c66353811d09b6306c0c9831886631adc1e24325a7221f4a18cc1b500ae016c3e7952b07bd062636592a50fe2062439386b70d4e016402e805700b610fc19283310676064c139826d015a162c8888319078608441f688008633016402e87c306321f2219dc331064a10fc08e81890eda1c9c35b86a700ae016c067801126720cec22d929f0f865b3c3e4433b855e444408597d7018202fca25950f003d0cc6192843f023a06243b686a700ae016c19880cf00220abc416929f0f86159479587c902165f5c94c948528963b22198c6b70d4e064c9c887d507861efa192c43f03120c94198834d03550cc60c486b7036a0c940c98273015a09b42c5843f0d4e015c02d911106620cec3e4952b0f690cee39386a700b2017402b805b08ce17bc23e82110f290cc621394d7055e06ac4278331202a5d1c1ce433187160fc2192c189087e16a435b8325069e003499c833107520cec8f380c100d6263219dc7270d4e016402e805700b60cea198c6b7069e4ce439386a700b2017402b805b06620f5401e911106770f3494f87c906761e521e6c05900ba20743d3833b88fa119a192c189079a101447583a709c60cec192837307a10f360c4843f08ca097424183cd03ee007c12e805900ba02fc04f809d0922401431f84691c9a33dc6fe4469823a156c234449183ee007c04f81b505aa04742e4805900ae0a246b843cd84ba0474248849b079a55fc04f908508d3306c234449b80b2017402d8e5d0ac6027c84243cd879a0034234c4690239124612e8483823a498c234c0010fbd119621f81b5023a062435b82d50b9209bc0568e3c887f06d43ba86e30d6e07d423288ed087e13ca232c6b7023a119404c843f002111960da81890eea1b8c35b8465032609ac2d0825b0b3e09bcc3393e688cb1adc226876d0e4e09b49c8858b08b620242b28f2b0fb5116e02c805d100a0c6440e444d808210fe0c9831f84da06fe12d8d5883131b2c0df831f03121ffc95287e7087e2d7c407443f823a06240df80010ffd0fb62f78466831306fc18f8727023a016402e90bf03120fb421f8001103910fe14f86cb023a000415f43ed80ba016439390bf0d9619f402b8801254a57fc3f280990f390a564008099254a1f92096c1b505aa0a7cbd3812c8313017402c8727217e0c7c365818909ce200495282948313118c26d8b5f03110c7e1f7831f032610fc1f6820d83261a9c0da811d0b92015c02d820d048e047a21fc6a7036a015c02d87c7041a091c3d843ef8d4e06d402b882d07de1f1c8de87b087df20b4353805700b64a7c1f6c7c300ba016439390bf0f921b2c33e8057254a57fc3e0857b0f290c7e3a9811c837f04741d7831f037e0fb4067882c87db1adc353819307860f169c887be837f017402c8727078a42fc1d786cb0796064c0df43cb823a033c008881d01320afa0dfc6cb0d6e19f49c892a5037e1f7c95387d2878b0ebc35b811d101e033c0c993910fad0f0e02b805b2c9d0c7e1d787691e9a1db438086cb0d4e06d408e805700b6159416b815f01361f5c18f8f3d265e1f9c2b6839b0f8e08440cd87b0873707d404c980a863f204c0958f2b10190c6623d84668473067408f41b5823a1fec11c811d036a1f848ed8f450b9e608c1a38811087a2052128c11d0b6616c43ec41b58ff606d412842d780ba015c2b29112825b1b2c33e805900ae4a9409642bfa54a1fb20c6c7270d96016402e82bf254a063215fc6cb254a1f9a128c11d0473055441641b58ed61adc33e81b4837f016402b87972bfe1f5a0dac11d0fc206d43e79429005d06d608e805900ae4e448c78193015a033c23192630f5257fc408418da17e1faa0c4c6cb254a1adc33e811d00b2015c3e98799272257fc0c98c1b0fcd04d60fa88e8825b57fc3cc4121818a16a4af9411d823a1fec09681210f9d04b6096811d040d04b60cc824704a2015c02d820d02b61aa436f904e824f06641ef412384ba015c02d82470332049a090c831025a01740c681230c46048409a81890f461e943d08f3b0e5a1b449528ccb0f310626090818d00ae062440d888f0fb5062608e87fb02460484418882708fa016402e90c702c219ec3408fb50dc252242324135826a04840c6811d036a20345ad87f703121c9486341b580b2015caff82390cfe1f6c7d4958e826b0484084818d025a016402e87a30f4a1e7c2f390bf0e521cac7d4831f0ef904860c6812d024204d40da87a308f21e7a0dac47d090e203209ac8310246170409084512d22122c311818d0b4a04b409a90dd0f3211f43f54135906204b402c805d254a06d436780ad0e564ee41fd846901661e8a090c8310246188c2e0818d0b4a04b402c805d026a114486e96910916048439684650f460b5c3f54121824620c431185a521ba04b408e86830da20c64952805900ae1e640ad8120826b016402e81350cfe19ec7d48fb5037e063409687a3101a02ec8c787da826b04b409a87a8837f42fc2338401101504d615f88108247048c09687ab023a1ff40c6882100b2017402b881708020f12091c39b104e04d4418825100b2017402b805b037e11f41e583ed0786443c35286cf07f6) (ReplayFast.packedGroup 6 0x15fc18985e912322aaa02dd59300b6166487d84948a774d8420fc9c314350afe084883c82330afc4ab405b8c4e169c7b1841f17ba107c2e4805b30d604640c982992e124d5a08cc0cf0686046226fc5c92d910466313841f0b92016c095850d0b2e14ec167861d02a2415c28684d909be253406285c9039a56fc43281188a7704ac22b441f883e033c1a68694883f4f6cc358627083e4454adb909c883f107c1a39110883f14ec20f90948a774f6cc3586270a0a56dc84e91108a6302f40be451582122d6c8b88aaa8a1316ec80f4503a05a21d227fc15d01f21cd227dc4db0222520a233d32f255a0fa4160825d0dc61afc32282d905b64e447cb809108cd13ce05d8d1c89df26142818c1a89db179c84944cd89b613321cec2af073910d62df80d30d821c747df948b086913ae12e918f28361ad424586c129ea4a0a274cfc10b1643c21f8c28307e110be0de85bb04ba4e4435d86b50ea21b0421744d1880a421a266c2ad0b4e07d43358b5f08da26e2256c76b0d6e12ae816973e8937417c1ea41a7834e4b6c067449583560042206cd0b0af21614811431789b6168c18b8d47081900260048630892300247974483801247ca040c0090101071600481c488fb0024a62446980121a4a233c009249d119600491e488b70024334443f8012199a21dc00920110fc60da8bce87df11f48128fb501f2365c14b43e38da258121e5c2c304c616e41fe84930c0610ec4ec88e4878b15441a185070b2e17821e1c45100310e4e66f8ae8869f2eb4068c3c31756034417fc45500325382068c6230b822e740688ba11b5e2d440848b77089245c45748aa3059a0bfcb4088b081a30f2c5d380d100322524229854316ee2d440848a450726034c1a740d187962e9c5ce80d1296e2a8c1e28b5115d2188c2e08448878b097c26984e712923304a068b770d6a2b3c2dd863d07f64732068c3cb174e134c31185a5078a114c4a4819d07c63f948f382ad11f203444e743e38bd60f8a1e5c62323a10f165bb8a4516a20424ab84393a2e24a5493a839287870f0c1e282ab02aa0f2c5d043ed948a2e741f68b51088e4d821f6c6f511310f2e313894d16b23f9445c8b9d2aca2d421e2c15517421d4c5bb8aa3032640b435f943687870f0c1e28aa315d20fb48ed862507de0f2c0678193205a461c35f94f10eea1bd42e743ef963e2a8c5678569139e251ca598b51117202ecaee915714890fb65518b9d07da2b3c0678193205a1afc3ba8f5316ed0fb658f8b9d0902461c0c980cf07972e847c28206878b0f141e543cd8176555a1e2c3c315464c6c1a18ba7304616bc2e7876b0d6e08ac81643c3878a0f0c5af83cb07850f161e183c5079700045d043c587862ba498d8343174e608c2d785cf0ed61adc1e28753032609b412d94e2878b22e498d8ba70b5e0d0cc1185cf0eea1b8c66f96ec87870f0c25a80cf0326291444c86f52a164d821e1c3c3078a026c5d043c58786476cc0f8ba717422ba42a085d68787033c0d281931ad6608c44c8a44876b3f94aa043ad89b6425489291e8873740b444c89f4869f188c2e098090b4a0a348f3834f018a02e46d6439393ea241c1da8aa0869f00642e0854f0bb20744846803913ea60f4483433baae22902198ca25113609d459f4325a6420eb2100c0b9256907fe0ff8201040a31a20ffcc3903fe30ea18fd49d0189059ebcb8d3e8233115c4394037a0ea00da042c347212900de02a80372cae0c7c1ef9347010a0e340b383250172109c08c43259d2203a47904167a68e370460b8de1033a1b54213831a810b41dc02a8037002a595c18f83df268e07ec0b38de51b7237046ed80031bbe361c0ec84f5098a02141df8511007258fc32e8ddd0e2214c48078de682cf41dc02a80372cae0c7c1ef9347064a5cb40b38d7e864b4d1c03b83251d6e3aa40ce8b32864b4d1c03b97d51b0e144405c8b6b14fe4444192837b084d0c961c98ae3094a2de475a8d951e223c6c783819d2c7d0c7e83a96570a1d0c668c583de85d317142e08bcf07be2984ac98283043d0b5e44c977c857f29545d98b89134e277a14ad84311325d5a128c78304d908ae0c9875284232f3c4a58bbb091a06d2106d5bb04e506d651e86e71285063681689f30dce24120c4d2e5019d048e79285171e2104762dc92ba80fb07d4a88407b8a864dba02ec8f12235016e0958af880b302b41154057892a15bc96b400980121eb408e802f00130164419811d036a015c3b587e12ce620bc27080090f1a1b6c99787090ada434c3e74059836a047402b876b2ce620bc00496e10f9e048c3f040098fe2016c0da87e11e7a1b347d4811d0d92015c3b585b30b9e1b0cabc81dd00f6002403e805926d64e4c2a4405980b604740da87e11e7a1b3448d80570ed616cc2e786c90d8655e40ee87b880af01740c98057031a3514875804100b2062408e85c90aaa004404c806904a20c142e785d108720834b7084b92c5908360da8099060a090c15681f5073615b4afe859f0cd64d543eb85b51025063602e819300b2015c0c486cb0d6e047495287e70fa616cc7a2918f0b9e10e4056985b057e00040af812d8162108a02ec05d00ae1adc18f405d8d961adc952832480b3103c02b812d00ba016439390bf00ae1c04365811d00220f2c16b8294825b1554096818c80af1a9c08e80570422)))) (q (q (ReplayFast.packedGroup 6 0x67c4d1442f8ba21db46a785fb0eaa0ce62f3834e862715fc9b094f6839f030c05e8625039e52cc2c7822b019e165cc0b819302fa04ac2fd91e9069e608c23c889905375d5c20641cf8186033c0c980bd00b605f409585c10b8a16ac2cd85fb24fe0d3c2f3829b087a2e3c17483051ab2073c141818d0d7e1dd4b39894085d3033c0c982cd0e4661343aa42cdaeae4aac433429ba4fe033c0c9829b02834d840a0429b819e064c6ac937326c25dd48c2885e82835d5c2bf40c3885e0b3405e812b0c4a030c006928706720e141c08647098d030e05e812b059a10bc2cb80c3212a27acc0a82e920b9030e05e812b0b820b34590842f02fa030c05e858f2111030e0c9862502560504290821905363fbc06141418b8a60ac2e08611301e050449a83f0859b10bc05e82238b2e5d44892834325ca2d24111905f301e18442af417d8b8205f45b5422b855e42220bec17d0456033c0c982cd017a04ac2cb8313076d08ae0be85970a9608ac1db447f945a26dcaa68a8e876f226451642cd82fa17142d583b70ade1d4c0c9973d05990ede2e08b6a82fb02f409585c10b8a05f45e78b53145e2d8c296893882fb11fc0be80bd0c4a057c2c78f652f9a04ac2d585fb076e0d3c2e785e70ed61db481f86b71e565284a7b447f82fa02f4312812b0b1e4f1c5148b4d0bce0edc44c909f03265f347b28010876f17142e0962c82fb0004b98805b000228a456a85ab0ba24d840be876b0eea1b2c37183b7151a15bc52343b7a6320aecaa6889f1c4a26d205ec4df017a026c5b084df08fe02f42d585d10ed61adc516822b272102f62bc84df013611fc05e83fd076e033cb698a3a876f0ff45c440bd821211fc26f809b0af20edc2d785b508fe137c2d585d10ed21b043b586b702124c5c05e85c1013615e41db85c517122e845378bc514aa43249c88ab11a323ecc28491652b6a55e22dac10908fe137c04d8579076e16ac2e8876b0e2a104c19395dd0b2e033c2eb9823032603444379185219227f22d7c05b2996016c38a8413082a0c9c05d8af700b616ac067982315d222140c99185219229ca1dbc5ab0b2e166c2f383ff076e033c0c985d10ed61adc81685d7219627f46ac9756876f0ffc2d585d10ed61c5439384131766179c2d590cb17122cc41db8f3a8af3137c04d847f021216ac2bc83ff0b5e17443b587730e2a1c9c39d8413064e2eccbd78b888b5f042423f84df013615e41ff85ab0b2e17443b587730d6e1c54393873b0826105419380bb0b5e175cbd78a3a8af315e42cb85b5148a4cac8cf85d78d6e1c54209930f272116d62bc8ba08b5f170426f805b0b8a165c2cd90950a1a364c0c98283007225e4a7188be8b0b05045ab456f8b2e166c2b7457b8282508a2bcc5970b32490c30890fa8adf433430990d289bf17045b5842f0212137c2e08a6107be17145e7982b0dce564414144df8b822e548b88aba885f10bc26f45238326148a26fc5c1179110be26f85c112c217042e28bcf0a5a2d4c2c1819d09a6165c2b783fd121a10bc2b2856d24862c2a2b7c5c1172914b698085eb1219137e2e08a6088ff170457c42e3a45e4dd20a0c1410b8a189c2ba861b05ce0b8c2e28d32876b179ca4742fd95c6115a0a0c14114fa0bf41da8d8700b6189c64a852d0356225a1daca7d0282154a17eca7d050d05b6c15828700722f3c4668bbb305606d46a98a60828305b40ab805b0c4e0b3c0a0814714fa05a49b6861d179e4f8cc1582870b3206d4aca803905622eec23897bd08862a94108913881571dac35b902d26c227f202dc0ab30d6016a14cd56513e1016e17e80ab0ea602ac26d829900b6152c0c99709059b1abc12841f9884e0e2c80e83d680b70b3405585a700b6033c17e84db302e2e7c9908f7f03f24a22183d0bb154e11fc8d442fd859a415c84642cd81560ed40678fef01560ed4067859700b60b344f5895a859b137c05583b5019e0b3402d85c9050e0bf4a11914125110bf631382fd060e1854c0744df82da0b321dac0ab059a165c4a683430a1a40745a442f18ed61adc12842cd8156016c3a98fef059a44fc94490bb076a16642e4959509be050c17890750ade115c9ec933e8adf583c8b08f4728b5137e05582cd0ea644fc29082530c26137a2a5c53f22490b362cd862705560b344f08f90852b0d3c2f38294876b253405543138a7e608c4f5905d30290c062bd85d08157189c05582b302d20b3c82b83008187191c30f40ab82aa15e402d85fb069e179c31380c3015615d42c283b519a205547e98011163a353c0c98312876b016c2bc8155018616142fd834f0c4e0ac453f83b519a25cc42b740ab818605542bc805b0bf60d3c313854b056229fc1da9683018a5cc42b792791a9601b484498072e9202ac00f456f8b92331c2b7853f2dc62d8490297928a97152c06145858bf60d3c2e48439089e331c5b0924b0e361afc9ad454b8c4e0a4cc0e854b018a113c4a840c38c4e47440aa805b2f2a15e42fd834f0bce189c7e98585018616a4bb485d10ed214b438e96672fbe559c4368fa71155030e0aa8fd30b92030cb168b052f263eec5d945858eaa40fc7d48a5523222c12061c1550b92030c66385cd0af74d7c3b54579906a055448081188adf00440c9952d0a764aba2a4c9f9232221ea02dc4a300b657bc2cc952e80b7189c02d92e68a83) (ReplayFast.packedGroup 6 0x2d4428422984ba09bc35b82c10d863efa0f7c73d0be21e3423341a793163ae20c4c899130659d206bc2b504f1028605081a68187226420f840c8143030c0f780a101ae1d4c0c9818904522aac9b0829910bd08a606181ef01ae06243a9819326c2097cbb0930c83131d4c0c9822a81af035c0fb80a1017a099426680c309b60424a1f8573002203f60c98f470281035e26d80bd0b4e035c84580fd13d60c8ca259699075903f629f80d709b6028402d81890a0a03f45af82ad0447095c11440fd8326030c0f797090b9e1dac35b85a7021202f485d82d7046d035e0f79709014207d42e480c309b6169c05e85fb0312064c11189eb0a0e449407e832704ce168cb4c83fb069e179c06b867705c609ec44e422389b606240c980c30b4e042405e853f0a0a088c85d85d30ed61adc11bc14104da1a5412d83168447136c0c481930a7e0b5a0f7c633034f030c050817d8212057c3a681ee81df0994a8740d78ba204243b5876d0e2a104c5ad984909d90286050816500b617242ab85a701ae479c081805b0b92155c157817d01de343a0bec05b0b92155c26d902b0311035e02d80a102ca17242ab82af019e3fbc85d80d702163e546ae801e81af016c06180a102ca17242ab80cf032602f40be8d930a7e04242fd80d7052905f626d85a7055e425494389eb2932547482e82a708da2e448f44165855e040c1a240a184460ad4061809b01425d8c15b817d046e069c061805b014202f43b382bf2c420b340c9825702c90b3604d81090a76150215fd3990ab207cc3109703029605146af4237894605f2111c0a1046d069e0be84a30f1102860be80bd09b602840d383a9302e59ba0d3c17d017a030c05080cf0326172457c80c302120502050c4db0b4e0ad4a598463034e033c0d284f72d32182c1348521029a028468a417d818604240be822308c6033c18281cb0326035c11582bf0156174c2e898230afa0c9c7a042bf951e51a4964422b915228ac2e7876b0d6e25e4223902d151d088e0be80c301360424a9682b7045614fc111877b0efa432c7da87190b663f4ca678a430a365b8a111c0c30136016c57b80c301360adc111876b1e8a2952111c22b0a7e05f4061809b056e042402d82230dba1db47a2977b299e290c24c96e28447026ca968109057e088a115c17d0186026ca9682b700b6042411585d30ed61dd4371822315ee0afe15f8a431386126450d42bf8d961adc15a93d10a76064c9bc8ab084471adc04d8b5b15aa28a411193d1160d0ade061809b0e9905f62e4805b0aae030c26d817d056e14fc16685cf057e064c0c442cd818617b215fc76b0d6e25e422383b6856f136c2d380bd212a0adc943417d89b6169c05e817d0a7e616cc1182b7a27e546c892928882fb174c3ba86e30ed61b2c02d817d15aa11fc1db417d8ba61dd4371876b0d961adc02d82b702fa0e6a15bc76b0e2a49b4193800d017a169c26d83068457026c15f4223ab522d82061c0bd0186088c11586251eca016cc0f94b30b920a24430422b8c4a3d9402d981f2966172414498090e86307a111c22301a304ac06842238bce04ac05e8223045611e415b85a709b60c1c3a942b7856e08ac8ed805b059a2ac44ef8a552e622bdc81f831311310ade115805b0a7e5fd415b9793059a5e0cbbd89df2e622bdc21790d6856f04ac05e85a709b60c1cc2d422b80b6030c56a8a8f145a26dc15d95330749088e2f380c30456088c23c82b6859b00046a790d714764ffc4e242b7818608ac9df8223968e16c45b0812b0002088ca6794f127fe26da111c5cf04461daa115c5a7045508de02d84b4844717ecbe6822306721cf2111d3c720425d0a0e7c9b7138a3f9c42d40c382be04ac06181ce83df172453741bf94ba502c5a340c380b6030c31281bf21ce0adc09580bd0ea60d0c5a4943f200d06fe0f780110326030c09585fb046e06fc111843d069e179c16685b305d106fe0af801103260c940af81be864b5d949b0423782be00440c980c3025608dc5838a29169a5f349eb8f2a846f07bc0088193018604ac2fd822330920edc2e5834f0bce1d543918a2c844700440c9814083df04ac44540c38186057c09581cfaa8214720dfc86d1fce28da061c0c3037e1d4c0c98898837f02f426d86250ea6169c095853f0a9613ec19291c70bf1030ec0f87530326030c35f877514b61724b39811e818740b4139826d037e222205ec0bd039e088c061417d939e2a8c522954d15d1030e2c780bd039e030c02d817d0c4a04ac2d5823703f63d942b7815f2e1a54b4225843d03de2b9c50584f3110507be21e815f075e496c7f390cb0ed221b443d856b0d823ecc34e81ef2af1112e0af8a3715be22ac54b80bb22ae577211bc0bd039e030c0be812b000208dcb9993be885f4d84189c2031f6508de2c780bd025618940be80c3039e000421e95dd046e179ca9691e7116d08de06181cf00022954061817d087a163c05e81cf0b561714095862500020c4c92d87750dc61da4360876b0d964d84298844b23ce10bc7d9954d057655e411b89dd1f7a1a1a225c17d018610f405e81cf0b8204ac000970d14dd10be54f84792cce435a189c05b0d12282a0e7c0c302fa112c0e780c3017a18942d5858f062615bc7b2815f0022064c8cc8b848627073c061817d017a04ac2d58d4f062610bc9e3848508f2)) (q (ReplayFast.packedGroup 6 0x5e1b58bef061e0f840038be1013a2f9c1d783cf17b200ac32986e50745002e003809d0bee0dcc00597a5002d014e5f084f517d9005e1b9800b2bce01cc2b68439000e17dc0299091010201fc0d995cd031e130400b8d5f020a6082040c0050b4e17dc2f9808129a2525404382b90541021e2d385a5292a259c0aa89750586261a040c5a513cd014e02985a70b1e17cc2d2861d059e155a03fc09d03fe300c5fe81fd180101ce1b980050a7e169c2c8858f0b4a14cc6c34053896e0dcc002853f009e584c2c983f904421292027c2370009002e002853f0b4e16442c785a505310016005838b17f2001c1bf8033013a321462781b90c921bbc00285a50b52013c25b8456809f0dcc1c58cab06fe328c1858cb907ca0d74218814f1849002e00385a70b4a002c65a8c4b06ea05cc2a9400b80160014003804f074a01cc1c0803300a605140e486490dde3ffc043809d010231ec62a8c790616075c03f408183c259040408c5b2b8e054c6314053800e0014005804f074a01cc1c080332bce014a0e4c09d01da30ac0dc8c2680a7014c32482b701da02740dc8145185506e60f095b880a702742fb822507021bbc043805318da31bcae3815318e1021e6228c432b8e054c62640538dde02740298c7b18f20d84216814f1839014e2d385a503c2023411781fd00a6193c359824b05aa155a039c14f028a06e2027c00b000a001c04e85f70be61444027837506d658e46428c4f0066078404680530c961ba4af283691962005c1848087041e104419683af0772303ca298072810f16a499d404f809e0e640038c4f0a2200142c7827907ee36340e683250aee41bcb48404f8a220b8a005c5a50b4e2fe48008bf906ea2fbc1c08bed000e2f845fa809d17ce00140058be3009e0754934404fab8e054c5fb400b800e2f8404e85a70bee169400583f717d2579c11282e90505002e0038be104f22fd2002c00b000a0e2c5fc400580160c34288809d0b22163c027837306fe0e2c29c8cab1946321418581e1011a4294324864f0dde1acc1af83e51972051c0028c348103027463d964118b9013e00580070716313a005c007056e0e941868511013a05cc0058be717f22fac5f78381009e2fb418583df03aa2f8c2958bfb07ce0d7c379808117ee17f413c84a707b1020604e8be701022f7c25e827880170e941868511013a169c2fb85f30b4a009c0058c7b1956326c0f0808d0466014c324864f1ffe1accb208c5d0a5632b419c8ca9028e0c0c1aa8c308017009c04e80870702321464e81e1011a08cc0e4800b028e32e2043c02700920c341d281730a2202741cc8087193231e411981e1011a014c32486ef1ffe002c650964118b614ac65283e706c6120c12784bd185d021e288809d06160eb463b83b703ae31542958c8701da30ac1208083112630544a98087097a10a46414241848212421dbc0270a2202741db86490dde3ffc1af807f07ce31542958c86876f027402980ed010630ac075889318290eb60f083de82e7144404e8cb517ea32046538381004e07840468c9f00a60c2c32486ef1ffe0d7c1f38cb70a56318403fc17300fd0e96003837517f2313c65a963904f2313c013809d190a02340f080530c9619541fb83a5075a12f40a18cb9085630921d2c5f70be6021c10783a52b3e0eb60768c34874b313c04e8c850b4e17dc2d4822d181e08140159857135d002e1f2800a87370274046808318f6567c214808718290c362f9858f061a187400385770b4e16942a9809d17f232146278c9d197232ec04681e1004e08cc19cc3e9001509360f0824d0055020e04e808d0106300a186c007013a0ce401982e319462fe46428c4f193a02340f08233073612f41fc83af00a6192c32686550dd200ac60795cd19620c3419683a506e6312465543a58bee17cc65a84111126083a1cdc09d05c632145fc8007189e07840468c9d067200cc2d385f70be6169461a830300a6193c3598355a0920d160fd8556800b02746428c9d0b2a17dc002904918e607ec7ad814d05450b8e2d385a50aa500ce1718bed00662f8219cc36b0702001c6278c9d1956051c0e4cbf9004e027464281e10466169c2fb85f30b5230d419c83e1196241e418a83c9181e5e740e4820e86732fe404e8c85011a002a192cc672bb10c8e04e81df03ba2f9a11bc5a7046d0c7e2888d86862f16942d49508862702742d385f7060f05fcaf382f5ae3e06aa003c5a5050e001a014c5a70b520c541e48354800f001c6448047013a169c2fb85a9035618dc8578355079e0c72003c09d0b4e16442c785a518ea2fa401482f5192a154c1ba838b0a22322c6488307007214f40ed8007250a19241f08fff191a40642ac8c6a860f17dc2f982d701d6022217ac09d18ea079c1ef42e985262562171c029004e310a16bc0430cc90b362d2811e84f3169c2d285a9231a093c0ce874d171502762fb85f30b52027413c80c504ae0bd45ee808884f3027412b85a50b520bd4166409d8bee16a413c809d20ee031a04ec5a5050e027213cc5a9018a17dc2f985a504f20a1c04442798b522f7204ecbe9185a17dc2f985a904f2039c0a48089013a0c7a166c16f129e589a15fc5a5050d0ade2d28287187d0a6629c8d86852b067cb1b427984f2307a13dc5a70b4a34e213ccbe901c230b211bc5a51b0d08ae15e9010816b) (q (ReplayFast.packedGroup 6 0x352019c15f118900ae01482c10b66173c3c092510ed21dd436086e305b208d41f482c1237602442b886d70e66116c232804d04ed00a60af82c10a2216cc2e48d87118a056c86d40178bf627ec5588783002e17241a24027a9fe1d6c1f485710e6610fa00bca5515ee005c012c5111f0d005e2d68bc509c2005c011906d1a063ecc36686c501be2dea011c1ed0abe15b498e965129fd005e2d69215225e1b2490b83e902ea08ea007c71108b5002e83b822c800b0afc002400981722d6a002c0050012002c007837b192a027463a85a70b22163c2d28d8707be14e40f18ff5187d003e0058c95013a31d42d285a91922463413c81dd074230fa005c0050b4a16a41c88af9192100260048c8f000a002c64a837d07220e246458c9119121bc483b8c068017027463a8009191e025425380050b4e1694005837b070e322c64483db00760fd401c870d1fea1bcc61f800f09ea14440118bc8801700242f99692801300142d385910b1e16941c78377192a0a64002838f192a0e0c644838d1922027463a8ff5187e078c0274007817202bc00440058b4a047c012800b000e001400b802700520afc5f44029813a169c28885a50b5201245f281e703b6317c632803918a60bac1458c1301d6039c6308c29070a0de41738c5b18ba31641ed9135001d009e04e82bf18e900960038005013a169c2d280250356060482f81fb215e00840238043059a009c63f8be718aa300c63c8c15064613141df8c8517aa31ec07583791901009e1668025030242bc02180470042169c0d581fb20be002c00380050b4a009c0f381db18be2ffc62d8c1318ca13141df865d17aa1c4462e80eb0f0e14a41bc8cb6804f0014012905f059a060485780470042169c0d581fb0016001c2d28bf317c62f645f68323098a0efc5fc865d17aa1c445f787870a522fea012c0070b4a047c00bc017004a2f840ed8c36804b0784b654017813a2f9c61d81d718a9002e003809d0b4e16942a98d8717f2321463281db023d001e04e85a70bee169400385531b0e074c5fc8c850016005c627822503c2239a00bc09d0b4e17dc0bf82f48017169c0fd81ab013a321462781fd18e5001e2d38025001606ac0038be109fa0f7a003c007004a002c00b8005005216942d38557035614442d4802b0ada14ac6598cab04f6313c1ed80a100ee078401388ef075e09fcb8391ee8057169c0d585910b1e14cc1c283df03c20c5c62540298b4e009400581ab002e00141cb852b005200cc04e800517ca14440158cad194a31440079073037100ae11a83df03c231142488c42804b005c003852f17f20f7c0f08313189d002e00b80070a22001404e85910bee00945fc852b17f60114005802b045901165f9823517de0f6c5f693c5001d009600b802507be07841898c44804b00140128029002e169c2fb85f307be078415f8c3f191200b416b8c07011202cc03240298b4a0a1c6474025813a17dc00597a4802f001c002809d0bee321463f852f18f6005cbd2809d000a14440038be7190a14bc63d852b190e31fc0128c03002e30ec2d385910b4a155c4ac8077075e00a463c802ba0f21572014c08f001e1bcc3869028804b02746428c7f011e005c61d80270b4e17dc2d2805f045a155c4ac8077075e0f5c1c28c81004a579c0ff402580ce195c2228332802f02742d385a50016199401681ab18f2008460181fb0089001e04e85a70bee0c1c04e800717ce169461d81e5023d002e0238664800f009404e85a70bee0f7c0f1830717c1001604e8007000a002c00b802917ce2fd45f0805303c600aa014c00b000a005c003809d0052320461d8c7903ca013e27a802b8b4e16942d48d8280530014012c1e70599008e2c885a90142356a00bc00b000e005c0128023195d009604e8c81189617dc83c83c9005208b4606801100e5008e005801717ea027464080071896009c1b58ca7000a42dc288804e802f0dac04e8017005601fc0118081011630ac0a3839b1905008e2fb80070046001429f836b001658ec2d385a900fe41f40158017004a009c0438083020a308c0768143186104160a6979b07f1020e2d49518804b0dac2d48c45010e0094a8c8c10804701fc0158017000e00141b58083010204146228bfd0046021a082c09d0bee08b42d385a920fa169401381b90c9619540438c09040a410408992070022217460c40878b4e169418f90b68103001c002809d0b4e169463d8c3b03ca009c18f90b480ff16942d483f715f100ae00b8007013a00ac1d783c9079e311c63e824d181500ae00b800506d6002c29f802b2c7641e41fc816b01da30ca015c5a70b5241f400b8007000a02742fb85a5045a00ac903801100fe30ec6018c1530260a5442e407f800e004404e85f7045a169c2d2807f12b22ff203fc00503ce001c00885a5109901ce2d2820513cd00ae041809d022600a46238c7d1816078c8529055208100a62d385f70b520c54014979d00e5005e00385a70bee16a400b8bf1062a41e41e480292f3a00ac039d6db2909005e00b8005013a2f9c0038be103c6002c1b5853f0be601ccb1d8f3907f2044c0fd84a702d62f7c265852702a62faa039c01706d62fbc0038be1013a2f9c00285a70b4a2f6401581132082195c379831f1b6500ae5f0809d17ce2f6410285f7045a169c2d4907d0b4a481c008885d17b5) (ReplayFast.packedGroup 6 0x21a4014802326362b4c6e49109122e171c143817f20ea060c2d1841d2f660facb0f811316f22f3c8338e351e2210b40da41138b9e1dac3b986b70e76336432c8477107503866fd80eb00d612941a08869050e38d406080551a5a03840b48e8e81ab0b4c06a40eb92220324089806f056a03aa089c34112220a24064801d10d2095408981310aae4c6cc1583692d3e5a6c1f84131805202b404d814b2ed204c20a5c0ad26362b4c27789170b9e064c97e4113805202b421c8113013604c456984ef03265052098d7630601044e6fd8131000a10741a089110192030414488691bf64c6c427800d305601541c581811efe00e4b968521042204bc308921a8193030405f834102260322035c06b16f1044e06080bf005201bc6a440d58512358c77e406b81362a72014c02901aa0d0415794d700d640541ce814b01dd01ae157806b020604f206ac341005202fc060803f0e1e34dc00f83a704c242146be40c98a3e0f5201fc0c1055e07dc5c880ee80530d0401f844f162600a48cb8b4903e2101c064403f9bf60354252803f16f2044c14492bd02e23a3a089c113007e37ec06a8b79068221a4252828702ce38d2089c113007f00141a080d51bf6026c01f90dd23a604a498d800d212a1bd45c981930ed61adc13980ad03f104a60129795153a21b45248a3714160584b5c403f81aa17d404d83411bf6009c094931b001a04d484a81a92e5600fc1c5972c825353f40119795153a5da404381058ed61adc3939769117a3e741f583d1073e1184a05858b2b1622aa06ac10501aa016c04d812916be023a094c10501aa04a4b96805b068221a41448171028a24b433741458136016c0b64129800a056c2fa8341020a035402d863f028a21a441f828902e219b420e803d0252512c1b882a70546156c30485a282b7041406a805b0682056c434828902e205cc31f866d1a82155c3b1800c82e7026c02d83412e5a05b61c59095011d056e1a084210b3216840a283d505a2186c30e8559029a0aa20a2cff7224d04160028341162642245a482ad1fed035606a810502274c6c0b640d58eba0d0406a84250b32168447f8289257a05c45ae8db881ab044c06a85551f1e356206ac341028a5cb406a838d125905162738dfb007a0be4098cbaf15c503562738dfb175e0bf406a41139bf622ec27380230bce0d048e596e1073e2ebc17e877d08421cac1fd944d0aad041652b8bb51716354c46340ed8e6e507c46640eb84ae0c72073c6b50d7a3d3439d85ff1fc6234206ac8eb06821162057c1810375027605090351462173a048d42907bd023e0128a548117226474c864081131adc9c886cb176e274c55596050eca44b4101845d22c9021e877963c81072e348968a9681032964477889880ff001436a4073863a007a033cf931d41013e0ee83de80570bc42e840238056008c22a8019009d00ae5228023009e0064229834f16ee0014011862b0056019c24991e70a29019e2dc81090046006421c806716b6034c42c4067a8ba2d42027cae9009e0d3c522825d058256c45bb404f948a013c1a7802304ba0b045ce862908a234045bb404f96a2013c033819911ea02e41a7822916ed019e05c834f04e61ad43608a4504ba0b047df8b7680cb097416086b8809f00ac0338073056a013c1a785e500ca28cc5b982c119fe3f44056807f0db50196033816300ca0d3a033c067173901fead496e9161d0196249806480e7019c027834f0bf6272c4e484a5137a41fc6778443136201cca4f81ab1d7d01ce229802280cf273c01195e9005501969098a44809f0b54011896300460d3c5228daf009d018e55c83de809f013c67f80b916a1013e160810910322d6cab8933501721ad435b80631e9a1b6c99792ad05b20b6c11f83e9012211f2011c065009e2eac5748207148a008c1c98d85069d008e5d585b3009e2ba426d802b08c64a9c0678aa30326097448d8d1905761a34366906d00460d3a032c04f1756081c5d08001159e3e12029d0e30261013e5d5815500562eac5d08753032636ec1f6404d89b644fc0dd4049803a07dc944404785821ad435b8f4d0db6553c956402b91720d3c0158ae928062912022d85b10964d44931403b800a4372017c2010e6d00ae015802f1756057c5d0402f80562eac01780110326291445c88990dea2d4492b8b76805f291445c802f00670d0cc11402f84ba06241e68b5080574d1c00c845308aa0d3c21c83df06622d04015802f00660ff4a0d8a4080672d0419892df041a06644b8402f82122dc44538b3f04024d22015c5fb02122d2c7968b77016a0cea014cd131625009e0fb826526c603ba012c02502be2bda012c0270a2217242a985c9005202840158027004a59d40568b13066900ae0088193004e009444c4027804e00bc493802a805f1604015c15f178a22640c980110b66057c2e7876b0d961adc2e480292c4207b479e85490aaa155a014c15f1796009e160815f005600cc0228027255a484ca3192e90f1a1e3c0ab86b70d8a25745d9804702a6580c01785b303ba55e4bc840278092057c014802b008a0b0401d91bb012217246c3895d2b6600bc415979103ba091413180268093057c160802b006600ec8dd815727ba122c2b69753292a1e3435b8bb3008f10e426483f70022064c9c84045a9de00ee36e876d1e8a1b64160962904ba))))) (q (q (q (ReplayFast.packedGroup 6 0x140fc40178056000400b80290142046a00bc005005617242ab802b000204c408c8005805600042e481fd002e0ab4ad9856d00de00a414f800512660c6c54e807d24d62322002c4e103fa005c037866b074e0a7c156802b000215546ab928b0b42166ca25800500da242c094406f802e138415681f500de000401586372696026404784e10c6e4d2c0fa82ad0596043c152406f80ee416a00bc1fd002e0ac40b380010056057c037807315620b0c52a4073800243045c4406f805603fa00bc1fd005600044fd810d004601bc00b8b1d004a296450d8a3713864d3a00bc1fd00de04340158001060a072c4fd801700e60004bb18305004613842af855d03da0e7c7c685370a7a14fc2cc85cf0ed61b2c3938053278e5fdc0af849703fe28da039c00113f61724317961d00024fcc01185c902c22a7418d8083010e100407e406f821a07f401585c900520504075862f056a01bc036816b2fb244acb808257013e01ca0a0c023000227ec012954113f2296443696a3146d0436086802b03fa00044fd8141002f15b40af80170f0107fe5708f3d152d0586000832914b1050601581610b32000404784e10abe05040fe85c9007e3534317416189c215742af95e702825a0c0fe802b0a6a14f4148837503fe03240b584c908d605848fb826883ff05042e4862f007d07f627080a10b8a15d420d80292c4a5abc148836f2242232a0fcc02b0b920a4c2ab4105807a19ac0828b9e8283086415a8010820b0ab433581f5020903f63b48f4d0ed61c9c0008023153a11841cf90ab0ada49145e5402b9a42064c270931b24fa153469891ab014253f407e81f9005627ac0c9944b1ab241740dd89d702824d84b9c41f9a4fa541207ed27d1e8e153427080fd29064c6c088927d0212028469094fd23560c9c0c985d10ed61adc38a902d1a222a3a07ed27d0212348498d80fc839321fcab28a928373597cad68aaa808b21f402288a282f340d43b586cb0d6e3f1402c8ce682bf00045e5415588ae0e5207fc0011765029e085809a808b40b40c98044813b4abc37f915281370abc6ae902a808b01140674001800215947c283de811744440114001811600040aa8aca81170b54000808b0b92026c2278289014e06e2045c155039202742788155014200040fd91db143e2cec4038acb0b9e0b043b587690eea1e0492886cb0d821b8c1f4808b150255e4a9a8f3d02f2413204ec15f09e2159407f80990046179c23d81f90a0240f404e40ff83f207f40aa80a115b207240aa8ad5014202743b587690eea1db43658f4d0dc65b3c16c802304862db40af84f10b5a03fc91f926f0916148a0feca8f03f3159419584850a022ad20f8c46f004507569338022839b3d3407f41c98a8e081a0dcca1f25022c52057c0292e5612e400e84e5015d06d65298af508ce2f1a0d9c0290929063e9948a90831b0b2ca23418988024eb4858878d01ee1c9c31c8588830342647df417582ea082ca1041758bde0824983867f0d023ea437082731b9a0b720b9c73d0be2461c36d86d12a9905b62f28477091e48d43bd857d1f6a1d62046c08d087501668168fd503260162002c0050e09059e0028f6c82c30014292415b800a51e20a5c0051fad05160028f28826700141704131800a369a097c0050539044e0029088820b001423640eb800a3d92070c0050265035600291e68183001417740a3800a4532044c0051f05010e0028f7e807f00142fc403d800a168a014c02908a6006401f9443007900fe0148453003247342cc845e807b00a42298019050200a42298019007a00fc169834110d2591c06091cd0b3217842a780552f660dd4bae85771b6229b44ce81d108865b4201fc0292c8e03048e68405007e545a01ec0050052591c8e685990b3a57cc02184531a820d044968019007a153c1408f7480d716fc89e403d8032073414082570f7500a6035834101464c6c0149095001a0e2cb96905f11d100a603580a30872038437a931b122e17343b586b7007a02240148dfb00460d0402d814505120034c1583d103260e7c4bc8b35031a2e3a035c03d01c2026c044802900d6016c06a802526f901ae01e80e101365d8c0448dfb2f2a5da4011834100d604142e840a381120d042109127014616748ee40e1807a02240148dfb00462aec4668bbf09fe2e5206ac09b004a5d8c4fc8a49146e110492440c982be023a01ecb1315e200f422782f9011300a41a088690112113c58983f71f622d24144812f19aa0b4c0648d631d0a38ac0718efa81932c4c1a083f7089e4c6c49b4089868221a46fd80c9084e0224427828707220354252899881ab0d0406484250b3a02248848427109e21a414383912636118c0c9891715a610e40148dfb0046253412c80dd2d3e276c3768d4281130d04064842507f6109c21c80291bf6008c04480d500b6026cbb185d10ed61da43b987270d821cec07097af15be2a5ca1d8a3681c32aac5758b7d2a06292206ac089068203242138dfb05fa035415a8bae81ab5bec0378bae811337ec014834101921094252806b01aa0accb7d806f07f6109c21c802301c2026c043876b0ee61c9c39d952501122922070c023175e0b940708aab04be2e0c5279631178503862f38d9d09da2a6c8d089c6819300a46fd80eb094a032403580e101a9032600280eb1bf6129406480ad0682) (ReplayFast.packedGroup 6 0x5a7a0bcc0011119059e00088fc82c3000495e415f80024b520a0c0012cf904ae0008b5c8253000497f411b80024f3a08cc00127f5043e0008f78821b00045ca40ff80022a6a07ec00114e903760008afe819f00044d540c980022c5a063c0011671030e0008b2a8177000446640b380022842057c001145d02ae0008964814f00044cd40a180022efa04ec0011605026e0008bd28133000459e408f80022afa046c0011731021e0008bc2810700045b7408180022a0a03ec001157501de00089fe80e70004443406f8002271a02dc0011285015e0008870809b00045b5404981724ca2022c2870af5010e0008a60806700044f3402b800255c44798a64804b0cf426e401788e2008a008d3990045001e2018022800b2cc42408bb28003010c015801108c6033c0d28193006600040028b451f8900160158011000258742e48025000e00147c580450c5e0b5400b40458056251c0214033808600ac0088463019e064c0128007157a40b435f87750066010c015801108c6033c0d28025000a0f7c5c99673168a2da2019c40f0003010c008802b08c6033c0c98025000e001400082d51b76021c00bc0070056010c002802528b2004423180cf032607ec1ef8b9322ce1dac3b886b70d3240b455b8abd0fde2aac4fe8057037a519c00b81eb04660232000c3df0002151401280050056010c0088463019e2e4c3b586b7006500060158043000a004423180cf229217241418039004a02a410d8215000e0b4c1ef8001133a23dc7718d8f03ba3bfc282838f06fa3bd477c963f1ded010e021802b004a001c0088005000217246c38bcb02f22ac2021c001000e004401582b5004a00142e48d8717962ac457b8b93057a410c4dd876a805700ac01280050002010c4af8080808700ac0028001178a011402183df121259ca022c02b000e00141ef800113f2234c52985451f89010e0158025000e00141ef800113c64eac4ee402b804a001426d802b0a962e4c3b586b70ea6064c00383df205a1e0ca1a8988805700142e480250ea6001c0158fef0b8e235c026402b802200ac6dd8109008600940029459000e0f7c022804900de2dfa024c025000e4b3cbda903e808b00940028b3717a238bc9674043802200ac6dd8007000a0f7c2a297292f0e1bd44548ab716ce2ee42b484810bd20272019c193000e0942015c0250b9200143a9819304b2001c169982b07be0a0c01c803300863b8c0ee88990055010e003800511c222647e289fc806709641698cfd1dc626740de8a62804b0094050805b000e00442e4802900661d1469185568067028401485c900b600942ab84db0ea61bd41a381931fde417468481ba804b0044050805b000e00141ef85c92c3a0a0c01481d10162438c01287530dea0d1c0c98099084210e405540258aa6615411396830c0e010a003c011004a05940198011004a028402d800507be17242ab825909b61d4c37a8347127645240538fef217602bc04d809902920a2c01180490376007c1c58379072244c43b887692c1a00e4b8485e70ec6417c01090e30ea203741fd884513a201b40ed8b9f02f615b426b8cdd1a4a0ec40034033804a00a40504025804a040c0084025804a1d4c00892a70135009600285c9004a154c0e8803304b215dc0d58011055e0f7c03b858701aa00a493c82f705da0bec0d180c7199d00ce00281d10b92154c01283df0356214a012c0112a2617240028d8700022e4c3b48f4d0eea154c0e883df050606d48db8a54802300cc0128045128e00cc0028025014204d403e80110326020cbba80728107028400294590066009409a807d0022064c25580830d7e4dcc3ba843d2efe173a022c0250066001404786f5068e02643b586b7089a01f40088193000a02643b586b7205a1dcc39d8727011e103c0128d09004609cc0228a99155611043424099ae12173a047c07d0022064c0128033000a028409a8083011e2e4c3b586b7205a06e2047c033000a0094050813500fa00440c98087ae463e2c4548f6e810700cc0028025014204d403e801103265cf40508b930ed6460c547407d804a136c01980050ea644940148343032614fc5af80a11a6a008c03e8b930ed61adc8168aab03921be4547407d804a1d4c019802901420d0c69a84db16be449429f8193000a2d2410d8b930a421dac2b686b7205a140c13992d7150e02ec43c4073895a2e4a012c08300e6016c01280a1000a0f7c000802914a65de4008854500f9020e03980a1006604ac014844f00225cac0d74073800a0f7c0008083170e28dc2a296751132023c0c98072810700cc06482b102ce05f40648033000a0f7c0008a7f005200440c98083088229246758bb081070004043876b0d6e00a400881932722295203ec193018500ce1ef8033035601f404181990002172406291d9050e3702047c8ab01762d0a041c1cf00fb00cc0d9407380520042019c3df00e6066401980a100521bd41a38d0911325d6414d4033800a5164041803300fa5c8a041c00528b20f7c039819911322e4c4378a630ed601f435b802904e602ec516407d8bca0f7c0398199000a01f444c87232eea25ecbc3407d800a5d844378a1f2eae5742039c00507be1d4c4f2885b032659cc3b586b7016609ca037d7572a8a611a036c9e5048e2bea015c977048e283a00bc545037a07a4b394005802e)) (q (ReplayFast.packedGroup 6 0x41606e809b0176500c021404189b60414a408040820702ec0bb804c81ab02e402640ab998202aa03ac0d502b601d407b8013009a005c04881330136047c02180a128524bdc8ac40ef808621241ef40d581ba04cc06a80430582097455c811e81ab024404d40138026049c09940138266004c01481ba802700a4009815b0276024403a80f7002e021c2f385f126620ed2009c0170052004c04cc47b018d004e16480910c5e005c2f38013015a4972009c2c9002e020c00e82af2a96004ca35810709b6040a009c01306a62244213850d09864342041c253021608140998083002e035431380870ace01d407b828f00520132041c133040a159c02183df285224340aa86bd0e323ea435f8165021604ec099801d040a159c08680992d9e17c47a585e501de020a0b2c10b0141055610a81dc8277042400e80c301dd042e0ad82528207007c0fb96bb0ac500967f7802481df0abc0858007106e0abc085812f01de4d4ca3540178216005a03ac2af02d2357c09d801d012201d411785a10362512a00bc2af007e040c077812f002e08cc42b801e802f0abc00e8017048212fc11f813b1abe01d2081c2af007e024409782af01de040c6af9551003e054c008410382d218ba048c2af022602440b58103021603bc01f812f02da08fcaf28165290a18ec1fc815482db042c157824d0482183cad7412f846a08ec1204103803a04bc0d281b301aa040c306860f0a4205b48804103a9c60994081833d06a25542081c26702060abc26d850d054a3574134412f84ee094c2f38091055e044c08481b9049217c435f839f0b3e02f42d0812f04ca096c0ca943284ef024405e975a84930074157811303720e7c048810904ee0a8c124860d01a909262f3824884ef0abc08980a1055e024408981090bce1df439580f720a60432134c1f7237e40ac0064253803a155a124d101040a070602181c9223906e61578113012204242f381c082db024405e855905a218820b5c01d042a18cc2ab4165873a007c3078010826700740194091803a00cc00e80290366010c1578113026602842768fa9012104f626985e70ef6010c1b3810c82670abc0858007048203bc41b823b2a2d00760b28103003901a623c804c803b0abc00e81f50549007609e8133055e05aca2997011abe02b400e8249017e01a200ec01d015a04ccb80805300d34a9c1028069035e06e4063804d08f6446a09ec5a1220901a61578069027a499400881d522763512034c06924ca004400b8235049104ce099810b055e07d407582a5059618ba099c09b0bca4a9c157816d026607d488282a50b3e0ae486980a1035e15b4302416d814211dc04d80f70bca4a9c09981af02da511c2b6825282db4a9c09981af013603dc15c816c84a752e43bd413383ea03548e0862f02662c9210cc9250431094608582af049a004400b859d0642092445294850a1909360858022847317ec03e82030417389406e41fd9f6a3d3427080a1021a09541cf855d239615b49d6809a83d70284b7095b30416026a0e0cf5f04a9019e2748583260900060d6819b024236ec03398272cde01e4098800080cf066c26d8b590262019a0d6d6c50335068e45297b0833701fc6c381dd040a04840d284d327ca00ca0b7c3ef0d69026654a809882730484098802b817601f4a64810c800308440d981eb000200ac0fe4121827204845ee4139815a05bc15981392ab60b140a49077205d04860cd8121203601fc129419b87860a1a090c3c30255036e71880db1d15011e29f80b7008e170c1bf836b249a04842ce80070a6614e40e095e72121048605b80470dee0d242e184e1024102de1a48347016d062e0039154816f081411c8047049a08141c1837f066e0dac0cd818b2ed6068c19382110136179405b418b821a0f7cbb5809b0a7e0ad4a91807f01ba0a0c11c8043031654c49e994b104a25f9421881e7192d066e1ef8029018e0e0c102824d07d60c9c79c8033033606b405d82290aad06b629f83c700c21c1c3558cbf0486079c66281ad1985068e1028029034509867da825581423cec08642518a7e04a4169972502fe3322127c44309260b046c84047808e093601483f88233001c211404786fe0d1c08c853f1b0e487c05682ff078618a40238af726162f2a023c3c3008e093457d40478a7e487c05682ff0c52463c0238bd1049b150c1ef4119868e296c1ef854314a9021e08c8087091a0232061c47708f6030a125c23f048205340f8402388e6008a120c475004508fe1d4802284770eac0114237893e008a085c10b004508d620480228467102c011422f85562152116c4db0d3d08a61e1978e844f16f47de4225867e1342110c5e71b3906c627181b0843717a4a524219923e108210ac5750b8a0bca108c2150052084210ac0c7091202ea108c04d090e02ea03bc25f04ba01da107c1c900763f5403e420d833e033a105c56d0311082636586b7205a4ef48364207887252320c7c6b70d960162000c001031d08160008bc881cf000407340ed800203b2025c0010095045e00081168407000424e41ff80021cba0fec001058d07e6000868a83d700043bb41e98002197a0eec001179d073e000890e839300049fe41bb8002600a0dcc0011e2906d600097ea83670004bde41af80025f520d2c001175d068e00097d082fb0004b45417b8002) (q (ReplayFast.packedGroup 6 0x45c4086403b807607ec02680c7090a003400b809b0bca0104099804900f901060068174807701340638485001a005c018c09b0bca03bc0194011806207ec0088211001a057c994941100fa043c00e811303f2045c121805f2c3500c62ab801102be02ec0268211001a00c49558067023e2be2018c01102be0134108800d00b9007e15e85e50be208ac35f86d109a9004603a804d003e04a403b801101ba018c0194023847e09042ce919c8023037400f812900fa0034021820b018e121499480ad0021007e03e85e9001a005c02680dd0086007c01182051c4e0702011c04301ba005c23180330bd205ca00fc10908f20342008c5e904364d0c808400d803e06cc086801f01aa003400e807d009a17bc8b8400d803e035404d80430b72008c03f80a1056206bc1ef800d0696041403e8263058600c469081dd037a338c3ad94ff15121b0c245856d02be0824b4191010022070a018c2c304c616e40fd819304da1ad47a686c1204a58d43008227036d00360d780d5001a46ac0c981dd026a01f412f826d1fe6338a011c01f004600c403e81af009a097c0818dbb22fe0282018c01f035e035427d854d0269008e00f80d5003a01f4026801f01aa080c0d78103015207b405c8d02803f010400f8205009a0694021810d01360ff42f785eb007608fc02b807f006201f41318023215615840ee81ed07c61632011c56d023a03dc11b802280af08fc04d810d01420f2c03e866b27de16740a981f08077026c01d80a1079601f400e81890ada063201dc09b00fe00c4094823900fa5c3c05d4031803a189401d401f8bde136c00f804d021a0ff402b83430a1a010404d8497006215b4949878d0e4e11841cf83d500c22d92018c10d00ae010404d849709b617bc2ae839f037e0134086803100ae010404d84970b6e1cac3c88fc70e521c5c2f791770242080c03e807502bd01a6020809a806300c402b406180ea407202bc4db047e158c1a1849b25c900c657c80a1009a04341fe84db09ce0ebc2f7848d26360d0c97281dd0b76015c1ad843306b200c49188fcd0e260fac7da8461073e158c82f83d2806312341fe80610e6e1c5439380cb08c200c48f64061896612c404983f30e1a1c2c37586fd065e57dc0188dd080af12341fe871e803f118c0268b5f017601f426d92db2ada05dc35a823f204a158c0f681f3052e03dc09782410466007a020c10d009a01040849571008501060688069002e01041fb89308083055c00b86252a1201040af8061252a1c6c33a86830d7e03c40698057024a09cc02f8079041e081203cc3f721d90186068811b017a13ac0574041802e0fdc31280eb0082069467c804c8083038487640178082129c0308109002e097c026939d02190116022803280c30434030812b002e018410880d5265101860638041090201841598443002e03549949187015a01e41a388fb040901e6110808a80c3010425380170bd2035406381ff04be46c43aa81930e2e0184026810d15f21a449188205064e0032030c0610082129c00b81ff01aa17a412f8fc1015a037408c80790916081a03cc0610082129c00b81ff01aa17a4146877b204a075407b81792b19018602084a7002e07fc06a85e904be3f04056877b1f6a0434acb80bb00f205041108439025a2be2020c0c70142034423d80170bd203547c080410066005c022d52707bd0106050862501d6028406880c708f6005c06a812b2651005e00b807d018e011403a804104b200cc1ef80bb0332084c030939518790106121858502f5005e00b807d01225b840ee82110ade179c06a813d0be2081435f8040802f01f400b82ad03ea022411140d5835e06cc26d80f901aa01f46ac866b0222099411d81a281ab06cc044828d04be035413786b70db60374085815702f20b6a085c25f01aa09bc35e873b01ba031c07c80d1014217bc0ca804d021a110c0b190e503620ef41458e8681ab02b406a81af036606c410b40f982c206cc08586bd0e3203e402682b5022651d4050416182161af438c86810d6a03e402683ff018e06cc0d781bb0bde02ec0af83ef082e01f408783c1106a044c08b410b81f2013405e81b3035e042c31280eb017601040bb807c8217042c07c804d017a06cc0d780bb30d60584020925500f9042e03a807d04be028408580f9818e06bc0d9816f03ee01f412f80f90176050408980a1042a09b40c981b100190856086848d09b617bc35a86bd1f6a1cec12a839f0766158c25881f3087208620fbc4db0cd60ab4226839f2d8206e613086b482df043420081af09b606cc2f781b902de19ac46a844c837306cc15a8911022603748a580a082df01f40868401035e02ec0b7807d04be06bc1368193304d041626d8d59020a19aa0d8c347035d0656ade810c82eb0844021815f28e5041611d944a803b0074082416d847e0f420b5c211017603740ba80a082cb42ec9b240fb8dc603ea0aac08103fe4ca209dc033018e12240d9811f24ba084c090817a823f17942f380d101350186030825902f604ea03cc1b3018e00cc0ff811f0aae0f7c12c817b0332461c03e8075017601e4030813b980a084a08fc3df006606640ff81b3018e047c03e8075008602eca1486bb0d7e1aa465f82430b0a4e8404d411f806606640ff81b3230d042e8bf804c820f01f4101810d008604041698289214d) (ReplayFast.packedGroup 6 0x341c6eb8cdb03ca3fd46df402597ba007e0008453003100760b88ba915ad0016000853f1f320074002801f004a150c01380290a1e0d2ca329854805304240c9914900521b9c51d402b81720804338401f800214fc0028109003a3e6400f8027033a00a45708b971476058c032402980522b54580945d141d00a649a8b6d049e28b2013cb6117122bdc6778bca800b000400e853f000a00942298f74800b000429f8f990a8636bc0148bcb2d122e2457b8b31000a1794127844302c6270c89c402580023e645e88afb171e093c52d401f8002170c7ba84d924be0db429c8311260500760008aef0a7e3e645e08b81149a097416080d30302078ca9840179c723c9c2158f2280273394507401199da349c330800d885a2e3a003c28506d100060068011000e251c0098001001a001c01385fb10d5004e0008007004e17ec02c4007804a00c40038013006602ec093813a8027001c0188017001a007400080110066026c2f28347011602b40da816a800f00340089827001a004400e8007068e022a003c031002e0034009817d03260004056801d000e00440d9828102f609641a3891312763b940aa82df1dd20eec026401d803a00c40d9401d80620264018810d002e007424b809a803b10042f3877b1e9a005c7b0801d2526026a00ec39f0e6200461028041004a009c008801d0086020c00f847b041a033c02b8080803f009c008802b092e10042db8001003a010c041805d0bca012c02282050ef64d3c38e81e92c9a007c21b402b803a010c041805d0022010410280c900de03fc23d819f230d007e2f886bf01be4e2200ec02b00ba004401d82050002011400e802b00ba009c2f2802504221d7c3a3877b1f6a3d340088053092e4a4ca05856d073e42ac0ee807b039d004602081af0022007c108802b80020ad4022801d020d007e015805f0142009401385e50ef63d3402382b5003d011e0068007232e0c9c2278027004a0af42f2820500b6011cb2980490219017e0008045003a01f401280270bca1dec7a68f490219017602081ae80b717c43bd916b0da20732029c08d057a03fa01dc001008a00740be821100a602ec01d808f269e03fa029c04500022b84039809d0c5a03f2020c001008a014c0204059803a059a029c01100b2014c06b802680a7020c0228001013a08e4041800101fa097c022809d15c20814053819f04da1ad4360805c8097012c02280430002004431780ea8097011404d805300b6010c00882b50106011402f800d0002012c09482d305123f1c77e878d0d6e065c7ea84bb22a9017e02f8043002202c4006405f80b6010c0088001031e035c3618ae100bb55740594053801a014c00384970219014e0068029035e016c008804301060114102800119a6465c05683271faa1aec35a87471e9a014c02e84f903e604a47fc405d80b6003466980ad1faa1adc36d86bd0ce6465c19b844f0052122c1ab80010a7e02dc8f084c900a2055ca9a80f508522b8202dc04300b3020c03e4057801a40b435a8f4d04be0af49668ab901ee016c024c5b71f8e122c24b81d4808700040228041802200740188211035e009405d807d040a01140be85f10eaa3ea466680aa807717c436887551f520454808403180520032015c0450002007403e4027808a026a012c00101b900462ab8001801a01040008131004e05f40068025000e0004090803300220f7c108824b03320132013c00d14fe0002012c011021a000404d849702710046006822900030034014800124fa06bc00880c3004a05f401d401180220acc00680070202009c056818b084a0e1c0b4902e804f003401481ff001a0004012802924fa06bc03b817d1f8100460068029004a000493e81af002100960068029004a0004ad9856d09c219ac006807525ea084404d810d0142031c0f584a1047606bc08888a4804b00940d9802a804b00942cb8599005600341558001034a46e49b28027035100ae03a82110061009603a82110002003404d83df0066010c2f28849285206cc0d286b526ca0d340b2802503fa00aa01dc1fd0ef500ae003814b01150006000800d007601141a3822d2129000601d8001001a01140d68347125201240158925304e064c4c080ad00ae2294112823b073e06e41394057801a0d1c4948925084210e40569827032615b40ee823d017e027c474855904e60904050808701cd00ae01d8001001a0d1c10b8001035a003401d804509b6434c8808057010e609c290905f03da064c01581691bfe03dc975807c805702b40154057801a609c0c9834712522494045823b084202b44528439017e027c0ea82730916028435e970501750126042800c80030114000803b001a0114c138fef03260d1c0148049035241740c281832d76236c045817d015a07fc026c1b324b901260068029008a00ecc138fef09b60d1c8ee808b2d764672022c041001900ee006803b008300a400b403b813617940cd8d87040a003405083df108200a4063401181360284086821101da459403e400d80d200ec03a801101420424026800d0bca1df438c810d02be032a01dc07d009a00ec05d85e9001a456a01dc07d0bd20044084803b001a17c435f86d100b20044020820500fa042400681c9230d0106006803b00fa004408484630bd217c435f8044802300440268041026201f2020c15b0422)))) (q (q (ReplayFast.packedGroup 6 0x294013836923ea15dc00993cb1bb201fcbed4013807223dc01880748023053c006c005008600b40398577004e0f7c01c9539001a0da40188011171e076cb4a400da3163cdc0208636800b009c002400b8072015c03980131c56569477b800d1df50016002806500de0e3cb49400580de010429f802d0072010c02b8079021200141ef983f004900160378389071e0f5c037838f07120df483a802d0072002c01a90eb002a01cc0028d3d02d9001603980550046015c7858017034e00142548f111c6a3bb42168364806b010c045400b806a002c037838f071241d40218073006e165c0318ea1043a00fa01bc0372f120f44051807d0ab600f203ec0a50a3d002e83a8599006e17d4005407980de0e2483a802d0842109c2cc859d0b4210140c8814480df41d40168078802701d403f81bd002500b603795e7004e0744030807d006e00b4bc4406f83a2018401b85f502b100961ef85e52102014c0128a5480af010c0398bd103a20f7c01c81bd00e6298a018c0390cc6198428c9200801f0fe403980230086003c0188057002a02541ed8089011a15dc0a3806f01c6054471c408d8aee3c9a044c0230086003c71b8519171e110c5dc407780860742037c0231d1e05340a98e4b1d0a054470281d1085a1e1401c40579dda051c73d815101c63882018c043001e008c2148b8f006200542548b808063010c039857703a200e42898519071e198c1ef400f801e0fe400a400f8046003c25784a900de3a22007c3df1dce02540188825048a015c744806f07ba003c1fa406f828e3c4202bc3df1dce00c41228825012a055c09f805702a63c4202bc3dd038a418a028c4290105008e0118043809a01ba011c0431e3e009c01181473031008e03980431e3e009c2bb802307be34f46498051006201dc790808900ae01044208052811305b411f83890ac2074ca9c402380e634f41fc814d0045010e0398089171e010c5e840898112022e0398576811302240e896d0811301dc79081d106de3c14af28f1706d201041ba837d0c6e0054695904b030d01de03981d1000e56aa00bc0731e02005c03b4079abf20f7a002c05500f228345c0400380060012009c003002501b6001806c800310d4000408794060002042c3c50001020e00189da8103000c4ae407f800627a203ecd1f000101ee00197ec80f3000c5364077800636c203ac003133901ce7b8800080e3178c000406f9eea0002035c455000101a67b9800080cf188c00040658c520002031c5d5000101862e1800080bf1704000405d88a6000202dc00315d901660018ad480af000c565405580060b4a029c00315ed01460018afa809b153c000404b8006283a024c00304b1011e0018914808b1774000403b8bc2000201bc5df000100ce0018a088063000c577402980062bf2013c00304ad00962f2877b0d820b0411381ee8043000c570401f800218a426794f3098d005600a80251a51005600a8e8b003e3c640748020803f005400f80db004340346ef401f8002000c229801f20ee0054745900d0292377c09b800902c6220200ac001000641dc806814320ea0154b2b8ddf1c623ac400a80211e06037c04b8f1908aa0e441bd81711e3a3c340e581c7061600e477c8df703b211a2012c00304ae3ba41ef805127ee07847fa8eb0803f000422a8f19003e377c81d8e3101ca4034694401f81d2037c74581431c61007600182808033000c5ee801c80070004012825d0006007c162810900620f7c00c843917ba01349d98419008a22ba012c00107be00cc00c85d9004a064c0ce928714a900960008031003e219400182c50212006421c92c70099000e0008019004e01440188439003e01340258003008e2f7401283fd01961c4c38d8675005200c401d886e804b000400f82c5021200c400c8439009222ba001c04d000600c401b40038002179400c8027071a01345459077003e00c4062825d17ba000c012805307820efca538da901a622ba029c001058a00c400f889504ea2c52026c001058a007c5ad8031114628b46a98b46804f00cc0188026809700041628031003e23045c082751499011e00082c50062007c4678a6304ea2e5a01bc03710dd00960188001003200cc2ec892b00490116000871b0d7e09c433a87130d82006421c80d3298e01aa01dc001003210e412e8434806f02d451d40338062007c5ee83df008a0004018801f018a011c6ee8019058a00ec06684311bc6051c6dc823107220e1c83a8037006625546e0404580020064018801f018a0b140258039008a00ec1fe84390212105438d86750c563694079978501b2075c15890bb1b81012e02581d0808f000400c804b0062007c062837b06f233746f281df1c6d011600082c5008a011c00f8b6c808b007c5ad803b006203142498de3028e36e40ae88a2807700ec05c8001008a0b14026855123664d1c2cb912514762e044e2807116290136000934707be00c400f80c503561d2c6e0404ba36a0002024c15d0055011e0008089003e3e640188019236a280c1c880c517ba07441ef81ab19ba00e40eb8dc0808b00c4457404389262ee2020c551000100ee00f8b468067000428591b280634604000402982ba03d2013c00100321764012c00101824d1c012801f018a0f7c6838027005233840f381e319ad00a68a481ab217605fc8df91aa804f) (ReplayFast.packedGroup 4 0x17c0338087089251bc0d08b608027001c002805d0212087c5c7957116d10046002805d145a004421c816323fe24d4015871b03c203ea008ca3f1446017c0338448801f124c5c783df043e28ea006c00500ba001c00c400b94924c445be400780d60016002800700e201040d5800d071e004c02183df03a23cda003c013001a0014011800700820dd41c781ab07be004427e8eaf085a10a470781511d69001e011804300e601a401d85f50b3600540038357085201dc01c800f02a615dc76481510015003e0098043000a048c0078eec800f010c0e880070072005c0278f12802f004c00683770631001e009804300e6001a00ac013008600140398b8f01063bbc00a8007800e3b9a00ac0430a2e38da009c0050091003e03683de801b010c002805700920034038853f008206ac1ef800f0026210c752806d002a01ec2b3801f12ed005689487411e9a0054486804a802b091c9568976802300140d580490e96020c752400f80ca122c263400d802a00440028049001a0214007400d802200341ef80050356012402b80730026210c752857700da0744b5840138102295490b80528023001402481d106d23fbc1ef95f906fa3cda006c0050356008c02484a90cb63abc0288ea4800b00440068149000a00b4021805700e6054406c903b0036)) (q (ReplayFast.packedGroup 3 0x87c5c7824f0025003e002805d1459002e00380010012001402e8109087200bc8594009800a0174084843916b600541ef80112ae2315c8b88201273a064c0cc8aab0db6096c13589728003001c002805d001a000400783df002204245ad83df0916001421c84972ae2002462b917103320674555897304a2002a00ac05b008e087c019400f87be003c008cb8f043e28d2007c00500ba00245ad81090872315cab8819d14a2021c0054001801e0f7c003800500ba0424008802100b2012c002843904ba16fc1fe80d3252a483c38986c3000209f40de80288023001c002805d02120044009c007000a017408484390026) (q (ReplayFast.packedGroup 1 0x2401380030009002683b900d13190016697918b1dde07847fa8eb68003001c002805d00020024005802100b23eb4025400b87be001c004800b001e) (ReplayFast.packedGroup 0 0x741ef8007001a0004030804d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32367 : (runProg 6 (evenMask 217) (s32367,get4 s32367 0) p32367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h107 h110 h117 h118 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4523,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z5432 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3233 u64 64),Z7188,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4981,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5539 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),Z6518,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,Z7439,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z626 79),(R Z5104 u84 84),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1655,(R (R Z5651 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2586 u58 58),Z6789,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3672,(R Z7740 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z843 65),Z5225,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1856 100),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2942 57),Z6957,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3876⟩⟩,⟨⟨⟨Z35,Z4647,Z35,Z35⟩,⟨Z1116,(R Z5463 u91 91),Z1116,Z1116⟩,⟨(R Z2183 u110 110),(R Z6195 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3263 u125 125),(R Z7238 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z5016,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),Z5561,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u79 Z2437 79),Z6618,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3521,Z7497,Z3521,Z3521⟩⟩,⟨⟨(R Z676 u30 30),(R Z5138 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6837,Z2639,Z2639⟩,⟨Z3719,(R Z7764 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u26 Z884 26),(R Z5259 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1893,(R (R Z5825 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z7040,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4912 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5481 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R Z6363 u28 28),Z2248,Z2248⟩,⟨Z3333,Z7287,Z3333,Z3333⟩⟩,⟨⟨Z484,(R (R Z5039 u56 56) u120 120),Z484,Z484⟩,⟨Z1560,Z5598,Z1560,Z1560⟩,⟨Z2498,Z6716,Z2498,Z2498⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1749 100),(R Z5754 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,Z6885,Z2668,Z2668⟩,Z3775⟩,⟨⟨Z938,(R Z5279 u107 107),Z938,Z938⟩,⟨Z1943,(R (R Z5851 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u121 Z3045 121),(R Z7085 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4199⟩⟩,⟨⟨⟨Z267,(R Z4953 u91 91),Z267,Z267⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2316,Z6434,Z2316,Z2316⟩,⟨Z3384,Z7340,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z551 12),(R Z5066 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1634,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6746,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,(R Z7650 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z774,(R (R (R Z5190 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨(R Z1789 u36 36),(R (R Z5776 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6904,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3835⟩,⟨⟨Z982,Z5301,Z982,Z982⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3121,(R Z7133 u28 28),Z3121,Z3121⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4543 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1092,(R Z5436 u91 91),Z1092,Z1092⟩,⟨(R u121 Z2126 121),Z6074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3244,Z7200,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z338 7),Z4990,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5543,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2368 62),(R Z6538 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3495,(R Z7446 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z632,(R Z5108 u84 84),Z632,Z632⟩,⟨Z1659,(R (R Z5714 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2608 u118 118),(R Z6796 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3689,(R Z7746 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5232 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1860 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2946 57),Z6976,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u118 118),(R Z5467 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2194,Z6298,Z2194,Z2194⟩,⟨(R u126 Z3302 126),Z7244,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5022 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),Z5566,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,Z6642,Z2459,Z2459⟩,⟨Z3531,Z7518,Z3531,Z3531⟩⟩,⟨⟨Z683,(R (R (R Z5145 u56 56) u84 84) u120 120),Z683,Z683⟩,⟨Z1718,(R (R Z5735 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2645,(R Z6843 u28 28),Z2645,Z2645⟩,⟨Z3737,(R Z7768 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z5830,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7048,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,(R Z5488 u91 91),Z1196,Z1196⟩,⟨(R u12 Z2255 12),Z6382,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨(R Z491 u90 90),Z5046,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1579 u15 15),Z5603,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2502 u110 110),Z6723,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3589,Z7586,Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u100 Z1753 100),(R Z5759 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2690 u36 36),Z6889,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3782⟩,⟨⟨Z943,Z5285,Z943,Z943⟩,⟨Z1951,(R (R Z5860 u56 56) u120 120),Z1951,Z1951⟩,⟨Z3071,Z7093,Z3071,Z3071⟩,Z4223⟩⟩,⟨⟨⟨Z290,(R Z4958 u91 91),Z290,Z290⟩,⟨(R (R Z1282 u90 90) u91 91),Z5511,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2321,Z6450,Z2321,Z2321⟩,⟨Z3390,Z7364,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z559 12),(R Z5071 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1639,(R (R Z5629 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2564,Z6751,Z2564,Z2564⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z787 79),(R Z5209 u91 91),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5782,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2792 62),Z6913,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩,⟨⟨(R Z992 u28 28),(R (R Z5311 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7141,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4579 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z5441 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨Z3254,Z7211,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z342 7),Z5005,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),Z5549,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2406,(R Z6554 u28 28),Z2406,Z2406⟩,⟨Z3503,(R Z7451 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z644,(R Z5114 u84 84),Z644,Z644⟩,⟨(R u1 Z1678 1),(R Z5718 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6807,Z2613,Z2613⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z859,Z5237,Z859,Z859⟩,⟨(R u100 Z1864 100),(R Z5809 u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4723 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z5472 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z446 26),(R Z5027 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1541 126),(R (R Z5574 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z6666,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,(R Z7526 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z690,(R Z5149 u84 84),Z690,Z690⟩,⟨(R Z1736 u36 36),(R (R Z5740 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩,⟨Z3754,Z7792,Z3754,Z3754⟩⟩,⟨⟨(R Z915 u90 90),Z5269,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z7055,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4922 u91 91),Z141,Z141⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5493 u91 91),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2280,Z6398,Z2280,Z2280⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z497 12),Z5056,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u79 Z1595 79),Z5609,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2507,Z6731,Z2507,Z2507⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1757,(R (R Z5765 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u100 Z2706 100),Z6893,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3789⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5291,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5867 u56 56) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7105,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4964 u91 91),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5516,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6482,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3433,Z7386,Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5092 u84 84) u91 91),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1644,Z5636,Z1644,Z1644⟩,⟨Z2572,Z6760,Z2572,Z2572⟩,⟨Z3644,(R Z7696 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5214 u91 91),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u100 Z1848 100),(R Z5789 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6922 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3862⟩,⟨⟨Z1054,(R Z5421 u91 91),Z1054,Z1054⟩,⟨(R Z2052 u36 36),Z6006,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7158,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4621,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R Z5457 u91 91),Z1107,Z1107⟩,⟨(R Z2162 u58 58),Z6142,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3258 u125 125),Z7220,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5012 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1473,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1473,Z1473⟩,⟨(R Z2423 u15 15),Z6570,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3512,Z7490,Z3512,Z3512⟩⟩,⟨⟨Z657,(R Z5122 u84 84),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5724 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6816,Z2632,Z2632⟩,⟨Z3713,(R Z7759 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5244 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u100 Z1868 100),(R Z5816 u107 107),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2956 121),Z7016,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4907 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨Z3325,(R Z7256 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z5033 u56 56) u120 120),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1553,Z5580,Z1553,Z1553⟩,⟨Z2486,Z6702,Z2486,Z2486⟩,⟨Z3566,(R Z7530 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z701 u110 110),(R Z5155 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u100 Z1741 100),(R (R Z5750 u56 56) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,⟨Z3760,Z7851,Z3760,Z3760⟩⟩,⟨⟨Z921,Z5275,Z921,Z921⟩,⟨Z1931,(R (R Z5844 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z7072 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5498 u91 91),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3376,Z7334,Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z5062 u84 84),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5616,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6735,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7595 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z769 12),(R Z5181 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1779,Z5769,Z1779,Z1779⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3824⟩,⟨⟨Z974,Z5296,Z974,Z974⟩,⟨(R u7 Z1981 7),Z5954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3117,(R Z7128 u28 28),Z3117,Z3117⟩,(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4971,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1363 u28 28),(R Z5533 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z6502,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z7419,Z3446,Z3446⟩⟩,⟨⟨Z609,(R (R Z5097 u84 84) u91 91),Z609,Z609⟩,⟨Z1651,Z5642,Z1651,Z1651⟩,⟨(R Z2581 u58 58),Z6775,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3651,(R Z7736 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z5220 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),(R Z5794 u107 107),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2938 57),Z6931,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3868⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5425 u91 91),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6022,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7169,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1083,(R Z5433 u91 91),Z1083,Z1083⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3234 u64 64),Z7189,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4985,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5540,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),Z6522,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,Z7440,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z628 79),(R Z5105 u84 84),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1656,Z5652,Z1656,Z1656⟩,⟨Z2589,Z6791,Z2589,Z2589⟩,⟨Z3675,(R Z7743 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z845 65),Z5227,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1857 100),(R Z5800 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2943 57),Z6960,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z5464 u91 91) u107 107),Z1119,Z1119⟩,⟨(R Z2185 u110 110),Z6206,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3291 126),Z7240,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5018 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),(R (R Z5563 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u79 Z2443 79),Z6622,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3522,Z7499,Z3522,Z3522⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5139 u84 84) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),Z5731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z6839 u28 28),Z2640,Z2640⟩,⟨Z3722,(R Z7765 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z887,Z5260,Z887,Z887⟩,⟨(R Z1894 u53 53),Z5826,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7042,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4913 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R Z5482 u91 91),Z1182,Z1182⟩,⟨(R u12 Z2249 12),Z6370,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3337,Z7288,Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5040,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1566,(R Z5599 u107 107),Z1566,Z1566⟩,⟨Z2499,Z6717,Z2499,Z2499⟩,⟨Z3574,(R Z7578 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5163 u84 84) u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1750 100),(R Z5755 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2670,Z6886,Z2670,Z2670⟩,Z3776⟩,⟨⟨Z940,(R Z5280 u107 107),Z940,Z940⟩,⟨Z1948,Z5852,Z1948,Z1948⟩,⟨(R u121 Z3046 121),Z7086,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4211⟩⟩,⟨⟨⟨Z268,(R Z4955 u91 91),Z268,Z268⟩,⟨(R u57 Z1248 57),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z6438,Z2318,Z2318⟩,⟨Z3385,Z7342,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z553 12),(R Z5067 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1635,(R Z5623 u107 107),Z1635,Z1635⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6748,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7688 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1790 u36 36),Z5777,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6906,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3837⟩,⟨⟨Z983,Z5302,Z983,Z983⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3123,(R Z7134 u28 28),Z3123,Z3123⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4555 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1095,(R Z5437 u91 91),Z1095,Z1095⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3245,Z7202,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z339 7),Z5002,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5544,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z3498,(R Z7448 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z635,(R Z5109 u84 84),Z635,Z635⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6799,Z2610,Z2610⟩,⟨Z3690,(R Z7747 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1861 100),(R Z5805 u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2947 57),Z6986,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4681 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),(R Z5468 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2196,Z6306,Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z7248 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R Z5023 u107 107),Z436,Z436⟩,⟨(R u126 Z1530 126),(R (R Z5569 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2461,Z6646,Z2461,Z2461⟩,⟨Z3534,Z7520,Z3534,Z3534⟩⟩,⟨⟨Z684,(R Z5146 u84 84),Z684,Z684⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨Z2646,(R Z6844 u28 28),Z2646,Z2646⟩,⟨Z3739,Z7778,Z3739,Z3739⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R (R Z5835 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,Z7049,Z3018,Z3018⟩,Z4119⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,(R Z5489 u91 91),Z1203,Z1203⟩,⟨(R u12 Z2258 12),Z6386,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5048 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u79 Z1582 79),(R (R Z5605 u56 56) u120 120),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2503 u110 110),Z6725,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3591,(R Z7588 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5170 u84 84),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u100 Z1754 100),Z5761,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2694,Z6890,Z2694,Z2694⟩,Z3783⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z5286,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1954,(R (R Z5861 u56 56) u120 120),Z1954,Z1954⟩,⟨Z3079,Z7096,Z3079,Z3079⟩,Z4227⟩⟩,⟨⟨⟨Z291,(R Z4959 u91 91),Z291,Z291⟩,⟨(R u26 Z1296 26),(R Z5512 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2332,(R Z6454 u28 28),Z2332,Z2332⟩,⟨Z3425,Z7377,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z561 12),(R Z5072 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1640,Z5632,Z1640,Z1640⟩,⟨Z2566,Z6753,Z2566,Z2566⟩,⟨Z3635,(R Z7693 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z788 79),(R Z5211 u91 91),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1845 100),(R (R Z5786 u56 56) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6918,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3859⟩,⟨⟨(R Z994 u28 28),Z5312,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u62 Z3181 62),Z7148,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),(R Z5454 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u58 58),Z6118,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3255,Z7216,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z343 7),Z5006,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1470 u30 30),Z5550,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R Z6555 u28 28),Z2407,Z2407⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z5117 u84 84),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5719 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6808 u28 28),Z2619,Z2619⟩,⟨Z3707,(R Z7752 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z864,(R Z5238 u107 107),Z864,Z864⟩,⟨(R u100 Z1865 100),(R Z5810 u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4727 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R Z5473 u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨Z3318,(R Z7253 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5028 u107 107),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2477 u64 64),Z6682,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,(R Z7527 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z692,(R Z5150 u84 84),Z692,Z692⟩,⟨(R Z1738 u36 36),Z5741,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2660,Z6857,Z2660,Z2660⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5270,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5840 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z3022 57),Z7064,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4926,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5494 u91 91),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u100 Z2282 100),Z6402,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5058 u84 84) u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5610,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u57 Z2509 57),Z6732,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7592 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5176 u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1758,Z5766,Z1758,Z1758⟩,⟨(R (R Z2714 u84 84) u120 120),Z6894,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3800⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5292,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z1972 u110 110),(R (R Z5872 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7118 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4965 u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5518 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6486,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3437,(R Z7401 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1646,Z5637,Z1646,Z1646⟩,⟨Z2573,Z6762,Z2573,Z2573⟩,⟨Z3645,Z7727,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R Z5215 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1849 100),(R Z5790 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2850 u56 56),Z6925,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3863⟩,⟨⟨(R u117 Z1056 117),(R (R Z5422 u91 91) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6010,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3200 126),Z7163,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4623,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5458 u91 91),Z1108,Z1108⟩,⟨Z2164,Z6162,Z2164,Z2164⟩,⟨(R Z3259 u125 125),Z7222,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z5013,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R Z5557 u107 107),Z1475,Z1475⟩,⟨(R Z2426 u15 15),Z6574,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3515,(R Z7491 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z663,(R (R (R Z5124 u56 56) u84 84) u120 120),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5725,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6829 u28 28),Z2634,Z2634⟩,⟨Z3715,(R Z7760 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z877,Z5245,Z877,Z877⟩,⟨(R u100 Z1869 100),Z5817,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2957 121),Z7024,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4908 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z459 26),Z5034,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1554,(R (R Z5584 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2487,Z6710,Z2487,Z2487⟩,⟨Z3568,Z7543,Z3568,Z3568⟩⟩,⟨⟨(R Z702 u110 110),(R Z5156 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1743,(R (R Z5751 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2664,Z6878,Z2664,Z2664⟩,Z3762⟩,⟨⟨Z924,Z5276,Z924,Z924⟩,⟨Z1935,Z5845,Z1935,Z1935⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4934 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1235,Z1235⟩,⟨Z2296,Z6418,Z2296,Z2296⟩,⟨Z3378,Z7336,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z547 12),(R Z5063 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6737,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3615,(R Z7596 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z770 12),(R Z5182 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1782,(R (R Z5771 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u117 Z2764 117),Z6898,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3825⟩,⟨⟨Z976,Z5297,Z976,Z976⟩,⟨(R u7 Z1984 7),Z5958,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3118,(R Z7129 u28 28),Z3118,Z3118⟩,(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4973,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1364 u28 28),Z5534,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),Z6506,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,(R Z7434 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1652,(R (R Z5644 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2582 u58 58),Z6779,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3661,(R Z7737 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z825 1),(R Z5221 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1853 100),(R Z5795 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2939 57),Z6932,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3873⟩,⟨⟨Z1076,(R Z5426 u91 91),Z1076,Z1076⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨Z3211,Z7170,Z3211,Z3211⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R (R Z5434 u91 91) u107 107),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6059,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3235 u64 64),(R Z7192 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4988 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5541,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z6526,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,(R Z7444 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5106 u84 84) u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1657,Z5709,Z1657,Z1657⟩,⟨Z2602,Z6793,Z2602,Z2602⟩,⟨Z3677,(R Z7744 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z847 65),Z5228,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1858 100),(R Z5801 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2944 57),(R Z6961 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4661 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),(R Z5465 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2187 u110 110),Z6226,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3293 126),Z7241,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5019,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u125 125),Z5564,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2448 u103 103) u107 107),Z6626,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3525,(R Z7512 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z678 u30 30),(R Z5141 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1706,Z5732,Z1706,Z1706⟩,⟨Z2642,(R Z6840 u28 28),Z2642,Z2642⟩,⟨Z3733,(R Z7766 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z897,Z5261,Z897,Z897⟩,⟨Z1902,Z5827,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4914 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1187,Z1187⟩,⟨(R u12 Z2252 12),Z6374,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5044 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1577 u15 15),Z5600,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2500,Z6718,Z2500,Z2500⟩,⟨Z3575,Z7581,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5165 u84 84),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1751 100),(R Z5756 u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2675,Z6887,Z2675,Z2675⟩,Z3778⟩,⟨⟨Z941,(R (R (R Z5282 u56 56) u107 107) u120 120),Z941,Z941⟩,⟨Z1949,(R (R Z5854 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u121 Z3055 121),Z7088,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4213⟩⟩,⟨⟨⟨Z269,(R Z4956 u91 91),Z269,Z269⟩,⟨(R u121 Z1279 121),(R Z5508 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z6442,Z2319,Z2319⟩,⟨Z3386,Z7347,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z555 12),(R Z5068 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7689 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z778,(R Z5192 u84 84),Z778,Z778⟩,⟨Z1791,Z5778,Z1791,Z1791⟩,⟨(R u62 Z2789 62),(R Z6907 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3841⟩,⟨⟨Z986,(R (R Z5304 u56 56) u120 120),Z986,Z986⟩,⟨(R u7 Z1995 7),Z5982,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4559,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1097 u30 30),(R Z5438 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2131 u107 107),Z6086,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3246,Z7204,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z340 7),(R Z5003 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z5545,Z1447,Z1447⟩,⟨Z2402,(R Z6546 u28 28),Z2402,Z2402⟩,⟨Z3500,(R Z7449 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),Z5716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),Z6802,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,(R Z7749 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),Z5234,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),(R Z5806 u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6990,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4683 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2198,(R Z6310 u28 28),Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z7249 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z5024 u107 107),Z440,Z440⟩,⟨(R u126 Z1535 126),Z5570,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,Z6650,Z2463,Z2463⟩,⟨Z3545,(R Z7522 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z686,(R Z5147 u84 84),Z686,Z686⟩,⟨(R Z1734 u36 36),Z5737,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,(R Z6845 u28 28),Z2647,Z2647⟩,⟨Z3741,Z7779,Z3741,Z3741⟩⟩,⟨⟨(R Z913 u84 84),Z5267,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5836 u56 56) u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3019 57),Z7051,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u12 Z2261 12),Z6390,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z5054 u56 56) u120 120),Z493,Z493⟩,⟨Z1583,Z5607,Z1583,Z1583⟩,⟨(R Z2504 u110 110),Z6726,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3593,(R Z7589 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5171 u84 84),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨(R u100 Z2695 100),(R Z6891 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3784⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5287,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7097 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4231⟩⟩,⟨⟨⟨Z292,(R Z4960 u91 91),Z292,Z292⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5514,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6462,Z2339,Z2339⟩,⟨Z3427,Z7384,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5088 u84 84) u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1641,Z5633,Z1641,Z1641⟩,⟨Z2567,(R Z6754 u28 28),Z2567,Z2567⟩,⟨Z3641,(R Z7694 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z794 79),(R Z5212 u91 91),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1846 100),(R (R Z5787 u56 56) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,Z6919,Z2825,Z2825⟩,Z3860⟩,⟨⟨Z1023,(R Z5418 u91 91),Z1023,Z1023⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u62 Z3182 62),Z7154,(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5455 u91 91) u107 107),Z1103,Z1103⟩,⟨(R Z2159 u58 58),Z6126,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3256,(R Z7217 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5009 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),(R Z5552 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,(R Z6562 u28 28),Z2409,Z2409⟩,⟨Z3506,Z7483,Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z5120 u84 84),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6811,Z2620,Z2620⟩,⟨Z3708,(R Z7753 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u26 Z866 26),Z5239,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u100 Z1866 100),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2953 121),(R Z6998 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4904 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z5474 u91 91) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z453 12),Z5029,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1546 126),Z5576,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2480 u64 64),Z6694,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3563,(R Z7528 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z695,(R Z5151 u84 84),Z695,Z695⟩,⟨(R u100 Z1739 100),Z5742,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2661,Z6858,Z2661,Z2661⟩,⟨Z3758,Z7814,Z3758,Z3758⟩⟩,⟨⟨Z917,Z5271,Z917,Z917⟩,⟨Z1928,Z5841,Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z7068,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4927,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u100 Z2285 100),Z6406,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨Z509,(R Z5059 u84 84),Z509,Z509⟩,⟨Z1606,(R (R Z5614 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2516 57),Z6733,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,(R Z7593 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u79 Z754 79),(R Z5178 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1763,Z5767,Z1763,Z1763⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3810⟩,⟨⟨Z971,Z5293,Z971,Z971⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5915 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3102,Z7124,Z3102,Z3102⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4966,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1358,Z5519,Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6494 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3439,Z7407,Z3439,Z3439⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5094 u84 84) u91 91),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3647,(R Z7733 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R Z5216 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1850 100),(R Z5791 u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u117 Z2862 117),Z6926,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3864⟩,⟨⟨(R u117 Z1058 117),(R Z5423 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6014,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3203 126),Z7167,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z5459 u91 91),Z1110,Z1110⟩,⟨Z2166,Z6190,Z2166,Z2166⟩,⟨(R Z3260 u125 125),Z7223,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z5014,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,Z5559,Z1484,Z1484⟩,⟨Z2430,Z6594,Z2430,Z2430⟩,⟨Z3517,Z7492,Z3517,Z3517⟩⟩,⟨⟨Z674,(R Z5125 u84 84),Z674,Z674⟩,⟨(R u65 Z1700 65),Z5726,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6832,Z2635,Z2635⟩,⟨Z3716,(R Z7761 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u26 Z879 26),Z5246,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z1870 100),(R (R Z5820 u56 56) u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2961 121),Z7038,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4910 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z6359,Z2245,Z2245⟩,⟨Z3327,Z7261,Z3327,Z3327⟩⟩,⟨⟨(R u26 Z460 26),Z5036,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1557,(R (R Z5585 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2489,Z6713,Z2489,Z2489⟩,⟨Z3569,Z7548,Z3569,Z3569⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5158 u84 84) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1744,Z5752,Z1744,Z1744⟩,⟨Z2665,Z6879,Z2665,Z2665⟩,Z3763⟩,⟨⟨Z926,(R Z5277 u107 107),Z926,Z926⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨(R u57 Z3033 57),Z7082,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5501 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2299,Z6422,Z2299,Z2299⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5064 u84 84) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5618 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7614,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1787 u36 36),Z5772,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6899,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3830⟩,⟨⟨Z977,Z5298,Z977,Z977⟩,⟨(R u7 Z1986 7),Z5966,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3119,(R Z7130 u28 28),Z3119,Z3119⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4976 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1365 u28 28),Z5535,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),Z6510,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,Z7436,Z3452,Z3452⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5101 u84 84) u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1653,Z5646,Z1653,Z1653⟩,⟨(R Z2584 u58 58),Z6780,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z827 1),Z5222,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1854 100),(R Z5796 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2940 57),Z6933,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3874⟩,⟨⟨Z1077,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z7182,Z3231,Z3231⟩,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4541 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1089,(R Z5435 u91 91),Z1089,Z1089⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3242,Z7198,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z337 7),Z4989,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5542 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2367 62),Z6530,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,(R Z7445 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z631,(R Z5107 u84 84),Z631,Z631⟩,⟨Z1658,Z5711,Z1658,Z1658⟩,⟨(R Z2607 u118 118),Z6795,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3679,(R Z7745 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z849 65),Z5229,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),(R Z5802 u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2945 57),Z6969,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4663 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),(R Z5466 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2188 u110 110),Z6294,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3294 126),Z7243,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5021 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),Z5565,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,Z6638,Z2454,Z2454⟩,⟨Z3528,Z7515,Z3528,Z3528⟩⟩,⟨⟨Z680,(R Z5142 u84 84),Z680,Z680⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨Z2644,(R Z6841 u28 28),Z2644,Z2644⟩,⟨Z3735,(R Z7767 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨(R u117 Z1903 117),(R (R Z5829 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7046,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4915 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5486 u91 91),Z1193,Z1193⟩,⟨Z2254,Z6378,Z2254,Z2254⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5045,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1578 u15 15),Z5601,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2501 u110 110),Z6720,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3579,Z7584,Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5166 u84 84),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1752 100),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2681,Z6888,Z2681,Z2681⟩,Z3780⟩,⟨⟨Z942,(R Z5283 u107 107),Z942,Z942⟩,⟨Z1950,Z5856,Z1950,Z1950⟩,⟨(R (R Z3069 u91 91) u107 107),Z7091,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,Z4215⟩⟩,⟨⟨⟨Z270,(R (R Z4957 u91 91) u107 107),Z270,Z270⟩,⟨(R u121 Z1280 121),Z5510,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z6446,Z2320,Z2320⟩,⟨Z3388,(R Z7356 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1638,Z5626,Z1638,Z1638⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z782 u15 15),(R Z5208 u91 91),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u100 Z1794 100),(R (R Z5780 u56 56) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩,⟨⟨Z989,(R (R Z5310 u56 56) u120 120),Z989,Z989⟩,⟨(R u7 Z1996 7),Z5986,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4567,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨Z3247,(R Z7205 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z341 7),Z5004,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z5548 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2404,(R Z6550 u28 28),Z2404,Z2404⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z641 79),(R Z5113 u84 84),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1672 1),(R Z5717 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u118 118),Z6804,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3692,(R Z7750 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z856 65),Z5236,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1863 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2949 121),(R Z6992 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4699 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z5471 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6318,Z2204,Z2204⟩,⟨(R Z3315 u120 120),(R Z7250 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u126 Z1536 126),Z5571,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,Z6658,Z2472,Z2472⟩,⟨Z3546,(R Z7524 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z689,(R (R Z5148 u84 84) u107 107),Z689,Z689⟩,⟨(R Z1735 u36 36),Z5738,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2649,(R Z6846 u28 28),Z2649,Z2649⟩,⟨Z3752,Z7791,Z3752,Z3752⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5268 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4920 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5492 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 Z2279 100),Z6394,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,Z7314,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5055 u56 56) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u79 Z1589 79),(R Z5608 u107 107),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2506 u110 110),Z6729,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5172 u84 84),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨(R u100 Z2700 100),Z6892,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3786⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5289 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1963,(R (R Z5866 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7103,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4963 u56 56) u91 91) u120 120),Z293,Z293⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5515,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6466,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,Z7385,Z3428,Z3428⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R (R Z5089 u84 84) u91 91),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1643,(R (R Z5635 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2570,Z6757,Z2570,Z2570⟩,⟨Z3642,(R Z7695 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z800,(R (R Z5213 u91 91) u107 107),Z800,Z800⟩,⟨(R u100 Z1847 100),Z5788,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2842,Z6920,Z2842,Z2842⟩,Z3861⟩,⟨⟨(R Z1046 u53 53),(R Z5420 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2045,Z6002,Z2045,Z2045⟩,⟨(R u62 Z3191 62),Z7156,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4409 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4619 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5456 u91 91),Z1105,Z1105⟩,⟨(R Z2161 u58 58),(R Z6130 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3257,Z7219,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),Z5010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5553 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z6563 u28 28),Z2413,Z2413⟩,⟨Z3509,Z7484,Z3509,Z3509⟩⟩,⟨⟨Z654,(R Z5121 u84 84),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5723 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6814,Z2623,Z2623⟩,⟨Z3710,(R Z7755 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u26 Z873 26),Z5240,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u100 Z1867 100),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2955 121),(R Z6999 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4906 u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z5475 u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨Z3323,(R Z7255 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z5030,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R Z1547 u90 90),(R (R Z5578 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,Z6698,Z2485,Z2485⟩,⟨Z3564,(R Z7529 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u100 Z1740 100),(R (R Z5744 u56 56) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2662,Z6865,Z2662,Z2662⟩,⟨Z3759,Z7849,Z3759,Z3759⟩⟩,⟨⟨Z919,(R (R Z5274 u56 56) u120 120),Z919,Z919⟩,⟨Z1930,Z5842,Z1930,Z1930⟩,⟨(R u57 Z3030 57),Z7069,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4929,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5497 u91 91),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩,⟨⟨(R Z519 u15 15),(R Z5060 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1614,Z5615,Z1614,Z1614⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7594 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R (R Z5180 u56 56) u84 84) u120 120),Z758,Z758⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3823⟩,⟨⟨Z973,(R (R Z5295 u56 56) u120 120),Z973,Z973⟩,⟨(R (R Z1976 u110 110) u118 118),Z5947,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3106,Z7126,Z3106,Z3106⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4970 u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1362 u28 28),Z5532,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2351 62),Z6498,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7413 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z5096 u84 84) u91 91),Z599,Z599⟩,⟨Z1650,(R (R Z5640 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2579,Z6773,Z2579,Z2579⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1851 100),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z6930,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,Z3866⟩,⟨⟨(R u117 Z1067 117),(R Z5424 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2067 100),Z6018,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3206 126),Z7168,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4639 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1114,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1114,Z1114⟩,⟨Z2177,(R Z6194 u28 28),Z2177,Z2177⟩,⟨(R Z3261 u125 125),(R Z7228 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨(R u79 Z2431 79),Z6614,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3519,Z7494,Z3519,Z3519⟩⟩,⟨⟨(R Z675 u30 30),(R Z5126 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z6835,Z2637,Z2637⟩,⟨Z3718,(R Z7763 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u26 Z882 26),Z5258,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7039,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4911 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z5480 u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2246 12),(R Z6362 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3328,Z7262,Z3328,Z3328⟩⟩,⟨⟨Z473,Z5037,Z473,Z473⟩,⟨Z1558,Z5586,Z1558,Z1558⟩,⟨Z2490,Z6715,Z2490,Z2490⟩,⟨Z3570,Z7561,Z3570,Z3570⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5159 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1746,(R Z5753 u107 107),Z1746,Z1746⟩,⟨Z2666,Z6884,Z2666,Z2666⟩,Z3764⟩,⟨⟨Z932,(R Z5278 u107 107),Z932,Z932⟩,⟨Z1937,(R (R Z5850 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z7084,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4952 u91 91),Z247,Z247⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5502 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2310,Z6430,Z2310,Z2310⟩,⟨Z3382,Z7338,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z550 12),(R Z5065 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1633,(R Z5619 u107 107),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7627,Z3617,Z3617⟩⟩,⟨⟨Z772,(R Z5186 u84 84),Z772,Z772⟩,⟨(R Z1788 u36 36),Z5773,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6900,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3833⟩,⟨⟨Z980,(R (R Z5300 u56 56) u120 120),Z980,Z980⟩,⟨(R u7 Z1987 7),Z5970,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3120,(R Z7132 u28 28),Z3120,Z3120⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4978,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),Z5536,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2360 62),Z6514,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,Z7437,Z3454,Z3454⟩⟩,⟨⟨(R Z625 u15 15),(R Z5102 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1654,(R (R Z5650 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2585 u58 58),(R Z6783 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3665,(R Z7739 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),Z5224,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1855 100),(R Z5797 u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2941 57),Z6935,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3875⟩,⟨⟨Z1079,(R Z5429 u91 91),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),Z7184,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32367 ok32367)
