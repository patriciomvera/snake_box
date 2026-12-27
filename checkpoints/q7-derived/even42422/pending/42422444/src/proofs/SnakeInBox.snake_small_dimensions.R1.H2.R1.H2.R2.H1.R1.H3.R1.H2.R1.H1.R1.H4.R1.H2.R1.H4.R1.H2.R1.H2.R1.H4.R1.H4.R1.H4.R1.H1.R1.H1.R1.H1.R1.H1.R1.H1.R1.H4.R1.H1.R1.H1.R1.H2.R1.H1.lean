import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s23837 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820090991149084) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1026922976736215098) (lf 2885984291) (lf 2885984291)) (node (lf 127556839325832) (lf 1130512368188047382) (lf 127556839325832) (lf 127556839325832)) (node (lf 8523800663) (lf 108861986488346) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 1008892084881145884) (lf 1269899) (lf 1269899)) (node (lf 837765199679471754) (lf 13422805064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526426882133) (lf 1130500274902138922) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 7305766433879904206896) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 8456454184) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 136347495645270) (lf 1466515) (lf 1466515)) (node (lf 7181492323) (lf 1130534363923857512) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 711654513434574986) (lf 109957203165236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 1130493675550572552) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261412394) (lf 7453277316283856453644) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 105562444922920))) (node (node (node (lf 1204359) (lf 85767678754844) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 9150539929242110165056) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 137999044608026) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056315) (lf 828753601907441700) (lf 2056315) (lf 2056315))) (node (node (lf 7526974222789667537028) (lf 136349911810076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 1026932871938129996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711950553) (lf 16845766704) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 13289062470) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 11543150636) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 1032278) (lf 12819161239) (lf 12819161239)) (node (lf 1099005867797004452) (lf 828752500516749320) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490145)) (node (node (lf 88521223348365) (lf 125351037157428) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324303) (lf 6493992585651732906004) (lf 69826438324303) (lf 69826438324303)) (lf 1105972))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 12885770304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040714443) (lf 1103500666699710496) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 8781695104366632828964) (lf 2105565) (lf 2105565))) (node (node (lf 1302667) (lf 102260621656104) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 13691240524) (lf 7449600047) (lf 7449600047)) (node (lf 6510321693) (lf 1130512370872401982) (lf 6510321693) (lf 6510321693)) (node (lf 3457321) (lf 15972810820) (lf 3457321) (lf 3457321))) (node (node (lf 14563942551) (lf 918828888023990316) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957909034) (lf 9150612004428334268512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394310) (lf 7010528434717234380808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)) (node (node (lf 253979) (lf 126452293746740) (lf 253979) (lf 253979)) (node (lf 47833655337027) (lf 1130488178797658132) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007667) (lf 720658408315027478) (lf 1007667) (lf 1007667)) (lf 112159515033676))) (node (node (node (lf 1368199) (lf 954848888681562140) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929636) (lf 13422477384) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 102762974726246480931749908) (lf 16845668388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248821441) (lf 828759099868315690) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288604689) (lf 1008918473160097832) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 9150593983432754987092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8523571231) (lf 1103509465343000646) (lf 8523571231) (lf 8523571231)) (lf 3522869)) (node (node (lf 972878685320429704) (lf 123156845821996) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 69823350956091) (lf 16643981418) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904835915977) (lf 118756383326216) (lf 136904835915977) (lf 136904835915977)) (lf 3359103)) (node (node (lf 10625756967207516225552) (lf 918836585679126586) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964805) (lf 1103509461987557396) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 972878684648833046) (lf 1859795) (lf 1859795)) (lf 15301959780)))) (node (node (node (node (lf 286731) (lf 1008892084880736284) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1035930177333149754) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1130522263792844822) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023655) (lf 7305703374689027883040) (lf 2023655) (lf 2023655))) (node (node (lf 42334217805837) (lf 1116978477548650524) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 8412670172889455689804) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287332425) (lf 1130512369530224682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 11811717168) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1117018059967332392) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 15033172054) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789603) (lf 81372987424776) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 1286173) (lf 112156226453556) (lf 1286173) (lf 1286173)) (node (lf 7121298999747529801888) (lf 134702523547656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315742821) (lf 108861046964236) (lf 7315742821) (lf 7315742821)) (lf 126453166161960))) (node (node (node (lf 1335435) (lf 10469408796) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 12885606464) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 1130534358689366042) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007675) (lf 8781397866791225835556) (lf 1007675) (lf 1007675))) (node (node (lf 139275) (lf 94564040146984) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 1117004865827717196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133398212635) (lf 1130531061630828592) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244315) (lf 15973417070) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 837764095804915756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675349635222) (lf 1117015860944044122) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 61029942616135) (lf 7969732104954111623176) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 8117288054694580748428) (lf 136347495612468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 1130494775330652172) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 7305703368091958116372) (lf 16040902862) (lf 16040902862)) (lf 1026922978950807610))) (node (node (node (lf 11074084997) (lf 900805693421453340) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 12885934144) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 8560081975002093977638) (lf 2007229) (lf 2007229))) (node (node (lf 1433735) (lf 102263037575208) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 116555346788436) (lf 16040468655) (lf 16040468655)) (node (lf 15101305045) (lf 1130522266477199422) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 130855172161606) (lf 3391789) (lf 3391789))) (node (node (lf 10805747849) (lf 954857686116761644) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 15033417824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870067985174806694) (lf 828759097586614280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785)) (node (node (lf 10805829787) (lf 16643981364) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1103473178103300116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111830139851395718072385586) (lf 6493992586751244533782) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1106006))) (node (node (node (lf 9740061023700435124228) (lf 8486457122796149047324) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 109958277054536) (lf 58827026571307) (lf 58827026571307)) (node (lf 1098997070630109332) (lf 1130496976098770982) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195139) (lf 7969786166841337839658) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 116554273030184) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 9150611997831264501844) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288354633530064926) (lf 1071967769841221706) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3309887)) (node (node (lf 50029725442067) (lf 11543593004) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732696719620923834398) (lf 137997837049864) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108541542600) (lf 6272559594774731063308) (lf 128108541542600) (lf 128108541542600)) (lf 1105931)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 1130491477466808342) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 8560145016600784257046) (lf 2007157) (lf 2007157)) (lf 15436177510)))) (node (node (node (node (lf 548899) (lf 7527046286976412385308) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1130491477735243802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583256) (lf 10737975328) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017453136398098442) (lf 123155772080156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 9150539935839179931724) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691792317210438565960) (lf 1103509463463952426) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 136347495776296) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416606359) (lf 15301640278) (lf 12416606359) (lf 12416606359)) (node (lf 57731139018789) (lf 82472499068936) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 15944730714125) (lf 116554273030196) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933327044768) (lf 1130514566271811592) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693613) (lf 5903633724897170210836) (lf 7315693613) (lf 7315693613)) (lf 9329164328))) (node (node (node (lf 1597603) (lf 837755298638151708) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 1116998268757950528) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 1130496975696117792) (lf 1695823) (lf 1695823)) (node (lf 893021) (lf 7305703376888051138596) (lf 893021) (lf 893021))) (node (node (lf 647199) (lf 11543085096) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 123158993305676) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 138001998348358) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244321) (lf 108864402407486) (lf 3244321) (lf 3244321))) (node (node (lf 1237139) (lf 8412580083304722071596) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 868442) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851)) (node (node (lf 8117414157133615890572) (lf 737332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 138001058463756) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 8781505944386189901844) (lf 131407076245678) (lf 131407076245678)) (lf 102263910547514))) (node (node (node (lf 738671712145571973) (lf 918820091930968092) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 134702523777060) (lf 1744981) (lf 1744981)) (node (lf 9445858999802391134396) (lf 11140628518) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695919) (lf 918844280247222312) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1026937269984641108) (lf 12819226791) (lf 12819226791)) (node (lf 14832803997) (lf 2056260) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 127557845188696) (lf 3178801) (lf 3178801))) (node (node (lf 14564139157) (lf 1026915279752052780) (lf 14564139157) (lf 14564139157)) (node (lf 9224227823600260169882) (lf 125352782151780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755017) (lf 7969786148149640167432) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)) (node (node (lf 12819095707) (lf 864793388808405050) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 1130500273425743892) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007219) (lf 828759098526138390) (lf 2007219) (lf 2007219)) (lf 737287))) (node (node (node (lf 13490069641) (lf 954848891365916700) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 123158724870216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401623) (lf 134701315031078) (lf 5973401623) (lf 5973401623)) (node (lf 3260675) (lf 8781623050071129653290) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 1117009263874179112) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 14227947604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140752589652184) (lf 16443572328) (lf 140752589652184) (lf 140752589652184)) (lf 3440961)) (node (node (lf 85231410240267290920763402) (lf 11543756844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 138000521404464) (lf 12819325103) (lf 12819325103)) (node (lf 61030211084331) (lf 6272613637970259607564) (lf 61030211084331) (lf 61030211084331)) (lf 85769020735495)) (node (node (lf 123708011454621) (lf 12482953274) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 1130496975025029142) (lf 57729259970569) (lf 57729259970569)) (node (lf 958517) (lf 8781541974282720559126) (lf 958517) (lf 958517)) (lf 1138794)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 1130500273828397082) (lf 112163810721930) (lf 112163810721930)) (node (lf 9445854497302812360888) (lf 118757993938976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1026932871938097228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564368585) (lf 134701986119728) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 8781623053369664536624) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670547) (lf 864785690750517292) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405095) (lf 126452293746774) (lf 16577405095) (lf 16577405095)) (node (lf 107598678076771388835266596) (lf 7969714090555602108424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 1117009263874179124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (node (lf 15906480301) (lf 8559964871516177481748) (lf 15906480301) (lf 15906480301)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 7527136358968959959068) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613411) (lf 1026926275271098432) (lf 56627600613411) (lf 56627600613411)) (node (lf 647239) (lf 1130512368859136032) (lf 647239) (lf 647239)) (node (lf 2056413) (lf 12349374500) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 5771788328) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 13691076684) (lf 4228243499) (lf 4228243499)) (node (lf 6241869901) (lf 134704671424600) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 13288128580) (lf 3227943) (lf 3227943))) (node (node (lf 12416376981) (lf 7527172396562072010796) (lf 12416376981) (lf 12416376981)) (node (lf 34638576115755) (lf 1032282) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407277777063) (lf 91268592222216) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 4228128799) (lf 1117015860944044084) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 8781559987581718446100) (lf 974931) (lf 974931)) (lf 12886040640))) (node (node (node (lf 319495) (lf 918820093004709916) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 9150539933640156676168) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 1103490771363348516) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735103) (lf 118758396592166) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214731789) (lf 13422362664) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 1117009263874228308) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272591) (lf 1130514570432561222) (lf 6510272591) (lf 6510272591)) (lf 3375413)) (node (node (lf 14564139145) (lf 94565114265644) (lf 14564139145) (lf 14564139145)) (node (lf 12953559213) (lf 15435907174) (lf 12953559213) (lf 12953559213)) (node (lf 57731139051561) (lf 104462731952136) (lf 57731139051561) (lf 57731139051561)) (lf 3441021)) (node (node (lf 35736342732817) (lf 864793391492759610) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035937878814244998) (lf 1103490770289606676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 7969786155846221561878) (lf 2023603) (lf 2023603)) (lf 15033491552))) (node (node (node (lf 221195) (lf 85769021210652) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (node (lf 7986667543) (lf 16845684774) (lf 7986667543) (lf 7986667543)) (node (lf 3449251) (lf 12349472816) (lf 3449251) (lf 3449251))) (node (node (lf 3422773267) (lf 8456421416) (lf 3422773267) (lf 3422773267)) (node (lf 3959857203) (lf 14228111444) (lf 3959857203) (lf 3959857203)) (node (lf 140752589619360) (lf 1103509466550960216) (lf 140752589619360) (lf 140752589619360)) (lf 3178821)) (node (node (lf 87421711769747) (lf 1026926274868150324) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 1130484879457419272) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 8781415867995595816972) (lf 61030076604459) (lf 61030076604459)) (lf 94560953106443)) (node (node (lf 123708011454609) (lf 12482986042) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147913) (lf 1130507970141470742) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523817079) (lf 8781623039076013375510) (lf 8523817079) (lf 8523817079)) (lf 1032203))))) (node (node (node (node (node (lf 286725) (lf 954848888546983964) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (node (lf 127557845983368) (lf 1130514567211335702) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986798679) (lf 6494019613846566944800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 1026906483659063324) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 954875276960628812) (lf 1417261) (lf 1417261)) (node (lf 53332287348809) (lf 138001058709546) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 104465416306736) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1026943867054456872) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 8456454230) (lf 12550824099) (lf 12550824099)) (node (lf 6913024067) (lf 5534653800828964536328) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 837756402579759242) (lf 13422362676) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691389089) (lf 1130494775062216712) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288167125515646877738) (lf 96766418878476) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9060401192))) (node (node (node (lf 1335431) (lf 85767947190300) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 954868682575216704) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458639373) (lf 1130512368456482842) (lf 51132458639373) (lf 51132458639373)) (node (lf 1040507) (lf 7305658340891777351716) (lf 1040507) (lf 1040507))) (node (node (lf 7527046280383705464964) (lf 10470015004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1035940071327088716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711885001) (lf 1103500667773452336) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 13557497930) (lf 3293463) (lf 3293463))) (node (node (lf 954848892909928580) (lf 1116987273641361452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096216887446) (lf 136347898544214) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1099008066820260004) (lf 7010501413119470108680) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 103914654638221) (lf 126450683002932) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 1130491476795719692) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324271) (lf 6494019607249497178132) (lf 69826438324271) (lf 69826438324271)) (lf 1138740))) (node (node (node (lf 4630814725) (lf 864776898818342940) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1116998268758081600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 1130522264463933472) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 828759099599880230) (lf 2105533) (lf 2105533))) (node (node (lf 1433739) (lf 102261695397928) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 116554273046612) (lf 11879702699) (lf 11879702699)) (node (lf 6241820749) (lf 1130514569895690302) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 1044953867785797700) (lf 3522857) (lf 3522857))) (node (node (lf 12416376969) (lf 8265060173910305767468) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 7305676339897124077576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)) (node (node (lf 4228112407) (lf 868404) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 1130491477332590612) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 87970996813846) (lf 811091) (lf 811091)) (lf 13691347020))) (node (node (node (lf 1630343) (lf 954848888949997596) (lf 1630343) (lf 1630343)) (node (lf 10920940888539839889416) (lf 1117002666804428872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102762974726248130400518164) (lf 1103500666968145956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303889002688) (lf 7010555475006696325162) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 9731940489) (lf 1026932871938015272) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1008922873220038740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8523538511) (lf 1130534361642156102) (lf 8523538511) (lf 8523538511)) (lf 3359035)) (node (node (lf 972878685320413320) (lf 125355869110316) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823350956079) (lf 1032298) (lf 69823350956079) (lf 69823350956079)) (node (lf 136904835899593) (lf 127552476479496) (lf 136904835899593) (lf 136904835899593)) (lf 3383707)) (node (node (lf 10805829789) (lf 112162668904506) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 855766397136388118) (lf 1859763) (lf 1859763)) (lf 1117018061242564708)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 12483117114) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1103509462121775126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 8781442900588476366880) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 85770363420700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8486457149184428113996) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 972874282441408560) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465171) (lf 15435874344) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 1117015860944044118) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 18143888236565) (lf 1008918473160097844) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545776) (lf 138001058430984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742797) (lf 8781541968785162420236) (lf 7315742797) (lf 7315742797)) (lf 1105960))) (node (node (node (lf 1597579) (lf 7084387479601361141788) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 1116998268757917760) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464460) (lf 1103472079396962336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056379) (lf 6494019616045590200356) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 1008900880973791272) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 112158642487372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586635) (lf 1130534360165761072) (lf 6107586635) (lf 6107586635)) (node (lf 3391773) (lf 1044953873154637912) (lf 3391773) (lf 3391773))) (node (node (lf 1252047976952643590) (lf 102266124582956) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989974287171734) (lf 125351439925338) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 61029942616103) (lf 8560027915313891016712) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 8117414157133615939732) (lf 8456421428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064261315) (lf 1130496974353940492) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 16040902830) (lf 96766955749396) (lf 16040902830) (lf 16040902830)) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 900805694495195164) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1116998269160849472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 1130496975964553252) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 12349390886) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 1026926274868150312) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 14227783764) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 1130534361105285182) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 8781623065464292442182) (lf 3440941) (lf 3440941))) (node (node (lf 12416458901) (lf 116559775957036) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 1117015861346893920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 792708305771692040) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 10805829783) (lf 1032244) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 1130494775867523092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 6494019608349008805910) (lf 2023669) (lf 2023669)) (lf 704523))) (node (node (node (lf 9740205138888510980100) (lf 954848890023739420) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 13422510152) (lf 58827831877675) (lf 58827831877675)) (node (lf 1098999269653364884) (lf 1130500274633703462) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 1008922871206674472) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1026937271729553492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1116987273641803820) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070832476190) (lf 137998776573974) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136355080093896) (lf 7453151215494289850380) (lf 136355080093896) (lf 136355080093896)) (lf 837755301926486044)) (node (node (lf 10805813393) (lf 954865384040333370) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 1103472078725873686) (lf 57729259986953) (lf 57729259986953)) (node (lf 991349) (lf 10066886678) (lf 991349) (lf 991349)) (lf 1117019160754192486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 12483280954) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 1130493676758532122) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988130267224) (lf 1071944679626932256) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112709673787525) (lf 9150593952646429409308) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 954875279644983372) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622493385) (lf 1130534359763107882) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293455) (lf 8781541988576371720240) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 8456585256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819308711) (lf 1117018059967332438) (lf 12819308711) (lf 12819308711)) (node (lf 59930162274341) (lf 6051225685288554807304) (lf 59930162274341) (lf 59930162274341)) (lf 3490133)) (node (node (lf 18143888187405) (lf 1008922871206674484) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602263833815416992) (lf 16442785800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315497005) (lf 6493929535256949604372) (lf 7315497005) (lf 7315497005)) (lf 1026915282369413164))) (node (node (node (lf 7158066364012550996100) (lf 8264979100320919928860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 105561572720704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1130500274231050272) (lf 5302214727) (lf 5302214727)) (node (lf 1711434936395595868) (lf 7453277329477995986980) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 647215) (lf 1116987273641295912) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1008918475173527628) (lf 4228259887) (lf 4228259887)) (node (lf 1810525) (lf 138002266783818) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 7969885257028256448574) (lf 3277089) (lf 3277089))) (node (node (lf 1302679) (lf 864785693569187884) (lf 1302679) (lf 1302679)) (node (lf 2039993) (lf 136347495776346) (lf 2039993) (lf 2039993)) (node (lf 108203214782563847118798886) (lf 7010510420318724866056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387)) (node (node (lf 1302559) (lf 8456454196) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1130507969470382092) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407076245678) (lf 9932668948) (lf 131407076245678) (lf 131407076245678)) (lf 1026926277485690944))) (node (node (node (lf 1105927) (lf 8265060165114212745244) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 954873077937373256) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 138001058660388) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800687) (lf 972868784883269670) (lf 8523800687) (lf 8523800687))) (node (node (lf 7600842271574581133446) (lf 954873077803057192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1035944469373599828) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 134704670638148) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 130856380121176) (lf 3211569) (lf 3211569))) (node (node (lf 12416458889) (lf 11543429164) (lf 12416458889) (lf 12416458889)) (node (lf 12953559227) (lf 136354743648356) (lf 12953559227) (lf 12953559227)) (node (lf 66527500754985) (lf 8560081958509419560968) (lf 66527500754985) (lf 66527500754985)) (lf 3375485)) (node (node (lf 12819095703) (lf 864793389076840506) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 134702523645972) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056439) (lf 792716002353086486) (lf 2056439) (lf 2056439)) (lf 737291))) (node (node (node (lf 900799099506311300) (lf 85767947468828) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 9150593976835685220424) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 101166881472560) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 123151745466408) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 1117009263874359380) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709823844512) (lf 16846225512) (lf 123709823844512) (lf 123709823844512)) (lf 3506497)) (node (node (lf 85232590831888008332066826) (lf 102260353220660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 138001460928574) (lf 12819325087) (lf 12819325087)) (node (lf 59930564976683) (lf 6493992581253686394892) (lf 59930564976683) (lf 59930564976683)) (lf 85771235967004)) (node (node (lf 12953329809) (lf 102263037804602) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745161) (lf 1130500273559961622) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 118757322850326) (lf 2040053) (lf 2040053)) (lf 16644104312)))) (node (node (node (node (lf 1335429) (lf 9150359765465805717532) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 918839885556187200) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 134702523695130) (lf 113263322349706) (lf 113263322349706)) (node (lf 9445854497302812229816) (lf 130852622024736) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112711552835717) (lf 1035913684658733084) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 112157300277324) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885013) (lf 1130512369932877872) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 972881985465417790) (lf 3162391) (lf 3162391))) (node (node (lf 10537312389) (lf 94563771777068) (lf 10537312389) (lf 10537312389)) (node (lf 16577405079) (lf 868438) (lf 16577405079) (lf 16577405079)) (node (lf 107598678076773038304034852) (lf 6125057697579801018376) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391835)) (node (node (lf 10478164982626875768844) (lf 116556688949300) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 1103509461182251016) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999)) (lf 105562444922932))) (node (node (node (lf 2483101701) (lf 7822284264148849655836) (lf 2483101701) (lf 2483101701)) (node (lf 10846892702916925472774) (lf 125357211287616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731143) (lf 1130514567882424352) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 1044936279626416164) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 123151745187880) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1117004865827848268) (lf 7449468971) (lf 7449468971)) (node (lf 6241869853) (lf 134705745166440) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 1071965570347876420) (lf 3260711) (lf 3260711))) (node (node (lf 14563860629) (lf 900814489514475564) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115739) (lf 136347898544218) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108608413863) (lf 7969741112153366380552) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 270367) (lf 15301640244) (lf 270367) (lf 270367)) (node (lf 97926681115941660810297348) (lf 1044912087619141644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974899) (lf 118757188632596) (lf 974899) (lf 974899)) (lf 105561572507659))) (node (node (node (lf 581639) (lf 112160655638556) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 109957203279944) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995510293) (lf 1130512369127571492) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529086) (lf 127554489745446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 954875276826345512) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 116556688998484) (lf 35737416605737) (lf 35737416605737)) (node (lf 8523620439) (lf 16443293766) (lf 8523620439) (lf 8523620439)) (lf 3391797)) (node (node (lf 828750302433935496) (lf 11543461932) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 136354877866086) (lf 12953559197) (lf 12953559197)) (node (lf 66527500509225) (lf 9127362568) (lf 66527500509225) (lf 66527500509225)) (lf 3473789)) (node (node (lf 53330676293661) (lf 900822186095870010) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 1130514567077117972) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056419) (lf 8560081966206000955414) (lf 2056419) (lf 2056419)) (lf 15033524320))) (node (node (node (lf 352267) (lf 10469687324) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 13422641224) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707))) (node (node (lf 5570256915) (lf 126450683035688) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 125351037190230) (lf 3557187603) (lf 3557187603)) (node (lf 1153045214430691488) (lf 1044953869060997208) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3195205)) (node (node (lf 102815008792731) (lf 105560230330420) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 1130485978969063432) (lf 175926223028272) (lf 175926223028272)) (node (lf 58830516477995) (lf 828759097855049740) (lf 58830516477995) (lf 58830516477995)) (lf 94567328481320)) (node (node (lf 8265006124671624773776) (lf 102263037837370) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906121) (lf 134700241289238) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121147495) (lf 6272613645666841002010) (lf 8121147495) (lf 8121147495)) (lf 774704900767809564))))) (node (node (node (node (node (lf 548869) (lf 85767678656540) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 9150611983537613340730) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 16845553686) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 8781415878990712094752) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 85769021243420) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 954875277229064268) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 1130507971483648042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7969849220534656024624) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 1117015860944044072) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1026943867054456918) (lf 12550824083) (lf 12550824083)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 837755303000948874) (lf 954875276826345524) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691323553) (lf 1130496974085505032) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288176132714901618730) (lf 8781442889593360089100) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 125353654517800))) (node (node (node (lf 1597575) (lf 1008892084880834588) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 105559156768832) (lf 55528894275589) (lf 55528894275589)) (node (lf 129757137707210) (lf 1130514567479771162) (lf 129757137707210) (lf 129757137707210)) (node (lf 1007723) (lf 7969741127546529169444) (lf 1007723) (lf 1007723))) (node (node (lf 7527046286980976582794) (lf 864785690750451752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 112157300310092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1117015867454554312) (lf 1130522265537675312) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326231) (lf 14497022040) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 7084387488397454164012) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 123152416637018) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1099008067021611172) (lf 738665110243147784) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3391845)) (node (node (lf 121506840682637) (lf 7114244148) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291535) (lf 8781415872393642328084) (lf 69826438291535) (lf 69826438291535)) (lf 9329164340))) (node (node (node (lf 9463472261) (lf 7527172387765978988572) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 105561572851776) (lf 11745419427) (lf 11745419427)) (node (lf 1728595) (lf 1103509462792863776) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 7305703377987562766374) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 12482723880) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1008922871206690900) (lf 11879702695) (lf 11879702695)) (node (lf 6241820701) (lf 16845881406) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 118760544075846) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 8412634126500250615852) (lf 14563860617) (lf 14563860617)) (node (lf 11585104749883086422042) (lf 15033253984) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076843046387410583718) (lf 93467615510536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424633)) (node (node (lf 253975) (lf 136347495776308) (lf 253975) (lf 253975)) (node (lf 56630687899719) (lf 1103472078591655956) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059)) (lf 14228217940))) (node (node (node (lf 1122313) (lf 8265096193911231774748) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 109959619199048) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1098999269854716114) (lf 1103509463061299236) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3162371) (lf 7305703380186586021930) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 13690830888) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 1026937270387376212) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12913288357932333383710) (lf 16845979722) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3391803)) (node (node (lf 1269787) (lf 9150611975841031946284) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 136347898544234) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117020816129425608) (lf 130851011411976) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060024331)) (node (node (lf 12953329823) (lf 954865381624414266) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691)) (lf 125353654730852)))) (node (node (node (node (lf 286739) (lf 85769020833820) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1116994970223198266) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130531059885998102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13872496543863466164312) (lf 12349341728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81000833945388945089052676) (lf 8412724189696705167388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 954875278302806092) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 16443064362) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 1071953475719954480) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 126452293746728) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461588500) (lf 123153758814294) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007331) (lf 675614715459846152) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 18143888236557) (lf 1026932871938015284) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545760) (lf 1130507969201946632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742765) (lf 118756651761676) (lf 7315742765) (lf 7315742765)) (lf 1138728))) (node (node (node (lf 1335443) (lf 7527109337371195686940) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 105561572687936) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464460) (lf 1130493677161185312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007725) (lf 828759099465662500) (lf 1007725) (lf 1007725))) (node (node (lf 253963) (lf 1035922479140667432) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 8412724216084984234060) (lf 1433647) (lf 1433647)) (node (lf 6107521051) (lf 138001461477438) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 1071975470918910040) (lf 3178785) (lf 3178785))) (node (node (lf 1252047977422446598) (lf 864785692227010604) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1107989973884518550) (lf 15301640282) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 57731273252903) (lf 8781388844198808289288) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 126450683035700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505150531) (lf 1130500272888872972) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407076245678) (lf 8781442893991406600212) (lf 131407076245678) (lf 131407076245678)) (lf 102263910383674))) (node (node (node (lf 11074117765) (lf 7822338307344378200092) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 918844281186779208) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 792723702625468452) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 1044936279760633894) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 12885426216) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1117009263874195540) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 134703462531140) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 130855440597066) (lf 3457325) (lf 3457325))) (node (node (lf 12416360585) (lf 9150539918246993887276) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 126459138850916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045)) (lf 3539321)) (node (node (lf 12819112095) (lf 7527136375461634375738) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1130496974890811412) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056437) (lf 93468555034646) (lf 2056437) (lf 2056437)) (lf 1138774))) (node (node (node (lf 79791760605864921497911300) (lf 116558702215196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 109959619231816) (lf 58827831894059) (lf 58827831894059)) (node (lf 1098999269854716052) (lf 138001058676774) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 3227907) (lf 8781541985277836836906) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 1026937269984591912) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 126458065109076) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510288929) (lf 16443441240) (lf 6510288929) (lf 6510288929)) (lf 3375425)) (node (node (lf 50031738740763) (lf 94566456573996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575611) (lf 137999716098084) (lf 12953575611) (lf 12953575611)) (node (lf 136355080077512) (lf 81373255860236) (lf 136355080077512) (lf 136355080077512)) (lf 954848888546885639)) (node (node (lf 12953329821) (lf 102260621885498) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 1130493676490096662) (lf 57730333745221) (lf 57730333745221)) (node (lf 958565) (lf 1044917583901917206) (lf 958565) (lf 958565)) (lf 126453166358630)))) (node (node (node (node (lf 1106053) (lf 774704903854850076) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1116994970625966138) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 1130494776270176282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835801273) (lf 108862389141536) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552868493) (lf 1008892086894460956) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 112156226535500) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272277) (lf 138001058758704) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 118759067680816) (lf 3326223) (lf 3326223))) (node (node (lf 10537312403) (lf 16643981352) (lf 10537312403) (lf 10537312403)) (node (lf 12819308695) (lf 125352782102614) (lf 12819308695) (lf 12819308695)) (node (lf 107598678076773038304280644) (lf 84671522357256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539285)) (node (node (lf 51129505521685) (lf 1035944469373550644) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 16845438984) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 7010438369321756573716) (lf 15906676941) (lf 15906676941)) (lf 1035922481624170540))) (node (node (node (lf 1089541) (lf 837755299711893532) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 123158187999296) (lf 125355869642884) (lf 125355869642884)) (node (lf 647243) (lf 138001058627616) (lf 647243) (lf 647243)) (node (lf 2105595) (lf 7969786163542802956324) (lf 2105595) (lf 2105595))) (node (node (lf 81605370723245044590002182) (lf 94566456066088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 6510321755) (lf 2007224) (lf 6510321755) (lf 6510321755)) (node (lf 3293473) (lf 8781541996272953114686) (lf 3293473) (lf 3293473))) (node (node (lf 10805764245) (lf 105564659515436) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 8456585306) (lf 16711688377) (lf 16711688377)) (node (lf 128108608643239) (lf 747672309497905160) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 2214846491) (lf 1026943867054456884) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1130514566540247052) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007735) (lf 108861583835156) (lf 1007735) (lf 1007735)) (lf 1035933476740448320))) (node (node (node (lf 73735) (lf 8412634117704157593628) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 8265096218100487585864) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 1130507971080994852) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975227967) (lf 108862791794726) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187857) (lf 109956934729768) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 116555346821204) (lf 16040583343) (lf 16040583343)) (node (lf 6510305367) (lf 134705744511044) (lf 6510305367) (lf 6510305367)) (node (lf 3260721) (lf 130857453863016) (lf 3260721) (lf 3260721))) (node (node (lf 14563942537) (lf 1116987273641639980) (lf 14563942537) (lf 14563942537)) (node (lf 12685107373) (lf 15301853284) (lf 12685107373) (lf 12685107373)) (node (lf 66527500738633) (lf 12349145096) (lf 66527500738633) (lf 66527500738633)) (lf 3391869)) (node (node (lf 855771900802187414) (lf 864793390150582330) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 927851487757353094) (lf 138001058529300) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 7305703369191469744150) (lf 2023651) (lf 2023651)) (lf 1138778))) (node (node (node (lf 1138699) (lf 1008892084881113116) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1008916276150272072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151127) (lf 1130514568285077542) (lf 5839151127) (lf 5839151127)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 7114244136) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 116556689129556) (lf 105564995944592) (lf 105564995944592)) (node (lf 1153045214430691488) (lf 16443621486) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3522881)) (node (node (lf 85232590957989897477251082) (lf 102261695397940) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 2056309) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076801099) (lf 6494019602851450667020) (lf 61030076801099) (lf 61030076801099)) (lf 10469212167)) (node (node (lf 15100813457) (lf 1008908577555562554) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906183) (lf 134702523662358) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007269) (lf 130851950936086) (lf 2007269) (lf 2007269)) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 918820090991247388) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 954868679890862144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 138001058578458) (lf 1679437) (lf 1679437)) (node (lf 9187586568371679461560) (lf 8781623044573571514400) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112711552966797) (lf 10469851164) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 13690912844) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930377) (lf 1130514568956166192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 1071961177267748926) (lf 3211543) (lf 3211543))) (node (node (lf 14295474325) (lf 1008900880973856812) (lf 14295474325) (lf 14295474325)) (node (lf 12819259559) (lf 8456585302) (lf 12819259559) (lf 12819259559)) (node (lf 1099008067021611234) (lf 6272631650169745866760) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277151)) (node (node (lf 88521223397517) (lf 6040502324) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130534357481406472) (lf 5570650179) (lf 5570650179)) (node (lf 69826438324327) (lf 6272613642368306118676) (lf 69826438324327) (lf 69826438324327)) (lf 125353654517812))) (node (node (node (lf 4630585349) (lf 864776896402423836) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 9150611986836148224064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 909391) (lf 16442982432) (lf 909391) (lf 909391)) (node (lf 2105589) (lf 891802890871013412) (lf 2105589) (lf 2105589))) (node (node (lf 1433745) (lf 426024) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 112158642618444) (lf 4228243495) (lf 4228243495)) (node (lf 6510321749) (lf 138004280049768) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 14496235588) (lf 3309863) (lf 3309863))) (node (node (lf 10805764233) (lf 900814490588217388) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 1026943867457142880) (lf 34638576050203) (lf 34638576050203)) (node (lf 127008828350631) (lf 8560036922513145774088) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 2080595991) (lf 1117018059967332404) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1130534357749841932) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 130851816718356) (lf 1007715) (lf 1007715)) (lf 13422878792))) (node (node (node (lf 1122439) (lf 9150503880653881835548) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 1008916274136924232) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632900) (lf 1130514568150859812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018081) (lf 130853024677926) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 112155958018088) (lf 2214731785) (lf 2214731785)) (node (lf 35737416572945) (lf 8412724220483030745172) (lf 35737416572945) (lf 35737416572945)) (node (lf 8523571287) (lf 16845946950) (lf 8523571287) (lf 8523571287)) (lf 3424565)) (node (node (lf 972865490509791368) (lf 8412724198492798189612) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12684992669) (lf 15436071014) (lf 12684992669) (lf 12684992669)) (node (lf 136904835916005) (lf 108860778528776) (lf 136904835916005) (lf 136904835916005)) (lf 3506557)) (node (node (lf 10625612834976808796176) (lf 918836584605384762) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 16845537300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056403) (lf 8781442895090918227990) (lf 2056403) (lf 2056403)) (lf 1035953267949748324))) (node (node (node (lf 614411) (lf 1116978477548617756) (lf 614411) (lf 614411)) (node (lf 837765199746654346) (lf 109959619362888) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332287348821) (lf 1130531060959739942) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 1044936280431722544) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 7114276904) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 7114276950) (lf 1532083) (lf 1532083)) (node (lf 1859683) (lf 1103512765085892696) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 102814874558611) (lf 12885426228) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1130488177992351752) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609034) (lf 7010555458514021908492) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9328558120)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 127557845983430) (lf 137998776172566) (lf 127557845983430) (lf 127557845983430)) (node (lf 8121147479) (lf 6493992588950267789338) (lf 8121147479) (lf 8121147479)) (lf 85765396955164))))) (node (node (node (node (node (lf 155659) (lf 85767947091996) (lf 155659) (lf 155659)) (node (lf 6644129827) (lf 126456320278586) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1103500666028621846) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040055) (lf 7010555469509138186272) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 10469720092) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8265096220299510841420) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882121) (lf 138000118349866) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 891809487940780080) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 123152416637014) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789635) (lf 76974940848136) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 837756402512576650) (lf 112155958018100) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288670369) (lf 1130500272620437512) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941613) (lf 12349177868) (lf 1941613) (lf 1941613)) (lf 126450682626059))) (node (node (node (lf 1204363) (lf 1026906483658752028) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 1008911876090413120) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960038027404) (lf 16845586458) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007707) (lf 8560036937906308562980) (lf 1007707) (lf 1007707))) (node (node (lf 7527046286980775231620) (lf 94563771711528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 13690945612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6241869899) (lf 1103509463866605616) (lf 6241869899) (lf 6241869899)) (node (lf 3195163) (lf 15570763880) (lf 3195163) (lf 3195163))) (node (node (lf 1252017190627065862) (lf 837764094731173932) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974287270038) (lf 15033172058) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 6936696433977169445004) (lf 704564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 1130493675819008012) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538181550126) (lf 7010555462912068419604) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 918836587893719098))) (node (node (node (lf 10000343173) (lf 900805693153017884) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 136352327729216) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 1130534359092019232) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7969786164642314584102) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 1116994970222805032) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1026937269984608340) (lf 12819243183) (lf 12819243183)) (node (lf 6241755165) (lf 1103500668712976446) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 127556637229126) (lf 3244331) (lf 3244331))) (node (node (lf 14564139159) (lf 112161729380396) (lf 14564139159) (lf 14564139159)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266164902) (lf 8781415865796572561416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 516127) (lf 8456585268) (lf 516127) (lf 516127)) (node (lf 56630687883331) (lf 1130493676355878932) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 8560009908611962896406) (lf 679987) (lf 679987)) (lf 123151745466379))) (node (node (node (lf 40134926016521) (lf 8412670146501176623132) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 1008916274136957000) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 7453277332776530870314) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 116554004594728) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (node (lf 12913288357932064948254) (lf 1130522267282505802) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3277119)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251527134608856825886) (lf 16644030584) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136355080093924) (lf 8781695088973470040072) (lf 136355080093924) (lf 136355080093924)) (lf 105562176487435)) (node (node (lf 15100813471) (lf 954865382698156090) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 1130488178931875862) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224480056518695862450) (lf 7969849206241004863510) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15436144742)))) (node (node (node (node (lf 548883) (lf 774704901304713244) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 102263037968442) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1130534358420930582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1693419988264583272) (lf 972878685319921696) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017446539126980612) (lf 1008892085552283676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 116561923440716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769417) (lf 16845717546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 108863462883376) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 868392) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606375) (lf 125351439925334) (lf 12416606375) (lf 12416606375)) (node (lf 1876069) (lf 7453160220494521352200) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 51129505521691) (lf 13690830900) (lf 51129505521691) (lf 51129505521691)) (node (lf 9445602264933595480224) (lf 1130512367248523272) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7315693645) (lf 130851279847436) (lf 7315693645) (lf 7315693645)) (lf 136348770959400))) (node (node (node (lf 1597587) (lf 7822257242551085383708) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 12885639232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137707148) (lf 1130494776672829472) (lf 129757137707148) (lf 129757137707148)) (node (lf 1007709) (lf 7010555471708161441828) (lf 1007709) (lf 1007709))) (node (node (lf 385055) (lf 94565113888808) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1008918473831350348) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 134703463465030) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 1071961172301348926) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 864785692495446060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581241) (lf 15435874394) (lf 1581241) (lf 1581241)) (node (lf 61029808136231) (lf 6494001586253917896712) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 8117414155484147122316) (lf 7114276916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 134702523580428) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040706222) (lf 12349243412) (lf 16040706222) (lf 16040706222)) (lf 12483387450))) (node (node (node (lf 11074183301) (lf 918820091662532636) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 918844282260521032) (lf 22542605918217) (lf 22542605918217)) (node (lf 116562394103954) (lf 1130500274499485732) (lf 116562394103954) (lf 116562394103954)) (node (lf 1810621) (lf 891803990382641190) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 1116998268757737512) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 116556688965716) (lf 16040452267) (lf 16040452267)) (node (lf 14832804045) (lf 2007108) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 8560262138778398425162) (lf 3522861) (lf 3522861))) (node (node (lf 14563844233) (lf 1008900880974135340) (lf 14563844233) (lf 14563844233)) (node (lf 9224218816401005428890) (lf 15301689444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273498665) (lf 96766150443016) (lf 57731273498665) (lf 57731273498665)) (lf 3187075)) (node (node (lf 10671579287) (lf 7822284280641524072506) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1103478675661520916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007267) (lf 8781415873493153955862) (lf 2007267) (lf 2007267)) (lf 8456421383))) (node (node (node (lf 13490004101) (lf 9150539909450900865052) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 1008916274808094792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973401671) (lf 1130507971215212582) (lf 5973401671) (lf 5973401671)) (node (lf 3252619) (lf 111062083518506) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 14227767336) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 1035944470984310868) (lf 97318457409680) (lf 97318457409680)) (node (lf 1585320401323098144) (lf 16846094424) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408193)) (node (node (lf 50031738707987) (lf 136350985551916) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575583) (lf 138000118751274) (lf 12953575583) (lf 12953575583)) (node (lf 61030211084363) (lf 6272586616372495335436) (lf 61030211084363) (lf 61030211084363)) (lf 954848888546885643)) (node (node (lf 15100813469) (lf 1008908577555529786) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 1130494776001740822) (lf 48933166948361) (lf 48933166948361)) (node (lf 958549) (lf 108861718052886) (lf 958549) (lf 958549)) (lf 1106026)))) (node (node (node (node (lf 1138821) (lf 8412490002516081475612) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 7822338327135587500096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 1130496975293464602) (lf 113263389532298) (lf 113263389532298)) (node (lf 9445854497302812360920) (lf 8781541979780278698016) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 1008918473160179788) (lf 103915460059301) (lf 103915460059301)) (node (lf 136903762026697) (lf 1130507971886301232) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178773) (lf 8560262124484747264048) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 1032232) (lf 14295408787) (lf 14295408787)) (node (lf 12416508055) (lf 15435874390) (lf 12416508055) (lf 12416508055)) (node (lf 107598678076773038304280612) (lf 87970057289736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178841)) (node (node (lf 51129505521677) (lf 14227767348) (lf 51129505521677) (lf 51129505521677)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 82473304375316) (lf 15906676909) (lf 15906676909)) (lf 94567328989228))) (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1130507970812559392) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 8560081973902582349860) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 105557411659816) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 6241869909) (lf 2056376) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 8781623061066245931070) (lf 3162407) (lf 3162407))) (node (node (lf 10134659209) (lf 864785694911365164) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 16643981402) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 2214846487) (lf 15033172020) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 16442818572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 8781541973183208931348) (lf 974947) (lf 974947)) (lf 105560230330375))) (node (node (node (lf 188423) (lf 8486421093999130017820) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 116561655005256) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133264076821) (lf 137999715696676) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800639) (lf 7969885243834116915238) (lf 8523800639) (lf 8523800639))) (node (node (lf 1140957193) (lf 1026930672914726952) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 14227816532) (lf 1450033) (lf 1450033)) (node (lf 8523620443) (lf 138004682096708) (lf 8523620443) (lf 8523620443)) (lf 3309873)) (node (node (lf 14564139169) (lf 94566456410156) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 1117018060370149476) (lf 12685107357) (lf 12685107357)) (node (lf 66527500738601) (lf 1044936277747367944) (lf 66527500738601) (lf 66527500738601)) (lf 3416479)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1130507970007253012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 96767089967126) (lf 2023635) (lf 2023635)) (lf 9329164378))) (node (node (node (lf 106507) (lf 1026906483659030556) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839052823) (lf 16443031590) (lf 5839052823) (lf 5839052823)) (node (lf 3350935) (lf 909828291610361904) (lf 3350935) (lf 3350935))) (node (node (lf 3422740499) (lf 704552) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 140752589652128) (lf 16846274670) (lf 140752589652128) (lf 140752589652128)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 12482723892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 61030076801067) (lf 7453250294686092181516) (lf 61030076801067) (lf 61030076801067)) (lf 10470121500)) (node (node (lf 15101075617) (lf 102261695660090) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125705) (lf 138001058545686) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007253) (lf 8560262110191096102934) (lf 2007253) (lf 2007253)) (lf 1106046)))) (node (node (node (node (lf 1138823) (lf 954848888547082268) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458688581) (lf 1130507970409906202) (lf 51132458688581) (lf 51132458688581)) (node (lf 9445854496202495295672) (lf 6494001601647080685604) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6346382602072256233604) (lf 85770363551772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 112158642454604) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272265) (lf 16443113520) (lf 15101272265) (lf 15101272265)) (node (lf 3227927) (lf 1507396) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 94565113954348) (lf 14295408773) (lf 14295408773)) (node (lf 12013854871) (lf 16643981398) (lf 12013854871) (lf 12013854871)) (node (lf 9003074085041039229092) (lf 6493992579054663139336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3318163)) (node (node (lf 86322065875085) (lf 123151745466420) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1130485979237498892) (lf 6644392003) (lf 6644392003)) (node (lf 61030076833871) (lf 87970862596116) (lf 61030076833871) (lf 61030076833871)) (lf 126453166161972))) (node (node (node (lf 1409392645) (lf 864776897476165660) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 126456722931776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198023) (lf 16845635616) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 108862657576996) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 136347495333928) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 6510321741) (lf 138001460527166) (lf 6510321741) (lf 6510321741)) (node (lf 3408169) (lf 15570108484) (lf 3408169) (lf 3408169))) (node (node (lf 12416458903) (lf 7822338316140471222316) (lf 12416458903) (lf 12416458903)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 4228112411) (lf 15435874356) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 1130485979774369812) (lf 43435608825923) (lf 43435608825923)) (node (lf 1007699) (lf 84672461881366) (lf 1007699) (lf 1007699)) (lf 13422911560))) (node (node (node (lf 1237127) (lf 918820094346887196) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 109958277021768) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400632852) (lf 16443015204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018049) (lf 8781695105466144456742) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 112156226453544) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 123159530176596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8523571279) (lf 1103500669249847366) (lf 8523571279) (lf 8523571279)) (lf 3473717)) (node (node (lf 972878684649324680) (lf 1008900881645305900) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 1117019159881777254) (lf 1564735) (lf 1564735)) (node (lf 128108608659657) (lf 8781541966586139164680) (lf 128108608659657) (lf 128108608659657)) (lf 3539325)) (node (node (lf 10625756950164884652048) (lf 8265060181606887161914) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 1103500665894404116) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 12349259798) (lf 2056371) (lf 2056371)) (lf 15301927012))) (node (node (node (lf 1155211) (lf 85770363387932) (lf 1155211) (lf 1155211)) (node (lf 837764100167843978) (lf 136352864600136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106603593) (lf 1130534359494672422) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 1071957878195994672) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 737320) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 737366) (lf 1466531) (lf 1466531)) (node (lf 7181475939) (lf 1103512766159634536) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 918844280247222324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 1130491476527284232) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609002) (lf 7305703363693911605260) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 102263909990440)) (node (node (lf 2617548835) (lf 1008908579568877626) (lf 2617548835) (lf 2617548835)) (node (lf 118760746303624) (lf 1103490770423824406) (lf 118760746303624) (lf 118760746303624)) (node (lf 8523800679) (lf 828759098794573850) (lf 8523800679) (lf 8523800679)) (lf 837755296490520604))))))
set_option maxRecDepth 524288 in
private def p23837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90a023c779049a3e2c12982d7062a016411a863b0c7218ac5f48c3116fe011c616807b029a2f0c07881270d363d7c115874f174606c4014802d0d0a00fc0c2808b032230423bcc97119ee0ac411b80590bb6174c45688af0ef215242d08f151e9e3fe47f080e102a615e461d4ff384e202d47b986c49fbf3fdc7ef8baa8cdf10dc21d8ff28cd7016467b82b500f602d4347866f0d721a3433586c5040609c42bc8ffd1fe53ec62a48fb0a003322c78a8c889f0b016415a8f849f03020c166862b050207f47c04fff84063ff629782429ff7049c5f84ff981be3f842bc8b90970309341298b809fef0a341438c4a808f18ec31c8019008a01240238f5d1eee2e8c0d68c2d178630440c8828d049a1fea7fac6b10cff1cfc33f4ff397223c545c74fdd80b2094c7ee4b83862a3e547df8b8319ee2fbc7f981b3036e06f46178c151ec6020479c819d01a20b340178f77175231a420d828718ea15e44b44fbf8c5601d403c807b182a31a40e88fbe970703845c18c2e9fe73e545f7805719ee3fbc15a80b50d1e19bc34f8fe91fe3015c0934fef886e10ec7f6cc751e2a31ca7f5c057025f02d47cf812e9707037c0a98b829fd303bc07a8fe8842b0c1c10a83429fd33d7460a4fe79e2a33727f2c0e101be2dfa7f1c5f1060e3ccc3074fe1846a038406f8c3102a62e12170c23503a23ce407e8bcd1ed6062415a819d175600fc04582e10d0d1b4e0db81bd18210b8636982e09fbf0a145d34fdd807201a27edc6db060d3f662ef85d31ec60ca27ebcc750a5e33627eac7510d0d3d3e7a782e09fa73054612852f1e2a308a777c5c90c663bbc39d4fd1809a027a120c0b50d1e19bc35c82409f9f31d45c88fc501be3c4a383c07f008a027a34ac62b165e281c0b588988cef10dc21d8cd88ceb1c2405a86770d29199e35b86bd0cce19d433e87071f393f3634780b49f9702d4345868f0cce19bc33e87031f3b3e740364fc98e7e1c0a7e3c1fd05013f16101823c9f87177c2e983289f830e6c23b83ce9f7f3ce41668fbd805a0a027ddc2cd05013ee60ce8c329f6f10dc21d8fb5993a3c5464d4fb38af20e6c25684109ea302047a84fb192ce25a42ce89709f5f1a7c0934fad98463c546124fab81ea3e8a7d4c90f04d623127d3c0690002049a369c7510da53e967cf80b49f471b5c05a4fa18e7e1a7a7cfc69f0e7e1a3a36bc6730d210b8e05a869305c619d436b4f9d800a0f2a7cdc07900f6305a7ccc0df17293e5e026822a9f2b0c4c65b4f93982e06f45f84f9180fe06847a44f8f8e9e1a6a7c6c22112413d8602b8f609e9b01a405a8f4d0cf93e2e0708c3e9f1311dc0974c958626320a62bcc9504b22e2a45acc5717020f9462d48ad915e22d42ce88ac9f0f0ddc0ee4f85816a1a3c7c1c66f0d723d4a339c6730d42049a7c0c2b100b23dfe05a868f0cde1ae411d4f579eae1ada0cec19d1ed53df62af82309e230b7c788823a9ef71d443534f79895a05ca7bbc63b0c6e18ac15382ab01060b347bac20b05011bfe3a786fe9ee71d443464f71839a18ac163838506e93dbe35681de9e8718ec31a862b1e853db60ee80b51e9a1ab27b5c62b1ed302040c14f4b9e96063403f8bbc9ecf177c2e9805f00c20ca27b2c6670cfa01a27b1c62b039a0e0c1ba4f6181ea02d4345868d0d1e199c335866f0d5a1a9c34f81df02e613540944f5f809a01fc31d863901c608ac04f802d029a06ac7aec1d11e713d6e09380691eb31a6c7abc74f0cf908d6315808304691cc63ab87309eab1af405a86750d253d463158f50846b0b3413e422d845a006c11a4f53840608ea7a8c101030d3d3e05a86d11e9b1d3c3454f4b8312062c0c68be5177a3d26025809e9e8f10e421a8f4599c63c5467548a7916a22a426e88a69e8702f4075839306e93d0600e8f3f806208aa3a9c7530c653cf631b85db0b9a147279dc6390bba17342324f398c563cde04081869dc717e47714f2d8bee133c23242159e5a1b8a109c213042a179a79ac5f3092e158430b4f299e521b8a799c7431e631d5c36d46798e8a19e4378837a9e5f181c2f9865f0662186a376c20f006519ee33d86ec9e5b1d8c36c4f058c663c1436e4f2b8bd61842388c7470e211c663b187189e531d8c3a04f278e8e1b72792c35b0ca13c8e165827a9e43133c78fc59508493c762fa851d0c96119278dc5ef08fe111c22e4f19841a082c7874f1786963c3c041820b059a09ea209c3a108253c56042843f0742106a789c2e11e231adc3a786d0869f18ac1aa834e9e1f18ac1a7453d80c6179c29e83dc9e1b0d643284f0b80c60f52784c7350d413c1e06280cb00651c9e31987271e0b1d1c3ac420f841a083c2f34f0380c610fc1ea4f0180c6185c30283dc8c3f197c30f4eff8c0a187277ec4cb085d3bee3158a0e9df3017407580729def0b242d84413810a10fc2094ef5895a2e42779c63306f61d543ab86ee9de3134c3284eef8ec61d4a2c0c6270b16101c2c04eed8bd6183c28b8eeb8e861c963ab87248d9b0a3c31986cd0e721d6a774c4cb0ca13b9e2f285d7039e074419344b18c4e12e420384b081ff03fc08281aa9dcb17ac2fc86230a8a15242a5859b1dc7183c32d8ee18e821d863b187609dbf04140c04edb9db63b7656f848116113b6e242848b15953b662f5855b091e184a76bc44b089a00ca306c5eb0c19) (q (ReplayFast.packedGroup 6 0xb41048f5d065925ae16d837e8e8f020431d86390c560064027804d030a061c0e481b08db3271c61386d903923ce4016819d0c56283c36e88a90102177c2e9874712da315c4b58fed064d25ae31d85df0ba6188431b821506be247e19686e3054e03b41c390108e8f072479c8019005a067445485df0ba60a0c5c0822b1fbe313c7b880ed064e0cb41978745858a0baa36ecc270102243c10c86dd0db2072479c819d005a315c4e3821d12d91b764b585eb121e097412c8c2700ca18ac7fb87450e8e1bc448f86dd02da0cbc4ba897b12670d841bd491f921e09744b585eb1fee1d143a386f104b2086461388a9010201940eb81c916a23ce40ce802d18ae2e0448f821d06fe25ec5be83871901247e6138081043207240ce8f39005a315c3158065121e22a45a88621123e24a433d832f126525ae4878219184e22a404080650c4218ac51c81c91e7206740168b51134a087462b896d125225ac33d83311265315e31d86370c560aac1548b6585860a024d2c9a5138d2d462ef85d3064e3dc462b4a39984e019451c816d0666271251cc6d9184e01940b68333065e243c310862b1486283433dc3610cf51b76487825d0be2309c032816d0db23fdc3a287470de2088412c8219065e17342ed86370c561b741bd83610a462802371c62b20151b762e685db0c6e148c51c46d9984e01940b68333065e22a4487862b141e29144e38b650be20be45a886d906120c1c084825904ba05741bf847b0dea184c37b874c8db32d44310890f184e01940b6862b141e0cbc52289c706662d9433d82f90be222a431d86370dc21b6436e86f70ec61d1c3a686e30de20d141bf826705ae097c16d86131ebe11ec153819f02b92d46310890f184e01940b6862b141e0cbc52289c706662d9433d88a90bbe174c810832d046e0be42f885cd0bb618dc1bc9023060e1b7c39c86c104c2152c2ab851d16a1408e310890f184e01940b6862b141e0cbc52289c706662d9433d88a90bbe174c810832d05f218ec31b821904ba08747af90230ec61b8c1a2826705460aa40739010a04717c436c87410612184c084847b02b919ee17c82150686096433d50218c420d7c18981d1042a02b412c824f058e31aa0b6c8a90bbe174c0ad816d064d407e2d78c468dcb1d5c372501d80aa03740db81dd024e406e7d086b0a03302ec179501781da0bca80acc132027039c14e82eaa0230b141794fd180fe039c14e8fd0a01f3dc460c500d9fc21bc2805c21105960a02804c3e51841401e30790058c661d0c3ab8754a0071ce43604ffd8c7618d409c8135826a0e327fcc5af181d3fde2fc860e9fdb07347b88f5d033a00b400c8f77045526be5c18c6a8e371d5c38d49a5935e13744d24fe18e8e1d127d8cc1f11522fe27cccf711eed3e4e4548c1c8e1f1d5c3874f918be20be41844f678836330a7b1c28119093d7e315892912da0d844994f518bbe174c1964f498702307233dc37b0cf61b8a7a1cfc51deb149c2d44cbd85f20c1a5e0cfe719852e06040862b04fe09f401680cd1e712df61338387033a3f7c5d6828b189d25660e4819c9153073c7a8419f810218ac0cf48a7810218ac01b803917662f5c0cfc0fd033e0612072c0e51f21011e02388b085bb305c2bc8c24808f0b747ca8cf7008e3d9c636824d04a609546298b8b197a229c05d80e91e85229e02485db0ba601cc1fc8fb085bb011c16b863b0bbe174c31a862b05aa0b741ba8393114e0ca44548c6d04a604f45c5492d9dea2df2454c2dd0ba6177c16a8047114e0ca47a888a90b5e110467284ad184d229e16a8047064216ac29f8bf7196211dc4a942dd85aa011c11a82d70c7618d406781b303a2074c0e685b31f360e4c7e1853f125a32c4453843905b20b745fb8c1d08ee03d47f5492d926e24bc26e892c915f0abc1588c68915b10e421a8fec90270964624470781c61c1a3bcc2d50b5d05b607e8f5c808f0b5c023816d17051b4e104822a8ce702ec0608f48815b18ac05642158be20852023c04702db0b5431580ad05aa033c2d740ad865e0dd2023c0ad02a6011c056867303663d440b68cf7046e08d42ed85d305c215e44b8859d0cde3c542a489668cdf30ec0db8c0282db02b402381b30c5625644578929049a05b4337867382a6050c2d2466f8c5624a41af86211e7200b400c822b16da247c10ac2f9042902b602380ad12b213844b640ad808e06cc67b82b1046e016411a85db0ba602b41708579062a169479c802d003208ac5c0866e8b4b1b4c5f381b517d10b860d98c31036a06dc60b8f5117e102b602380ad015633dc11a83151ec6030c06885a51f262e1412982e08b4b0ac411b80590bb6174c2bc85a504a619be45685270cd7152478a8fce8b4b06cc5bd8b91037a106c5be802f1e71011e67b82b100b208d418a89710ef2094c023815302962dec5c28b7900f6080c07881270d421cd47cc85a4808f1de41298cf7046a3e2c0238b850cde19aa023c779049a3e2c4b88cf7062a0ac402c8235029a011c6258bed178e01ec10180f10ce61692023c235008e01ec03b8f5f1755011e11a8c8f009205642e686390bba053423380471f1625c467b83150562016431d862b04063d7c11581b1005200b40c285a50e6a1a845e08c09177e2ff422c8b9f0326204a5e0c12701ea03c45e045a580b21a4435d80b50b4a) (ReplayFast.packedGroup 6 0x31ac14c88ae85b3000460a807906ee037405d80cd05b231ac7e882eb17520a0c606c037114d1a1e00081b30176033445a868705e63062343c1b3116a1a1c06e805500f21b6c34d86a10e9e1cd433e86910d7618445d686a9006e093c03448b581ba094c1588682914f0634045468781ba06cc05d80cd00aa1a1c03c86db0d361a843a787350cfa1a4435d88a704a6093c17986a98366033c0668b7d04060adc05a82431f6e149c2d9c5b3195509a61bb81d7000218ec31c81ad18f21a1c03c863b0c72075c00081ad00aa06cc34386db0d3e1cfc35480f503123de413448a781ba06cc06780cd00aa1a0c03482b1056e0afc001803b16fa08fc50685270b66324a343c0dd000206cc06686870d060ac415b8c19141a305a343c001019a094c12788a684d300040d9805504d21cd435086db025a309478a8477184509a60eb80dd0d021a1c13448a7a02a3062343c03d19a109a631d8639000206b40d580cd00aa0194034806b04a6093c1348c5d20263272134c04b019e030478a8417083622d404e8f3e8003177c2e988a903a20cb406780cd12f603dc805800081ef01ec647400192f630340e481d1036601541348c851862037434380b50d1e03dc39f80011f5d1a1e4bd80cf019a0b042d78c9281ef30340e4897b186203740e88c85036602ec06680c100aa18ac345868f0e9e1cfc34286ad0d3e049c62b80ef06ee0de40c28c8103120bac07b8283011509a66258c0d03a206cc02a82690002229c09382b91f4909a66258c0d03a206cc06780cd018e030402a862b04d20614016802f01de106c09386a10e6a1a4438280b505720aec1258cc31996149c29f8fc1198109a60e4806504d23e9c0e882691eea06246068165015a07240d98055016a1a2c347869101ee1d3c39f87350d0e1ab434f86e7050e09ac0968c33192e077c26d836a9eeb0ae41578c9684d306240e881b3019e033402a8269189603dc05a82b905763b662d78cca81ef30340e481d1115206cc02a85df0ba61a2c34786910e9e1cfc39a867d0d5a1a7c034806b024e04b407880f720463dd40ef84db064e0ccc4d98b3b0be20c247998ed8a0472e8c0cf8bc2989707243a3c0dd187d09a60c4897b02ca02b40e481b300aa021c06b8687050609a414580b50d161d3c3568c4b04121d1c115468781ae30340e881b3019e031c02a808b0e8a1a2434383df0e7e1d4434f868d025a02d423b82b905763304665853f07b5408629f85b2a03316bc63f4bcb806e00e45d4819f1795402e21e85af1e8d3fde1608c9298b7033c060805500ca317478a841b18b60e5423b88b507913f1e1f283ca981b22a479e81d117f23f1c5f7897b17e20ae40e48be901ba06cc02a807b016a1a4439a86e70d1e1cfc381868b0e9e19f48058c0d181e19641b483791fee2fca7cec5270495303606780cd00aa16cc29f8fdb0a4e300460683eb1f39402e4548f3d03a22fe47e38bef12f62fc415c81c917d203740d9805500f602d434887350dce402c5f9837904be0da460686591fb6303a805c8a91e7a07445fc8fc717de25ec5f882b903922fa406e81b300aa01ec05a86910e6a1b9c06780cd1ff23fde0d980bb019a19641b48fed86ee0bca7edc0cf019a14e42d94fc783a222a42ef85d3046e0cb27d3c0dd1fca30ca7adc0cd018218ac7a9823b1f8e30c2341c0550d061c7c35e823b001a000c7ad468380aa1a0c3518fa69f0f10f47a34f758d661a840d980c100aa18ac093812d01de13540c2818903bd30b6618896d1859315e0d980c100aa18ac09381dd01de315a7b9c37705060baa5cfca0d173d3cf621a843918063c546004c5783120612627c4350169312e0d980bb019a18ec31b82a9185a3e1c1754bc7802602d47b9866896fb18ac6278c8101063dd25b6cb6d185125b6105896c96db0cf46494b518836327237ec73f0df91c2610582a68dd71bac3844a43855a039c5068c69057231bc51cc38105e5283603f862b052a09f24eac2c90b5d27160268299041608aa4d2c68d016925ee04186e292db18ac041829304fd247e02786d28e8b015406b808b00d61b7633f86888db703d409346d98c560744360c2c706e919ee2d78caa8c23033480c418380f609ba056cc27015a25b40c187471e7a08c20c1cc270dba1b640c18611147217ac315854b02ba1d0c3ab86db138632f450546119152020431d85df0ba618dc0e4819d1f32247c193415d8bd63fda056c183184e020405681c91e7206740168c56815b1b745b68c2711522fb40c186d90102243c02a80650c76177c2e98637147205b461685f901ba06dc056832d046e1b8c15482a3033e0b5c0ae8bc708f600e40788611024e1d2434d87390e9e1b0433e82610ab601aa056c63b0c6e074405682cd058e0a8a0c1c6d90dba309c4878065134a19ec3a2816d065e060c18981d1015a31241638253189d060e5c08c4b16da22a42ef85d30c560cb462a8f5f0306313c12f82db1fee27544bd874306721d5c7ed4183810218ec31c862b058a0bac05d80e703063ce407e81b08e8b309c45486dd134a2e04040890f0bbe174c31581c90306067462981ed03d627141968c551ebe3f7c3a28c4e938b3dc41898c4f04a6312233dc9a50dba314c6138a39010218ac0e481830db2243c310833303da290c506867b138926966138747045625b645485df0ba6))) (q (ReplayFast.packedGroup 6 0x1547e5418f806a25ec7ca87bb05c600047cd81b3019e030402a818f051230a46238b6d0396303c07a8f47016a1a3434787510e7e1a9c3818177095a33ac78a841b19c60e5423b83c907ca335a144c055000200d41718f9512f61eec0c78f9b0366033c0608289191e15e421e80b50d1e1cfc381865906d6304461281cb1e2a106c5f38c23072a11dc80483c886d70cf4000803512f63e6c0d98055016a1a4439a86e706d50cee32c80f5095a15d42b7817702e61394274833b098211e423a8eee8513309c1448c8e948712b48004289867a196477d418f92f63e6c0d98621186e307c5b98ccb190a072c0c78bf9016a03d434687510d4e1b143858a390af212b4208839d02e6103c59a801102ee0e7c263865304e20cfc1448eee947306cc0c78cc31e2a3304504c4771fd5229e01a897b190a00047cd80cf0182015401d8201002609c41ca85791ecd0b8e31a863b03ae00d406780cd0b5e3e541c7897b0c560b8c4538a4913ae29041358c930cb23212453c97b0c560de416d8fa919090b8e01a897b019e03342d78f950f7618d431d81d7071e00040d98055114e3e6c31582e31492275c52085a116da332a453c3791996229c21b843b1781229e1bc8001183e00d44bd8f9b0366015405a868f114e1cfc5fc869f0db519de33b8ce3086633aa45ac68b0169229e18b8cac8f773dd41598c84806b033c06685af00691b467cd8c1704061a6a354c43508723eb2172cca90a6e326a0c7c43508722f0201ac03503a6063c134c269057e0b04637426998fe0af4665418f99ee1aa401a81cb03a606cc02a863b0c6a10f4453838f031e0b9403c80b50d1e1cfc38186d104d230bc6378c7518d6196445a4269819a09a43dd8253049e2df2134c6350c76074c0e5838f019a030431581fd03fe09a41408b7d0cb230c464588b586f212b451947bb887a06cc02a80791efd0b9631a863b006a074c0e5838f087a00040d98c15183e304460c865904a60de43dd82e4831f00d40e981cb114e10f400081b300f6063c60a8c1f18223064129837905c9229e21e86a9000206cc06780c100aa229c0568c15116a3e6c60b82dd016a15e478a841b0d1e3f4c61183950e7e30843818fc6916b00040d980cf019a031c06080550c560a04506896d006207f45d08c1300ee00dc12780b50d361a2c293852f0e9e308c1ebc67d07ad229e21e86a9006a072c0d9805500f202d4345874f0cfa063c4538c2f176230b2453c43d0d5206cc02a8079016a1a3c39f8703031e1b44345874f0cfa1a1401a81cb03a6000406680c10c56229c5048659116a12b4645827d141a0a0c6068bb4941301e406680c10c56321413e8a0d050630345d948b58d5200d40e58c8f0002033431d8639141a25b40d6888b031a2ec45d348a78c7618e46378c7518d219642568a0d035a2ea40c6888a8da3033c06680c100aa18ac202841b00620e541408c8718d2229c800418f887a1aa40d9805500f202d434887350dce1a343a8870b0d8a1a9c01a81cb03a6176c2e9818f1e2a152436848a78a5e3f1a368c0350396074c21e81b300aa01e405a868d0ea21a9c362870b0d221cd4373818f0c56331432c833d14123f9c2978c78831f01e421e81b30c4218ac34386bb18de09a45b98cc3095a15e44fb8271166a103c208833f0ca6063a35dc659067a0daa343c62b0d0e30da354c03503961d1a343cc3b01e70cf42bc84ad13ed00d601a80010366033406080550c562f9c5f780790d0e3cf40798bf1050200c41058bed049e0b6460782bf0d521a6c06f80d7173e2fca354c0cf018e149c29783dd18011a6e7aa823c81e700d406780cd1ff200d45f782b71e7a1a1c0008be700f22dac0d980cd00aa188431580f3180612b42bc8b3513ee194c32c833f17f23f645f480dd016a1a343a886a70d8a1c2c138840f0822063e2c9800f073a0e7c777818f02e503ce343800117ce01e40d980cf0182015478a841b18020e542978bfd007a0f941e587010e061d4439f86690d1e004c05a80f301ba2efc5f4814b17ed1a1e06680c10c5607f4101828117e100d62ef85d3024a1a6c34380350d7630dc3548253195a325c1c388a68d53000435d8c1f0d521a1a172c2bf00aa037c05a868b0e9e1b4417246bb819a049401a868700023f6460886bb017603341298c35147230ca453c0bb019a0bcc64b43d787ae0f7c036473d8eae1cf42e446a984d206cc02a88a70d5208ea453c0cf019a0afc76c46bb8d0e00d409280cf019a3f6435d82bf203d1aee02a81b31eb61aa635e871f0d461b6a34dc35f06591a1e01a8125019a177c2e98c2f1fb20cb201ac69b006a229c34388ad1fd23efc0008c1501ba06cc06780cd00aa1b6c80e86a1031a1cd45d48691141a02d463482bb20311a6e45380350d0e049406780cd18d63f0c2d78b828d0f00040d988b50d36306460e83810d0d1a6e0d988b501ba015403c80f50db6407434d86a1031206343a787350d0e19f434886bb17621aa41c08a4297630154127803b00d1290e5d88fd118a5229e0928f5085b3033c06685ae84d30334060862b03fa080c7b1403586ee037400081b30176033402a82690d0e305403c86db0d361a843a787350d0a19f434888ad016a00d4624803b00d209646358c6d05d6290c14188a7175100d606e80bb0182015416c8069006a00dc5d48fd1013e) (q (ReplayFast.packedGroup 6 0x103405a868d0d221d4439a86a70d8a1c2c38e8367204200340b981d302dd00361b38f150c420cec0ea800d01ea05dc19e833f16e6330c2bc8411081e2cd4008839d073e131c329847904e1075660781d519950cee3108b6f190a40045f88c930cb20cec59a43679802322466081d581ea0cf40bb41d382e605d407a833d17f100365fc8c0308121042002c03512f6001416c80cd019e059c0b88cf705763252002c2d9006a059c206813b000225ec7cd81b300aa02d4006831319ee07540e98f15000200d44bd8f9b0366015405a868d0ea21c2c345874f0cfa04ec00284111965001606780c700aa0e5400283d507be01aa0eac1671961074e01a897b1905003634887350e3a1a343a8870b0d8a1a9c7cd81b303aa00340ba8173001e323c19e8cc119963c542088cc2801b06cc05d80c10312074c0068273198230dc78a818b031a330c5eb8bb30af2012c207841d014109ce315826f867a19644fd400d988e332c7a5833d050605dc006826e83a7321461886551926196427281db1ffa28ca09dc167000200d44bd8f9b0366033c06680550276073410381711486103405a86910e6a1b9c16c86bb095a3d120c7cc0f086e300a0b8c17105720aec6609021199505c64bd8c851912408423a416988ea2dc209dc169006a25ec0b38a43000204ec0b88cf7057610347cd81b3095a063c78a8c3b1ec2300a0c7c167000200d44bd8f9b036630e47b08c0082d305ac0c48001006a25ec7cd818f02ce10340d98055148604ec0b88cf7057602d4347873f0d3e1c0c34687510d8a12b40b48f151876300c0c5818d17b62ed47e88673050609ca0b4c16902d606cc31c86350c56300433d84d509ba13dc4ff4171806a00040ea831302ce033c0669021196104ee01a8167081a25ec52180011f3606cc02a81d3040e0cf415c80b502761a343a886a70d8a0b640b8800d04de0a0c000803512f63e6c0d98055016a1a4439a86e702ce063c05d80cd095a3d1432c84e906cd103606780cd201504ee01a897b02ce290c0e98207057200047cd81b300aa02d434887350dce0b6410382b9067a12b47a2865906ce04ec61c8f150d0d04ee31c86350c56062c0ed89ff09ea051c09d8bd4840f330478a84ad1985059e000803512f63e6c0d9805505b2081c0b38c29182e2dac15d80b4840b15e4661416782ce18ac4fc88a7040e0b64000803512f63e6c0d9805519ee103405a82bb147205be07a8bf082cf059c453820705b2000401a897b1f3606cc02a816f040a02d42d18cf6840b229c2ba8001006a25ec7cd81b30d1a1d44353817301ea08145fc416f914e081c16c8001006a25ec7cd81b300aa05bc2068a3901692dc664282bb199528e601a897b0366033c060805519ee0aec5f88477095a19ec64586a108361cd41ca870507920f94643440d8d1e1cfc34f81b300aa1b6c4538207006a033c06680c7018212b4601841b081a2ff2453c575040e0b64000803512f63e6c0d9805503a6321466582bb016a1a343a8870b114e3ecc66148a7800200d44bd8f9b040e06cc02a857505b2332c64282bb016a033c06680c70182106c2068cbe82cf15d416c8001006a25ec7cd816b02ce229c0e581cd17f23214665847705762bf42bc8a38914f0b644538cf703a600d44bd8b710b470aec5f8847715fa168c5814b71914e074c01a8313040e00044bd8f9b0366015405a868f0e7e1a7c5fb8b6d88ee19ea453c1890aea081c16c818f000200d44bd8f9b036601546428ccb186e0aec0c5818d016a2f5c5d9868d1fa219cc3a88c55050619a436288a68aeb06cc01a800112f63e6c10382d908ea015405a857516d509ce000803512f63e6c13782730402319c2bc8c5a96d7081c16c80350002033c06680c7018212bc20d840d184115d601a897b191e15d4000803512f63e6c10381b300aa0b6423a80b50d1a1d4436286a7031e02ec066833d02e20034137828305dd1956618818b179915d632a8001006a25ec7cd82070366015416c8475016a1a343a886c50d4e2d4419e8177001a09bc141857496a300d44f9c97b191d195601a897b00023e6c16c8475040e06cc02a80b502d6063c34887350dce195233dc0550251195601a897b08ea06cc05d80cd1fda0d922d9c0bb019a0bba2bac001006a25ec7cd82070366015416c8475016a1a4439a86e7031e02ec06682eb06ee0d922b7c055016a1a4439a86e70d1e1cfc381868d0ea21b141f283970796149c12581fd04de3dcc1b244e986ee0baa257c03512f6000416ec0ad05ba30a2208c579082112a632c84ad111511d615c8ff6881b1a3c39f8703072a00c402a83e51f3a0f2a13acc21007a0f94035420785b210ec67b420586262fda0c7c035031e08147ca8c96840b063c06780cd040a3edc33d4205806a25ec0c78c810572000460c833d16e23e6c0d980cf019a0154310862b016a1a343a886a70d8a1c2c23a8c9b1e2a32742049021195615e450789f704ea09cc2068655095212bc103820508f3164c777440985720cf4007801102ee102413a4475800200d44bd8f9b031e320415c81b300aa02d4347873f0e06033c060847519520fac23c83cb072a0e6c5a84479819e033429385290b6511d634887350dce00040c78c19006a06cc7ed8cab12f6320415c86ba86d711dc32c89f2831f033c06685af031d0b8e12f83eb0513) (ReplayFast.packedGroup 6 0x3222137c023000218ac60a803518d103ee01180010c56309464580359f7a061a011c02301be328401a802301ba03ea033cf7b0e0100d601180d701be00d43158ca1198a024419e88c1004600d431c86350c56019c4ed826f093e13c20b4c435193903e61bc89d28047008c07c8cdd1e2a10d467240f98872008a07accdd1e2a3392011c023006a15d407c80f519ee3e5415f81690676015403285db0ba618ac460890111fa167413585790cd623ea120cf150a9105a607c81690ae908d602a825304e505a664782cd046903d607c857504820abc208807918f20c841388c0502d203d40de8a08882315d412082af00f201541298f530d7a1c7c349856e848315d407c82d5046b0004315837506ee015464780830dc608d41408c79050607f412982b11e2103e6662841113e6331407c803508f212bc03c805501f209a42ba803504a633dc1208527081912be0df8cc481f312bc2ba80350c5631e407c8cc4895f15d43158c79191e331415e8083059e0a040df81fd095d15d60118ca081f3094c07c433b84a60cea2b7c1c1016911e623c8c7e895f01e402a80b50d1e1cfc35c8253047512a617285a888230cf401a862b13f1103659c8b310b3a2cba15fc2bf19ed09ce06880c50c560a0413e81fd05063c420dac8af056e31aa07cc33d1181008e01182c501f210c480540f9804603e40df840d036903e601182c512f601e402a80f904e60c8425485af19ee104464744a980f20154647817508230aec05a868f0e7e1a7c02a86db180909ce07c8023058a25ec01a84110b5e3314647827319ed1046647817504e633120baccf702d3110c66e40f981f2008c1908f7112f600d403c86390c6a13dc6478c0504de03d423b8afd04da3faa07cccc500460b1407c85af006a18ac0ba833d13f6196467b40f9804625ec01a805501f205a46628079017e008c1628061006a18ac0ba833d13f615bc32c8cd682eb27cc01140f980f21884315844119ca33145ba8c8f07360ae419e80b513ee27ec34685730af6195c3a886a70e1605dc07c8174873f406c0f0426f8c5627ec4fa84db13d903e607c840a8047008c31582c700020e7a07dc001058e18ac1ba83811ee230d2011ccc500463e1c21889d4804731e407d89d5006a18ac2088cf704de3c541de81bf00f212a480082c3004512a60318035000219643eb84a901a60b0c64744a982ca18ec31c80e701da024461f81ad031a12a2208c0350bb6174c2a484af19ee14bc59740fb837e00d403c80550c56104413480b50d161d3c33e8c7919ee19644fd833d191e25b45d88c6081f3131c07d80f91ddd104606881bf00f20154220844319ca31e466e839b057a02d4347873f0e06074c7e083cb180a0fa42088cee89d31c043a8870a89cb021420b44af88f2338a001c055016a1a2c3a7867d00da000c34d44798cb22ce2208c5df0ba6051c192440f8ef233da0dac165036a16941908c36881b3dc466243d7810a106a1eac90b121e167448b439f86ea0e0465b42bf856a0afc635439d80c20b14069409197720244647436b85a64082172c0550a4e1a6c129825705c90d9e05f80d105dd09c616985ae840f0acc15e8c6a82df18ac50540918586283201ac16f012200d41038f95198900d6138803501ba037c6628ca11ee230fa19dc9af18d900d60b78f8700f207040488cf70576015405a868f0e7e1ae401a8f1519ba0aec02a8fff18f109c60b78091040f18ac19e827119ed05ce073842e82cf059c20d4091812205cc4bd8f95190905ce0b7809119ee3e1c0e08079191e0cec15682cd0586081c6378c970a5e037c1298173197d0cee647816f19ee00d4000862b06760d9c13482b5057e0dd4635838118d90d9e042862b050200c420c841d04fa0a0c2e98f150bb615247c381c100f2015405a868b0e9e1a140478bb9013a1a5463c852f19b902464f98035010a0244068841b00620ab43158c8f058609fc1b380df19410d9e0b780351e2a021420b8f87038201e402a80b50d161d3c33e836b0cb218e431b862b085e02741b388a286d7015463f8ce31956335c129803d07ca01b2048c33b13e6024219dc0df01ae323c6508a0d177102460b7835f04d200d40428f87038201e43158cf70cb20cec13e828100621064048836782d6284a047c037011d024620e828300aa02d4345874f0d0a02445dc809d11450cee32c816f1f0e01e40e0835f04d2015405a86930e3e1cdc5218c690a5e169a09fc32d027e0c92171c0bf05e50a261298f8484e31964509402380aa18ac04186e3050231d4011803103fa082c15f8c5d016a093c01d868b0d361d3c29383d71fad081633f86c683ab037c21982e283a7149c2d541b381be035c5d6416f82de0b4c16482ad01a212b46728f151dea070403c8c7919423374668825301be10e40b9c3e5051105c677a869a82df04ec01a4167804a034a09dc4410b5d00463158083059e0a0401884410835001616785ae800300046138b51027600447f38005039a18ac0b389f713f605bc32c820482df033406785af19ed059e00281cd16a20cf4662413b80223f9c01ac4ad19c9004616c80050396073401a897b191e3014662833d19ee18ac1b5400d88ee27b2002c747006a000406780cd02ce00146118f15204212ba002c167000200d44bd8f9b0366033c0668055027600140e581cd02e2)))) (q (q (ReplayFast.packedGroup 6 0x3dc2188779000503de01a800301ea0b3407b807b00fa322a07bc023015a0014001803501ea0b3416a816919ee015405a868b0e9e19f40b88579051231d207ac62b010200040c380ef005a3dac0c488a9000601541ba8fd905020ddc2d2807b016a1a2c347874f0e7e1ab434f81dd024e2fa201ac0050006008c60c8c25182a00d42188437081d00d61298023184a01f40018055016a3e043478f83182d001600180230002177c2e9862b058e0dd41c08f930651000e6628035000a000c4bd81730012071c78a8cdd010a000402a862b01ea168c0c381b3005e03bc20d843101f603dc05a40fb80aa1a3c39f869f1f12301207ac02300aa22a460c8f9b1852037c21d80b50d161d3c33e8274801311041384003838e00d410380051e2a101401180031f6a308c63980df1152094c2534003806a00142ef85d30aea081c0088405004601546148c19182a3f4c21d80df04a630841f280030cce002411e40119e2a008c0008055088200441eb802f1e72308460c8c23182a305c01e83e501be094c036867d0e9e1adc7a14005804602b400280fb12f605d44548411000a03ec4bd81750c560204000818701de00d40d988a908ea015407a8c03191601ec1348f87016909a602a86d681eb001407d897b02ea18ac0408001030e03f4077802f006a06cc4548023015a05a423a80f500aa01f46278023015a25ec02a868f0e7e1a7c13485791ff509a6345874f0cfa018402a8be519c600e4034806b04be0f7c680853b07b103ee0e38035000a03d413482cf036622a407d82dd1f6903ee0028269006a0b3c13980fb086e33da07dcb81050601f431580810002061c0778f6b031206cc4548055016a1a2c347874f0e7e1a1433e869f067603ec5e5808b175201a414c881281f701f407d433b80aa049c5f94273895e09ca167c023185230646128c1500fa10dc0e380df00aa02d4345874f0cfa094c06f802300aa01a401e8c2081eb001401a8023015a03d44bd8175115206cc208847502ea18ac0408001030e03bc45483bd0cee008c0568055059e01f405a868f0e7e1a7c5b682e58676303a167c0551916300c03d8477025d05a664e8c810af232aa07ac005006a11e407a40fb8506094c02a8f4e81eb0ef42e985db0a92008c6148c150a5e008c60c82530cb22432002c0f504e2071c01a80f501f600140408001036618ac0c380210b5e0b3c017820700aa05a46358c6918e62f2c03d83dd115a14dc05a8c7d0d16097c7b24169806a03d407d8005010222a400081b30c56061c01085af059e00bc103816904a6105c25383dd05ca1a0c60144a78d063002172c20300f610d41724169806a327464d807d02d20f7220bc68317e105a6640816904060b92002c2070046309460a8023000a305c101807d1832037c0e386a90951074e25584a71ddd03ee07a827101ea03ec45481c7006a06cc10385af059e074c64e82dd98ea300c0eac2530d0506ce00080dd01be3ee40d941d3873610cc03e82070c560204000818701de22a402a80b50d161a34347874f0ea21cfc33e86690d3e1ae40b881d31f122fba0e9c62b010200040c380fd01de0154101801300722f441298f5282e318ac0408001030e03f46408bcd1fba31a207dc0f5004630941388035004630640118c1504a616bc1678c17040610cc03e82b301be01540e3817081eb00d400080550c5603140688431088609bc0e385a31152061c01680ef050205cc07a8cd9180201f47d140f5806a18ac06880c50002168c0c3802d050205cc0e380cb01ea092c293853901f505ce7ba87bb190103ee6798c8f19ca328403d81d481eb18ac06880c5000200d42d18187005a0a0407e80ef1152071c137843100aa081c07d807b016a1a2c3a7867d04de31e45ee8fdd194100d66628035000218e431b80f505ba25ec16281d302ea021420b8173073912be31580810002061c07788a9004602b402a807d086e15e45f881270d421cd434880b501ba035c618819d175509ce0e3862b010200040c380ef1152015464984af00f63e1c35087350d2209cc05a42dd8ba6177c2ba85a284e7037406b827283a718ec31c862b03a505d601182dc81eb00d401180ad038e15bc4bd84750b4e05d4647857901e9169e4bd85a3115218ac0628001030e03bc218826f180a323c23b807b1fd516965f8901d1861168e0118c268adf008c0e380d1018a00d4000862b04d2168c61388a9030e00b407782811fce09bc2b745a38ba600d42ed83bd0a92008c67b8c2718f214bc4548659180a11dc58c457591520cb22b7c431004602b402a80fb00f602d4347873f0d3e12bc2bc8127180512be02a8127181d03ee21880d1018a015407d807d016a3e7c7fd447991523d42208c1c3181e300c19dc57917e109ce623819d177900d601a8cc483a702047b58187004203f40e980d2806b0b2413780350b5d09be011800101ba035c61f8bb9033a309a01ac023038e110c21880c5006a0ae403d800100aa18ac05a868f0e7e1a7c1398c271152061c1378c0484e7008c00080550c56308c4548187180203bc093426f81de3e2201ac9f30069074e07380ed0361024637f867c806b275404882c9018a1104221826f006a03ec0e382bd03a5024606b809083a701f421882c90046015405a868f0e7e1c0c61381d311523f046024035804600043158c23006a) (q (ReplayFast.packedGroup 6 0x11862f7846088bf17bc22f43078be20c1a292c5eb0c1d0d063148340868b18a41a243438c520d0a291c5eb0c2511762f7845c8a43188c32d451b8bda146a28ac5ed0a29145e2f68516881b1d5c206451f8eae1b2228ec7570d550f6639f83d8895f1cfc34c44ab8e9e22d21c4c74f071112a637b86f4894f1bdc37044798dee1b3a23ac6f70d8511b6391872088d71c8c38944698e721cca233c7390e59119639c872887b71d8c1ed441b8ec61cba20cc7350e39105e39a86b287231d441c844158ea21bea208c75f0c65103e3ae8632881b1d5431944098eb618ca1eec7590c650f6e39d85c8802719c400943d98cda004a1c8c66900250e263328012870317c465e436b8c0a3cd21a8c0831e450d362f98efe869717cc30f40a780fe029a051c07f01450d262fa851e8677021420a4339810a1062125c06104950a06041828084f7020c13d427d810609f213fc08304fd0b96315834a85c317cc30b42dd8bee119a050c07f0141027e03f809e814b01fc05242cf8bea147215fc5f50a490a262fa8520850f17d429142758bee11b2139c5f708d109c62fb846484df17dc235407380ba01ca134c5f30c3108f62f9861c846b17cc30d42078c560d420e9c62b069906fe3158348836b020476f4181810206020bfc08102fd061604081848367018c1ec41a980c60f6a079c08301e5069e1d08f02833f012477c400180022e720cec0011731063e0008b8c830f037c7ee41758352193c0d3416f8b320a8a097c5990849049e03183dc81eb1c7c37440b58c82193c1c540ab8722190c1c44011984e10340b7816b1139001600280110bbe174c4548326802300440a98002802303d40028165000202ac4bd817300223ec45c68cc3186e325c02b81b7029a01f40708bd701e205646648435025d004631a863b01ea0e3c00288a9000218e40088b91193a30ec601837902b2339c27a847109da289a008c0f5015625ec0b986350c760e3c0028011029a05640ba8057038610d405a8bc3188603c42388186816b18d431c84f50386049c070837900ae01f4040862b016a06140c48f6c824f18ac652847109da289c4f78361161902d602b80ef016a049a0c3c129016b1a8439a8691016905d603e80f512f605cc31a863b071e00144548be917e60de40c381750866063c0b68c00830f25ec02d87b7180205b4172401180fa22a40008b871fca2dec5bf805703860de40088b7901e210d47d1401180022e145c38b690c76188431b862b033e2ddc15382871ebe24bc49b89250ae615ec008412f88e204ba05ac07d016a3e2c650417591522fa45f981b901c20de405a868b0e9e1ab40f084ed181105c6078812681eb001445485df0ba603d41934169855203e607382f281eb02ac162800301d60cbc17940f38c562d92055c479000900361108eec800b309c0068cad001a03e4002400d800a177c2e980f501560cf4011897b000203cc0068b8a81e700045c880f317390036000816d171e18ac18b8b7b125a003207ac13d02a60c9a056c1cb01a502ae0118005000225ec5c281531905001666286350c7605a41c7802312f618ac0028c9d1876322c1bc80f4808f08241184005804625ec0238005191d011e011816d05a605a431a863b071e02ac0df897b02e63e6c13880bf015a323c0b88045008e1a3434787510e7e1a9c3628703081216ac0b6817100c2149c0ba83df00e505d60ba83cb19b902ae4bd80aa82eb10cc66e416980460b1400180eb02d20bca0b8c05b19b905b6221836a82d318ec31a813b865e0e3207cc00102a62e3207bc05d009201ca079c0010c5603cc5c240f5867a275a058c143065902b631d86390c6e0a9c0d680ad067a02c4256862b13a6249c1bc8287174502c63158c33175a06342568830815b32045d58c31031a0de4256883c815700043158b85170e2dfc496833d01f1011e6508c3f01c2313a01ac49f09f5008e0018f510bbe174c0a183248023195c19c81d2800b0cf43158cf70af219645074003972a000600180f7000600043158047010a00144548187005e106c0688034800b011c0428005002202ac0578003004600043158c15183202b460b82cd06ea0a041bb8031046a106a056c0050046306460a8253008e3c546118405002202c405580af00aa02b467b8fd31f8a402433340ad80060b5409d40478006000431585a30102061c0168fbb0c56168c0408001030e006401688a9000a000c01180ad01ea33dc0b4816d033a3ddc023822b1fbd05b60088023015a0b842bc866e81eb000c45482d5006b3f644548011038a06ec5f44011800609bc7ca8035010a000431580050022061c017841b01a210c422082bf01e9004601a80051e2a000c01180550bb6174c60a8c231832094c158801119ee152421d852f0da21e1c7c04035800600d407bc0010c560b4418983750c7618d42d18f6b01ee03ee0f6839281ef168c00180651ee205b201ac0030bbe174c01a80f7115206cc36c8381065103de06f80dd0006008c8078c10806b000c00085df0ba618ac01a82ad06ea0ddc07b808111523dac0c38fd90652062401680ef07020a040da85a481ef18ac0018001055a0dd40118c1505623d2460c40358006000431580350102061c0168fbb01ee001401180ad00aa019431580fb19ee05a421d84371fde167c2d0900104a623241358fce81f7) (ReplayFast.packedGroup 6 0x1a606f803900d219f41f2815700c2014c3b287831ca238441e182b10f390af605c8937057a1d6c05c42bd80ba3582102c37f09de11b437941a380ba1f846aa40b980c63a8405c89f300c6055c0d141d59d720fc476341a3925e3b120c3c1a30ca102e605c80631c2902e605c820513e62324031806100be39546f78e8f030e094c158876503a9081605c89f31192018c02f8def01e21d541bb901c83ab06dc07880dd00a619f43408f8f0956105c2bd84d903bd02e64f988c901ba031c05c806300c2017c01080150312064c0c58e551bde362470081b7013e05fc141833703aa3f4414a8e3f1cd62ec40ff82b70409075602f80631bde018472a8e8f03aa018c01082b1057a0adc74086b31cc927d61278e30872301ec101839093e701740318d5c8b4f064c2d3408d807e036404649ef859e27b62f0826e93b7017468b49d580c601746ae88b51ac5274e02f805d1a2126be784812c8fc3018c3f0496d8a0a0b3a496c357030124361f4890c924f1494799830891932324493892d126f0f941f48ebc925b23244938063125a24be1f78eb8925b018c76249279192018c02e8d5d00ba358402e890d87c2356a480c1b703c123f606480b905dd232646488fd00ba05446aa48fd9192018c0a887e091f7093c71c48ed8b760c22464c0631b6a23241f28db29193017468440078e0a3f247848fcd000e04a245ac3e31ab522be27f85890a2d22b628283488eb31d6469e48a78ada15ac2828286907b032405c856d0b2e0bba409cf3106191f8675087d787ca3a7a089c11308a21292046c19301191f06267826e8f77166404e842e8f6f0e6c20544af9e620c1a046c08d095e044a28dc5910a351e760db84aa8e5b181c198872c8f2f165c3284787888e1172048c39701211e1671182591c891d8e126824f1aa11d7e36f83068ebb158c118475b88e61f222a3c5af0a8d1d661268d528d230d74348475784aa347a3aac0c901720bca3a8c253049e38b23a7c06300c21d2e28285448dcf1924373436583720d923a3c35505c91bf61cb83e10791009600e8025005600c476b8272876f102c1db86fd0e191d161ab8ef082ef12b40bb473f8752179a39ec0e300e51a561a986948e7718ac1a986508e67163c39947398cc23c3239bc4ff0a291ba62dc85bb0dd11cd626684f68e670ec42aa85148d0f17e430645c387661a1a22ac5c308aa1462391c5050e451cbe2f8870a8e5b197c134417580fe02040f681748e53128411a47238abe0b3a28dc21f0a350e4e0fb839288d711ac22e47218986199a37bc5930ded1c7e2c587968e3b01fc04182a70542165c36c4715892609c236fc4650dbd1bee1ad807f01021bea389cf2707011c463c685570fc11c2e78283808e071d0c79883808dc31b8410e82230f091b863be821f0f39063604186e10e0606340c88d9c8e071b8403f80831ad2062c6b846fb899a07c40d646f78b1a1f0237ac55d04611bc620385728dd3117c18484a70e291b9e32782a88dc7102423285148dc301fc04180811ade37ec0c98d9a8db70a9c06180b705e51b6600b802904611b5e3f8858d0f311b0e25386c28da301fc04086cf899a07bc0d646c9818602dc17746778cee0f72362c40f08b91b0e3a685248d7b0b2c108824a8d770b1435b46b991da236c1d888d28d6f082412546b383a20d1c0bf46af8bfe148219fc629067e1cf2355ceeb0a49081610281828a17142c354c6090bcd1a9e05f80bd0b5d029e14385950b2e029a350c43b0a520f2a34fc0d1017e092c00d80728d3706dc7d2812c85eb15bc1af8267037d0bb617a80bd05d91a6679386f08d2b0db4349c2fd037d1a46269809d03611a3e4e488bd0aae26ea346c1f7099213ea345c4c904e11a2633f8270881f11ac207407d8b1201f2343c70f0e4a14542e1845c8d071984278467f8bc20b3a33dc48108be11ac3a58f2a8cef1c4422f46718bf23caa337c5090a0e00ca0ccc10f033119b6240866688d311a4204466b882216d47954669a00a18321a2c2f9068901f603e807b0cc9199e8028f2a8ccb13fc2b945a5803208aa045c1dd0b4a022a32dc0d701be360a32bc2b5058235f232ac03f00ae036432981711f1e1a12329c19301150d96159837906c9193e2fa82308c6713340d84091807a0f941e5809100d5187e30f8e9107de3a1a30fc3e507d23a2a30ec4cb03020064050461b808a028230cc599085913e624f84f389f2190427943a583863fc218dc04907f601ca188c31106360e8e1d283a30bcd185e36e808c8c1f0dd41ab860e815b017c0564613899e1942307c2fd1e1d17261cb83c88b4f077c04685a59faa1aba257c4af0d11168e01b80688b430be41a0401382523c24009459f89563dba152c459143d0a86152864d05410cae25c840c86470c8c2ec832a886b10d47e0458580ee1d122c1c6231dc515fe2f98f008afb18ac78b4171836e05c22bdc1b70cf5023e03b808e842b18a410a406d80aa01b2034c05500d101ae02a806a8aeb18942c245738c4a160a2b7c6250afd14de312857c8a3317b428c423b80b208ea0bbc07902ed0f2e02d83ca811701dc04543c980b60f221e7c05b079d0f3602d83cc847f016411f424380b2090a094c057025104ae02b812a825b015c096440b80fa102a046c07701190c2e2f8830a861317c4184430d8be20c32231c5ef08c5))) (q (ReplayFast.packedGroup 6 0x2d8c2c6897093ab2f444ea8bb094cb12142478a64974f2e9c2c5858d128d1abe02b8faa85eb14042ce82f50d5d2f6e598858d12b52f465e88bd79762136c57f4bd189ae2ec25e6c55d04792f2e268811d1787126413a4b79823a2de22e3c47b04e90c2622285c70611289626d8a2497830bdc1834bbf843a0c1a4b0c58d12c12ef62228270977315142a184431e152ed62ca87229767135c4ad49d593aa2ce2184c30904dd083e107822a97632c9c5a484dd16110dfe2f8837e975b188c3138b34869b128c1a6437f881a1bbc1bf4bab8a0a152c1444ba98b2a0a1a5b6c69506da2db25d3cab90b2625a25d1c4c1097e21625d0cb4f0b2225a25cfc47b172912be77687430b8a12ba3afc5bb0ebd2e76025809e9733130425a8884972b047413a4a5f890a123c52f48ab844608844554b918c1214342f34b8f84460884459489389ba135c585488991122ca425d8892911312d42608888971b0d440df4b7f8bc2175c5bf4b6b96d603f47874099813210ba5c5c5eb0ccd2e1e72582531aa92e162fc85fd16052e0e2fd85fd16312dfe12385488cd317ac33443e787da0f9c75c430b96fe0c2a5c0c4871609240e10e890296ff04241374aad85fa0dc40df488d911a12fc26088549013131c404488d955a131c4464a998b162a62559cb7f1566131c44a4b7f897e130442f482596fe262c263882496ff12fc260881c96fb0b6c7794ad395a612e45454adb95b612e45494b7b8be2103233cc6790a491cae17e82068d571624355873688d711ac39548a5844608844524aa1896e130c55047278e4e1cda5bcc1ed03612dd62538b748e8b18ac3a24b77896e130c5554b758b760c1a5b9c48116192dc6245867696d70bf47878b6b030115062e585cf0a812dbe1e28551090e3cac3a484670a6123f6280859d11f928e651c8adc88c7188c2fc84628d8b17bc3624b6d86a21aca39fc3a70e7d2a1e240848b1609285e1a982fd06da0b92432ca17150e213425f8864950f13042638a86942f130c25e84c510a5028602680a09077285c263883a93b71ba44ed4a2d8bf217f443f47e18bfa28b2230c7e108c1118e2f88666881f103c2314a27944e2d025b5c2fd16d30dcc0df4b658c4a13fc2c48b5f8e4e145a5a8c0bf07ad2d0e2428afc960f3ccc2914a718bd617b44de4a63891e121c58347d98fee1f6426d87c894a7229c15f434582ca0d12184c1090611290e2f9865d0ca128e62428ac68ccb16243324a2788fa2c4a507c1e301a50ea61d483d68b430d840ae8f290b4128367c88f3302b928262a988ee93ff12042468a6093eb123453841cf864e04060e78101030127ce10c828693b73cac22fc7431e621c3c22f469b8c461a6a476c40d07ba1d0c79388ed0a49275626a8b2092db15744b649d38b3a2d0a4e3c59d15d9269626b84db158525d62ce89be926f12142478a52907b204c3a1400d8aae0032223c447107924be00e82308cf7111c33d48fd878a14c2468c5010b3a15d2464c361140922d62fe89aa907b043c33dc5fd0cf5209e1148286902f22840878af6901f17ac2f789988d3710343a1815c8d0f015c34d421586c20852165c623081a1d0c343421184220b2c140480b83b6291a244c489091611f453147fd913a162444b47fb8b122cfa22fc45f0fc3171c18447bb8c4617e4333479da00a148a3c2c7ef0b121f7a3c1c6290c4a25d23b4c48b08fa26a23b3c6230ecb18944e3475b937616244e14129887204a2045c0d901151b9e32286e68ca703740ef41c187d622d20bbc1c102ed1876266861c886b00fc329405b80b610d22c2c0370b09160e2f585828e2b132438a475589a61eea0b8c05702e1023e06b808e830b18ac0c2802f1ed2033c1eb81d10009077629a81dc8e3f164c38f473d808a1cf239ac10906191bce24984f08da707c439a46b385fa0c92358c02d003208c2351c5e506511a5e7ac806a8d030124369467d809e048a2d5c4b70b55186e30d8b4f0b1e2ae230dc58b0b122ad22d5c4c50986214216ec4c905b916a630185fd0c022d7a2d3c6090a0a15022bdc0eb05e513be1da83b311a11366071861a86a308441a843a58f0a094c4fa439187220e944078221102d0e9610e821f104d0e463fd880b04461ff215ec5a901a216aa0eec5d50b9e176c2f0821303470b14125412980f2016c23781c10cea1bf2089c4d3036102e612982b11e99014e05c805300be274c1f28dea818f12dc224845c811700fc2d34069836e03847f54053817201a402e808b1a9e0af40d188c902261364158815713b603840db80f1018e01740108053074a1a8c7d080f50d620d940ee83370312062c0bf8d1480a701746ad8041072e055c4ed84d91ab20cbc0db80f100ba014c3b3812903ba13bc21c8d4507222692089c05d00d202e406580c9022610ec2d78d6482270174034808b0172353c15e81a31192055c4ed837909b20ac407089d50c2a06dc07883df00ba014c6ad8d59072e01043b48129134a0e446a284ef03be13ac08944ef80ba00840c4818b0d663452089c0f109561a5c08941298d621ab47d084ab078604a2045c069057a068c0ab88c907be01744ed89d5036e185441e88fd0eaa229c1418377053a341c01f819301b2022a26cc06100ba34e2236c3e51d7d01a646480b903460af41f28069065e1d54744406987ca01a403082531ca1) (q (ReplayFast.packedGroup 6 0x32ac08786470c7a115c43e848d0916211c01a899e88af32ac2f9845709162c7a22bc1091956116456285f5129e2a5c5888cab08ae116456285e9044223742c7872711e92a5e2fa8691152e22ac5824a978c8e17d431e85f31959253e54b894e995b00d42b68cd4952f11ec323863d09f5253e2fa85f3160a2c2c25785910b1e253c3488a96853b0a7411645c58b8a0c1a655c5f7159532762fa85f30ad91c5e2fa80490462082c11686490c8a1cf40cf82a68dff1bfc38b4add8bea17dc56e88eb0442264a61ec59119392b362768c3c90fb17cc43e49a98b121c9a43ec9a90be617dc566810f10f932a658489a703de043c43d4ac591ee17cc58f85f50aae2c420fac6470c7a07d427d499f8bee21d44cf810f15893296304832c994308846134b0782123e4423d8b06993b088c257431d8bce0c742a44c9b84f20d3a64bc221095d1d6664b87591a55325e64b8253049e38da64bce2704b23922051c4cd0301011602280a2992b0a3406d8f129927165415f4c2d8bae30b2647c4cf04e91b562f784c5081915362a686d51229322e48488bf044622ca644c21d043e26f22a6cc89120e15344854c898aa6155c5a6420f8092083a36acb530a9e2d6a2acc55916a5105e20b86d4806f00dc0354c8786420c5c055439f836e0e7c7f84c85809208c41158c838b2e0b3a640c5050aba0d2263fc0eb202110fe21f83a1024d1d7e16482e31ded07760ee86bb050d12be25785b70ebd12be257852498fb043c26289da98f318fc4b6479d865e07b405547878bd6131c3ce449d8cba1274170467189021e1c3384c758b1623920d2c1c902fd061e0d2818698e70c3c18c8bf898df10e437e4c6d88660e6c1e446978b2e1c8a0b8c0dd02e200e434b434385f20d0a635cf310c520be41ed840d09660c223c3c7430e1e1e1a634c59713da0a1a30cc09d0c3114de2c485368adf16242b746d38cc21b4a39bc599104d10d62c4873681b3036421a49fb8c4627ea538c5f114e130e63158c3898cf181c32e83330e5114f61d1853c8d1b015c7d144298cc21a32003c057000d109e214864b084d103e2f7840e98c30ba417380d298bb12e41ee4c5b892613d262bc73d054131560878f908403130c10042dd892a0b72307cb610b162afa00fc3570102020c06080c30c1e007a051c0e30145313e28382ce9897178c2ea8326989318242a24b1983923cda0e9c03302fa074a2d4c5a916310a3e135828e987f0be461f49fb8c4e18a44fd4c47889609ba621c08101063c3a61fc361068530ee05b80c305d509fe105827e8b4b00b42d242cb8bd60b2a166c507050d0a061668280987300c40168f371eba033c61bc3d700090e9e1d3833a9653125413a4b018bc20a1a449c8931602136c594480f8be2203a61ac325028e0cb2619c2d1049505e60bc81ab0396041a51bc36106f91d4651b8d210ea23882618c21d07010c0617f8300946f30c451b4301860200ca169c2d3049514862fc8520986309641268d30985f355c73e82531c99078e0d881af03c63cda616c5e5064930a674d8e7b06f2383a1a0c361068128de72187511a9128c651884d7146d283e2668a4283d707ac5074b7796ee390c12b8d488c33134c30c4c278e060572612c5fd11f12e0e292815d17052c662fd8b1896ef095412f8d308e4317ac240872095b72ddc56d4c2383de13e253eca7d090e2c72399c4ff0e6530862fc85fd164106862668275184218fc21781a109e5308626684f08ae7099c2b94b9593aa13345ca4573880a15ca29bc4ff0a6d059e22081668aab15542ab88d8983f275433081f106ae0db409d4c1d939626c426e89a6983318242a14c1795ae12e45474c158aae2332608c6051821304e26e8a609823197424e856105c12aa655484b709722a42554cad909862aa2607cb37096e2bda606c1ef00693026268826e8e33189425c87188ebf1d7c28b4b2389aa2c8a5c6c2fd171a1aca5a4cb27096e2b7a0b3c08502cd274e4e98b48980b05940d54c0397d22ce2519c4d514652e865d0858d0b12258a512c4d7144915be27f856e98030ccc11a47278c4a1c9a52ac4bd14a92cae313862516552ff6220873f07ad25fe1d9897e97f30e8c0934b658bda2d92290cf2b1dc214823ddc5eb0f750d2e313862515490cd6251833506952fde26b8a80934b269457c4bf396720bd45974bf1866609a25f7c351062606fa5f6c595059d2f46199823c94ab12d456b46c7806229521ecc4bf097a2612100c3af1e35060e10083d90d8e060a37cc20b04f50ee61c486f907712a7e28282889293135c26a8a9e8cdb17f4336493f927e164c2c58948927f2a342c6893e975b189c3128b2495c316e436246a98bea1414354466b8c4a2eb2333c66b094e0c1c2e085bb0ccd250e570858b0b1a250a570caaf0b26257a539cbdb08192966578858d129527d6313862515a90266269859501310dee16d837a926f01fc042842a803f020400f81d2891327d4244893714b12956016844f17a127d652a89f514e529565628ae1090e2952539ca7308fe2c2a52ccacd090629625f4c4db09ae2bfa5f3c8bd0ab6260a3dec5eb0f39074e17281d301060c12029c0530f790c16181830500652f96040807f035d2f7628482169667189c3128b328cd71d34335427b858609ea38cc7530e3212c25e8c5f50c560c0c28485e69763) (ReplayFast.packedGroup 6 0x1246330873a879310e4276846f07921bfc24840b980aa02e228ac3dd0b7a145207ec0fd03011c861d181b28e3f224c5a5417582ea397c720824f1acd05d60ba8d3f04ba38a211ec4a30c0e08f238ec5bd1dd91c66320842e8e230d740d5470d809e01240af470b8b6a1ef2382c35119491bee49681be8def18fc326838a8dc32a9c2c78b2c8daf300c59346bb86a60e32350c5d70bca0c9a34fc597050d19d62ea85d71e3916b60708f4e8aff190431f84248a9f178c2ea8324847f03842a7406d890a122c50e403b847e00ec03642138426092a2a7c2b51f99151e1fc853b0d3e06a220cc4ed083114ae17f8b7f172101ae06e806a800f001c1e443cd8d4a1bac1e644e7809208c42828c84883311bc63784e708321c12256c477079902b607680ac80db3d5c0364449935e1c121e5c05d01d6034a19acedb12290c5e75e83e51ac10bc64648a3c82ff0d540bf426b98c62fac62c826b17890a861cb86a0808f17d4023426b88e6115a12bc04b024508162f985f704ae081423e84851331081612b85f3040a2b7212bc5f50be6095c56e84811682088448242578bea17cc2fb847d090a21f2128cbff19be2f64119c47108ad081624089b883ab1af435d82a883a31304102400f9fd6001c00783c882ff0d3c0e881be82ef2ddc617417584a2095c6964103820605fa062c75902ea05dc062875902ea05dc68f41bd916e229446541758eb2096c12e82511a5d031612a8d1a810313142638a8a80cf162c38c402780ce1c443ea862700ce17ac06180b7010a01fc041808103aa1b5c062841d09721f143f887990892101c01382a104d61ddc6bb87a3037a0a3473382f102ea1bec0848b710fb506f60ea8081018a1f543f88407004e1ebc25c86d70c4e019c2f5870a804f1e643e2808500fe009c00b82330f46048c3bb8089037908ce1ab86d113a903163e18317176a03120eac3170d2e03120c6c5af0b4d0316033878d0aa61fa2040c0c5031a1ee40ea81e30faa02043df8bcb0eee285c150418d831a03162a58597062e1264062418d84660474084806706ee078c3ea86270bd6030c05b808500fe020c0c682f10f461f0c3f887990eee12e4203808907ba36046bb8f27050a0c32119c54b04660c5e3df81d583aa019a119c499046609d2175c5fd0e410ae631486250f590a863cc826b05421f0a0f1c59503c50a86042807f010602040448d771ade101c0b587ac8467192c062c0c500561c8c09383fc83c7133c49b41d58ab61e320d6c4c9092609d20c6c6f70e3e251a060c5430a99019e3fa8067018a00ac09380c50056019c785854b066a03042a584970c0a2f42060c2330c0a075406180c1016e01fc0138017010600a42a584a305c208f431f86410c860bcc153822b054206b40f181fb031a1dda0d6c07f004e005c0408123029606b2119c0670a96102c062802b0c86128c2bf41d580ce031401587f51e16304409341bd821e35aa03ac54b07d60752033c067018602dc3fa82330a5601d4179871c80eb1e3411980b701860bac12e825f00aa021403f8075002e020c0148081045612b47168e331bfa38c46b98e2b04960c5c189843307360fac06b85271b9238bc1e581bd057219d2295c6070a96190c5f844ad818602dc00b802905d608ac0bb42338a961cb20bbc25704be097470f406780ce1fd42a58177018a030c2d680290186092c3f4828b046634fa205c2fd18850a2e29585291ca908ce2968d5e845f020c04082fd069d019e033854b045e169a033c0670a961fd40bbc607016e005c03984a317a1019e0bb80c30182152c11980670fd61fb43d5872d06ea1ed41b080c3002e00a41258789046234cc1288d2280cf08cc0bb828b0a9614b4205854f0f1e030c06080290e5a0dd412587910efe019c699440b8186030401487e30fca1ea439683750f660d841258d32846705dc14580c3002e020c014808105fa0d3c119840b0a5a12b43c986e10496346a256c28b0a5a005c014823302ee153c061802904961df43bd82231a35102e00b80290106020417e834f04661a5406180b70fba1e7c3ca822304961e2417587571a3505de0bb828b08ee1f32117c0c5018616ba0bbc22f02ee0314061854b0c120c842a3422f8a4e0a2c04280811a16343c2568439073608bc205870d1f920f2c1f18d0c845f0214687807f1a06108468641778fea181406280c3016e01fc00b8083005202042a5872d0e560ccc134863f0c8616bc17982a7045e0a846a08d470cb205da033c017005208c4041808106c21ecc3cd80670f0105de00b80290462020c04087e50f621e443d280678442344c19e8d1c80b7016c0338176854301fc04182a104d71e643f8826b0f5d0a2e3fa807f018602dc00b80830052152c39682311a4e0a2c4f6c2f305410a2e03f8d050106350c1458c3b0ef6096c6a649e58aae088441e815c936b133c4f68ba8933f18942c584c708192636318897f8aae325a4aec95d097612dc417495d906213144f24833897e131c41948278b2e209a4a7c509044e2ea248ecb99111e12ec592429d8bea0a7236ec3b50869023e36e808e920725fc4c648f582820c9a22bccab08ae17cc58f445788ae122c65448f181be327a45dc39d0a8522ae078812a847f07fc127823e90fb2ba411088f0908f22ec4da821f1239115e22b89a68e4f22ac481895c88af))))) (q (q (q (ReplayFast.packedGroup 6 0x17842ed866f04e631cc077806d1b5a382c7468e9308b20e5c1e4406d825636dc75a8ebb1c2e11641bc80e100da2882095c47302561a7435284150dd631b41528eaf1c260de40708a2b00db01b41cf42a5872e28f41d48db880f70334104818705a61af4024824b046203440618c33034601c4092804704320174152869303ea03d40a9830f190a17842ed866f04e631cc077810702ca040c74c8eb71ce23b2c70e81c300f6038421c878c854b08240c380490462086411b80650a96158c15282d31da50a9627485a90c1a098e3a4900304c60f52066c209030e0b4c02482311866068c0388125065e1e7405586a101ea05540fb82730a8e158c23e8ed309d203341528b170b3a2c82152c79b13850a8616d896e842b25dc43641fb899209d20e3ced704dd061e10480491efa2852066c47d08ee3b12038c20900e2033427382090092017412581310462030c3378c84819b01c410480cd1866061c0a680f4830f01c406681f5041230cc0d180f502a60cbc0ac8c850bc209cc0c381fb038e364c6ca83791b2107ee6e38de906f2376a0e3c06500e2033410481a303ea01241188c3301ea0cbc0ac8c850bc209cc1698153030e0c3c12585db0632143c0688047038e07ec10a84590f52370210ac99b0f6507ee5768a0915ed071e1ef8dd91ba61164020853d1baa0a841cb8701082a0eea0c3c1c71bda061c6cc41c7947e26a45234187947e23345238553054a37da081c4e90b52040c0c3859d1386290410a8a0a830f272c57c89171642284c2a984810e05040e51f8b5d140e08544df40f598963212066ca1500e30824501824b01a203d406681030c0e0c642ea85d90bae071c06182d318661af4038831b0a8e13ac0c3802f0756081c79b84e51e5a287451b81490679061e02e818703c31e5c139418789d628c2081c2090092280c61981c7046208ac2cb875d01ea13ac12580cd0d7a068c038831b008e040c1bb8663146e054c0fd832706ba177c0c382a6820708241698c3309d6092c06686bd03460784197879d0d2a02ac05a82d1064e05241388103067a28720f0c2df03c2121451442df9bf2379c32c8a48838f03d41048a030496030c61981a300e20c6c024805d027a04dc0a18c87026208c40198563004a071c5148a251465078627587cc838f13ac0f040f58412280c12580c31866068c038831b009201740e382310ac603d409e8143190e04c4019802509f228d40f0c47d185103d65018049041208c42b1824b055a30cc0d1854b043208dc0328a4b04560a0c6eb8a5b1bca03840dc82df03c2098c35a86bf08ea03d4798874d06ca0da41c0815d1391296e1bc8de49497377c0a98dc2947b116402083ba838f082450182d3186601c418d8547029204dc0e38de4940701245014a379be613b46e1441984220a9a0e3c1c71b8637d46f98def1bd610f432c8418867b37d46f98dbf1bd637346cb865908b20cf44f54a3188fa378250ec47d1bcd285610484e6940708247be42a19bba37541508dd293bf166477e49af8caa36a2349c20918661af40248693045526a62a988cc93370de46f349778b5624b62638a8e80b7374473a8dff00b639da42ec84d10ba213c2d5866c91e7120424588f2921b22742c5885a920b08242d3823091db23b423983791d1d0f3621d83cd025923b66f284731d61238e51d8c15148d235e141868091970124118469386aa1a4a404c04d046112fe25f88089193315457346fb8c4618a450a447d9db62d1c58f847d15ed0b7e1bc82de840f1bec10348b78f56216c456c4c115611c0e381860c8c2717dc309480b86a606fa3fac13d06511fb64d584811335024621d80908eb30bb473c44e98eb22d9a11ec23d09d231b23f5c599085d1fa639585488fcb3cb42f08ba88fc7126464747dd8bda26a23edc64d085d1f365188a4a8f8b17ac47640e981d203da3dfc55f11590df61b0837c8f732bc42c58a8e8e77038439d47b78a0a1a7a1bec37d201a05723dac58b131d105e505858b13c5057e017801d024500864f1858f1405005600a802100ba057a168c6a105a21a8a0afc12302bd0b7e0dc80e105be105c0f047b39a32050c6e245a381ae168a3d8c9df098220b23d5c4bf098e2242109c5e304251ea61bc8de28f4b27a43d1c837021e25da3cfcb47101622820c5c18b146d1e6e5788c7d11391e664498b3a8f2f045c08f80328a6717fc29944ad887212b2147c58d051d10ce2ab8ca08343124c0d04199898a066211ec4330f6d07d6199823c806f035c01b402b893e07d200fc02b003d16a630585a88f2b1324594466d8bde19b20e9c35703a5199e2f886668f2717f45b74429892a10a200fc017003d16a62fc85a88f23132c01a4093812610ba3c7ca5b14da136c53346ed809e1bb23c6c24b055a1a32150c3e305411a8e2eb86a2862f1e3448683168f1b3b1475c83ef1ab91e262658f1e83a3076c0e84781893630023bfc54f050d085e12382168efb198426684fa8ef70424602469b8bd61a6a3bbc5f50f2d0d362b0834c8eb32d6c2ce8b608eaf093464a45338a021674299473b80f63fca109c32706520b4410946778bde19da396c5eb200d145e2f884090822119425385168b8b164411187251e62145e2e285168d73153c2a144ef89de1ae4471472b87463c2a35cc6b909de0ebc46b44ef89de1ae237fc3d7084d) (q (ReplayFast.packedGroup 6 0x1204469426f933e0584431426384c609ba1b2c30f0aae0d2647b88ff09ba245a0e7c2fd039d0cf61b686ba863f1314223431d8c120b1c16486b886330e0434c8932861f2c445aa84dd16590c1624f82d0839f0db40e78a168603189450042e18c12150c62483d30b5d0ad6325827085670ad4159884885bf1e3c26b84dd14b90b4e330839285a307c43be42c18212171a15ac4bb098e2932159c4b910890abe6c38ea308423a7a156c29713a90a9623d8078824b0d74092416982d20a8a14dc5e10bca1fa214bc11d092a01e20e3c5fd0e59029607380a4802b00540e341e1802a0782131c0150dd9095e00a8796847f00543374207802a31820e9c01503a507ae00a81ea83bf005418041a3802a0c12069c01501a500ce00a8032830f005476b4173987a24ea092c599013a0aa2065c56b069103263138a6a80c7005403f82571dae3cb202fc2471831014e0848926802b005402980cb01921f6424f85b10fce1fdc3e4805f0b3a1fba02fc06300be049423784711be100560298609002a157c3a74015802a0ccc3c587a10f0a1f7c4bf87f282c3189c62e406186ba02742cc82aa80bb0d742cb8a0e802b1f6402e805f00a6127c0b081ef002a018402f86a30d1504b626486f282571324278412580c6017c76584771bf1044e12c8d3a81d3358c2368ec681c3165426789ee8167158c24b82e10c7e190434440a98c0e1e0203cc4d104e901de2ea85d7092e3c72038c50904120d22036c11309a61f6a032c727108d016e440887509ba2252012cd8701b639e2005c00b0aaa29dc2ad8906801729fc2ac8914800f0124104800700e602f435b800b0a8e139a007c3e31d89002e003804900e6002c05e86b70a722852005c049000e01cc05e86b701d2241402d8065004a003c293806d1b8638441f0800a80db0354276847b09e611bc21c8a5d0f8e0f843438dea801f001c03280e91c2a13b4764843d0092001c03980bd0d6e241403280251bde03a470a81b70e7a362403b805700b614d430480d5033e011c34384ab0d1a01e435680ef01e238040ef89011b6a0624476814d001d009623d8049000e082403980bd0d6e02dc074805d026e04c411880330aba0094054406580da019400380e90e7a36247628e15029e36d446b865480db019402480070e7a0824074807100da056470c8d8d1b7602be11582830ca901b6003873d1b0e0124003807301d2035402d806500e201dc0578d9f1c3603c421d806c815f01dc00380e9009201cc06a873d016610ec46b80ae816706dc34680f11b5d01c60a6814f1d4901b60e2868c80cb01b40ac80651bbd01b66f9806582860514752405b800e067c074873d00b61a04141806500e201b419081451d660acc748407180e20ad46c58ecb1c2e19540a78db680e33a447048d7f029e26ba032c049000e01cc05e86b70412241437a806480db37c415a8dd480cb001c0cf805b00ca012403980bd0d6e017410489050a6a1a0414d829712f61824074873d008e106423d80b705fa03842f3405b8d02001c074873d050601c402d806d015f3b4c70d8d8f029e19546de406d816602bc239812d0d4a1bac37e8ec080b701c4024800700e602f435b80af0a4e067c15a805b08e60f341f08e8880b70ad403880070506067c074873d02563a54024800700e602dc104805d017a1adc482806d12f614d43048047063a3b5c18982b500e2049414d82970a4e02fc05d819f01d21cf40a782310aba12943198efd036a0e9c20c83371b5603c402d412b856a0b0432b8e071d0a19540a78da680e301c415a8007033e375c15a82c1000e067c1908e8280e3001c0cf80711bba050c73f4071856637d419081431d3901b61418007033e03a439e806d02e601c40958143028a3ab20b9c17305760ad47018d751cd219540a78da282e705cc1578e711af238140a786551b4905ce74c8d851c16053c32a8dac8257001c0cf807102e501b6024800700e602f435b8527017e067c0368071025605ce6e782af1bb904ae23d8049000e01cc05e86b70a6a082430480b7033e03a4023805d06420c7c0b982310bce1574070ced7015313cc2444071800e067c16082bb056a372c1908e6280db02cc0578473025a1a9437583cf072a0e6c1eb8ecd057639ba003c049041203d400382ad1efa1ada032c0651d260aec7324065855e0ad4736400f9eba061c18e400b838a11dc22484ac800f03d402482091efa03d42a3807100ca0534036814907be08240d182d31d5239e4750843d038a11dc003812d015203843528fa11c321bac0954007801e002c003407980f21aba0e1c2071e6d061e77380fc8257015c21d84730b9208fc70840f580ca053403881250412285461980f4819b120457c407b92e20b6c524406d829e019603881250412061c1258c33017a019418d815901e901960c38049041208c403d85630a9601b4032812a80f701b403880cd0412061c024824b0462030c61981250432017403d412b89d216a410c823704c61492081c355037d01ee34981f501ea0c3c64285e10cde09cc0838165020501b603d8209030e0b4c02482310a1e30cc03883df00da151c7648473038604ac76041c3915604b40e18db082570e5c34e8415147a36f2036c07b019a08240c382d30092092c118850f01a2030c61981a300e204941ef804700ba07d407a8153190a) (ReplayFast.packedGroup 6 0x130c4f445ad94aa2d2221ec43d0b591b16379896e88cb11fc4374455896e131443943a387463c1c5fc440f95f2271c57844098dfa2d4a1f3c409081e1b142328454801f003c1f387011d7d003e768800f1d791c061f08ec68dfb163c55f46f98bda2d7a37ac41307f91bce2c88b528ddb224c38f8b230f311bae45b86688d6b1ad472c43f39d2a353c1f78e8887db1bb437583f307da356a376c6eb1d7e0fbc6b146eb9d7a35841f88ed08db714143548637059d1aee26487388d7334dc1f08d348d6b34e41f78e508d5f00740d9411382261d8c69482531c69044e72381131c490f9669d8e5307ca395a356c2930df10b7e1d18f070e5503a616f878f17ee29d203ac07501d1187e23d83ef07d2187c12c8e3c8d4b3a843eb8d548c27165430946018c0223f2042c085084d077e0ef8c168833078c20c4471952a12ec427404d936a078c2678595188e10bc0268015129e027c05f83d71e4109be13784711099195e280859d08de14c22a9c657098e154a351c6a3098e12e440a46a3902212ec4a0469d8d3a131c25c88308d3b277425d882c8adf17f45c284bb0972213a21bc437104612dc40f4437898a12ec4c843b7900e12dc40143998cca15bc1cc8437076d062e61f818b1f2116c62d88c6881bf14943a18fe10e4a037a34cc08300fe1b6a349c73d05551a2624c82870bc209ca064c3af01911a1e4da894f0b6308a400a453789fe16c4457426f8b1609ba037c40700f90146037805087532bac2408b14830718c41d4407d80fa14dc33282bb03051a0e244848714a11a06565848714ad19de2ca849f176a1e2477e843f0e0e0ffa33ac60b0ad519be2c587868c8319043a14657903a12e441146418bd620a44cf898e81fb04741aa8c4301fa095a319c1e3129e0e6a317c43f07fd0c0e31284ff177a0f6a07ec30304f23c3c0bf80fc8c5b16544538c928c330dec4b445d985b6254a090c56b1d5504660908119047d172645281bd043e24622e3c58d126916c610c8554879f0f3c428431d858a0c72127c5b5049d01de2b180768ae7141c5f6455b88961f02079c63b0c6e0aac07982a88ab317c4635451585621d5a06fc5ed0a2902e606f80b8849f18b438e403b849e00ea2abc6290e5d155609285730c31154e25d89888aa3069c212453d87ae109229ac843098e286a290c86109762b0a27cc62513ea120458e43e387c6221425c885887c712ec2638aa4864b2e8c1f184c7155d02263148625064a2eec41a808913c113b6133834e83bf12dc0ef44e7893e1a0a272c66103ee1e421d4c5ab125a0ea2238c4bb15090f3e25a8852810311c404083ce897f12fc43584c310b112fe26284c715190ea631785ab07522172223c623088d12b6263889689572b9c2408b10892f26dc245899689132a742c58b1a854f0a9c2458b7288072a8454484b915a10f2620183c888eb2a1c51c44198bc2106411f43c98792219a238c08110d111b6400858b10190f661ec89930986262a231c46310e2130c42f4463898a131c549443b907613142618838887312fc47084c11001100e26284c310a90f8e5d1888e86d3118c26283688143028415143d58c1612221cac3951272162c49e43958b1a164c52741c18382216c25c88868383131c25d8aa680eb01d40e08d5c86cb16fc22e43258c52189449442e18bfa17ec4d1424b8d7a092a16ec7a5061908562d5821484c71ed44e1404f809a013c0d841eb83d606c20c6cb590b162ada0a5c4cd0cc23c92058c2fd05e901c62cb873880bf0d942a589d50162017c21d81ad09261c5415a86750bca100c0038137029a0ca202fc3650162275424a85050992009c2a580710c7e06345e18715023e17940c3805f029613da0c6c5970a0a13242a58bab072a247c13a40718992009c2a58723189e098c0c68071030e0b720efc4c3154d02c6058855303be2d742a98b1709ba2cba0efc365087216542c380b113aa156c170849f0a96077c1b242e194ae298406482eb14a102c623882e1087627542a5849f08ea0c942ea846d0806001c1ea80b0864b0d941f185870b2a0c921f1c3e306c911d61b2854b1926243c63a832588da0c92238c2e1087627541b2854b0bc60bfc1448c85093e100a170c36505c227542a5849f03bf077c20142e186ca0b8421c446d91de120447b446391b6131c401436989862002192c46311790b862ca858717ce118c1b4848d11dd017e304824700be0b8416a832488c7239448b88ef0986118a224c64b17850ad614482bf0bc20ad21eac35f122e0f5429044478c4a244a125c24b058a0a8a21dc43b11b2154c53c443b8ab61544485439f91e60e7a0efc54b0a0a0a24304802700de001c3a5854307a60f443bc81df016103d607a8288831b14143048bb91e1609240c640718a0a1824038805f08861d2a21cc3650a0a0f8e2a582ce85bb095c16e426380320f8c2a58c4f0bea009c16785e10bb6175413144198232302220ac5090496153a099c32f06de04cc19142a795c6121456740a181420a9a1f1c54b057d0f3e2618856879b043c33b43c9898e2a22180c62906010eee1ad8b788757297c53743a98972218a1d3c2fd06da285c34a81010e0903d607a8400816302c4192439f91ce1214475437186e20dcc069439b899e09c4267844b04ae09d21cac6091772112c345439385462024153436991aa))) (q (ReplayFast.packedGroup 6 0x3fc08342138426165c3058a528427017c34081e884230d5c38881b102fa025c11f41e98cd606365d381df0f7904d64f184b913f104ce311862514f9048e313862516862eb2065c5eb1fc21d740b087628103020402f85eb019604d42d485250e8604cc335872d0f56048a099c0450b0e2e9c0c68132826b032c040805f0b5204d4335816383821cb209ac58702662c0438a41338d06162c244848714f5032e040805f0a461d0c065813302c604d40228587174e063614380b70bc2142428381e082c7032c02f85a902c606343128382831b0c943358b8a82c7162c3c0848909b62d1209ac8b70b45032e02f808102661c542f085a90cd61a7c5d380ca826704cc560813503821eea09ac133031a2ae4280859d09121e4c528413380be148c3a185eb02662d8c4cf88a2826716a4305805f0a461d2423381330f76131c44e82b310f623f444c41338b0e294a095ca630755048e3ab83ce8233188c3128b1c819b17ac06687430c1a16d457040cd8e1e0d92052c6290c4a279a040c05f0bd616a429287430e92119c05280cd0f72046406484bf0102195c23140cd814a16a402f85250e86120407d80c90986131442740a580be0334052411990c22a0c4cf8ac882030cb414086c10545033631881e8819317ac206869b09f102d62f5852504de1cb2052c215014902ae3de85b50155029638580a4815718343a186690b4603244fa40a58cd20b2c312876713ea1ba444f40a1874a1cac69340898bc2046460440458112011418289d4811301140fc8045016a02841b6808900be0cbc05285970155029624c8f3b0bea1a24143811f022e178c2ea8509014a0e8c09b83fe816b02842d4808910ca0db402f80cd10ca0afa052c5e10bb6084a050c045014202d423d80a4815704043a18b82814b0ad40fc832f0156029431f864b178609c4350864d026902960528286820327ec2f58217104a2acc39784390f0e1a8a05ac045014207e4044805f065e126415a80ab015a02d445b8288816b165c052869e815702d437b8b0104e102860448edb008a07e4050808910ca0cbc02f80ab02020a2417384150d3d040619780ad8d2a285c35e810081570cbc05586f70282312c14340a181122194022805f0142157c3df8cfb0b0e1ef2050c08910ca017c2f580a1015a27ec2d4860d0e8607a420640ad865e0d4c20586950d7a04cc2a7832302621a7c161836704f60f2c056801b0246058a050c089065e219402f85eb01561bdc0f9812b13f616a43068743042e0d6405082110efd085e5d3840c82570cbc055808910ca017c34a86bd0b520c8c09e8113088e04ac33440898852022402f8215019b03ec34d80cc81f71ee42408488811310a407d8597008a1efc02f808906da27ec16885fb031a085a168c215057f27ec33481e98f72098c15f819d821e243207dc04500be02241b689fb174e085416586690b7217ec0fc8aef13820f3444d408981120114330832f03ee0e3432687bf01f50226022849f0cc2017c044859706b207a415182ab042213640ce81130eee12cc4fd821702571ee4131846d021e0afa044c05f174e1e3c1b689fb042d01163058797011211ec09582d1008a0f52095c60b0f2e0224095835100be0e541c7412b85a61984044847b02550b4e3408088808b0cbc08e81ed05a601140b143958f1a1a6a1c7ca650f1629d21a8c943091e0e520f4c6610b2e0d64155836d071607a41c742d389a20eea15fc7b908be098a044c9d50da60224282869f01120e9c5d3805f13f60e0c2148089074e27ec5d3805f042d022630587970111032e0e086688113032c044842900be2e9c45b87990d2a285c13d8351005a04cc0c0410182020c8a044c60b0f2e0222144c9fb174e19d207dc38d0c9a0a1c15f80a583ba153a044cba7019603ec052805f0c1615ac0448217842a1ef207dc0cb0c161a5413d85090511032e065835b0c160cbc529863f01f5032e06585050d3e032c02f83a713f6085c5d38382842f182c1698a5282430bfc10b40cb8c16032c31f8a528197032c1ad832f01f5032e3058797024210a42d4860b174e0cbc02f80cb13f61baa3ccc9fb0ceb16a43344121865e182c33a84a500be0482065c35306da2e3437b85d501951e5e2cb8a528ceb0b4c33a82be85a7193419782d28f1f07dc19780aa8f1b1eac3be478b890e2c323c3c21d184d1e16268869f023231a2063cb39018e2be23c0c58b16c51ba6087845f8dd2117c306461d8b7e1ef21c1c8b70f7907e62af8a9e83c312640f0416b933a05ac41041e98b2e17d4248835903d207e41c1869f0c3a178c172477d88e2121c15947639092121c439475d9fc21d0c2f58161133e29a42438afc8eaf0d2c456840c8b4717ac20682cb0c4a2af2047c08f0b45117622e893f05962be21b2c3650819091635e824502d11d3e32881b103de198a144c56b05111ce624680c68e5f20cc3d8471f8e3e24aa150c2a11229030e2528316816f020c03f80b7018627b2395c3a51a6e09346a642a18542291a393c17f03011c7e2c989e28e0b1c14483471d944e2ba2382c58f11c910fe21f83fc876f0edc25d84c511d11c0e5b0858916a50bc61788b568b572cfc2c78ab084df12fc2d587431fc209ba340c9ff0d0103360668b208e032b4c25b84c315451be62db86f88c5f18bc21246fd943e120451446f393c6) (q (ReplayFast.packedGroup 6 0x18e427b41cb839a072c0f385d3000a0e842ef832702ae054c18b83ff01d1037606e859e87b317d414386370bcd09be137892287ab08b463283cf879e322a027c04f04550f3e1e78c89171e248a1e7c909191225921e6c65d0e510f2e3028bcc8793099c2ba43bb975201121d9c41116ea1cb21d8c47b191d0eae10c862c86632a046098a6a8437181c32f833104363cba134c60504d101f6262807c863f0c7c51d423b8452089c01941ff83fe093428a82b1047507ae31f8718837b07ac0de8979043a24c21d3c2a905560b0c2bd43a5854a1ef2120cbfd04810e8e02f80c8872b017c2fc872c871f17b42c987250a3e103428d842305210d2e33085f506950e0e2498c8e86d30a4c116436592960b6c50f429f853e0bb21a9c8f70bb228a21a1c61f06860f846a542e381a20b8a1a8c18704e50d2e2ca8ee886871cac718401f9926007a19ec6c306190cb61fd8270864b017c2c143238f86162c3f842698aba09a218fc90705b6258a182c2c1057e1c52169c27901fd0b4616084d1023a16c2165c6bd186606fa066c4d701990b062cb8509044e0a1a15fc5e1104e061a15dc4c9092a061c13842b58e2a15aa070c0e10a122fb2070c57304ae0382159c5fd13410a6e2b181f48513171c52042818bde17c44cb427b8a9a159c71b427585da002c2b68e36839f1c1c31740ad86da02b430481ce84df2534087881a842f17b410b426d85b62482111c2231f1a22c2111c21f044622f2122c8a109762cda10dc2fd06da23d419e421787ce16f42df846b0a31084e4dc876913310846267842483d7143c2e441e992ea270a0d6c43f025d0616356879c82f32d944e1416b899a3032099c54907ea150a018c031125d04c67c8877b0685042e4c683b68203040425a84bb1121040659384c1110d033626d887281570ecc39c4053808a014c55a804500a60334080888d00be04c405540cd808a014c256804500a6017c08080cd021604c62fe8b2b0e59042e02f89a1020e04240878795158d033602f88770bfa1cb431388828157014c0228b1080a7014c05580cd026225fc21c897f0696042a098c053131d042e02f872d0bfa2372066c0ab00a601142d589490dc102ae0558053008a033430d810b00be132442f8abd0c4a04c4099410b80be270c312810a82671ef41608106826312ec555410b930e154c0e340cd80a6017c022861b0d36216c25d8553131a237a055c60b0306014c02f860b0156033442c86250b122172066c0cd12fe041c08788da819b1624546831f153502ae4c289c30c4a1624336898680fb043c186851308c101be2fe89a680a7014c25c84c7110d019e17d807c80a7014c02f806700be163c34d83370bd630f4257810701be08941d6866b0e5a1d4c2fe841b10fe1f3c58e8b03021601ba033c58f0d361d94066405380ce163c02f8021026204cc0558c3d095e131c10d869d00a605ac51686aa82d7017c44f87710bf216841b0837d10f2160c33c81bb09c60aec39d41338042019c098805f0266131c29a883f105617e402986aa826727ec2c7805f0d361f8439641318b1e017c098897f015630f426384c3097e118c417876d0ede17e42d0836106fa09b42c18679037610f2098c58f08761a6c4ec88431446291436e86df18a9019e4e187830aa6163c02f85eb0e5a16e42fe8973133a05ac033405387621eac17c82b30ade014c0d640ab8b1e25fc02f869b13f602aa06fc5eb01be16dc2da86e28243043c083c7c50b6a170449340ff8a1a0482059c44b1e5901de03b80b280230614008406397ca07aa025c04b00c5032e24686e8816f30f4458402180be0082055cc250e5900860558021019602dc4bf8916816f163c56040ab804201145aa402193aa008414b80b702ba1d0c39280cb0156239411088af157102ae05b80450c3605747f087430c46032c05585eb12fe058447440b7808a186c05b40ab898603fa010c021008a041c30d869b015610e2083c5f90c460114446872d0203011430d40ff8b1e2dea010c0cb008a03fc2148021020e040421989e2804305743a18f3107921a6c01088c9112d0406382810081ff19840fb80fe820f163c080c97f06d21a6a065c0cb139503fe197833c819b22d439640cb808a182c34780cb008a03fc06689c30eb604044c7815d0e861c943998bcb130504061ec869a819b032c07f815d0e861c9433081f1099a263c06689c30e66316c4c140cd82ba1d0c39280cd138503fe4e1864102b9033636e8996819701144dd40c9849e1be439640b788061a6a055c69b12fe209203ac07502b23a9a022c01f0f6e007c0fc804500be2e9c0558133016e11ec5ca877d0ade032c29240b78bd60f74396869b1e4e16ec2fe88f912ae2efc4d540ab80be01145d3866b0f7a2754259849504ea04740e04081898612341d780cc808b007c0fc8681003e07e402f81df0089014605f86a7053501165d380ab0a461d0c387861d08b9007e4ea8081052e020400f835d0b2e084c26680450da203fc028401f803e017c2d485250e862e9c0ef80c8803f084c04084cd008a007c083859706ba02dc028c18d0d3e14242ea85e30bc20d742cb8051047e045409881790201014604b811b00a10636122824a820f017c00f89fb0319007e040804500be007c0f480ff899a07bc07f869f047e046c10840ff86ae0bf40be81150262) (ReplayFast.packedGroup 6 0x14c40cd8461056e0764094407580be120457c8af100ea2bb207dc66b023a010c02f805301f60864080411d8d02308c03c410184c2307203cc0791db5027e26780b3009a165408f809e80f3010c23d805f00f2042408e81011386041c58d84850bfa048c493821905ee0be40e4805313fa2cf405980fd0b22257a080c0790212010c02f86250202162434d872d020e22d2080c1010c4a01e4084804300be0a9458884850ff50a9639681070565040631280790212010c23d805f03920864091810102571a6c13089aa820316340804123890a17f419e89b682031224319895280f311ec091804300be0b841528303043201e4095831f0b120e940804303854a0b844db847b0246010c02f8261191e16aa152c2e1136e11ec15281230086017c0e48219076209844a1822f0452089c1a842e188f6048c247848514c20c0c0e4821905c10c0e242848f14c21f8c091804300be01e410c830280f31f8c23d807900a50a96091804300be0a9418d848f090a29843f1805304320b84181c32504c20c0c5b28a98864b270c5b289a085c31f8c021805f17861224325872d04c21c8c170431b854a048c021805f136e27f41d88053043209841c084a70e9a14942fe8488863308744a84303961e163c54d4197861a30720b9c1fb0212041c4d54101991e014a021c1010632010a080c6810202308c021410b987a3072021c31b0086042c21b412f95aa12ec43540438636143c08084b308f6017c30585eb064a17f424385250e861d04392804302e60c0c45782f70432014c19880e58d1611342ee85d703f617dc072812f13be3c545fe804b07fa14ac2b3417380be0f8c3b9884b01660e6c1c180e505fe042444f80fd1386283441a4043890e11ec02f84bb00860f8c53480b307063cb40728109166a179407e89c3141a27da021c4bb098e017c2fe85250e861cc4392848708a2065c45780430732099c02f85fd0a4a1d0c39288af0432014c23d81fb090e0c9c072817313010c9e23d85fd03f6017c29287430e4a22bc10c868b089617ac259874106060bdc27f874908ce166407e8937073603fc19389ad00ea26ca193c631131a15644604325864a12ec57f4325863620844c688048637040418d8325064e21cc43b84b9032a11c2193c325098e12ec54a819515f50c9622a852086370404240831b09762b5c25d81c1032a2cb218dc86d0382065444b41018636040218fcb8106610c6e2d6831989662e7a17dc4d511150a6647d8d54851f0934692427b8b16189425c84070b0233a423440db8cb6036c6834273836a09ca13ac10910260916110834883eb16241ca41c98fca01120c7c4a31e5d059e2a581f48273180c09c40e18bee1aea017c1e3048900160f180e0800325647cc862b1632177c45485d3064e054c0c7802f186e034405f81c9000a059c32c800080eb17fc32b400f80ea003a136c32f1d5509862f583b2849f162429b40038c6a000a065c5ad01962b7a0f5c58b0de104b6444879f1666291c1bf89c881cb124c09681eb01ca13ca03dc07b122d0916267868682bf12540af42378d4a0cc2058c3550161076e263859307b906f61c8806503b606f210fc3cf1c75084632885d1037d071e26286e881132fb40f180888373017c29240718bea01c20cbc05f0d5506560268595099e125408f80b30c66027e217809f16a20842092c94f057e1254796408b89a60d7404e808b024904e61e385030a61035e2b880c986c20c9205bc05f038d01be45c821f123500e609c8039045a0bb4037831f12c628ec48389bb043a31344b18ba116222cb42fe85250e5a12e4011406f827200e4111806f12422e84257406f807204e405b8223049e08b42c8819512fa09b4064827507be035c037852481af16443a187490e9a1c9428f838f200612a428d829104ca25ac01e819701ad065601c8139187902de05b88bc8273017c01cc96f05da0a8411683cf04ea00e43478c4d0d8a29c44718139048a2f2c6074139922a10443668b7d0aae12a423c84a704ce0d7c508896b05220c3417e8193037e0d5c450403985da08b415083cf189a09d413d86c505322d4c147896f05420bb471684eb07be272452389150b8a2d9c35f86ef06320994130896b06f6284411b835f03720bf465281391b42065401c4299845a0a841e7827505f60a645a942fb8b5a2f2c444429985da08b415083cf189a1b14147c517139105e628b8178847725845a242139cb63b542978ec683cf39742968ec880d702f416488ba807300e40358ff50ca50236210808c839b0fbc19840d7806e035c30b41cb892e084a0bacbe317c21942053cf410b4a113a011c2db043a18c43a1874d0a3e3cc40118290812b0a3c38986ca811706bc133834480472efc18682fb09520dec4b581b9011a12f4045401182ea1d7c0624009902e2722001c5db0b2e0b3c31c85970006002414c842e8013177c2ed85d30bba0f62001c5db0e6e18ec3aa85970006029c15440038c72165c217800903ce177c2e9800302a61fd2004c7550b2e072c04a81cd0c72109400880230012001c00040118022079e0038002839b18e421281cd1f2a004467b41cd85aa059a008c639084a3c542ed85d30bba166c2a4801100061cf418d832d0ac61e4420784e913a6122c67741cb8b2e18e406781cb005e14f20e5c5970c7224dc11d81cb13aa)))) (q (q (ReplayFast.packedGroup 6 0x179c0138c1d00a21d5402d84cb0d3e02b41b981b51e1e271477e40ad86aa0bf408f81f90205028e11382d280b71d5402f80e900b6028c05680cd038e2b2a056c0cb10e9028e43f8c7d159d016e3aa805f01462ce426a805a81471d5402f84db00b7032c02d4051804e031c1988071008a02b460e8045138a182428280710bea0bf410c862b004e165c2f3867f012a04ac3a18f3100be182c028853b000e030c3528313030618ac1aa860b0e8e04140bd80a30e6a1d3a028cc1d008a271414986090a0a07cc038822f0bea0bf4113862b004e0d5404a85e700be182c02880f70306036c3598c35194a074c188831681b7182417e862b068e0dc421886cf094a3a9435a83f3062e0c5415880db05be37cc07781c502b5060e305866b03061ef43dc81c71219031e304850500e20bf42fa862b03e6011411380270bce025409587430e1e0d3c081810506be0b7c0dc80bf01ee0cc435283131dca2b0406383af15f106e61aa8aad05fa040c30485af0a92001c189823681333d5c121409588f614140138c1d02561d0c79880950776086418683310212121c24781fb16110256013868080e302642ca8505183a04ac3a18f3100e227cc1c04071813201c43aa892b012a04a460e4095983a01c404c8095045627a409587431e620c3408485ad09a61d542ca85f503720d6c0f8834b065e314a115cc1d00e202643aa805f02460806495858d1415026660e812b0e863cc404c804504320e044f14099983a04ac3a18f31008a08641c08095004e1c3c4f489f104020cc2038c095183a04ac3a18f310456011410c80988007132c00180708457165428289f3012a307409587431e6202661c082dc812b3074282812b0e863cc41dd8219013202541868109009a04ac3a18f3104320e0402f871f0455025660e812b0e863cc428283bb04320e0404c829f0bea182411382bf012a18e45e085e6853f017c0f182b90f5a1e9c3b580430cdd025628283bb044e026410c8c1d02561d0c79882bf012a1884001812b0e863cc41c0869d082e09fe02f82608133026428283bb183a04ac3a18f3104320e043d782d0812b14142fa8609012a179a04cc27f03c63074268812b0e863cc428283bb043209fc7a085a5012a02640198735048e182428285f50f8217741208f2084ff010c60e812b0e863cc428283bb04320e0438f81350ccd02562f282f70615009e60e850502561d0c798805f176a02543918587004e2f2c1dd8219070208ae34e8122804f0254391864d0a0a1a5c1dd80270abe182417e8bef0db615f42a18bcb05b206d204ac697012a14141dd8027176a307411582498c560bf405386a8845704ac3a18f3104320cbc1c08925139e27344e883070b26170417540958abe1414641822b183a010c1bb85050776157c5da809502561d0c7988219061a017c5d382ed024616b424f8ecf1d2e3b0c22d841f06ca236a115c12b0e863cc428283bb04323074186810908921c8a107c12b0e86017c2f5840d0d36189c59c41f9938a10b20f9c2290e6e01120dcc5ad07020c3408484c303de06e434886f283730e0446283070b7606e41c089d70702008c49541f183e20d6c0a581ab1872013a091c2610b6a17047f140138246004a0cdc1230771037609180dc8173048c05c417782462f1a034c12300d1056e091868c81eb048c1c440ed833632e204ac4130b4e11047a0833a804f07e4282855f190608ac13f82cf0c7e09a4159805f004e2ed404a82470492001c07a83d3082614fc7cb817701da0c841b780d3123e07cc0ad40ed8c9a18fc37b838d0b6603b41ce40f58abe141407a417785420a7c7398e611cee39fc6bd84210af22aea04ac55f0a0a0acc11582cf0c7e09a431b8c8303f2086402f85f50c121d2c2a183d30ef216bc616831d041e1bdc0bb82a1122222fc4598095118d08ae282855f059e19346418609171a08ac190874b0a860f4c3bc422b8a0a157c0fc860919060bf4194824704561c3424f89d48567157c753418f8ace063c2b442a584d218fc640420d80461cb20ecc05f034726c44ad8c3d1659061602187bc815b0cbc34a836d030a02b20d0c045013210641dd419b88ae2f4a0ccc3e10661065608c88ca82e70ffc2b541718c0e2f42045c1090115048e3fc81230fa504ae02f80430a4504a610e8348824713743e5411f8c56179c172873f020a113a08ec4a11e5d042e02f810a82331c2415541078066068c64d40e581ca00ca080c171181503ee5e98bd50ca10396106820b0e4e3c6202dc05b09b60bea05bc221043a2512037c0b700de268205bc221063101e61ac838b0526202a03ac3e50d720fbc1f48e4e808701d403c804308f6017c05b811901ca072410c80fb091204aa07dc633052e027a072c0e51636162458840e580ea01e4021847b00be1a6c0b940b78086039433580b681cb121c03c807508f6182c19880e50c360c8c1828ba681cb13240d08f2d0bca0654072407581f61204578807501f612044fa80430b1202da03ac0fb090227d403a804315ca040405b40fb80ea010c02f8b1b01f6040434d40fb81f61fb2080c589095503ee1d48acf0b121f7422c810680eb047403c804300be1a0461080fb09ca1e242ca8bb51dfa1bf420280870a4a30743a187490a3a3cc4387873108ce01d4565887b16362c8458b810f033214042ce88d10a66) (q (ReplayFast.packedGroup 6 0x5a035c0170e7a005c65a814d02b201ac19880350c8e19242f985f7036201e403f808318562e94631819308ca115a041c0350bea17cc1e7407f80162f145e7828d1ad901e619885f30bee25341378bdf08fe2552035ccb502a6005a01accb5002e054c01a40638016331c65183791881011e0a68bde806b32d400b8159196a011c031803519da17dc22c8acd15bd00d603585f70bea17cc5ef8acd136e0e7c01a89e5054d018e6698acd00c501ae0a6801680c717dc76e4047996a005c323863d02b213d200bc00b193e0d2400b8b9304a631da00bc00b0bea19242f98645008e159c2a686bd1736329c031801718ca0a8c12c88b0802f002c2fa86490c8a082400b40638bea0a0c116800b194e31941428c90808f018c023853b19e1018e5c98cdb008e018c29c8cf080c7149c00588f119ea024466740478016327c5c9825f069100ee12c8348805714b45ad4017872608b2005c02b002e17d42f9800b19e100ae64e80178056005c041802900fe1b9c364402b996a0cbc01540378be617dc23e403588ea1c72019c6470c7a00d2015c0790c8e18f401a806b00560b142a586470bea19242e6863d0bee19142d682f30066317c06680470126186c65a83130422029401b40338be617d401c82c501f20b8c03182190be60b5c2fa80330076102409640638c8e1914217403b8c8e1914217805280670b1432386490066018a01bc5f50be617a437d841102f2129c4de8381140900ae03580cb07be17d42f9857b0ace03e4293802b019a2e4c63b8c8d176e080c15b8099006d00ae62f80cb05e600ac06a85f300d617d42b3852705c615ec1ef85cf0b9602ec01d85af026500ee5cb803b18f5032e32485d1058e0b0c0df82c90b9618f42e7864501a201e4035854b0c8e17d42f985f70ace152409984fb07a216b4065853d0149032e16385f30c92174416181bf13f60b5c2fa85e90e06291c77982f1019605e203cc079202e0b1c16285cb0ba204fa03cc38700d6036c03c8b8881b704f41fc83fb02922fd46578cb908e603b203cc1ed070a0e1c1ef86470bea1744324863d0bee191406d8c51053a08b435880790cfa2ebc14181a501f616140c88c1a81b707dc1c283870b96174405d88f5197102ee2fa85f30bee072c19a8205044211d4589406b80d6036c07480bb0c8e17cc27386ec81d3041405dc3df0c8e192431e864500be32ec077815902ae02ea06dc0eb080101ae1ef86470c9218f4322806b0086017c65d8cf902ae0fdc05dc151028e31145cd810102e901ae03585f50be60f4c06d406b822a02ec03540df8be62282035c06b05ce034c1b781e50c9218f409d406b8bea173c2e585f30b660d9c17780df00d6153205dc5f50be602ec05f82e901d20f3c62f411585c60414073802b022a104c1d086fe822b191c2fa85f30c8a10ac20486470c8a10ac2fb85f30bea33c43478af7022a17cc2fa85f70b5a0d245a9847d04420ed410b41158be62afa082c2e30c2217d42e785cb0be6034c03580db8a9a036a077c04300be33e2074c5f50db2081c11640df8bea17cc1ea40db8be60af42748cfe819b17d41b440cb848a3072063cb4f0b3a2d52019c11b022a0b1463f86490c8a1a6407c81d5048e00cc65a8151018e0cc41e883fe818f0f7c64e83ec81870df40eb8361026102262b58088814b04ac3a1805f0b5a17ac30d80c3081a037c3148625014a0ed44f040c386021032056c9fb14e5029e02f8043038d025e1318381082d01c6116821e809f2d6c2b5804f0425017624681c680b7009c2b5404f8516079a026c2550669007602f818480330d5417e8597009a0064114801d02fe0d3c154809703010076133804d0452011400e833900b618ac05382bd081e013c02e8a9115e609ec56c404f8f7227d4056404d80e208bc027823f09fa0bf44fa87310c56029c0be834f04ce013402e85ad018617c43dc840c818726144e181eb1321029e4fa83550c56165c06187b9015a290c25980a681872a44579880f133e21ba056c5ad014f0a04206407180b60bf41aa8070809f016c17e8355009e01c609587410ec217ac4fa80710f721cc4206870105ea2b6a038caf51592137456a404f80e2181c5488af3101e27d42c5804e80e3016c398871b05fa01c42f880ad15222bcc31280a715b102b61aa862b0b2e27d43dc840d0966290c2d640a78b160caa038c5f50c56179c2228985132a270c2808991096207ac0b284ec80b70bf431585970d52014402d89990aba19fa02dc0510b2e27d42f8896d0f72013e554840c809b2a4457981eb15b1009e30485f50a0a01c431582fd0bce009c141804d014e1654282828700e2009c1418249009b182403880270506016c2fa860b015a1654027812b0e863cc460e8505077608641868109009a02b628283bb0432009c60e805f055a02b40e08122815b0a0c5d340a381460afa013c505004e0eec10c8c1d02561d0c79889d5061a02560848794809f1d1414b8662804f009c05684cb00a2182403885050d8e02541ab81ef009e2ea204acc1d00a2025402f80c300a2252a061c1c7103102b6028860900e218ac2fa850505fa179c053c0a70089009e0288c1d00be16b4013804504322e9c091402780a2009c60e805f0b5a182c316821902462ec45d9823a80b70cbc5b640518c12141403885f505fa0d542cb80950c56) (ReplayFast.packedGroup 6 0x1d243a08af9081e1cc423387610b06136c17a853109ae0d7c2c5823d0792040a019c00b00662bdc028800b15da0d5417e8af700be04ac3a1874115f2103c39887610b060bd41af87b902061e24133840511a1007e017800b066200dc0258aed0a02319c57b840f003d012e028804b15ed00de00589a515bd007e3c98aca8017002c008c22900b6018c11782bb13a9002e117805b00c60afc2cb82cd0016078402d86950d7a165c10d82cd036615ac00f82bd009d002e2cb82cd045e016c03182bf06aa0bf41a482cb00160aac008803703c21cf201bc0c503c215aa008c2fd0c56181c03b8331006e1cf43a880c50c2a0132005c00b015219744ea400b8b2e016c03382770af60b5c17e806306aa0b2c11782bf0c560044005861280230d24022860f00220c143c2812c802315ac274801080cf0d54556816880c7165c1aa82fd00c500be1aa82fd169e2bc42cb805b005e018e113827917ba1a540c6402f845e0afc035802f0042018c0848b61183a0eac033406b80b601ac03b8b5916360cc41e282fd0c56181c01b83331d4101ae58d822f16c2011411482bb168a135400b4067907a04aa031c49b1e59016e11782fd0c56028c354405389ba005a026c075022602841a1861f07c20a3a025c59712d9011e013808880730e047c8821901150026004874e806f0024390402d80121242014c0090a150086004849917960084014822d099e09c42f285e10bba175c3f1802d006e091c07f8241084e15fc5ce867306d602f40da8039142e09f201bc0b3022e095c0258084805b00a424c8bcb004200b431f80a9007215342b3832f00e2010c136402d89322f2c26781cf085d00a624c8bcb0042133c13880b30fc6166401484250c5e0f5c0a6813701a2033c35087e30932133c0d680b304e2179407e818f06e900a60048499099e166449b839b04e217942f085dd0bae091c1208424804318cc04f401b88ee3a8200bc9d518ce2cc459c8017166e006c0108755008a08641ae812b0e821d843a187311e6226c455383810b160c1c4fc82f705ea009c5974017983a006c010835d05062cdc00b812b0e861cc43728f310e4a1d0402f85eb167219ac2fc8a2f0fa22cc45968589095e13fc21a822503ea093c2598aa703be0c2406183ad083e019c1ed40219362256c0948b3716622f6c09587410ec21d0c3988f3100360c1c1c082f713f20d5c5f98b3700be009c0d14017966e005c09587430e4a017c0148021043222bc598402980522cdc00b812b0e861cc4392805f0036093c5984029966e005c28781d8802f2cb40148b37167217ac00d805f02ba1d0c798802d066e26c461382190042068400b85ad015900b600d8c1f13f100a6004859700362cdc3aa8045043226c459c805f184e27e4315814b17ad006e00d8b3718ce1b5a00dc88700362b5c05389b080371b5c016812b0e86006c02982190052154c4c4858f074500a604a881280371b5c00d84950faa0e6a00dc037005a0bfc014850f0dae125400d81d8806f27e4016812b0e8626c401acf31048a0e02016c9b1110e1b5c596802d006a078c0924035805a1b5c0298229044e1f5415d402d805a014c10c812b0e863f8479883070b8217ac4ad81db154d00b636b860b000a19dc02d401b873600b400d80b301fa09e4083817f04e500ce2b18607093900ae02f81c9160e26d200bc009099616544ad8349092230c44fc400b8f82253c005850704ad002e31582fd0d522fb415a86628013005c65a81530c8e002423d863d09f600dc004c5f50be600242b680090056005c1fd814319710026015800b006a328c67c8033005600d467c8009002e17d42e785cb0be6001c0604035828a005a019cc6304b60d22015c0170bea17cc0198047005600d400480170bea17cc1fb8ce10a821532023c63d0c8e13c44ea403380120ef40198541008e33f46038cf908ee14a458b4047802e056465a4035802e191c31e85f30bee12940aa84f68067005c2fa85f319da00ae1fd856c8013005c65a815919da32d400b8159029a050c035800907f209440a9863d0c8e13d401a85f3159a11bc58540098012005c65a86450c9205340ac81430c8e18f40ba8cf90466302a004c54b002e32d400485f5045a05340058153000e01ac01a85cf0b9617cc2fb80330a9a2bdc34785450886018c015869101be043c5e48047009a2f3a031c00b0c8a17d40048017045a1924024864f0232191c21284d90012005c0248cb50c9e082c32281530c9217d4116814d0c8e06ac005811901c61ac436c85d105b2034c16a81c2805732d400b806b02b21bd2004ccb5002e056403c806b006a005c2fa85f30bee0024676802b07f2319466a845910fa2662015c07919da115c0848cb5002e191c31e8153028609ac27d8204801300d465a8017001617cc2a5800900fe328c631802b04b60c4c0a9832f00c6233a03fc00900f200d465a80170286115c084826b010633342398bfa801301e401a807f012205b400440918be617dc22c8af68013002c31e806b006a17cc2fb8c711932095419a816b0011020e2fa85f30bee11642888ae880ff17d42f9807f18c501e665a8079008d01fe669851116a500ae63d8cf90b9e172c2f98cdf0a8a00aa023c01702b2011a03cc06b196a005c0a9814d006602ec5e2406b802e002c324864500f21a4c03540798e2e))) (q (ReplayFast.packedGroup 6 0x8da015c001000a126c013841d011d00a6002800f828a053c0aa8ddf1b5e195470640058002008c0158605079608d431f864300521cf400283a70002008c01583cb0052181411a863f0c86001471c83cd1d4a0bb4032800f1cf10016002822c805300a4752402b9d4a00ac014c0291aa900ae015802f1c9600cc0168e38806700ac0d480bf01ed00be000854702e100b639e8d87005a03ac0ff8e78805b00ac357807280573a8475281991d3d00a60e68e9e804f13bc74f4023800204744ea4017835208da00ac00118f209a2007c00f06a500460088ea08027004c1998ea680270ccc6aa833300263a7a005cea7002a3552000c01700161374000402181ea1a1200fc3c1066100761e1833080330efc198401587d60cc2009c3f1066100461e28330801f120c198400d80ae004a000c001163d002e0008b668013031c5a640058e7a067c0ca400392ce0b6c51f400193aa007400485951dfa021c001800500020d2409587430a3e307400586d300f5002e5d88971043a0a42001c0050012000c00e40058012000400e8755000a010c57c88a318fa3072004c01d008a08640008ac1183a005c3c0866b097209fa000c05f0c4617e4006800100122e9c0b140098002007400680038c1616542658003176a3bf478f87071e2a100424f81728007132c00e859500be182c19880270aa215ac0074001801a017c0ae87431e6200742cb80010006011410c80090c5600b407084b30016007c34d400b80be1ee434d4009803a000400180450432003402f815d0e863cc43118097008a086460e81c104c100060068001183a002c318800900221e8c33d89f08023017c0ae87430dca3cc462a82f9113a00544204009803a3074006805f02ba1d3425487430dca3cc40088009003a006420b400b803a3074006800100be05743a684a90e861b9479885f90c461cb40058011098e00244f18019800a27a2004c0090316287a008c837001221b2005c5f90c46017c396815d0e861b942f586d5113a210441b8a0d187e03242d084530aee0cfa000c01d001a017c0ae87410ec21d0c39886230002008c00580110daa2274058889880230074000800b183a0d24006805f02ba008c008841d0e92119c31880a7113a1dd444c859d0a6608e4021887b13b618043388139021a04440cd4011845e017c0ae87431e6217e43118045043200441988305003202d400fc197033a3072008c04500be000460e80110016085402e890d0d35003600e8001001a007c61183310052002c011802100be05743a087610e861cc40408ab901622ada014c01d008a086402f8c1d184e05743a18f310bf2188c04b81350e59008e02d80508043014c244401f80460036611801d03121d5460e8017001a165420e84cd00be05742fc862309d60d240158029005a00bc019801f14b2083450f401f80be05743a684a90e92400c00f82890b1a138426f861905b625ac1b1802104c900ce00b875509ba254a017c60b075500ae02f801d0c160eac61340298402007c4f44023803a307402f815d1fc20d242f58045174e08646138017004605844a34023802e2e9c02f815d1fc217e431185eb0e5a05840118135183e2862010c05501b90076000830e802b035c1a0400987020864004400d8c16008402340058042182c013856b000900260158044800300042c78c1d12fe0d22000c001158217e4000850f0c362ae427f8c1d001a0d22000c015007200bc1988c1d02561d0c3878f3100be143c2f58001005200742c480090ff900a60958fe10bd612344fa83dd0b122bc200ec5c313ea103200ac4cf006600742cc8015085e027401a401580661d542678033003a0d541178c1d02561d0c2cc80150432204c084855b0f8210bc226809b01c900560198599003a18ac1aa82fd045e00bc02f850f0c160aac0b7809b04f2061c00a8f2d04ae00a40a8804a807300740198355045e307402f85990c6212bc10c8039009a013c03082ab02de026c13c8187002a3cb4031815f1239018e019859906aa0aac04d816f04f200541178256809f01342598033003a1d5401ac59905fa0d54217829500690136019801d0b5a00e460e805f0c6212bc10c802f066204ac3a1870f009a013c0308017015604ba027c0330b320a5477e404d8b3212cc2d6802d00cd00e660e805f0c6212bc10c898d006604ac3a18731007218c427f8555076d00e609587430e6218c427f8033183a017c25782190aaa007425982fd0071012e2b28ea6807300cc1aa8599084a10143328267006b2dac1a78b69036a1f0200ec01d183a04ac01a8742803b30740268221007200cc02589fb009e230c2c4801c809f005c25d87fe809b017c09587430e4a22bc505404b813a133c3f5403982561d0c387802f0662005c05589fb0e621c9402f803313ce27ac2c4824f12ba0e5200ac4cf126e005201bc24b1c9500be0008021183a04ac3a1870f1e621c9402f8349044222bc44e8009805e2bc2000cc1d02561d0c3728f310e4a017c01985990c16134c1ae809d007200dc34881af03da012c10c88af0012000477d404b8d2207b4269835d013a06bc2cc8009187203ca01bcc1d025609d43a14033821604ac3a1872500be088c4578968805f01f42628120803f12dc107400b805e0d5417e800b003e0f7c0198adf0d2e2bb4280829b15ee017c09585fb0e86) (q (ReplayFast.packedGroup 4 0x36bc6c380251c1a39e4078803f036e0ac4008800d0032007c0344011800a05146ef81551c1a053c6d7873d1b0e000c02481fd015d00360bb801d0019003e0038e4b00b2000c0028031045a3a7c78582831d4208dc1cb8145029e1cf40aa80491bbe36bc6c38e0d046203c402080d903fa0082005cddf02823832003c00300160004003802d0025002e00386b701a2005a001c0010046003c1528349000639e417181a91d42006c14c800b0022392a00dc02305da0a0c39e80291b0d00460008023001e0a940018e7905da165c0ee40038002008c00d8349001e0a9471c825b049a09640138ea71c96355400185470021006e1a48e39134e08744a9801b004f00041a4800f054a38e416b824d04b2392c6aa86bd18ad006e0118001001e001471c8349134e08744a9859709422c241528b17145211ec73c81d105c63bdc43d81a91d520d74750852f058200da007c349004638e4007801b1aaa09643ac401b8002008c00284a1093605140a7873d02aa377c6d78e0d01e206f4036802700de00ac0d3801a80573a7c6c38ea3055e023405b8902801f38e40028283005e39e40198d870056003c6aa402b84b200aa019c73d00763552017c023005e361c39e80e706920a648088e4a805f0a0c71c80291aaa00ac12e82991d4e392c2b4802d8a76) (ReplayFast.packedGroup 3 0x183330001000e0008003000a158c0038e3906920024005822116a9002e4e580098002000c002856100120af475440098002000c0028561000e38e41a48009044207a2004c001000600142b1856100160024754400b8002000c0028561057900160028ea6800f0004001834d0002008c00184a31d4a001475385630062001c2378ea107f2049c06882e30d6e39e45c38348800f00046338b2117d22c22002c00102ce000e01180071c96000c00680bf086203dc6aa8e9f007a001405c82e31cf1001600281c50376002a006c00f002a06a411b8005000e003c00a81a91d42392c02c8145029e1cf40aa801b1bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23837 : (runProg 6 (evenMask 217) (s23837,get4 s23837 0) p23837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h56 h64 h76 h84 h90 h91 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s23837 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4910 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5573 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6208,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u57 Z3030 57),(R (R Z7378 u40 40) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5029 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2245,Z6452,Z2245,Z2245⟩,⟨Z3355,Z7698,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5794 u107 107) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2518 57),Z6712,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R Z647 u109 109),(R (R Z5355 u90 90) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1637,Z5976,Z1637,Z1637⟩,⟨Z2743,Z6986,Z2743,Z2743⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4943 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,Z5615,Z879,Z879⟩,⟨Z1931,(R Z6264 u98 98),Z1931,Z1931⟩,⟨Z3124,(R Z7491 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z295,(R (R Z5054 u56 56) u120 120),Z295,Z295⟩,⟨Z1123,(R Z5726 u109 109),Z1123,Z1123⟩,⟨(R u76 Z2287 76),(R (R Z6516 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3427,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z484,(R (R (R Z5205 u56 56) u90 90) u120 120),Z484,Z484⟩,⟨(R u91 Z1384 91),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2610 u98 98),(R Z6796 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3762⟩,⟨⟨Z689,(R (R Z5384 u90 90) u107 107),Z689,Z689⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2839,Z7084,Z2839,Z2839⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4988 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2019 71),Z6334,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z7566,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5107 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2364 62),Z6576,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3512,(R (R (R Z7811 u40 40) u98 98) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z579 76),(R Z5260 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1469 u30 30),Z5841,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2660,Z6820,Z2660,Z2660⟩,Z3858⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5411 u90 90) u127 127),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1767,Z6108,Z1767,Z1767⟩,⟨(R u57 Z2944 57),(R Z7194 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5012 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2161,(R (R Z6384 u40 40) u104 104),Z2161,Z2161⟩,⟨(R u126 Z3306 126),(R Z7633 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5141 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),Z5772,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u47 Z2417 47),Z6646,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3570⟩,⟨⟨(R u76 Z597 76),(R (R Z5295 u56 56) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1557,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1557,Z1557⟩,⟨Z2700,(R (R Z6874 u40 40) u104 104),Z2700,Z2700⟩,Z3880⟩,⟨⟨(R Z783 u12 12),(R Z5538 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1820,Z6162,Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R Z7253 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4914 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5580 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6220,Z1888,Z1888⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7437,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z267,(R Z5034 u109 109),Z267,Z267⟩,⟨Z1080,Z5711,Z1080,Z1080⟩,⟨Z2253,Z6468,Z2253,Z2253⟩,⟨Z3375,(R (R (R Z7707 u40 40) u98 98) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z5181 u84 84),Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨Z652,(R (R Z5365 u90 90) u109 109),Z652,Z652⟩,⟨Z1653,(R Z5990 u28 28),Z1653,Z1653⟩,⟨(R u62 Z2777 62),(R (R Z7017 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R (R (R Z5622 u56 56) u107 107) u120 120),Z909,Z909⟩,⟨(R (R Z1973 u98 98) u104 104),Z6292,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7500,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5065 u84 84) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,(R Z5730 u109 109),Z1127,Z1127⟩,⟨Z2304,Z6528,Z2304,Z2304⟩,⟨Z3445,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z515 u12 12),(R Z5231 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1391 91),(R Z5821 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2619,Z6802,Z2619,Z2619⟩,Z3780⟩,⟨⟨Z700,(R (R Z5388 u90 90) u107 107),Z700,Z700⟩,⟨(R u65 Z1704 65),Z6052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7121,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4994 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z7586,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5114 u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2386 126),Z6588,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R (R Z7826 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z583 76),(R Z5273 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1495,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1495,Z1495⟩,⟨Z2665,(R Z6829 u28 28),Z2665,Z2665⟩,Z3862⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z6118,Z1787,Z1787⟩,⟨(R u57 Z2948 57),Z7204,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4610 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5016,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1027,(R (R Z5683 u109 109) u117 117),Z1027,Z1027⟩,⟨(R Z2186 u98 98),Z6404,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5149 u84 84) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,Z5777,Z1222,Z1222⟩,⟨(R u47 Z2427 47),Z6669,(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3611⟩,⟨⟨Z606,(R (R (R Z5307 u56 56) u117 117) u120 120),Z606,Z606⟩,⟨(R Z1578 u27 27),Z5874,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6889,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨Z794,(R (R Z5548 u56 56) u120 120),Z794,Z794⟩,⟨Z1827,Z6176,Z1827,Z1827⟩,⟨Z2965,Z7263,Z2965,Z2965⟩,(R (R Z4700 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4926,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5584 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6236,Z1897,Z1897⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7463 u40 40) u98 98) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z271,(R (R Z5039 u56 56) u120 120),Z271,Z271⟩,⟨(R Z1102 u30 30),Z5715,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2264 u12 12),Z6486,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨Z460,(R (R Z5188 u84 84) u117 117),Z460,Z460⟩,⟨(R u91 Z1370 91),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2576,(R (R Z6759 u40 40) u104 104),Z2576,Z2576⟩,Z3710⟩,⟨⟨Z657,(R (R Z5374 u90 90) u109 109),Z657,Z657⟩,⟨Z1657,Z6008,Z1657,Z1657⟩,⟨(R u62 Z2790 62),Z7038,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4971 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5630 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,Z6304,Z1977,Z1977⟩,⟨(R u62 Z3191 62),Z7515,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,(R Z6544 u28 28),Z2320,Z2320⟩,⟨Z3471,(R (R Z7777 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5241,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩,Z3803⟩,⟨⟨Z704,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z704,Z704⟩,⟨Z1724,(R Z6064 u28 28),Z1724,Z1724⟩,⟨(R (R Z2876 u120 120) u127 127),Z7144,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5004 u109 109),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z974,(R (R Z5660 u56 56) u120 120),Z974,Z974⟩,⟨Z2136,(R Z6362 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3210 126),(R (R (R Z7607 u40 40) u98 98) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5127 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5762 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2393 126),(R (R (R Z6612 u40 40) u98 98) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R (R Z7844 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z588 76),(R Z5279 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1499,(R (R Z5859 u117 117) u127 127),Z1499,Z1499⟩,⟨Z2674,Z6835,Z2674,Z2674⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R Z5512 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,Z6128,Z1794,Z1794⟩,⟨(R u121 Z2953 121),(R Z7238 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5020 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1046,(R (R Z5690 u56 56) u120 120),Z1046,Z1046⟩,⟨(R u47 Z2196 47),(R Z6418 u98 98),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3323,Z7684,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z5155 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z6682 u40 40) u104 104),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3616⟩,⟨⟨Z620,(R (R (R Z5311 u56 56) u120 120) u127 127),Z620,Z620⟩,⟨(R u91 Z1590 91),Z5910,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2723,Z6934,Z2723,Z2723⟩,(R Z4105 u117 117)⟩,⟨⟨Z800,(R (R (R Z5556 u56 56) u107 107) u120 120),Z800,Z800⟩,⟨Z1834,Z6188,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7277,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4934 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5605 u56 56) u120 120),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),Z6252,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3119,(R (R Z7479 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z291,(R (R Z5048 u56 56) u120 120),Z291,Z291⟩,⟨Z1108,(R Z5719 u107 107),Z1108,Z1108⟩,⟨(R u76 Z2283 76),(R Z6502 u98 98),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3415,Z7729,Z3415,Z3415⟩⟩,⟨⟨Z473,(R Z5195 u90 90),Z473,Z473⟩,⟨(R u91 Z1376 91),(R (R Z5810 u107 107) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2585,Z6789,Z2585,Z2585⟩,Z3733⟩,⟨⟨(R Z677 u30 30),(R Z5380 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2818 126),Z7051,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R Z5639 u117 117),Z921,Z921⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6324,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3198 126),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2356 62),(R Z6554 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R (R (R Z7798 u40 40) u98 98) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z575 76),Z5247,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1458,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1458,Z1458⟩,⟨Z2646,(R (R Z6813 u40 40) u104 104),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5401 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R Z6084 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u57 Z2940 57),Z7162,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z5670,Z982,Z982⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R u47 Z3231 47),(R (R Z7623 u40 40) u104 104),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R Z5766 u109 109),Z1187,Z1187⟩,⟨(R u47 Z2406 47),Z6632,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3563⟩,⟨⟨(R u76 Z592 76),(R (R Z5288 u109 109) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2682,(R (R Z6851 u40 40) u104 104),Z2682,Z2682⟩,Z3876⟩,⟨⟨Z772,(R Z5520 u127 127),Z772,Z772⟩,⟨(R Z1815 u107 107),Z6142,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z7244,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z5699 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u47 Z2208 47),(R (R Z6432 u40 40) u104 104),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3333,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2505 u104 104) u111 111),Z6694,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3632⟩,⟨⟨Z626,(R Z5346 u90 90),Z626,Z626⟩,⟨Z1614,Z5960,Z1614,Z1614⟩,⟨Z2735,Z6981,Z2735,Z2735⟩,(R Z4123 u84 84)⟩,⟨⟨Z804,(R (R (R Z5563 u56 56) u109 109) u120 120),Z804,Z804⟩,⟨Z1854,Z6200,Z1854,Z1854⟩,⟨(R u57 Z3019 57),Z7289,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4911 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5574 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6212,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u57 Z3032 57),Z7423,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5030 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5708 u107 107),Z1076,Z1076⟩,⟨Z2247,(R Z6456 u28 28),Z2247,Z2247⟩,⟨Z3357,(R (R Z7700 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z5172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2521 57),Z6714,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1638,Z5980,Z1638,Z1638⟩,⟨Z2744,(R (R Z6987 u40 40) u104 104),Z2744,Z2744⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4944 u90 90) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5616 u127 127),Z882,Z882⟩,⟨Z1942,Z6268,Z1942,Z1942⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7494,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z296,(R (R (R Z5055 u56 56) u120 120) u127 127),Z296,Z296⟩,⟨Z1124,(R Z5727 u109 109),Z1124,Z1124⟩,⟨(R u76 Z2288 76),Z6518,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3428,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z491 u90 90),(R Z5206 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1388 91),(R (R Z5816 u107 107) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2611 u98 98),Z6797,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3763⟩,⟨⟨Z692,(R (R Z5385 u90 90) u107 107),Z692,Z692⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2840,Z7107,Z2840,Z2840⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4990 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),(R Z5648 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2022 71),Z6336,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),(R Z7578 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5111 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5753 u107 107) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2365 62),Z6580,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3515,(R Z7813 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z580 76),Z5261,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1470 u30 30),(R (R Z5844 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2661,Z6822,Z2661,Z2661⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z6112,Z1770,Z1770⟩,⟨(R u57 Z2945 57),(R (R Z7197 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5013 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z994 u28 28),(R Z5678 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2162,Z6386,Z2162,Z2162⟩,⟨(R (R Z3315 u120 120) u127 127),Z7634,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5142 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z5773 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2418 47),Z6652,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3589⟩,⟨⟨(R u76 Z598 76),(R (R Z5300 u56 56) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1562,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1562,Z1562⟩,⟨Z2706,(R (R Z6876 u40 40) u104 104),Z2706,Z2706⟩,Z3881⟩,⟨⟨(R u76 Z785 76),(R (R Z5539 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨(R u121 Z2962 121),(R Z7257 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6226,Z1893,Z1893⟩,⟨Z3071,Z7443,Z3071,Z3071⟩⟩,⟨⟨Z268,(R (R Z5035 u109 109) u127 127),Z268,Z268⟩,⟨Z1082,Z5712,Z1082,Z1082⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3382,(R Z7708 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z446,(R (R (R Z5184 u56 56) u84 84) u120 120),Z446,Z446⟩,⟨(R Z1312 u28 28),(R Z5800 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨Z653,(R Z5366 u90 90),Z653,Z653⟩,⟨Z1654,(R Z5992 u28 28),Z1654,Z1654⟩,⟨(R u62 Z2780 62),Z7021,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5623 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),Z6294,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7501,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5066 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5731 u109 109) u127 127),Z1128,Z1128⟩,⟨(R u47 Z2306 47),Z6532,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3452,(R Z7764 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5232 u56 56) u120 120),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1392 91),(R (R Z5824 u109 109) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2620,Z6804,Z2620,Z2620⟩,Z3782⟩,⟨⟨Z701,(R (R (R Z5389 u90 90) u107 107) u127 127),Z701,Z701⟩,⟨(R Z1706 u98 98),Z6056,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7123 u40 40) u104 104),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4998 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5652 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),Z6356,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5121 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),Z6600,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3530,Z7829,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5274 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1496,(R Z5852 u127 127),Z1496,Z1496⟩,⟨Z2666,(R Z6831 u98 98),Z2666,Z2666⟩,Z3863⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,⟨(R u121 Z2949 121),Z7227,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5017 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1032,Z1032⟩,⟨(R Z2187 u98 98),Z6408,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3320,(R (R Z7668 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z5150 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5778 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,Z3613⟩,⟨⟨Z609,(R Z5308 u117 117),Z609,Z609⟩,⟨(R Z1579 u27 27),Z5886,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6895,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4068⟩,⟨⟨(R u76 Z795 76),(R Z5550 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1828,Z6178,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7267 u40 40) u98 98) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),Z6240,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7467 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z286,Z5040,Z286,Z286⟩,⟨Z1103,(R Z5716 u127 127),Z1103,Z1103⟩,⟨Z2279,Z6492,Z2279,Z2279⟩,⟨Z3388,Z7717,Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1372 91),(R Z5805 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2579,Z6765,Z2579,Z2579⟩,Z3713⟩,⟨⟨Z663,(R Z5375 u90 90),Z663,Z663⟩,⟨Z1658,(R (R Z6010 u40 40) u104 104),Z1658,Z1658⟩,⟨(R u62 Z2792 62),Z7042,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4972,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R (R Z5631 u109 109) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),Z6308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7516,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5071 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5737 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2348,(R Z6548 u28 28),Z2348,Z2348⟩,⟨Z3472,Z7778,Z3472,Z3472⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5243 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5833 u109 109) u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,Z3806⟩,⟨⟨Z705,(R (R (R Z5396 u90 90) u109 109) u127 127),Z705,Z705⟩,⟨Z1726,Z6068,Z1726,Z1726⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7147 u40 40) u98 98) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4448⟩⟩,⟨⟨⟨Z88,Z5005,Z88,Z88⟩,⟨Z976,(R Z5663 u107 107),Z976,Z976⟩,⟨Z2143,(R Z6364 u28 28),Z2143,Z2143⟩,⟨(R u47 Z3228 47),(R Z7608 u98 98),(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5128 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5763 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2394 126),(R Z6614 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,(R (R Z7845 u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1530 126),(R (R Z5860 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2675,Z6837,Z2675,Z2675⟩,Z3873⟩,⟨⟨(R u71 Z748 71),(R Z5513 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R Z6130 u28 28),Z1797,Z1797⟩,⟨(R u121 Z2954 121),(R Z7240 u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5021 u107 107) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1047,Z5691,Z1047,Z1047⟩,⟨Z2198,Z6424,Z2198,Z2198⟩,⟨Z3324,(R (R Z7689 u28 28) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5158 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5784 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z6684 u40 40) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3618⟩,⟨⟨Z621,(R (R Z5331 u90 90) u107 107),Z621,Z621⟩,⟨(R u91 Z1591 91),Z5918,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2729,Z6948,Z2729,Z2729⟩,(R Z4108 u117 117)⟩,⟨⟨(R u76 Z801 76),(R (R Z5558 u107 107) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1838,Z6192,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7283 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4722 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4935,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z5607 u127 127),Z873,Z873⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6254 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3120,(R (R Z7482 u40 40) u104 104),Z3120,Z3120⟩⟩,⟨⟨Z292,(R Z5050 u127 127),Z292,Z292⟩,⟨Z1109,(R (R Z5721 u107 107) u117 117),Z1109,Z1109⟩,⟨(R u76 Z2284 76),Z6508,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3422,(R Z7737 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5199 u90 90) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1377 91),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2586,Z6793,Z2586,Z2586⟩,Z3735⟩,⟨⟨(R Z678 u30 30),(R (R Z5381 u90 90) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),Z6022,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,Z7056,Z2825,Z2825⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4981,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u27 27),(R (R Z5640 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1996 7),Z6328,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),(R Z7529 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5081 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5748 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2358 62),(R Z6562 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,(R Z7802 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z576 76),(R Z5250 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1459,(R (R Z5837 u109 109) u127 127),Z1459,Z1459⟩,⟨Z2649,Z6814,Z2649,Z2649⟩,Z3833⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1736,Z6095,Z1736,Z1736⟩,⟨(R u57 Z2941 57),(R (R Z7163 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5009 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R Z5672 u107 107) u109 109),Z983,Z983⟩,⟨Z2154,Z6376,Z2154,Z2154⟩,⟨(R Z3233 u64 64),(R (R Z7625 u40 40) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5138 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5767 u109 109) u127 127),Z1193,Z1193⟩,⟨(R u47 Z2407 47),(R (R Z6634 u40 40) u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3564⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),(R (R Z5866 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2686,(R (R (R Z6858 u40 40) u98 98) u104 104),Z2686,Z2686⟩,Z3877⟩,⟨⟨Z774,(R Z5524 u109 109),Z774,Z774⟩,⟨(R Z1816 u107 107),Z6148,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2958 121),Z7246,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4664 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3341,(R Z7693 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5167 u84 84) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R (R Z5790 u107 107) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2506 u104 104),Z6695,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3633⟩,⟨⟨Z628,(R (R Z5348 u90 90) u117 117),Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5964,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2738,(R Z6982 u28 28),Z2738,Z2738⟩,(R Z4124 u84 84)⟩,⟨⟨Z808,(R (R Z5565 u109 109) u127 127),Z808,Z808⟩,⟨Z1864,(R Z6202 u98 98),Z1864,Z1864⟩,⟨(R u57 Z3020 57),Z7295,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4912 u84 84) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z5575,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R (R Z6216 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7433,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5032 u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5709 u109 109),Z1077,Z1077⟩,⟨Z2248,Z6460,Z2248,Z2248⟩,⟨Z3372,Z7701,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z5176 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5796 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R Z650 u109 109),(R Z5363 u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1640,Z5984,Z1640,Z1640⟩,⟨Z2745,Z6991,Z2745,Z2745⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4945 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R Z5617 u107 107) u109 109),Z884,Z884⟩,⟨(R (R Z1971 u98 98) u104 104),Z6272,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7497,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z297,(R Z5060 u84 84),Z297,Z297⟩,⟨Z1125,(R (R Z5728 u109 109) u117 117),Z1125,Z1125⟩,⟨(R Z2289 u107 107),Z6520,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3430,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z493,Z5222,Z493,Z493⟩,⟨(R u91 Z1389 91),(R (R Z5819 u109 109) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2612 u98 98),(R Z6798 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3776⟩,⟨⟨Z693,(R (R (R Z5386 u90 90) u107 107) u117 117),Z693,Z693⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2842,Z7117,Z2842,Z2842⟩,(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4991,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z954 91),(R (R Z5649 u117 117) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7581,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5754 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2367 62),(R (R Z6584 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R (R Z7823 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),Z5262,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2663,(R (R Z6824 u40 40) u104 104),Z2663,Z2663⟩,Z3860⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5413 u90 90) u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1773,Z6114,Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5014,Z141,Z141⟩,⟨(R Z996 u28 28),(R (R Z5679 u107 107) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2183 u98 98),Z6394,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3317,Z7636,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z5775 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u47 Z2425 47),(R (R Z6656 u40 40) u104 104),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3591⟩,⟨⟨Z599,Z5301,Z599,Z599⟩,⟨(R Z1574 u27 27),(R (R Z5871 u117 117) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2713 u120 120),(R (R Z6877 u40 40) u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u76 Z790 76),(R Z5543 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z6168,Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R (R Z7260 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4917 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5582 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6228,Z1894,Z1894⟩,⟨(R Z3092 u64 64),(R (R (R Z7448 u28 28) u40 40) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z269,Z5036,Z269,Z269⟩,⟨Z1088,(R Z5713 u117 117),Z1088,Z1088⟩,⟨Z2256,(R (R Z6474 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3384,(R Z7711 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z450,(R (R Z5186 u84 84) u127 127),Z450,Z450⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5801 u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),(R Z6756 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨Z654,(R Z5367 u90 90),Z654,Z654⟩,⟨Z1655,Z5996,Z1655,Z1655⟩,⟨(R u62 Z2781 62),(R (R Z7027 u40 40) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4968,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5624 u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1975 u98 98),Z6296,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 Z3181 62),(R Z7512 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5068 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5732,Z1129,Z1129⟩,⟨(R u47 Z2310 47),(R Z6536 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3469,(R Z7765 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5238 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1393 91),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2623,Z6805,Z2623,Z2623⟩,Z3789⟩,⟨⟨Z702,(R (R Z5392 u90 90) u109 109),Z702,Z702⟩,⟨Z1718,Z6060,Z1718,Z1718⟩,⟨(R (R Z2874 u117 117) u120 120),Z7127,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5655 u109 109),Z971,Z971⟩,⟨(R u121 Z2119 121),Z6359,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),(R Z7595 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5759 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),(R Z6602 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R (R Z7836 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z586 76),Z5275,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1497,(R (R Z5854 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2668,Z6832,Z2668,Z2668⟩,Z3864⟩,⟨⟨(R u71 Z739 71),Z5510,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,Z6124,Z1790,Z1790⟩,⟨(R u121 Z2950 121),(R (R Z7233 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4612 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5018 u56 56) u120 120),Z164,Z164⟩,⟨Z1038,(R (R Z5686 u109 109) u127 127),Z1038,Z1038⟩,⟨(R Z2188 u98 98),(R Z6412 u28 28),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3321,Z7672,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),(R Z5151 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5780 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u47 Z2461 47),(R (R Z6674 u40 40) u104 104),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3614⟩,⟨⟨Z615,(R (R Z5309 u117 117) u127 127),Z615,Z615⟩,⟨(R u91 Z1580 91),Z5898,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6896 u40 40) u104 104),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4081⟩,⟨⟨(R u76 Z796 76),(R (R Z5551 u107 107) u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1832,Z6180,Z1832,Z1832⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7270 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4929 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5586 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z6244,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3117,(R (R Z7469 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z289,(R Z5041 u127 127),Z289,Z289⟩,⟨Z1105,(R (R Z5717 u107 107) u109 109),Z1105,Z1105⟩,⟨(R u76 Z2281 76),(R Z6496 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3390,(R (R Z7723 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1373 91),(R (R Z5806 u107 107) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2581,(R (R Z6774 u40 40) u104 104),Z2581,Z2581⟩,Z3715⟩,⟨⟨Z665,(R Z5377 u90 90),Z665,Z665⟩,⟨Z1659,(R (R Z6012 u40 40) u104 104),Z1659,Z1659⟩,⟨(R u126 Z2815 126),Z7044,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4236⟩⟩,⟨⟨⟨Z35,(R Z4975 u117 117),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5635 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6312 u28 28),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3195 126),Z7518,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5072 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2351 62),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3473,Z7781,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5244 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2643,(R Z6810 u98 98),Z2643,Z2643⟩,Z3823⟩,⟨⟨(R u7 Z707 7),(R Z5397 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z6080,Z1729,Z1729⟩,⟨(R u57 Z2938 57),(R (R Z7153 u40 40) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z5665,Z977,Z977⟩,⟨Z2145,Z6368,Z2145,Z2145⟩,⟨Z3229,(R (R Z7613 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z334,(R (R Z5129 u84 84) u107 107),Z334,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u47 Z2402 47),(R Z6622 u98 98),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3548,(R (R Z7848 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z590 76),(R Z5283 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2680,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2680,Z2680⟩,Z3874⟩,⟨⟨(R Z754 u111 111),(R Z5517 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1813 u107 107),(R Z6132 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),Z7241,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5022 u107 107),Z194,Z194⟩,⟨Z1049,(R Z5692 u127 127),Z1049,Z1049⟩,⟨(R u47 Z2202 47),Z6428,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3326,(R Z7690 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5785 u117 117) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2503 u111 111),(R (R Z6686 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3619⟩,⟨⟨Z623,(R (R Z5336 u90 90) u117 117),Z623,Z623⟩,⟨(R Z1603 u127 127),(R (R Z5934 u40 40) u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2731,Z6971,Z2731,Z2731⟩,(R (R Z4109 u56 56) u120 120)⟩,⟨⟨(R u76 Z802 76),(R Z5559 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1852,(R Z6194 u28 28),Z1852,Z1852⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7286 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4724 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4941 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R Z5608 u107 107),Z875,Z875⟩,⟨Z1924,(R Z6256 u28 28),Z1924,Z1924⟩,⟨Z3121,Z7485,Z3121,Z3121⟩⟩,⟨⟨Z293,(R (R (R Z5051 u56 56) u117 117) u120 120),Z293,Z293⟩,⟨Z1114,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1114,Z1114⟩,⟨Z2285,Z6512,Z2285,Z2285⟩,⟨Z3424,(R Z7740 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z479 76),(R Z5201 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1378 91),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2607 u98 98),Z6794,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3754⟩,⟨⟨Z680,(R (R (R Z5382 u90 90) u107 107) u109 109),Z680,Z680⟩,⟨(R u1 Z1677 1),Z6028,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2836,Z7070,Z2836,Z2836⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4983 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5641,Z940,Z940⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z6330 u40 40) u104 104),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3200 126),(R Z7539 u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2360 62),(R Z6564 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,(R (R (R Z7808 u40 40) u98 98) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z577 76),(R Z5254 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,(R Z5839 u117 117),Z1461,Z1461⟩,⟨Z2655,Z6816,Z2655,Z2655⟩,Z3835⟩,⟨⟨(R u7 Z716 7),(R Z5406 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6100,Z1765,Z1765⟩,⟨(R u57 Z2942 57),(R (R Z7166 u40 40) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R Z5673 u107 107),Z986,Z986⟩,⟨Z2157,Z6380,Z2157,Z2157⟩,⟨(R u126 Z3302 126),(R (R Z7626 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5139 u84 84) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1199,Z5768,Z1199,Z1199⟩,⟨(R u47 Z2413 47),(R (R Z6636 u40 40) u104 104),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3566⟩,⟨⟨(R u76 Z594 76),Z5292,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2694,(R (R Z6864 u40 40) u104 104),Z2694,Z2694⟩,Z3878⟩,⟨⟨(R Z779 u12 12),(R Z5534 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),(R (R Z6152 u40 40) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2959 121),Z7247,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4676⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2243,Z6444,Z2243,Z2243⟩,⟨Z3351,(R Z7695 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2507,Z6698,Z2507,Z2507⟩,Z3635⟩,⟨⟨Z631,(R (R (R Z5349 u56 56) u90 90) u120 120),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5968,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z6983,Z2740,Z2740⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z811,(R (R Z5569 u56 56) u120 120),Z811,Z811⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6204 u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u57 Z3021 57),Z7309,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4913 u84 84) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),(R (R Z5578 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z6218,Z1879,Z1879⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7435,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z247,(R (R (R Z5033 u56 56) u109 109) u120 120),Z247,Z247⟩,⟨Z1079,Z5710,Z1079,Z1079⟩,⟨Z2250,(R Z6464 u98 98),Z2250,Z2250⟩,⟨Z3373,(R Z7705 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R (R Z5180 u56 56) u84 84) u120 120),Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5798 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),(R (R Z6726 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R Z651 u109 109),(R (R Z5364 u90 90) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1649,Z5988,Z1649,Z1649⟩,⟨Z2772,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2772,Z2772⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4946 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z5618 u107 107),Z897,Z897⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6276 u40 40) u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7499,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z298,(R (R Z5064 u84 84) u107 107),Z298,Z298⟩,⟨Z1126,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1126,Z1126⟩,⟨(R u47 Z2297 47),Z6526,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3443,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5227 u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1390 91),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2613,Z6799,Z2613,Z2613⟩,Z3778⟩,⟨⟨Z699,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z699,Z699⟩,⟨(R u65 Z1703 65),Z6048,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2850 u56 56),Z7119,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4993 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z958 91),(R (R Z5650 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2086 57),Z6348,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z7584,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5113 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5755 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2368 62),Z6586,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R (R Z7825 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5265 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1487,(R (R Z5850 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2664,Z6828,Z2664,Z2664⟩,Z3861⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7200,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z160,Z5015,Z160,Z160⟩,⟨Z1023,(R Z5680 u109 109),Z1023,Z1023⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,⟨Z3318,Z7637,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5148 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5776 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u47 Z2426 47),Z6660,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3610⟩,⟨⟨Z605,(R (R Z5304 u56 56) u120 120),Z605,Z605⟩,⟨Z1577,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1577,Z1577⟩,⟨(R (R Z2714 u84 84) u120 120),Z6883,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3923⟩,⟨⟨(R u76 Z791 76),(R Z5547 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,Z6172,Z1826,Z1826⟩,⟨(R u121 Z2964 121),Z7261,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4698 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4921 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5583 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6232,Z1895,Z1895⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7449 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z270,(R Z5038 u117 117),Z270,Z270⟩,⟨(R Z1098 u30 30),(R (R Z5714 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2259,(R (R Z6476 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3385,(R (R Z7713 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z459,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z459,Z459⟩,⟨(R u91 Z1369 91),(R (R Z5803 u107 107) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2560,Z6758,Z2560,Z2560⟩,Z3708⟩,⟨⟨Z656,(R (R (R Z5370 u56 56) u90 90) u120 120),Z656,Z656⟩,⟨Z1656,Z6004,Z1656,Z1656⟩,⟨(R u62 Z2789 62),(R (R Z7030 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4969,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6300,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u62 Z3182 62),Z7513,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5069 u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5734 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,(R Z6542 u28 28),Z2313,Z2313⟩,⟨Z3470,(R Z7775 u98 98),Z3470,Z3470⟩⟩,⟨⟨(R Z519 u27 27),(R Z5239 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2632,Z6807,Z2632,Z2632⟩,Z3801⟩,⟨⟨Z703,(R (R (R Z5393 u90 90) u109 109) u117 117),Z703,Z703⟩,⟨Z1723,(R Z6062 u28 28),Z1723,Z1723⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5003 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5659 u117 117),Z973,Z973⟩,⟨(R (R Z2131 u107 107) u109 109),Z6360,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3209 126),(R Z7605 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5125 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5760 u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2391 126),(R (R (R Z6610 u40 40) u98 98) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z7838,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z587 76),(R Z5278 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1498,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1498,Z1498⟩,⟨Z2670,(R (R Z6834 u40 40) u104 104),Z2670,Z2670⟩,Z3866⟩,⟨⟨(R u71 Z742 71),Z5511,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨(R u121 Z2951 121),Z7237,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4617 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5019,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1044,(R Z5689 u117 117),Z1044,Z1044⟩,⟨(R u47 Z2194 47),Z6416,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3322,(R (R Z7673 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R (R Z5154 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5782 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z6676 u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3615⟩,⟨⟨Z618,(R (R Z5310 u56 56) u120 120),Z618,Z618⟩,⟨(R u91 Z1585 91),Z5906,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2722,Z6920,Z2722,Z2722⟩,Z4083⟩,⟨⟨(R u76 Z797 76),(R Z5552 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7273 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4710 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z5598,Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),Z6248,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3118,Z7473,Z3118,Z3118⟩⟩,⟨⟨Z290,(R (R Z5044 u56 56) u120 120),Z290,Z290⟩,⟨Z1107,(R Z5718 u107 107),Z1107,Z1107⟩,⟨Z2282,Z6500,Z2282,Z2282⟩,⟨Z3412,Z7728,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1375 91),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2582,(R (R Z6788 u40 40) u104 104),Z2582,Z2582⟩,Z3725⟩,⟨⟨Z667,(R (R (R Z5379 u56 56) u90 90) u120 120),Z667,Z667⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),(R (R Z7048 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4976 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5636,Z917,Z917⟩,⟨(R u7 Z1993 7),Z6316,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z7520,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5075 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2354 62),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,Z7793,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z574 76),(R Z5246 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1447,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1447,Z1447⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,Z3824⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R (R Z6082 u40 40) u104 104),Z1734,Z1734⟩,⟨(R u57 Z2939 57),Z7157,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R Z5669 u56 56) u120 120),Z980,Z980⟩,⟨Z2149,(R Z6372 u98 98),Z2149,Z2149⟩,⟨(R u47 Z3230 47),Z7614,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5132 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1182,Z1182⟩,⟨(R u47 Z2404 47),(R Z6628 u98 98),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3550⟩,⟨⟨(R u76 Z591 76),(R (R Z5284 u107 107) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),(R Z5862 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2681,(R Z6846 u28 28),Z2681,Z2681⟩,Z3875⟩,⟨⟨Z758,(R (R Z5518 u56 56) u120 120),Z758,Z758⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨(R u121 Z2956 121),(R (R Z7243 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R (R Z5695 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u47 Z2207 47),(R (R Z6430 u40 40) u104 104),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3328,(R Z7691 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1235,(R (R Z5786 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6688 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3620⟩,⟨⟨Z625,(R (R (R Z5337 u56 56) u90 90) u120 120),Z625,Z625⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨Z2732,Z6976,Z2732,Z2732⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u76 Z803 76),(R (R Z5562 u109 109) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1853,(R Z6196 u28 28),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7288,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4726 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4942 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z877,(R (R Z5614 u56 56) u120 120),Z877,Z877⟩,⟨Z1929,Z6260,Z1929,Z1929⟩,⟨Z3123,Z7490,Z3123,Z3123⟩⟩,⟨⟨Z294,(R (R Z5053 u117 117) u127 127),Z294,Z294⟩,⟨Z1115,(R (R Z5724 u107 107) u127 127),Z1115,Z1115⟩,⟨(R u76 Z2286 76),(R (R Z6514 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3425,(R (R (R (R Z7743 u28 28) u40 40) u98 98) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5204 u90 90) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1381 91),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2608,Z6795,Z2608,Z2608⟩,Z3756⟩,⟨⟨Z683,(R (R Z5383 u90 90) u107 107),Z683,Z683⟩,⟨(R u1 Z1678 1),Z6036,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2837,(R (R Z7077 u40 40) u104 104),Z2837,Z2837⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4987 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u27 27),(R (R Z5644 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2016 71),(R (R Z6332 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R (R Z7547 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5086 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2362 62),(R Z6572 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3509,(R (R (R Z7810 u40 40) u98 98) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z578 76),Z5258,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1464,(R (R Z5840 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,Z6104,Z1766,Z1766⟩,⟨(R u57 Z2943 57),(R (R Z7183 u40 40) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5011 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R Z5676 u107 107) u117 117),Z989,Z989⟩,⟨Z2159,(R (R Z6382 u40 40) u104 104),Z2159,Z2159⟩,⟨(R u126 Z3303 126),Z7632,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5140 u84 84) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R (R Z5771 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u47 Z2415 47),Z6638,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3568⟩,⟨⟨(R u76 Z596 76),(R Z5294 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R Z5868 u127 127),Z1553,Z1553⟩,⟨Z2695,Z6868,Z2695,Z2695⟩,Z3879⟩,⟨⟨(R Z780 u12 12),Z5535,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R u121 Z2960 121),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4682 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5028 u107 107) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5705 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2244,Z6448,Z2244,Z2244⟩,⟨Z3353,(R Z7696 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2512 57),Z6710,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨Z646,(R Z5352 u90 90),Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5972,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z6985,Z2741,Z2741⟩,(R Z4136 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5571 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6206,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u57 Z3029 57),(R Z7343 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4907 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23837 ok23837)
