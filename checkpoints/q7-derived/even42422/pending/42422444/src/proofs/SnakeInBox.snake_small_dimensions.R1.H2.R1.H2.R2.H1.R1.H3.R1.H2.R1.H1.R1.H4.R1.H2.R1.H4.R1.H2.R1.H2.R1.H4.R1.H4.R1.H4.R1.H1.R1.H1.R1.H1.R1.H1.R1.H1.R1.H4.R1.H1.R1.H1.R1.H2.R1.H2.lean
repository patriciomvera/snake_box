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
private def s36717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 8560027923010472411158) (lf 57349)) (node (lf 10671579287) (lf 13690830888) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608659657) (lf 137999715696676) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13490069641) (lf 327691) (lf 891800691847757856) (lf 13490069641)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 6241755211) (lf 125351439925338) (lf 6241755211) (lf 6241755211)) (node (lf 2056403) (lf 1130512370872401982) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 868363) (lf 972878686393663536) (lf 9731940489)) (node (lf 7449468971) (lf 918836584605384762) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 138001058430984) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 765686708007419912) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563942537) (lf 8412670146501176623132) (lf 14563942537) (lf 14563942537)) (node (lf 34638576115755) (lf 12885934144) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7305703363693911605260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3457387) (lf 1071957876451164182) (lf 1335429)) (node (lf 10805813393) (lf 1117018059967332392) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 1026937269984641108) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609034) (lf 137999849914406) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017446539126980612) (lf 9329164340) (lf 8560054952304818077732) (lf 81000834017446539126980612)) (node (lf 10920940892388331913224) (lf 954873077803057204) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 15033253984) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 1103512763877933126) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 85769020833820) (lf 127555697705028) (lf 12013707411)) (node (lf 35737416605737) (lf 12482986042) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869899) (lf 666609718919331852) (lf 6241869899) (lf 6241869899)) (node (lf 3211529) (lf 1044909887320522760) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 10469720092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 1008916274136924232) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304034852) (lf 1130514567211335702) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 5903633724897170210836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 8560262110191096102934) (lf 2483101701)) (node (lf 11476967587) (lf 837764095804915756) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 14227947604) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1130522265135022122) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 13422878792) (lf 828759099599880230) (lf 385041)) (node (lf 837765199679471754) (lf 116556688949300) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 116562394103954) (lf 1032298) (lf 116562394103954) (lf 116562394103954)) (node (lf 9187586568371679461560) (lf 666607516205088776) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14295408787) (lf 7084387479601361141788) (lf 1044943972181000260) (lf 14295408787)) (node (lf 3557187603) (lf 1116994970625966138) (lf 3557187603) (lf 3557187603)) (node (lf 6241820749) (lf 138001058463756) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 666609715228344332) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 837764092583575592) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 126457259802696) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 1130512368456482842) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 1008892084880637959) (lf 828752502127362080) (lf 188423)) (node (lf 125905692565667) (lf 918828889097732140) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839325832) (lf 123153758814294) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007699) (lf 1130531061630828592) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 1026943867054456839) (lf 8781559997477323096102) (lf 1695879)) (node (lf 130303739125925) (lf 1117018059967332404) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269854716052) (lf 1130480481410842632) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2105589) (lf 828752500516749320) (lf 2105589) (lf 2105589))) (node (node (lf 10134659209) (lf 8412616103305648078876) (lf 10134659209) (lf 10134659209)) (node (lf 16577405079) (lf 105561572687936) (lf 16577405079) (lf 16577405079)) (node (lf 1576312652178309150) (lf 1103475377126588436) (lf 1576312652178309150) (lf 1576312652178309150)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 864793387331960872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602263833815416992) (lf 1008918473160179788) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394278) (lf 1130514567882424352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293515) (lf 8560262109091584475156) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 8781415873493153955862) (lf 548869)) (node (lf 1318945) (lf 14227767336) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1117004865827848268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 1130514568150859812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 221195) (lf 94567328858156) (lf 8781541979780278698016) (lf 221195)) (node (lf 26940786663461) (lf 126455380754476) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 126452293746778) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1103509464806129726) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1106046) (lf 891809487940780080) (lf 11879456905)) (node (lf 11879702699) (lf 918836587021303866) (lf 11879702699) (lf 11879702699)) (node (lf 12691792317210438565960) (lf 137997836648456) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162371) (lf 792708305771692040) (lf 3162371) (lf 3162371))) (node (node (lf 972865490509791368) (lf 9150539909450900865052) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909034) (lf 8265060189303468556360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024067) (lf 1130494776001740822) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 8781442889593360089100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3482023) (lf 8560145016600784257046) (lf 1335431)) (node (lf 12953329809) (lf 868392) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177416278150) (lf 1117009263874228308) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176132714901618730) (lf 1103500667102363686) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 95118293049477) (lf 1026922978950807610) (lf 7453277329477995986980) (lf 95118293049477)) (node (lf 58827831877675) (lf 13422362676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256455483408) (lf 1117015861346893920) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 16712130791) (lf 1071967769841221706) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 774704903854850076) (lf 1044946176573243466) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1008908579568877626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586587) (lf 1130488178260787212) (lf 6107586587) (lf 6107586587)) (node (lf 3326217) (lf 8781541966586139164680) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1008892085552283676) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 109959619199048) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867797004452) (lf 1130531059885998102) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522869) (lf 8559964871516177481748) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 12013854883) (lf 864785693569187884) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 14228111444) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740300070958) (lf 134702523875376) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 385055) (lf 13691347020) (lf 855785095410728998) (lf 385055)) (node (lf 59926672416811) (lf 126450683002932) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076869) (lf 134699302215688) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 7305586267904576503816) (lf 1007723) (lf 1007723))) (node (node (lf 14295408773) (lf 8264979100320919928860) (lf 8781560015069509140550) (lf 14295408773)) (node (lf 12550824099) (lf 112163071557696) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 1130514566540247052) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 94564040146984) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 13422805064) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 1130534358689366042) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260741) (lf 7305703368091958116372) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 10470121500) (lf 6494019613846566944800) (lf 1237127)) (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 125352782102614) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 16443179076) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 15301927012) (lf 7305703380186586021930) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 868404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151175) (lf 1130488177992351752) (lf 5839151175) (lf 5839151175)) (node (lf 2007277) (lf 7969732104954111623176) (lf 2007277) (lf 2007277))) (node (node (lf 12416458903) (lf 918820091662532636) (lf 12416458903) (lf 12416458903)) (node (lf 16577257623) (lf 105561572720704) (lf 16577257623) (lf 16577257623)) (node (lf 794717) (lf 134702523645972) (lf 794717) (lf 794717)) (node (lf 3244321) (lf 7969732107153134878732) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 12482723880) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 112158642454604) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 1130534359092019232) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 7969687076654419230742) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7305703369191469744150) (lf 548875)) (node (lf 10625612834976808796176) (lf 704552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 116554273046612) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080077512) (lf 1130534359360454692) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1269899) (lf 11543085067) (lf 828753601907441700) (lf 1269899)) (node (lf 57727649128487) (lf 94566456573996) (lf 57727649128487) (lf 57727649128487)) (node (lf 129757137707210) (lf 16643981402) (lf 129757137707210) (lf 129757137707210)) (node (lf 958565) (lf 138001997414468) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 837755296490520604) (lf 8781541988576371720240) (lf 1543675923)) (node (lf 11745452199) (lf 954865384040333370) (lf 11745452199) (lf 11745452199)) (node (lf 136903762026697) (lf 1103500665089097736) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 101164197117960) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320413320) (lf 1026906483659030556) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911276715) (lf 918844283602698312) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 1044936278015803404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3252619) (lf 972859988790247446) (lf 1597579)) (node (lf 8265006124671624773776) (lf 1032232) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964805) (lf 9150593983432754987092) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 1130534359494672422) (lf 7315742765) (lf 7315742765))) (node (node (lf 6346382602072256233604) (lf 102263910547514) (lf 972878685588357156) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 112156226453556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513262256455483408) (lf 136354743648356) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 13872496543863466164312) (lf 1103512765085892696) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 918820090991247388) (lf 891817184522174526) (lf 1220629)) (node (lf 864788446912544912) (lf 1035930175990972474) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 837756402579759242) (lf 125354795368476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 69823216705583) (lf 109959619231816) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616135) (lf 1130493676758532122) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 7305658335394219212826) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 7822320301741961707564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286921) (lf 7114276950) (lf 5973286921) (lf 5973286921)) (node (lf 16040706222) (lf 134701986119728) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302673) (lf 704523) (lf 972878685722574886) (lf 1302673)) (node (lf 11068532859376786292772) (lf 8456421428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 137999850315814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007725) (lf 693629113969360904) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190627065862) (lf 7822284264148849655836) (lf 8781695132953935151192) (lf 1252017190627065862)) (node (lf 11363716796102272647188) (lf 116561118134336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832738461) (lf 1130534357749841932) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 828744804203675660) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 94565113888808) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 8265096220299510841420) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288199) (lf 1130496975696117792) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 1044936278552674324) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 9328558120) (lf 7305703374689027883040) (lf 40134926016521)) (node (lf 1368103) (lf 1035922479141011500) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 8456585302) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007267) (lf 134704671424600) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 125353654730852) (lf 1044936280029069354) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1032244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7986667543) (lf 1130493675550572552) (lf 7986667543) (lf 7986667543)) (node (lf 1941693) (lf 828753600028393480) (lf 1941693) (lf 1941693))) (node (node (lf 14564139159) (lf 8486421093999130017820) (lf 14564139159) (lf 14564139159)) (node (lf 1107986675349635222) (lf 1026926275271098432) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510321753) (lf 134700107071508) (lf 6510321753) (lf 6510321753)) (node (lf 3162407) (lf 6494019602851450667020) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 954873077803057192) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 112157300310092) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 1103478676735262756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 7010483406417541988374) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 101165136642070) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1026943867054456872) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504451858438) (lf 14227783764) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 61030076801099) (lf 1130500274633703462) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42333143965709) (lf 126453166161972) (lf 8781397866791225835556) (lf 42333143965709)) (node (lf 57727112224777) (lf 102261695397940) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 125359358771296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007269) (lf 138004682096708) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 85767678656540) (lf 972881985465417790) (lf 5570224147)) (node (lf 16040452263) (lf 12482953274) (lf 16040452263) (lf 16040452263)) (node (lf 15101272265) (lf 1103512759717183496) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 855758700554993672) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1008892084881145884) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 116561655005256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930162274341) (lf 134700241289238) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260721) (lf 1071933684510654476) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7969885235038023893014) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1116987273641361452) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 9150611997831264501844) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 1130507971483648042) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 105560230330375) (lf 8781695104366632828964) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 1008922871206674484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586627) (lf 136354877866086) (lf 6107586627) (lf 6107586627)) (node (lf 136904835801273) (lf 5460866824533992112136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122309) (lf 1008892084880834588) (lf 8781541996272953114686) (lf 46732801122309)) (node (lf 105564995960976) (lf 1116994970223198266) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869853) (lf 1130496974353940492) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 10469851164) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832476190) (lf 1008916276150272072) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808365607) (lf 134702523695130) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408193) (lf 828752501322055700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 7969786158045244817434) (lf 11074183301)) (node (lf 55528357437477) (lf 900814491930394668) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 1026943867054456918) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 1130514568956166192) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 737287) (lf 972868784883269670) (lf 1433739)) (node (lf 97318390292621) (lf 8456454196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269854716114) (lf 138001997799494) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2105595) (lf 7969714090555602108424) (lf 2105595) (lf 2105595))) (node (node (lf 10256777031044682629126) (lf 864776898818342940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308711) (lf 1008911876090413120) (lf 12819308711) (lf 12819308711)) (node (lf 8523620383) (lf 1103472078591655956) (lf 8523620383) (lf 8523620383)) (node (lf 3277083) (lf 8559964867118130970636) (lf 3277083) (lf 3277083))) (node (node (lf 6936696433977169445004) (lf 109955995041832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545776) (lf 116561923440716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941351) (lf 1103486373048336416) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 1071938082557165588) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152082650513412) (lf 126450682626059) (lf 972878685319921696) (lf 9740205152082650513412)) (node (lf 88859811084653856798556166) (lf 94565114265644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163810721930) (lf 123152416637018) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 139273) (lf 1117019160754192486) (lf 855785096081817648) (lf 139273)) (node (lf 4228259887) (lf 864793389076840506) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1130496974085505032) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975227967) (lf 7969741112153366380552) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416360585) (lf 918820094346887196) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 12885770304) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214430691488) (lf 1103500665894404116) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326247) (lf 8560054939110678544396) (lf 3326247) (lf 3326247))) (node (node (lf 516127) (lf 112155958018088) (lf 516127) (lf 516127)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 57731139051561) (lf 138001058660388) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178841) (lf 8560009908611962896406) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 828753600967917590) (lf 90117)) (node (lf 12819095707) (lf 116554004594728) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 9150611993433217990732) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915977) (lf 1103490771363348516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900799099506311300) (lf 1138728) (lf 972865486348386336) (lf 900799099506311300)) (node (lf 15503515811) (lf 125355869110316) (lf 15503515811) (lf 15503515811)) (node (lf 7315497035) (lf 15301640282) (lf 7315497035) (lf 7315497035)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 1138794) (lf 1044936280431722544) (lf 10805715085)) (node (lf 4228243495) (lf 8265060181606887161914) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1103486371437723656) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 7305676339897124077576) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139169) (lf 8486457122796149047324) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115739) (lf 1116998269160849472) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 1130491477466808342) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7453277316283856453644) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3285391) (lf 855766397136388118) (lf 1597573)) (node (lf 12953329821) (lf 125352782102568) (lf 12953329821) (lf 12953329821)) (node (lf 927851487757353094) (lf 1035944469373599828) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609002) (lf 1103490771497566246) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017453136398098442) (lf 918836587893719098) (lf 828759099465662500) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 109957203165236) (lf 1400875) (lf 1400875)) (node (lf 130855776895174) (lf 123153758896224) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523800679) (lf 1130534361642156102) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 774704901304713244) (lf 972886383511928902) (lf 14161191059)) (node (lf 35737416572945) (lf 102263037837370) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241869851) (lf 1130484879725854732) (lf 6241869851) (lf 6241869851)) (node (lf 3227913) (lf 7453376393276635529224) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 1116978477548650524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 109958277021768) (lf 12685107357) (lf 12685107357)) (node (lf 130307766132901) (lf 1103500666028621846) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 6493929535256949604372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8781623039076013375510) (lf 4630585349)) (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1117009263874359380) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324271) (lf 1103509463463952426) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253963) (lf 13422911560) (lf 7305703377987562766374) (lf 253963)) (node (lf 1417261) (lf 6040502324) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 136347898544234) (lf 1744981) (lf 1744981)) (node (lf 9445854496202495295672) (lf 7305577260705321746440) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117108525670547) (lf 7527109337371195686940) (lf 1071965570347876420) (lf 117108525670547)) (node (lf 1532083) (lf 109964048269376) (lf 1532083) (lf 1532083)) (node (lf 6241820701) (lf 1130507969470382092) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521685) (lf 864785690750451752) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144299262110) (lf 13422641224) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108203214782563847118798886) (lf 1130514567479771162) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 8781415872393642328084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 85769020735495) (lf 7969732118148251156512) (lf 319495)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557845983368) (lf 125351439925334) (lf 127557845983368) (lf 127557845983368)) (node (lf 1007667) (lf 1103512762401538096) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 15033491552) (lf 8781695105466144456742) (lf 1433759)) (node (lf 97318390243469) (lf 125352782102580) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401671) (lf 1130484879457419272) (lf 5973401671) (lf 5973401671)) (node (lf 2105581) (lf 7010501413119470108680) (lf 2105581) (lf 2105581))) (node (node (lf 12416376981) (lf 900805694495195164) (lf 12416376981) (lf 12416376981)) (node (lf 12819259559) (lf 1008911876090445888) (lf 12819259559) (lf 12819259559)) (node (lf 1576329145255411742) (lf 1130496974890811412) (lf 1576329145255411742) (lf 1576329145255411742)) (node (lf 3522845) (lf 828750301761896460) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 102260621656104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1026932871938097228) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1103500666699710496) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 8781623037976501747732) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 828759098526138390) (lf 548871)) (node (lf 35736342749213) (lf 1117009263874179112) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 112158642618444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 1103500666968145956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 352267) (lf 1026915282369413164) (lf 8560262115688654241824) (lf 352267)) (node (lf 22542605918217) (lf 1035922480751755308) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167947789) (lf 868442) (lf 5167947789) (lf 5167947789)) (node (lf 9224480056518695862450) (lf 1130531062570352702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 1032203) (lf 972874282441408560) (lf 11879587985)) (node (lf 11879702695) (lf 954865381624414266) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987481672) (lf 1103490769484300296) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 7305703361494888349704) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320429716) (lf 954848891365916700) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957909018) (lf 8412634141893413404744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 855785093665898508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3359091) (lf 8781505945485701529622) (lf 1597575)) (node (lf 15100813457) (lf 136347495776296) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 116556688998484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 1035930178205564986) (lf 7969786163542802956324) (lf 112710479093893)) (node (lf 58827831894059) (lf 1117002666804314164) (lf 58827831894059) (lf 58827831894059)) (node (lf 184723054329872) (lf 126459138850916) (lf 184723054329872) (lf 184723054329872)) (node (lf 2040055) (lf 1130534361910591562) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 1044953873154637912) (lf 12013756563)) (node (lf 11215908654132681310224) (lf 1026922976736215098) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107521051) (lf 1103469879031496716) (lf 6107521051) (lf 6107521051)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1008916274136957000) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 1130534358420930582) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359035) (lf 6272586620770541846548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 7305631313796454940698) (lf 4630683653)) (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1117009264277127252) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902862) (lf 138001058758704) (lf 16040902862) (lf 16040902862))) (node (node (lf 9961448981879765155846) (lf 14228217940) (lf 101166210383910) (lf 9961448981879765155846)) (node (lf 24741897609229) (lf 7114244148) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 137998776573974) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 7453160220494521352200) (lf 1007707) (lf 1007707))) (node (node (lf 117108525670533) (lf 837755299711893532) (lf 8560262136579375169606) (lf 117108525670533)) (node (lf 12550824083) (lf 918839885556187200) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1103509461450686476) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875768844) (lf 1008900880973791272) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 1117002667207360584) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726957799) (lf 1103472079396962336) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 7969786154746709934100) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 94560953106439) (lf 8781415878990712094752) (lf 1368199)) (node (lf 125355399856260) (lf 9150539918246993887276) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256454401242972170) (lf 15435874390) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 111830139851395718072385586) (lf 134703463465030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 15301640203) (lf 7453277332776530870314) (lf 1187857)) (node (lf 8707655931444491223180) (lf 136347495776308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151127) (lf 1103469878763061256) (lf 5839151127) (lf 5839151127)) (node (lf 2007261) (lf 8560027915313891016712) (lf 2007261) (lf 2007261))) (node (node (lf 14563942551) (lf 918820091930968092) (lf 14563942551) (lf 14563942551)) (node (lf 855785096216887446) (lf 1008911876761583680) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 794713) (lf 138001058529300) (lf 794713) (lf 794713)) (node (lf 3277089) (lf 8560027917512914272268) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 1116994970222805032) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 1008918473160212556) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755045) (lf 1103473179177041956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260753) (lf 8559982887014198624278) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7969786155846221561878) (lf 286739)) (node (lf 10625756950164884652048) (lf 8456421416) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664485213765386246) (lf 1008922871206690900) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 61030211084363) (lf 1103475378334548006) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1400971) (lf 11543863340) (lf 7305658340891777351716) (lf 1400971)) (node (lf 57727112241161) (lf 136350985551916) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027404) (lf 1032282) (lf 120960038027404) (lf 120960038027404)) (node (lf 958549) (lf 134704670638148) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 900805692213231644) (lf 7969903263730184568880) (lf 1812111379)) (node (lf 12819226795) (lf 102260621885498) (lf 12819226795) (lf 12819226795)) (node (lf 14564368585) (lf 1130522262853320712) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 891813890416492552) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 10469687324) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 954873077937373256) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 138001058545686) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1071957875780075532) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1044917583901917206) (lf 1335443)) (node (lf 1335331) (lf 1008900880973856812) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1008922873220038740) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 1103478677137915946) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 1008911876090232843) (lf 1044936279626416164) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 1008918473160097844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 15301853284) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 1130534362850115672) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 954848888547082268) (lf 972881979022803006) (lf 29139004465171)) (node (lf 105564995961004) (lf 126456320278586) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321755) (lf 1103473177566429196) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 5903624713299868942348) (lf 3326221) (lf 3326221))) (node (node (lf 837755303000948874) (lf 1035913683316555804) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732417495893935505438) (lf 1008916274808094792) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029942616103) (lf 1130494776270176282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 7969714097152671875092) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 7305676349792728727578) (lf 11074084997)) (node (lf 1351717) (lf 900814489514475564) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 737366) (lf 7047028745) (lf 7047028745)) (node (lf 131407076245678) (lf 138000521003056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 1138774) (lf 1044936279760633894) (lf 1433745)) (node (lf 11068532857727317475340) (lf 126450683035700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632852) (lf 138000118751274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007709) (lf 7305604282303086018568) (lf 1007709) (lf 1007709))) (node (node (lf 10256777031044682629126) (lf 864776896402423836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461588500) (lf 9150539929242110165056) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510305367) (lf 1130485979774369812) (lf 6510305367) (lf 6510305367)) (node (lf 3162395) (lf 675616914483101708) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 11543085096) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 8412670172889455689804) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 1130500274231050272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 8781505944386189901844) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 102263909990440) (lf 7969786161343779700768) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 11543429164) (lf 56627600613411) (lf 56627600613411)) (node (lf 927853687049044106) (lf 16643981398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 134705745166440) (lf 2007251) (lf 2007251))) (node (node (lf 139277) (lf 15436144742) (lf 1071950177185071146) (lf 139277)) (node (lf 1433647) (lf 7527136375461634375738) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1103473177297993736) (lf 1777753) (lf 1777753)) (node (lf 1810621) (lf 7010510420318724866056) (lf 1810621) (lf 1810621))) (node (node (lf 10805747849) (lf 918820093004709916) (lf 10805747849) (lf 10805747849)) (node (lf 1107989974287171734) (lf 125357211287616) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288929) (lf 1103490770289606676) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 253979) (lf 109956934729768) (lf 253979) (lf 253979)) (node (lf 14161600707) (lf 13690945612) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 792723702625468452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 720658408315027478) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 891813891356016662) (lf 1106053)) (node (lf 12953329823) (lf 1117015860944044072) (lf 12953329823) (lf 12953329823)) (node (lf 12027736550504384708614) (lf 1117009263874195540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076801067) (lf 138001058676774) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 1105972) (lf 6494019616045590200356) (lf 42334217805837)) (node (lf 57727649128457) (lf 12482723892) (lf 57727649128457) (lf 57727649128457)) (node (lf 129757137707148) (lf 9150612004428334268512) (lf 129757137707148) (lf 129757137707148)) (node (lf 2007253) (lf 1130514570432561222) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 85767947091996) (lf 1071961177267748926) (lf 3422773267)) (node (lf 16040583343) (lf 102263037804602) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 1130534357481406472) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 891787497708224520) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1026906483659063324) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 9150539933640156676168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 137998776172566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 7969885229540465754124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3473785) (lf 8781541974282720559126) (lf 1089541)) (node (lf 3422904355) (lf 94566456131628) (lf 3422904355) (lf 3422904355)) (node (lf 4899528713) (lf 1026937271729553492) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 138000118349866) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 12886040640) (lf 828755801064947750) (lf 139275)) (node (lf 783720904639398026) (lf 1035944469373550644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 15436071014) (lf 6107586579) (lf 6107586579)) (node (lf 9445854497302812360920) (lf 5534653800828964536328) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182836931262867980292) (lf 1026906483658752028) (lf 8560262132181328658494) (lf 10182836931262867980292)) (node (lf 105564995944592) (lf 102263037968442) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321749) (lf 1103478675124649996) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 85770363551772) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 8486529204579442917448) (lf 12953575611) (lf 12953575611)) (node (lf 65428391780423) (lf 138001058578458) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 7969732111551181389844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 738671712145571973) (lf 837755301926486044) (lf 1044936278955327514) (lf 738671712145571973)) (node (lf 55528894308389) (lf 7822338316140471222316) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906121) (lf 123152416637014) (lf 128107668906121) (lf 128107668906121)) (node (lf 974931) (lf 1103500667773452336) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 737291) (lf 7453376409769309945894) (lf 1695883)) (node (lf 130304007577771) (lf 15033172020) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406036) (lf 138002266234954) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 6125057697579801018376) (lf 2056429) (lf 2056429))) (node (node (lf 1237139) (lf 7527172387765978988572) (lf 1237139) (lf 1237139)) (node (lf 12819308695) (lf 105560230510656) (lf 12819308695) (lf 12819308695)) (node (lf 8523571287) (lf 1130493676355878932) (lf 8523571287) (lf 8523571287)) (node (lf 3326235) (lf 8781325796003048243212) (lf 3326235) (lf 3326235))) (node (node (lf 8117288054694580748428) (lf 426024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 9150539935839179931724) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 1130507970812559392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7969885233938512265236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152083120300038) (lf 126453166161960) (lf 1044936279357980704) (lf 9740205152083120300038)) (node (lf 10847144904496058220550) (lf 11543461932) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 113263322349706) (lf 15033172058) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 134702925643838) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 126452293746699) (lf 101166881472560) (lf 3288604689)) (node (lf 7449485359) (lf 864793390150582330) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 1103478674856214536) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800639) (lf 8560036922513145774088) (lf 8523800639) (lf 8523800639))) (node (node (lf 14563844233) (lf 954848888681562140) (lf 14563844233) (lf 14563844233)) (node (lf 2039993) (lf 1116998268758081600) (lf 2039993) (lf 2039993)) (node (lf 140752589652128) (lf 1103509461987557396) (lf 140752589652128) (lf 140752589652128)) (node (lf 3408169) (lf 8781415867995595816972) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 112156226453544) (lf 10805829787) (lf 10805829787)) (node (lf 1017928978064261315) (lf 1008918473831350348) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66527500509225) (lf 1103486373316771876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211609) (lf 6493992586751244533782) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 6494019608349008805910) (lf 155653)) (node (lf 12819095703) (lf 116554273030184) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 1130512369127571492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 136348770959400) (lf 1071944679626932256) (lf 1138699)) (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 126450951569498) (lf 5167996941) (lf 5167996941)) (node (lf 1859795) (lf 1103500668712976446) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 16644104312) (lf 1071957878195994672) (lf 11879456909)) (node (lf 7449468967) (lf 918836585679126586) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 8781415865796572561416) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139145) (lf 954848890023739420) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 7822338331533634011208) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 7969786150348663422988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3309935) (lf 7305766419586253045782) (lf 1138823)) (node (lf 15100813469) (lf 15435874344) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 116555346821204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261412394) (lf 1130512369261789222) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112709673787525) (lf 102263910252602) (lf 7010555471708161441828) (lf 112709673787525)) (node (lf 32438747504683) (lf 1008916274136809524) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510190665) (lf 136354475212896) (lf 6510190665) (lf 6510190665)) (node (lf 8523800663) (lf 1130522267282505802) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 7527046286976412385308) (lf 1044943977549987910) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 1008908578226700346) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 1130485979237498892) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 7969885227341442498568) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 85770363420700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 13422477384) (lf 12953559213) (lf 12953559213)) (node (lf 1099008067021611234) (lf 1130522263792844822) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3473717) (lf 828744804740546580) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 6272613645666841002010) (lf 1409392645)) (node (lf 15235063971) (lf 864785692227010604) (lf 15235063971) (lf 15235063971)) (node (lf 7047028805) (lf 116556689129556) (lf 7047028805) (lf 7047028805)) (node (lf 1648378493627318318) (lf 1130531061228175402) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 385035) (lf 112159515033676) (lf 7969786164642314584102) (lf 385035)) (node (lf 26941055131685) (lf 123151745466420) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 16644030584) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 5682272789415183171592) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 7822257242551085383708) (lf 1044953867785797700) (lf 10537312389)) (node (lf 1466531) (lf 7822338327135587500096) (lf 1466531) (lf 1466531)) (node (lf 6241755165) (lf 1103490769752735756) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521677) (lf 954857684640038952) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 109959619362888) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1130522264061280282) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 7010555462912068419604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 85771235967004) (lf 8560027928508030550048) (lf 581639)) (node (lf 94569074278532) (lf 8412670155297269645356) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 15301640278) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 15033524320) (lf 828759099868315690) (lf 1695903)) (node (lf 130304007577765) (lf 15435874356) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401623) (lf 1103464381204840456) (lf 5973401623) (lf 5973401623)) (node (lf 2105565) (lf 738665110243147784) (lf 2105565) (lf 2105565))) (node (node (lf 14563860629) (lf 9150485866255372320796) (lf 14563860629) (lf 14563860629)) (node (lf 12013854871) (lf 12885639232) (lf 12013854871) (lf 12013854871)) (node (lf 1576329144852725790) (lf 1103478675661520916) (lf 1576329144852725790) (lf 1576329144852725790)) (node (lf 3178785) (lf 7305631306099873546252) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 1008908577555300392) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 112157300277324) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 1130522264463933472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 5903651740395191353366) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7010555464011580047382) (lf 155659)) (node (lf 35736342732817) (lf 123151745466408) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 136353133035596) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 1103509463061299236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 1035922481624170540) (lf 8781623044573571514400) (lf 614411)) (node (lf 57727112241189) (lf 11543593004) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315496973) (lf 136347495776346) (lf 7315496973) (lf 7315496973)) (node (lf 2007157) (lf 1130534361105285182) (lf 2007157) (lf 2007157))) (node (node (lf 792721505079361672) (lf 774704900767809564) (lf 1071953475719954480) (lf 792721505079361672)) (node (lf 12819243183) (lf 954865382698156090) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493385) (lf 1130512367248523272) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 7969786148149640167432) (lf 3195139) (lf 3195139))) (node (node (lf 972878684649324680) (lf 85767947468828) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104749883086422042) (lf 918844282260521032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 1103478675795738646) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 101164465553420) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3391859) (lf 891795194289618966) (lf 1204363)) (node (lf 15101075617) (lf 8456585256) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8412724220483030745172) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 1103509463195516966) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552835717) (lf 102263910383674) (lf 8560081973902582349860) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 954875276826345524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184724396539920) (lf 15301689444) (lf 184724396539920) (lf 184724396539920)) (node (lf 2023655) (lf 1103509466550960216) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 94568469331996) (lf 1071975470918910040) (lf 14161240211)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 1130491476795719692) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 8781695088973470040072) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 9150593952646429409308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 109958277054536) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008067021611172) (lf 1103469879971020826) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391803) (lf 6272613642368306118676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 6493992588950267789338) (lf 4630814725)) (node (lf 12013887651) (lf 864785694911365164) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 123151745499222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902830) (lf 1103486374122078256) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187979) (lf 123151745466379) (lf 891813892429758502) (lf 1187979)) (node (lf 59926403964965) (lf 704564) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 137999045009434) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7969669054559328321544) (lf 1007675) (lf 1007675))) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 8781623065464292442182) (lf 954848892909928580)) (node (lf 1387172460461703204) (lf 954868679890862144) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832804045) (lf 1044912087619141644) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 5903633720499123699724) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 1026915279751708712) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 954875276960628812) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 1130493677161185312) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 8781442893991406600212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 94560953106443) (lf 7010555469509138186272) (lf 1630343)) (node (lf 1026915284114751620) (lf 94564040491052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328511995280900106) (lf 126452293746774) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2023669) (lf 138001998348358) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 15301959780) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 8456585268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986667591) (lf 1130491476527284232) (lf 7986667591) (lf 7986667591)) (node (lf 2007229) (lf 8781388844198808289288) (lf 2007229) (lf 2007229))) (node (node (lf 12416376969) (lf 8265060165114212745244) (lf 12416376969) (lf 12416376969)) (node (lf 1107989974287270054) (lf 123158187999296) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510288929) (lf 1103486372243030036) (lf 6510288929) (lf 6510288929)) (node (lf 3293473) (lf 828753600296828940) (lf 3293473) (lf 3293473))) (node (node (lf 270367) (lf 12885426216) (lf 270367) (lf 270367)) (node (lf 5570650179) (lf 1026932871938129996) (lf 5570650179) (lf 5570650179)) (node (lf 57731273498697) (lf 1130494776941264932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293521) (lf 6493974572352735019030) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 8560081966206000955414) (lf 548883)) (node (lf 87046201075363972919820304) (lf 737320) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736542807803314182) (lf 1026937269984608340) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084331) (lf 1130496976098770982) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 105562444922932) (lf 7969741127546529169444) (lf 1663115)) (node (lf 26940786647049) (lf 11543756844) (lf 26940786647049) (lf 26940786647049)) (node (lf 129756131049612) (lf 136347898544218) (lf 129756131049612) (lf 129756131049612)) (node (lf 958517) (lf 134705744511044) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 918820090991149084) (lf 8560262124484747264048) (lf 1812127763)) (node (lf 16040452267) (lf 1008908577555529786) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 1103509461182251016) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 972878683709308936) (lf 3285391) (lf 3285391))) (node (node (lf 32437539397651) (lf 1116978477548617756) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 8265096218100487585864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1103486372377247766) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 891789696731480076) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1071939182068793366) (lf 1597587)) (node (lf 2617548835) (lf 94565113954348) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1026937270387376212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 1026926277485690944) (lf 891802890871013412) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 13690830900) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 1117018060370149476) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 1103512766159634536) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122323) (lf 85767678754844) (lf 1071961172301348926) (lf 46732801122323)) (node (lf 97318457409680) (lf 1035930177333149754) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869909) (lf 1130494775330652172) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 126454307012636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251527134608856825886) (lf 123158724870216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273252903) (lf 1130496975293464602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8781370836397368541204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 828759098794573850) (lf 10000375941)) (node (lf 55528894275619) (lf 900814490588217388) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668906183) (lf 136347495645270) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407076245678) (lf 1103490772168654896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 8456421383) (lf 1071957877524906022) (lf 1695889)) (node (lf 11068532859376786243596) (lf 7114276916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726246480931749908) (lf 138000521404464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 720650711733633032) (lf 893021) (lf 893021))) (node (node (lf 1252047976952643590) (lf 864776897476165660) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416606375) (lf 954868682575216704) (lf 12416606375) (lf 12416606375)) (node (lf 8523620443) (lf 1130488178797658132) (lf 8523620443) (lf 8523620443)) (node (lf 3195163) (lf 7305586270103599759372) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 1116987273641295912) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 8486457149184428113996) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 134702523744288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 891794094777991188) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 105562444922920) (lf 8781442900588476366880) (lf 9740205138888510980100)) (node (lf 56628003282983) (lf 1116987273641639980) (lf 56628003282983) (lf 56628003282983)) (node (lf 927853687049044106) (lf 1032278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 138004280049768) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 15435874315) (lf 8781541985277836836906) (lf 2214731785)) (node (lf 3288719403) (lf 7822284280641524072506) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 1130494775062216712) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445858999802391134396) (lf 747672309497905160) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12416458901) (lf 112160655638556) (lf 12416458901) (lf 12416458901)) (node (lf 1107989973884518550) (lf 9150611986836148224064) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140752589652184) (lf 1103492969312894996) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 13422362664) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1117004865827717196) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 1130500274499485732) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 7305631311597431685142) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 972878684648833046) (lf 1138821)) (node (lf 15100813471) (lf 123153758814248) (lf 15100813471) (lf 15100813471)) (node (lf 113812943986883) (lf 116556688965716) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 1130507971215212582) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 425995) (lf 828755800930730020) (lf 80999653353768227677749252)) (node (lf 10920940892388331929636) (lf 105560230330420) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 1026943868799320160) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 1103500669249847366) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570256915) (lf 1008892084880736284) (lf 108863999754308) (lf 5570256915)) (node (lf 1450033) (lf 1008908577555562554) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 666609718516678668) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 909801896486141960) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 1035913683048022044) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 954873080621727816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 1103490770423824406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326257) (lf 8781541968785162420236) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3506553) (lf 8560199059796312801302) (lf 872488965)) (node (lf 6644129827) (lf 7084387488397454164012) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 126458065109076) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 1130512369530224682) (lf 15906480301) (lf 15906480301))) (node (node (lf 139271) (lf 105561572507659) (lf 7305676356389798494246) (lf 139271)) (node (lf 837765199746654346) (lf 14227767348) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 1117019159881777254) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 630578719186059272) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981046450943836164) (lf 85769020932124) (lf 8781623061066245931070) (lf 10182981046450943836164)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 1130500272888872972) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521691) (lf 136349911810076) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 65428391780391) (lf 1130507970409906202) (lf 65428391780391) (lf 65428391780391)) (node (lf 3506497) (lf 8560027921910960783380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 954848888546885639) (lf 891797393312874522) (lf 1105927)) (node (lf 55528894341157) (lf 918828888023990316) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557845983430) (lf 15033172054) (lf 127557845983430) (lf 127557845983430)) (node (lf 974899) (lf 1130522265537675312) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1138778) (lf 7969885243834116915238) (lf 1302663)) (node (lf 103915460059301) (lf 1117015860944044084) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098997070630109332) (lf 138004682154094) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056413) (lf 6272631650169745866760) (lf 2056413) (lf 2056413))) (node (node (lf 1302679) (lf 900805693153017884) (lf 1302679) (lf 1302679)) (node (lf 12416508055) (lf 12885606464) (lf 12416508055) (lf 12416508055)) (node (lf 6107619359) (lf 1103473178103300116) (lf 6107619359) (lf 6107619359)) (node (lf 3375389) (lf 6272586616372495335436) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 136347495333928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595480224) (lf 954875279644983372) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805189808295) (lf 134700912377888) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 8781541973183208931348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 327687) (lf 7305766425083811184672) (lf 9731907717)) (node (lf 10847144907794660253702) (lf 8412724198492798189612) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679437) (lf 1117015860944044122) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 138001460527166) (lf 2023603) (lf 2023603))) (node (node (lf 270353) (lf 126453166358630) (lf 891813893100847152) (lf 270353)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1130500272620437512) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523735103) (lf 8781397851398063046664) (lf 8523735103) (lf 8523735103))) (node (node (lf 14564139157) (lf 954848888949997596) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 105561572851776) (lf 16711688377) (lf 16711688377)) (node (lf 140752589619360) (lf 1130531059751780372) (lf 140752589619360) (lf 140752589619360)) (node (lf 3457321) (lf 828759097855049740) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 1008918473160097832) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 123158993305676) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282196222757367775272) (lf 1130507971080994852) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277145) (lf 828752501456273430) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 7969759134248457289750) (lf 286725)) (node (lf 855771900802187414) (lf 1008922871206674472) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926090784102505085681668) (lf 13691076684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117020816129425608) (lf 1103492970386636836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 106507) (lf 9329164328) (lf 7969885240535582031904) (lf 106507)) (node (lf 1035923583015338118) (lf 1026915281496997932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 15435874394) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859763) (lf 1130522266477199422) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 16644137080) (lf 7969849220534656024624) (lf 10805715081)) (node (lf 7449600047) (lf 112162668904506) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 134699301765128) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303889002688) (lf 828759097586614280) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 828750302433935496) (lf 116558702215196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 918844281186779208) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 8560081960708442816524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7969849206241004863510) (lf 1204359)) (node (lf 123708011454621) (lf 126452293746728) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 14227816532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 1130514568285077542) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552868493) (lf 1008908577555300359) (lf 7305703376888051138596) (lf 112711552868493)) (node (lf 58827026571307) (lf 1026930672914726964) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510157841) (lf 15033417824) (lf 6510157841) (lf 6510157841)) (node (lf 7986798679) (lf 1103509465611436106) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 972888582535184458) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586635) (lf 1103466580496564236) (lf 6107586635) (lf 6107586635)) (node (lf 3293449) (lf 8560181037701221892104) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 1117002666804428872) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 1103509462121775126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506485) (lf 7010438369321756573716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 828750302701420570) (lf 2483134469)) (node (lf 11476983971) (lf 864785692495446060) (lf 11476983971) (lf 11476983971)) (node (lf 4899512329) (lf 136353669906516) (lf 4899512329) (lf 4899512329)) (node (lf 1648386740300103726) (lf 1130534359763107882) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 253959) (lf 13690830859) (lf 8560081975002093977638) (lf 253959)) (node (lf 26941055131661) (lf 125351037157428) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 137997837049864) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 675614715459846152) (lf 1040507) (lf 1040507))) (node (node (lf 14295474325) (lf 837755298638151708) (lf 1071975465952673860) (lf 14295474325)) (node (lf 1466515) (lf 8265060184905422045248) (lf 1466515) (lf 1466515)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7969660049559096819724) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875817996) (lf 94563771711528) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 136352864600136) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 1130531060154433562) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 792714902841458708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 10469212167) (lf 828753601639006240) (lf 1122439)) (node (lf 125355869642914) (lf 954857686116761644) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 1117018059967332438) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 138001461477438) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 1035953267949748324) (lf 7010555475006696325162) (lf 1695919)) (node (lf 6936768500368374268044) (lf 126452293746740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1130485978969063432) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 7305649318299359805448) (lf 2105533) (lf 2105533))) (node (node (lf 10805764233) (lf 7822338307344378200092) (lf 10805764233) (lf 10805764233)) (node (lf 12819161239) (lf 1116998268757950528) (lf 12819161239) (lf 12819161239)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 6493992581253686394892) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 102261695397928) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 13690912844) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1103509462792863776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7010456384819777716246) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 792716002353086486) (lf 286731)) (node (lf 53330676293661) (lf 7114244136) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 13691240524) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 1103512761596231716) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155211) (lf 94567328989228) (lf 6494001601647080685604) (lf 1155211)) (node (lf 26940786663433) (lf 1116987273641803820) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 8456585306) (lf 51132458639373) (lf 51132458639373)) (node (lf 991349) (lf 134703462531140) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 85765396955164) (lf 7969885249331675054128) (lf 1204243)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 1130514566271811592) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 8560081958509419560968) (lf 3219847) (lf 3219847))) (node (node (lf 972878685320429704) (lf 1008892084881113116) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105016045559979) (lf 112163608428616) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 1130500273559961622) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 891813890684928012) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3473779) (lf 909809593067536406) (lf 1335435)) (node (lf 123708011454609) (lf 16643981352) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528773) (lf 123159530176596) (lf 4899528773) (lf 4899528773)) (node (lf 7315742797) (lf 1130531060959739942) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552966797) (lf 12483387450) (lf 855785095276511268) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 112155958018100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184724396507152) (lf 125352782151780) (lf 184724396507152) (lf 184724396507152)) (node (lf 2039929) (lf 1044953869060997208) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 9150359765465805717532) (lf 1071984267011932264) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 9150611983537613340730) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584816600607743361050) (lf 1103472078054785036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 1008892086894460956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956079) (lf 13422510152) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 720657308803399700) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 828753601236353050) (lf 9463472261)) (node (lf 15235113123) (lf 7527172396562072010796) (lf 15235113123) (lf 15235113123)) (node (lf 7047159881) (lf 125351037190230) (lf 7047159881) (lf 7047159881)) (node (lf 131407076245678) (lf 1130507971886301232) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 1106006) (lf 909828290939273254) (lf 1187975)) (node (lf 26941055082509) (lf 136347495612468) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 137999716098084) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056379) (lf 6051225685288554807304) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 7527136358968959959068) (lf 8560262138778398425162) (lf 1237015)) (node (lf 1387172460461703188) (lf 954868681233039424) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832803997) (lf 1103512759985618956) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 1035922479140667432) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 954875277229064268) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 1130494776672829472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 101165002424340) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 792721499911225376) (lf 1122313)) (node (lf 125355869642884) (lf 1008900880974135340) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328519691929477130) (lf 868438) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2056437) (lf 138002266783818) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 1117018061242564708) (lf 8560081977201117233194) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 16643981364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839052823) (lf 1103472077786349576) (lf 5839052823) (lf 5839052823)) (node (lf 1941725) (lf 6494001586253917896712) (lf 1941725) (lf 1941725))) (node (node (lf 14563860617) (lf 8412634117704157593628) (lf 14563860617) (lf 14563860617)) (node (lf 1107989974287270038) (lf 9150593972437638709312) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 794657) (lf 1130507970007253012) (lf 794657) (lf 794657)) (node (lf 3326241) (lf 7305658327697637818380) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 1116998268757737512) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 1035940071327088716) (lf 6644392003) (lf 6644392003)) (node (lf 57731273498665) (lf 1130496975964553252) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 828750302432985110) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 8781442895090918227990) (lf 548899)) (node (lf 10625756967207516225552) (lf 8456454184) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821732469624815622) (lf 116555346788436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930564976683) (lf 1103478676869480486) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 125353654517812) (lf 8560036937906308562980) (lf 1155085)) (node (lf 57727649128485) (lf 102260353220660) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464460) (lf 1026943867457142880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2040053) (lf 134706147213380) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 954848888546983964) (lf 8781623053369664536624) (lf 3422740499)) (node (lf 12819226791) (lf 102261695627322) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930377) (lf 1130531058946473992) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 1044936277747367944) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 85770363387932) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 8412670170690432434248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 1130507970141470742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 972854491232108556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3424633) (lf 7453376400973216923670) (lf 1597603)) (node (lf 2885984291) (lf 11543150636) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 125358553464916) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 138001058709546) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582794) (lf 1035933476740448320) (lf 8560199067492894195748) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 116554273030196) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 15435907174) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 1130534363923857512) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801187861) (lf 85767947190300) (lf 7969885257028256448574) (lf 46732801187861)) (node (lf 864788446912544912) (lf 12483117114) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869901) (lf 1103475376589717516) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1035913684658733084) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 9150593976835685220424) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029808365639) (lf 1130500273828397082) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 6493992585651732906004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 9060024331) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 29140078370853) (lf 109962706092076) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 8456454230) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007735) (lf 1130512369932877872) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 123154631229530) (lf 891803990382641190) (lf 1302667)) (node (lf 97318390292645) (lf 737332) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 138001460928574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 7305631303900850290696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1252047977422446598) (lf 105563585773596) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12416606359) (lf 105559156768832) (lf 12416606359) (lf 12416606359)) (node (lf 8523620439) (lf 1130491477332590612) (lf 8523620439) (lf 8523620439)) (node (lf 3244315) (lf 7453160222693544607756) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 94566456066088) (lf 121506840682637) (lf 121506840682637)) (node (lf 7121298999747529801888) (lf 954875278302806092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 138001058627616) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 972858889278619668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517800) (lf 101165807730720) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 94566456410156) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 113263389532298) (lf 136347898544214) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056439) (lf 134706147819630) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 15436177510) (lf 8781623050071129653290) (lf 3288473609)) (node (lf 3288719399) (lf 864793388808405050) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 1103475376321282056) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800687) (lf 7305658325498614562824) (lf 8523800687) (lf 8523800687))) (node (node (lf 14563942549) (lf 9150503880653881835548) (lf 14563942549) (lf 14563942549)) (node (lf 1581241) (lf 126456722931776) (lf 1581241) (lf 1581241)) (node (lf 123709823844512) (lf 1130514567077117972) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309863) (lf 7969759128750899150860) (lf 3309863) (lf 3309863))) (node (node (lf 253975) (lf 954875276826345512) (lf 253975) (lf 253975)) (node (lf 14161633475) (lf 112158642487372) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 134702523777060) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 7969714098252183502870) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1044936278686892054) (lf 1204357)) (node (lf 123708011454623) (lf 15301640232) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 1008922871206723668) (lf 127007083520195) (lf 127007083520195)) (node (lf 58830516477995) (lf 134701315031078) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 1138740) (lf 7969759141945038684196) (lf 81000833945388945089052676)) (node (lf 10920940888539839889416) (lf 12885426228) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1103509465343000646) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1026906483658653724) (lf 118759604551748) (lf 10403094675)) (node (lf 35737416622121) (lf 102261695660090) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454554312) (lf 1103463281961631756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 972852292208853000) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 85769021243420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 109957203279944) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076771388835266596) (lf 1130512368188047382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 8560262104693537964044) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 8781559988681230073878) (lf 1409359877)) (node (lf 11208532131) (lf 837764094731173932) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 1035944470984310868) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 13422362631) (lf 8781415882289246978086) (lf 253969)) (node (lf 837764100167843978) (lf 1117009263874179124) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 16643981418) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 7305541231908302716936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312403) (lf 10469408796) (lf 972886377069330500) (lf 10537312403)) (node (lf 3959857203) (lf 12483280954) (lf 3959857203) (lf 3959857203)) (node (lf 6510321693) (lf 134702523580428) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 10470015004) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 137999044608026) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 7969885237237047148570) (lf 73735)) (node (lf 55528894275589) (lf 8265060173910305767468) (lf 55528894275589) (lf 55528894275589)) (node (lf 118760746303624) (lf 1117015860944044118) (lf 118760746303624) (lf 118760746303624)) (node (lf 1007715) (lf 1103509463866605616) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 9329164378) (lf 8781541983078813581350) (lf 1433735)) (node (lf 95119232770189) (lf 15301640244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 1103458883646619656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056381) (lf 6493992579054663139336) (lf 2056381) (lf 2056381))) (node (node (lf 10805764245) (lf 900805693421453340) (lf 10805764245) (lf 10805764245)) (node (lf 16577405095) (lf 1116998268757917760) (lf 16577405095) (lf 16577405095)) (node (lf 8523571231) (lf 1130494775867523092) (lf 8523571231) (lf 8523571231)) (node (lf 3391773) (lf 828747003226963980) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 8456142888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933327044768) (lf 112156226535500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394310) (lf 1130512368859136032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260747) (lf 8781559987581718446100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13490004101) (lf 1105960) (lf 7969849211738563002400) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 123153758814298) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 1103490773108179006) (lf 2056419) (lf 2056419))) (node (node (lf 401425) (lf 1106026) (lf 909828291610361904) (lf 401425)) (node (lf 4228243499) (lf 864793391492759610) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 134702523547656) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 7010528434717234380808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458889) (lf 8265096193911231774748) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 1153045214430691488) (lf 1130534358286712852) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522857) (lf 7010555458514021908492) (lf 3522857) (lf 3522857))) (node (node (lf 12819112095) (lf 1026932871938015272) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 1008918475173527628) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835916005) (lf 134701180813348) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x904160522782761b3c06880d307860cbc73283c501aa033416186df0db2029c081810108ee37a41f08d1b1d5647d41ac805f011a38c417b828f23d5489623e91a71d463a641f2842f2441488e42087cca44301940f980cb0e6a1ce438587130fca1f4425485530825487e4218736a43b07fc367830d07a60f0a09dc13b1cf10a9608a806101161b3c90580cb054a0a9c59d819f163e1d4c2aa921b8e1648663b28212a4170454030920aa3b71b7c36c86cf23b5485e36783c3078a48561089213819647b43b252118d9e483e04881b0a3c7478c0dd808f1aa147de341867700d201ac1b8413b8d9e47dc900813b1cca0f3c1e180d106614816385871f00e5480636781ff07a20f0a09dc26f1c8e04ec1628e11058e354402b808f05ea47dc3678de923ea482468d9205036e02c406881b106b60d646e48dab1c62045411c9200a40b017c07d91f505ea022c9028205040636ac6e4920d822a032c905c7350e6e1ce4385870f0e261d943aa874b042606842a98152a40b0bd436783c306b20f149028e30a413015c04786df0dba040413280b1006605e40ee920784062962902c28f01f647d4108876b0e2a1e6419551f781a603641378e4702760c3473282c51c220b1c6a8805701620c5c718823905e6038c1ad91f71b55480e03182770ee21c2c38f80f723ea48040028072a3ef015c132803314b237240f7811523ee48040bc8d1aa403018c147815104ee47f63a688230ee947de6e4811503de018c36f86dd1afe07740bf8d1b007e0a3c07b8a6d82a201cc444c7470fbf210438f47438ece1c764218742827704ec73c83cf1cca271c38e82671c220a241ac8e30827704ec36787df078504ee09d91f723f91f7e4e3871d062e0c347188e650512099c708413b911204ec0688205040607fc6d58dc9022a1f7c75591a71d4613bc53651fd840a080c6d58dc90a563aac8d391fd1d4547fe1e78e78a3fb13bc53b426f8d9e024c13751fba3f64766087811523b147ee03086cf07860bcc18b81591c621d3c11c827723f31c5c3bb51f78dba1b640ff855b0aaa15ec537481f9092207a8f8c77701961c5c39e51ef8d9e47ba137c313057904ee09d8dc903de4752133c267004209ba09dd1f51bd2079406180bf0e3a2a0c3678091036206d40e681b7039e007c019810f1afe3544022809d0e5a1cbc38787130f2a1d148f882691c22096c09d51f1a3ea37a40f280c9017e1b3c8f883c3078a0f4c1928e64a3eb079436781e703d237246d5809123dd031e06480c723e708e413b51f183ca03648f851d5a3aa36aa8f8c6cf03ee07cc6d58dc923df04940da51ed90821cd28f5c0ff23d30c948f3c79323cb1c2c39a80ca8fbf37246f491e301121b7c36e852b125206840ef81dd0eb2015405a871508fa1f7c23583e71d31478e0db81b9037635fc6a891dd80aa02c252bcea3234e3aaa4e3c9d71392156c4e3471d94ae1b6433b866f0e3a0dec35e471d94ae1c7435c8e7894af2a2c52b8a92a3b7034c0848cdd87c20f0a52bc3ab0d8a1c7427985e9152a1a7437f915d0d611c7636d867f0cde16948ed871d19ba17fc52b8eb30db619fc33791dd1d4601b421385ab23c3008c8efc03704c947762188e98a3b71c7454951d994b2372266eca8b0c0a2a4a422c8450dad2a2e36d867f0cde169238ed1d50e3929c636e86810cde136252cc6cf102f02440da471da3ae3acc33f8677075636ac38e8eb70bc2139453885f3138d1c766d58eb319ba1b142f4915f1522476452c86011516161c34f86b310661c7440b85c109ce29da8ecceb309fe29da8afc69d22bd475e1ac8e78a3ab0d6c73c51d38d36153426c51c3a3861eaa8e8c24904961a2a8e7c6970a22180c35d51bfa37e1eaa8e6c835239721243d0471b906e1c6c3dd83c8a3931c2c3f284aaa38f1aac34b870306f21afa8e2c24500711ede38e87b6a38721543cf51938dae464c3d147ff8d1e1ad23f9c8390fe51d763ff88550eb9470642a87fea37f215441951bd90721e8a8ddc3a70de946e618982b8a36f0c4415d51b58a9a46ce31c8490897712dc25d840700321f0c4208708a3631a642d286ef09b146be34984f7096a13428d6c243048246828d5c3972342024c1208313057546a612082dd057111ce1f88472a34f025424e83f108f51b0e38086c2a34b0c9c8d1c77110821e4a1cdc6cf07420e6a8d0c6cf07351ebe17c8329076a1e4c42087aea33f01b434585d7085546761d286f4a33701b421151998fa6465e411874c8ba310942e3c5c70ba21a2a8cac0db01c200e2407c6d7101e464e41c884a848b090c122868aa32301b424e8422a31f01b435d86a90855463638186c2a3171aa436051898a92126a8c3c6cf1675461603381090105460e085918187aa0ce28bfc8410fc945f6187865288e7025424e8472a2f71b6436e857ea2f314ac68751778dae0f2442388490f7145d62a886f4a2e721544225171848e0ae2312c6cb0c5e119c312516f8d1e1acc2ce916d906a2036424880ca2d70b4436b878f105221328b4c5490de9459e344867b0402080c1b751658d9614dc233852ea2c7048c09681dca2c31a3c34e86c70bc6179c2f4863f22bf1acc37f915d9066214e42a8852a2b704b40d75157a2ae456661784f918b9455e27e85031831455634785fb0a0e1ada8a9c4bd097e00e2358c68f0d61) (ReplayFast.packedGroup 6 0x1ce4389877304f94a664218782a52f018c93d529583362cca949ce271a1e49ec07b91a4a5231cd4420872aa51f023c02780b0a51b05840ee47198fae1c5e06587190e7d1c2e3b887770e161c5c38f87d524a14a2e38992898e72032a943c0ff05f61b3c9278db51c7a33e46438b3303364a1606587350e721c2c389871f0fa249469288076a507032c20a8739250320c43e8527f80c60194712527d84660b0293dc23904f149e6341867706e149de1f484ef083549d62df8414a4e72964189927180660b02937c0630d9e09dc8f982331c6a49b618982c0a4d748ec6e952699cb2469c72b52678c3a0fa42958470a3df02448f74e4b95122a343208a94854b0a94915826f06b2392c71b52598e960542913c10f022a481c6da4e4ba2f60d6418b86df0db21b3c0458e4b24b20f841e1836703ca080c9135265822a497292cce4b22f60a941ac83170d9e07fc1e1836724b23502931ca29055227a2930c073000a054292ccd9324b207bc03080f1058e0f14180808b24a949666dd822324211e5642187949c970d6472542a586b20c5c8bd82a503ca081410181ff24b1497e92980caa4bb480c065525b90621d2a92cc08f23aa493c9138e4aa4af13bc6c9522785f6364c6eb8dbb00c2045407d8151244e494e3a588310e71480e38a873a854b0c5c152808f23aa45ec36f86d90d9e0f0c1e283e106ce48ec90182c3249e494c7258d9300c20bec07f925581961cf4194879b8e2e1e6a929cd9303de36ea928c0090829493e044808b1b69480e11f8cdd80ae0992152c317011e47548bd86df0db21b3c15283c3078a0d641b383e1247633749018e371b26392c6dd830103de022403091eaa49736d40f78d8aa407392c9018df8a48f023c0e991dca4070b1471b51f590821d1a66ec35919ba013c8fa42a58dbe1b6c18b808f23aa0ba48bd867f0cde03440f28205040607fc8ff808b0602491c901835923ae013c05881b70b5636ec92582c5054a493607e8dd2a4972a0c924c25b146d0a961628dd3054a363a923cdf51b0e36c46e680fb241a023c0db81b9016201546ad5203a2f60c5c04791d523fe0c0404581ff040608140f280d10dbe1b6c17492031ba636dc6c7924719fa013c05881b701fa4836030920ca48f018402080f5248b01cc921c0cb23db47b438f5203a2f60c5c04791d523fe08140f282c506b203fc901524189de0562901c3010116480c3c9870b0e6a489e6c980610195480e1808326a3ff0d6471b475990461d6266ec6df0db60c5c04791d505d21b6436783c306b233741f08223016147d66fc91d79c960a546804cdd8dbe1b6436780d102063372700ce0119e210d470249cf93a2275c32089cea3ab1b3c12382c0a2f7475c09d4e79878a084209dd1d51c2247fc91386dd0d0219bc718813b05160a241468d1b1cf2399475b8067009e020c90e845908b605b40bc8de91d323a8c75984d91b5635fc8bd84e70ae61334609413ba3aa3844718823500c604ec16186df0db61b3c90180bf019207948fa8de9243a399417483130786482e1e291a2a40738c49018e65241604ec8ff82d91c8e0bf40458063247f032c91cc739246f1c4c3b991f2a417480c732921d01fa37a238ac7150e9a0542901d1d51c2238c411a91ff011e04ec36f86db0d9e0c741748313058200cc9038dc9011247ec07d8de9240239e28fdc2f700c6476606587390e261dcc13b51d5a3fe04ec16f82e31c8e399404582f523aa0794102820303fe36ac6e48de900c203ec06587390e261dcc8eb8e3123e603ec1478d1b1cf2480c90551d5a3fe04ec1718e6505be391c17a808b05861b3c8ec81b72422372491c91d5062e0f0c1b383c51b5601840f791eaa3ab48e48ec81b7242237248ff813b05be391c73c91d51bd20f441ad8dab030607bc8fd84e51d65475691b91d51a351f7e3ef8770a46f47640db9211246e372291cd1d9036e48446e491ff02760b8c73291d71c620a3c68d92379cf2480e0bf81791bd206e46bf51d9a3fe04ec1718e65246e346c8ec828f23ae38c28ecd1ff240637a491d8dc9246e346c02f813b05c6399416f8e4705ea48e438587470ee247cc71883671b56476491ec1ef02a148e68ff813b05c6399491b8d1b01ee017c9018de905be391c17a82c30d9e1a0c33b871f0f2601cc91c8325007e0f146bf83c302ea0c5c1b8523b839e484291cc05f02be01cc01f8d7ea46f480c6f4817f1cf148b6300826aa40747fc09d82e31cca47d407d922d062e38c403192031a3639e41ad81851b563acc8ec81510e8e1c2c3b292358ada084a901d22d062e475671891ff02760b8c732828f05be391c11c82f5240647528d1c325234609da919c8410ee148b610491ff02760b8c36f86d90d9e0f0c1bb83e0a3ff48b406b91fea45b354409d922b243a37a407780870dbe1b749168e4723fe08141018dab1b92077c0dd811500c247d490580cb02a21d1c3a4870b0e1e1d943aa82130342067c2aa82ab137547fe09d922b061a1b3c8ff83c2a463210c3aa522d9aa204ec915921d1bd203bc8fa830d010e0b0c36782d7058238440198037008e481c6e481bb013a1cac3858753245a0f0c072820508f636ac7558115245f14ac0d0522d827647fc915c6df0db61b3c17682f101260c4c914522782761b7c36d86cf019a034406983c3065e489c17682f12453)) (q (ReplayFast.packedGroup 6 0xca636286cf127a25544dd894b067e0eb496f420b8dbe1b7409881dd1b5e36ec1bb8a290d8a1b3c105893d12aa252c1e3886d1b7a0a241ac8db2841736bc07d86df0dba04c40ee8dbb06ee19bc3408a89011e0ca426d8b4f078e083c1058dbd06b20d6c6d98d810312018c9688067009e04043a3808301662104216847d262f1f942584b4f969e2a72194c131151236bc07d8dbb145205c40c28d81124e33a403092d1052a0a3c3a38db11b66210402b8359047e1e4c6de826505f20f1c1618328969f04dc5a7529d811e0414171929ca62b48746db5313a5ee1eea38bc7170fdd4c46123831105814c3e6d9828f1b6d4c3621a8dbea6171bf46d553098d664c1e36b88351092211a982c8290ef947b606591ed00e94c0e36f86d902c64c060af83daa5ff19446d552fd8d3a1aca97dc1ff243a481c91d8033003e48ac13252f98ada13942bc8c5a95ab4af470c480190922002565cad50ab62b2a97bc839106d4bd639e80caa5e736f473a8d96a5e3487491552ef9b264bb673a8dba8fe321243f852eb8d2a0cfc1a752e988f63a0a973c2c11c714b963678a4115220eb452452e38d0619dc1ba52e1879e36ea96fc38b0f6f0f243db87aaa5b349ec966c5af0c95491e19f834ca3ef024436782bf057a00cc0718a58a3df08cc15f51eba5a236028edc2a307aa48ec3898d3d059637d28bcc1fb247539d610091ee948b02443678a449c970244367803d007e350c6b78a45823e07440d9486b8206491a191c32313a51c3e6da861d1b850c8e18e8323054a45ec38791f71c360a2414782911bf2340473a886b138f034408391da90d7014c33f86770106116472543238e1e0c7436f86830cee1b64367831b06460f0c1f089c706e221ac70d828f02ce34024e4d17919d121ae13783230cee1a0c18d86cf0e1e271c1b891ef249e4ac41e183c513ae2724435855f23d5271e18d870f06ce19342ed8d931cda13bc539432386361c3c137831d0dbe1b6407281e5040608140ff8655249e0f8493c85db148a39b44e3831f0646364c6dd84ef256704549604a45949a291c2ad8a44a5630bd417b8e14a44f018471e922703ee4902949c2951bd9492e080928ea4130c6c3284a79823e481a387c31d0e1e29e495e51dd847e09928e1c0d101ae4772544ca892386348c0dc8d28a38707040dd8d549513355c6d781bf1a591c56367871490db1a54436470f8e1e29e618d86cf0e2a0c6c4e7c0e50ca11c561bb83c28e1f1c540bf870f0e2a470c0f291ef139e45ec138826f0cfe19dc3ca861d152a19044e891a70bce2a224e8cde103d236824e7c7150e1e07943678a7913a22904144819b139e470e0bf816d124d273e3678a4107561b1452c8033003e09946678a3510db0cfc8e147158e1e1c5453c855f15211c5638781e522f60bdc138806304de19fc33b87150f2a18741ad892714b200cc00f8265259e21b2493d2b11b02079c6c1479583ca37440f381e91b6a47bc6c547158e1e030c05f917b04de0d6c90080d901ce1c549258cf9051e1e5238ac2f704e2018c33f86770c3a1c54147886d939e16bc2f391a725251c560f28ce71a1e07bc23d8ce9006a2962387c2f700c609bc1ad886d051e1c3c0bf817519ce33e4671808b022205443a6882301fe4b32387c86d051e09bc07f87150e1e33e238ac86d051203fc1ad82f700c609bc0bc89271bde361c6ad808b02221c54966492784de249c0458087241234e2493c053030a19bc36e868102f2136c95980ff06b60bdc03186df0d9e482413281e3005e00cc0d992cd10461d349688da51aa6366c2668d250382249a968c151022a04446aa52cd80c64b2e39d80caa56721b414480ff051e0c741ad806304de1b7c36e86cf1b06374467692cb1b9a022c0bc8d57022205443a3920904ca210469681e3005e00cc3958045036602740df8dae90db45ec17b827100c619fc33b89cf13a221b42f391a725424b4495980fb02fe18746f052ad855e487e065921f0f051e0642087808e274b349568d388e1f018c8bd82fb0116032c39c87130ee61cdc387878304720abc30e92d92589392e2f38e4aa5bb38fc8d38e3ca47f018c17d923ea3f7024c18986cf058208cc8fd52db84724b662df827ea5af20c43b952d582a2362a969c0f701e23382968c0f72566187468752cf85120a3c67852cd859e0b1c6f752cb8dbe1b7400f804f00a60144903922b1a5a077c6e68d571b5e06fc167828912194b263b492c790621c8a962cd0f234e3432955c063051e4aaa95ec35b054a49cc95e917b1b124b140f281e903de373c6d992010122296491d80e7062600d49158d351c2a11ec1638e270c3a2a32939c6cf010a02240458db31c2a080c93952bd81f64af46e752c5854a3624030917b05f6032c39c87130e964ae4961c06102a14b0603092bf8196494c0ac52bd81ee05fc67a52b9821e045495c52bb81fe032a8e1c34d23860e2a95cd2071b654ade07d80f719d94ad634a834d239a1aca959c26f01f603dc6e8817f19f11e56137820314b2047c6b19211036e0bec91d8d39008a02743ca872ca56307a40f78daea55f1e0c3cac795064d4ab61628d30a55700fc03952a98f420d32953c6830cee48041b852a59c4e16fc74d52a390861cb2950d1e7064d4a7e6d98dc30b7e469c6e051738cd61b5c8b9882aa53b015c058529b8196) (q (ReplayFast.packedGroup 6 0x1b3c6fa8e35012648a296fd2df1b912a761208a9c95f715bc57d52f98fca12ba96fc3851c8d4b4623d8e588f8f20c43e352a984820bb28edc7b50fad475e17981051ab6385417f8e1d22ff0f3c19c4d5b811e1b3c16c82bc999f0c3c3284cafa522032a5bdc05705be2dc6120826496731cdc0654afb819612bc8bf873495d738d41c28e4e9597024c3d54a9d8d9e024c16b82be952301648ee4a3580be03b451a4a8b807a00fc6ad8d23253a359a51ac09d00ea20de963872e8f6f04540a847a3870a0ab23bec10b0ef91e8636782030f3f0c341e1477d9cea1a0c33b921d127a0dd2194c0e306511c5604582ac8313082c0c48a910e2a20e4545826a8e2b082c3d1879f0f6e1c545b8868f0d9e17a435a883510921e845749247166d1c5673a80910dbe1a0c33b86db03f648ec9788a3506dd1ad634792fc83131edc1058091031207ec52c923b0066475a0c4c7a3199e082c73a8d870f6e1e7c0488a2900be01bc36f86830cee1b6c5b88a791b9a1a7407a81e90e2a0dd413887ab05de0ba4522831d0312356c279803f02221ad40a8883b0e8e20a4420877d0e3e0a742fd80748e2b1b7c36d82030e2a0c4c18682e88f6f1e7c3d1820b145201bc56587b7106e29e41bb8a9d06b2080c38a8ded061a0a3c6fa4a9da3ee37bc6678e750d0619dc36783751bfa4b940d88df505360c8497e8afb153a20d41c08849255106c604886df0dba1b3c185833101a204140d88a59023e078a41bc20b1cea1e8c56591f7012228a434186770d9e07ec0d8923b1bf2088c1108aeb06ea37f49728713106e37d2575d21d06b237d41478dec8f6f2b2c3d18df904162dc404886cf03f606c43cf8a290d8a0dec1118b7b16721edc5754acb841620e41328a919cea1a0c33b8033047e481c1ba4a8f86420f3241cc0910dbe1b74367801f00b2015c0d981b503f6078a3cfcaed04161e7c0fd8a59006648ec3678b3b0f4639d404886830cee20e454891d7151e4bec1b74a8f8dbe1a0c33b86c50db621b41d58a3586ea1eac176810b07aa24f241cc1fb14b2007c019923b1cea1a0c33b82c323ee09943898df5243a042c1b7837506ee20de18583308f47082c0488a2904a61e8c3cf81fb14b248ec01991d715da095c54847a3951e1a3c5148299052a082c03786cf25fa20dc41c87bb146a1e8c53c837715322a74524c3ad079128d65148299151e1a3c97e883710721eec14a8253041639d4048806f041207ec6578a59247600cc8eb91f7146a095c1e68a9d23b60f5471a4a358416024412981fb2476296401991d70d9e01bc5148e75195e1b1451a8a410f6e0ddc5244a8f9452094c1058e75012201bc36286cf16e207ec52c923b006632bc565825723ae2a445208a8f0f6e0de452451d78dbe1b6c36782f105de330e18482c095972b2c5764caf8d0619dc1b7921d23ad2dc6105806f16e229e41bd8aea96e31e7c105806f14f20dec1bb8a290d8a1b3c5bd8b390f6f0eb43db47a394520a6434a820b00de29e43cf92fd106e20e43dd825b052a094c1bb866f0cfe1b6c36787a307920eb42d58b2a8f571b3c98847a38cde19fc36d85ab16e11e7e105806f14f20dec1bb8e7514521b3c59d8b7d15da330c34a833f195e1e7c1a7834d02620a5414c8189079a13cc3df86b70f8220fa3cfccaf0d8a28a4105806f14f21b3c59d837716fa2bb41bd8cc30f6e0cfc34a8e750dbe1b6c3d4879f0f461f0442a8839107e1eac3dd838d079a0a8c18e829b06421adc97284f305da29140c44caf8d8a28a4105806f14f21b3c59d837716fa2bb41bd8cc30f6e39d4341867725a20dd4138833f0d2a19bc33f86db078e4b7c1a687a510521df414e85e90bee169465752df8d8a28a4105806f14f21b3c59d837716fa2bb41bd8cc30f6e39d4341867725a20dd419f86df0db6094c14c825725ca4b7c42a87ab071a0a8c17482ef020a24f296fc6950f3e20cc1a786b7026213cc0c447b7867e21b41c582950f6d4b4636283ab06b2080c4368715052a0a2c1868e1894f339d43418677030e29e41b74d558ca237a23d6c8490f592d6e02f80f503d208440a88b25a4b61da2194c0d10671082e1058d55065205d46dd43298416355419492d119d10ca6514820b1aaa2c946d78db7051e36ec6d9837702fa058c1ac8d811b7a0ca41e38b5aa5a305e46dd4b25964a4b8459286830cee4b441bb836ea5a32c9410593031aa94756085833899471fbc5b5c7b50e652c96592820b1aaa05f46dd4b25964a371436e86d90d9e48741868daf0786081497c8d80964b082c6aa86830cee36f4592893d06da058c9714b259b8a1b7436c86cf021636bc2bf8573164a328c1d68b6a951336c43c3c10505c60cc2194c4e51b89082e51481311b760ddc105816902fe060c6c08ce91b8a018401f83291b7a4b8c0fa92d10e8e210438f87871b6e042c49ec30b06711e1e07b8075089636fa194c359243a4c3a105cdbb1b5e082c0f5892706b636f2105c20b1b6e1b7c36e813103ba36ec1bb832915124a746d88105011e24f46de92df06ba0c2c6c091d5066201849688db5249e0b0c3a682ff046e208c3c352df9b7628a46d992e305162d3e0b68ce8927b082c6db86df0dba04c40ee8dbb06ee0ca4544929d1b6204141ac835b061a36cc6c0833100c608d496882c305b21d346da924f10460bf43c3c787055d) (ReplayFast.packedGroup 6 0x48a454487471aaa376c73c828f1cce393c1ea92729cf3045c6aa8dbd1cf22a2293cc30500be03dc065873510821e4c1954d5581c6053c3a38a89022e4a9c6d78d5501a2038c1478dd722fe374a939c0d101c60ce47275261884a10b403b482d909220b43354e79a3ae079402f8e7924e609da73cc0e501c60c1473c4d5595121d1c0a780e501c64a9c93083051aa9498602f81e524c249ce3bb88050e9e1eda914c3ab06e92a263a3814f01c61a0c33b8dcf254e0dd23abc55b15ed1d1e544875725ce1d1c95c9273022e36cc07a81e501ca038c02f87b716b61d340dd88231a6a1cec6ad80cb1c2a0c049954a89a5ce1d5c3a3814f01ca038c70c92790ca24af23a3c11703ca49f43a38db71b760f3c544474783ca49f407a805f011204543db8b5b0e8e1d340db81bb1082208c544871f0e764cc491483cf265d4cc602f828b008201ca997cd41253a37e2973c14f25c5490e07280e30ca148be921807aa3af038c06b86cf046608e49734757878a03d408b81e501a2038c02f8757151236cc04487b70e8e1d3442088230e561c7c39d80cb265e37b40208073052a386470d833123ae0b0c9178d34a65f03d406880d700be4cbc039803b007a34d494e80b11c320b7c958532f822e36cc04483c501ea0344071831f1c324a741988d3505864c3e01e922e9513045c0f280d101c649f454483391b6d2a260f2927d151203d402f80890f6e1d1c3a6884110461c7c39d83291a7a48a401e828b00e549f607a828f05ee29b292cc5af0ca948be0dd809ca3bf391c54e8e10951303d40f280d101c6017c54480890f6e1d1c3a6884110461c7c39d877523be0a3c14583392453079407192591be9380632a8e648eaf0f1410481170dbe1b740ef92291512022436f86dd0412045c0ef805f03ca2a243db874b10621d5c08a81b7245e38028efc0f503ca0394071805f14da01cc17b82fd060a001c0208df504f6356c2d786551c8d2a2607a811703ca038c5448a6d05ee0bf46db8d5b1b692a2608b80e3051e0a2c5444e01822e079402f8e0110461d343db81571b86469c2778dc09c03082407a872523be3802544ca891b6d477e3ba873b0dbe1b74104811703be03d40f280e501c6035c02f86cf0086477c23b80af057a38ec92cc2fd0195477e020800701c6382492c828f23bd496607a81e501ca038c02f8a6d04f60c0c18285af1d06195409d4e018dbe1b7408b81df03ba038c02f806f00e601d4147828b1c0238248efc7871cb1380602a80e501ae469c23b847b1c0202bc8ef5229822e06dc07a81e500be36cc04481150f6e1d1c3a5884110621c7c3ab81a10a56389c8d38e251c4236a621d804300e9045e34186771cea080c1ba8da903f62b2c08b82a78dba1b64045808d1ba24b74277857b0ade233208bcacb1b5207ec10181e500be0a9c71c8dd101ea48a40658739022e20c40029258a4532b2c07280e3060e194472341179b5207ec5658dd101ea080c71c81e501a2038c06b805f0d9e1cd439c884110621cac3b2874b02a248a408783c5078e06cc71a81b70662045c161809c854f03e46d4820303ca017c15380051c96054417f925e854f03e46d4820303ca039407180dd01ae017c36782a7036600cc01a810f08f605443a688230e761f4c06582ff06020a1c7418e8d0b5e176c93b8e80854f07ec03782a724fa080c1539155036e36a40c9818903f6079402f80cb0e6a1ce439d8117108220c4411932f0eca1d2c3d882c70552055c6e98e4f0426155c1dc515585fe0bd472742a7836e080c0f280e501c6017c15380f9022e032c17f83011cf3194474648398ade13bc58a41179b5207ec1018e7503ca017c34186770e6a1ce439d88411062208c38f87650e9601cc03a815102ae044408b8839261e084c2ab836f06f62b6464a8695069e47348aa48399a5a29146ab42a7836e2b2c0c9818903f6079402f809701da4cbc16182a70596032c39a88410eca39e411f883904c94cbe0768da90406079407280dd00be027451a872f0e5a10b441888430e961cdc0ab80cb09de0bfc1808e811d1a176c214532d8bb61952995c6511c614ca601e803f1a6a29146af532780be010c2268074a64b0c1c7235323878e0caa990c0e501ae017c0378e09234e11ec70283e309de38042095311886a10526d4ce750406365c9888d891596362c17f81fb1b0603d40f2805f0116032c39d88230f621ce441887d10e6a210438f93211b5236ac37e83b7078e4c746c752518b5e0a1a6d4c0e501c6017c32a85db263216bc6cf8da908824942990ce750406365c9888d891596362c17f81fb1b0603d40f2805f0116032c39d88230f624c846c783c705360edc6d486fd263236aa990ce750406365c9888d891596362c17f81fb1b0603d40f2805f0116032c39d88230f620394071931d25fd4c7e2b784aea63b079406880e30dfa0edc98dc3c506714c6607280e30b9e1952988c2031cea1a0c33b827106e949f607a92b71ba5498607180d70d9e47cc13b927d1ba129b602f9261100a1ddc13b8013000e29b2930c05f0e4e1d3c930530f8ed61d340f280d700be1b3c0a88157021e154c0d981b7042537366e88a9d1b9948a60f280d700be1b3c0a88211021e48a297ec2c3066134966ad8d24a45306dc0d94e7983ca034407186df0db60bbc6e68e7906611e2640287889beb)))) (q (q (ReplayFast.packedGroup 6 0x45c0de8acb249e079402f92431676032c39d88230f6208ec06880e306620f141d95285878a0cc292ac6cf16462c6c2958e6189de3682700c1bd1596045c6d4c18919ab1c3c6e444718c3a11c259dc2ff26491be639c88310fa20f8c01b805f086a494420a46139b5236fa296c47b1c7d14961ac8d9285934b1c3f4423d80be08f211dc1bd022e079407280e300be0b246db823b1c9e08141528d8f0caa4c6499681150b5e398472b8441047b13bc0a99199083108ee0de8acb059238d417f81171b6e0e1466a924f03ca0394071805f0d8a1b3c065873710861d543c187db0c26395c8d38e5908d24cb4732861d16762c7c15982b108da1be4292852d047a08ec30cc63722e511a617f8385002a005c0d284690565184e08b81bd1596493c1648e3505fe079402f80cb0e7220c43e880e501ae184c73084410c3210541f183e925a1186607280e30b5e16c470046138e76208c3d88117059236dc0de81e5263239945658e3505fe3552164c0e501c6194416444f180be4a12164c1bd15960a949399255022e493c0f280e501ae017c16484f11b9237a496f81fd1b56045406587370e72210c41887550fa206942958eab234e11ec75183e309de104c21a8e9889e3017c08b81bd24aa0a9456592730592493c0f280e501ae4af4278861d01961ce441887d10dfa184c6d78dc303fa469c23d8d811b820f8c277930d0825184e1c28117037a2b2c92781e500be032c39d88230f620ee2278d24f03ca1b146e88db519a607f40658d8b0e6e1ce439d8115108620c441187550e96200c275924125b913ae37e81150a56186430981a50342158c2b283830a7e13c42759172a57b493c0f2820b257a37440fe8d8b022a4b0437e84ef191e4b9e29592dca57b0e1437e918685932b2c92781e50d8a376c6de8cd71d1a38e40fe8d970196045439b88430eaa1e0c3ed92b90c3a14ac23883ed034211bc6478017034a0fbc2a286f7055e0e1c1649172a573079474191a71d0249f627792c0a4c706f45658e39022e493c07280d700be010411b8019055e0f8c30e92e8a4ab1b6436f8209037a03940718651054a0f7456586cf24aa498c5c08afd16f20aa472386fd1c71498e56586cf078e0c849318e38a4ab06f456580e501c619441529273022e079402f927d249e495293ec3c7022e36f40de8acb249e079402f80cb0e7249e44188d970e961eda93cc35d1ccd49ce8aa82f91c7106f607280e30ca206f28ecd24f1b6a08e46a94dcd9cc2173472b4747870a2c720dec747040a06f445ec8bd060a0c1c70e48bd9c620c0c74641bd81f21d1c0fe8205022e079407180d700be1b3c0de8e311b9237a4746808901961cd4420871f117a391c16082412662384245ec1171b9202240f2805f01961cdc42187830eaa039406880d7070a08e415682c323c6067c0d180150a563aac8d384771d4611f474c8435244106f607c874703fa08140f2805f0dbe1b646e683dd037a22f404480cb0e7220c43e8927323b2373c70e8e271c321bf493c51d981c649f48ec828f051637d293ec6d90dbe08140fe83dd01c6035c3678233046a475c1608df50dfa374471f9279878e14ac5b451d983ca017c04491d8917b1b6436f8747040a07f41ee811703ca36cc6de8daf1b6e1bf414783c7117a49e20dec747040a07f46e6811703ca022c0de8db31b7a36bc6db828f078e49e26e6c0f9022e079407280d700be37340c48db324fa493c6da870f019618748d3847b0e724a7c6e083e3106236fc3e89310a4fb045c0f280e501c6037406b805f0d9e0b046ad8a9d006e08cc6948db1010e00f414580cb1aa61cd42d785bf10823704930c71f24c1373607c874703fa079402f808901961cd4420871f037a49f46e793311b9949f607c81e500be0224065873910621f440de92730e76208c401873510821cac3a3820501c6035c36792b90dfa49f42958e3f057a356c161930f1a914ae604480e301ae1b3c71c82bd1ab60b0c9878d42a4fb079493ac56f0ac549ce07280e301ae017c367846508f600dc1f182c11c76385473c92dc837b03e40de4e798b7e4c420dec0d701ca1d1c10281fd03ca017c04480cb0e6e210c3aa87830fb61cec41187b1037a11ec1f191a70e7220c43e88e791b9e377c21d92749cf31d1c0fe86d90dba15ec06b80e5040a079402f808901961cdc42187550f061f6c39d88230f6206f423b847d234e1cd442087e50d9e39e437e8385245315bc5944e799d0215bc21d84a8837b02240f286c50d9e34946aa8e1d23ae335c741852b0c3a2c7c1578c8f08de11c41c386f70379355637e8385077134963678ddb1bc2332e1c28a898c3a14ac58f47478e8e045c0f280e301ae017c3678d811b1202245448ccb1b160b0401b82411b0e0a2c9218dab060a35546a980f701da34946c74d5581ca03742d785bf0856367a6a9d1f104f1332e3a380e501c64bfc3a38d8905fa2a2408b8d810112332c0f280e300be1b143678d531b4214ac30e8c8f163e1bdc37e83871b2e4a9c6c180f501961cdc42187550f061f6c157846f08e206f631b801507da0fbc8b981bd0341354e54481171b0202240f280e501ae017c8d3847b1b3e0f8c2df8d9b008610d420a87cf0fa2210c418870d0e720064065811301ea354c6c181751b252a2607180d70d9e08cc11c82c11b151d1e3418677029e) (ReplayFast.packedGroup 6 0xc0c14586550b5e354a933c385033637be2958089022e1b7436d8def1b37017c3678e3f01261eac18a80f91b35488618a86509bdf025424f847708f611f401b83e3093637bc8ffc0891c0303e421d92209bdf1b3c17982f901d20b040828e349b370b0421d8e2704820c0c70480cb0516010430cc739258e01da08bc0f9022d06f62778daa832f38e46c58e4709de1bf462b419589de2c4a08bc1bd022e03940718195032e37048d3932d1c01065e0ca8117037a2b2c92781e501ca038c02f81971b3607f40ff86f901961cdc39d884310461d543c187db10064a1499686190342499c6f74619a50a469c36292b924ea47fc08a81a5070a0e1c66b8e830c3a11c42378c8f002e0fb41f785450dee186415752759b5649d474652b98d8a334c71c92dd1b16391c37e84eb191d4a166cf8e3d1d0249d608a83850349499e0d081a3022a0e146cb520d801201d28ffcd971b4211a42384d9b837a2b2c6cd924301c603940ca86f922f60c048ff4d9ba48606f40ca8197022e2b2c92781e500be032c6cd835922f6499c90691a7022e06f4565924f03ca017c065873710861f6c39a88410e3e065c93a84711cdd49d607280dd00be0f8c0048423085a01d2933c1951cd948360de8acb1c6d366e39d882310061cdc42187db0f061d5492781e5040e366c0d181a1002a38441c28e811d1a469c2388e829c231cec41188031c72374493a8e469b37079406880d7036e366c70891e31d02376c8d381b903763a0c6b78d430c3a0154237847d0165478e3678e3b870a1bf45914e119bd23a348f183850586069400982ac9b3738e46e892bd1c8e1bf42b1820f26062da239fc73f0195065e0ca8117037a2b2c92781e501ca038c02f819703fe149437c92e701961cec41187b1248635545944d258a563682594c52b14ad1be637c82ff06023a049968e8c8df32b2c71c8e3d265a2cea11dcb3b1c75065e0cb81bd1596065497381170df2081c692917b0602493c0f2852b0476469c6f0920d1b4108ee0ca8117037a2b2c92781e51bbe48346cf4197833206dc08b81bd1596493c11d819503ca017c97386f9040e34948bd830101961ce4418874b0fa21cdc42187830a56065c8d38de11b4206e40dd8d771a924a748e182c31c21065e0cb819903ca1b7436c86cf1b3e4bfc2a9855b0af62ca2692c1bd022e081c1ac819501ca038c9968e6c8df306f40ca8acb25ce045c92781e500be0814292838505fe032c37c873710861d543c19243033e004c15682c3022e06f4565924f03ca017c065873b10461ec40ca823b01a2038c2958a570dfa4a141da46f9837a2b2c0ca92e7040a149417f8117249e079402f80cb0e76208c3d892430a4a0bfc1c2852b14ae1bf41da86f91bbe469c69246f98dba1b6436781b9041e2ca42bc817102ca35aa292ce81234e14ac7414195822e06f4565924f03ca017c92181951b9236d497483010195065629281950d9e2c8429292672486045c0de8acb249e079402f820722f61be406583011b3637be08a8d8a8a4b499c6f79243037a2b2c0ff8e391d1a4ae46cb84ef1d0618742958c50832b06549339243022e06f4565924f03ca017c98885250196081c990917a8a4b499c6f78117037a2b2c92781e50e6e210c3aa81a1022a14946cb5311a4ce490c08b81bd1596493c0f2805f033a1be46cd80ca9c7738e41808e8c9b3706f4565811703ca039406b805f040e45ec1808d8b09de14ac97f8e3f0e9a11ec41183e30fa6104c21a8e3a8df31ce4418874b03ca017c3db9267037a039407180dd01ae14ac6d0847b0df2366a933cdef2486045c0de8acb249e079402f82051c723a3418080cb0e6e210c3ed92b924ce3a0a95cc117037a2b2c92781e500be37bc9218e8d1c720c0406580e501c6037406b926388f61be473e41959bde490c08b81bd1596493c0cc819524c607f40ff8d971c723a34277830118a2187495c5263a486498c8bd8205037a2b2c98893218602362c2778c510c86315a988d263040a06f41ac81171596493c0f2805f01961ce4418874b1b264c2e27792fea4c706dc6f792430476045c0de8acb249e079402f8e391d1a376c18081b90376032c6b78d430e6e4a748e188431bfa0b0c386878324c5460e92786cf23062c8c0d281152615460e96f83851b161bf427785649bdf038c0f281bd022e2b2c927823b24862cec02f80cb25d237bc0fe83ab2305384608b81bd1596493c15682b1046e384430e9320a3071a0c33b918306dd4ba692181bd022e039407180dd01ae380423d86f91b7d37be08b81bd1596493c0f2805f24862cec065873b1046200c6f78e471ba24ba493ac6fd24e937be6f78117037a2b2c92781e500be490c59d80cb0e6e210c3c18755047603440718385033e004c15682c306694ba608b81bd1596493c0f2805f24862cec065873510821f9407280d71ba210ec295856f1c7e12a423e8476a57b37440dc8d629bdf4ba408b81bd1596493c0f2805f24862cec065873710861e0c3aa8def070a069400982ad05864af26f7c1b7022e06f4565924f03ca017c9218b3b01961cd4420871f0476374421d81bb1a724a746f7804100e94ba60de8acb022e493c9218b3b03ca017c065819904761cec41187b125d14c3e23e84a8a5ff017c0a952e9837a2b2c59d81e501a2038c98d83b2a5a303440718334a57b)) (q (ReplayFast.packedGroup 6 0x7cc180805f0196066458d882e8a53469c08b86cf0a523a041e183cf1cd92c6e39a88410eca045c58d82159d02085490e856f1bbd20be08b86cf1c3a20bc1e14b1b8e7a20144128301257908563678e81078648741e282151bbd2c5e0ce852309e216ee0f980890d9e0e1499785ba8c87041424d45bb81f20bfc02f80cb0e6a1ce439d88411062208c3f287d10f62469c7518529077114b6296847a8a53017c21d80950ab6155420984a907c611f423c44f1833a07cc04481170d9e13c42db852915964b9c71c831707860a9407c8367078a48746c58dd1022a13bc5ad92c103322c5c3218b1a8a53067427885b703e6022429485bb05e60c4c18485251c3a393c2df80f7051e480473e45bb8a52067427885b70a46045c36780f90b7622f417d830507863864417c3cf1c3516ee04a86cf058200dc23c847d057a07cc044805f01961cd442087e5105e155425645b7a2f63a32294c4f10a46469c0ce81f30112017c7238e151c720c1407c928b0e96489c6c5835b1c6d13c6291809509e2039c179847708f611f41f185b7159614a22dbc523012a13c4073847b006e0bcc36785b706120afc07c819d0a46469c04a847703e6022402f80cb0e6a210438f85bb0dfa20be36e86db0d9e126c0579321137d16ee02f8e311d46399474c828f008610d403b45b78a46025427880e708f60f8c23b847d05e614a68ff92e689e3067407c84f115964b9c294852b07072b2c72386fd0d9e0e0c59f43b595962cec98d83b487072b2c21d808903e6017c59d80cb0e7a2014412873510821f9472386fd19a61b141c186490b6e16ec335882f1052208466084ab0c5e189a278c19d075622f429191a7012a07cc04486cf244a1bf498882bd058200dc120847909e24c860cc8b3e9a6300f405044f188fa0b0c02f80cb0e6a210439580a309e202bc4df44f19a6a351c698843b0b7e0a2c27853118dfa067404481f3075622f402f80cb0e7a201441292e71c2a4af62df8648a44b025404486cf1c8e0b0401b922508f14986341867724a30dd491fc16906d93556065873d100a20943244cdb82d239ba2dec0d5067116e6755867f0cee1b3c2de4523833a14ac75585230a5207cc04480f91aaa16e471f93211d060c5c1868e271cb2191e147923e8b7b179c9528b348b7302240f980f900be0bcc065873d100a209406c8eab19b61b1436783130f560c247418e271cb21bf41478647167e192495083830b7a16e431891729aab14ac07c819d1d5607cc044805f257a498471f830101961ce439d883110461d2c3b987b11aaa4c449288e82a65f1bf459f532b8dba1b64367857b245237826aac301022e1b3c7138d551d064c941e14d55860207cc6aa526180be1b3c04987ab0582389c0148037046609041828e0901960a2c02087351aa621042d7926125494af629580f9033a3aac0f98089022e017c36784a3081a4af471f830101961ce44188773264214941e193251c4e0d64737532580be47cc1478e6f079e3962990c52b26233aac1c286fd0d9e2cfa95ec0db033a14ac75581f30112017c36787ab0582389c12083051c12032c1458041240a1cd292ac05f07d24952942c05f24ab10ec20a525186ce1edc6924e2181961ce441887d1082a38062d7864c9613017c9458b089bdf03dc0768d3c9613017c3e88773082a10d47108e5304720a3c13c419d833a0c6c17980e701b214ac58485251d0611dc23d847d07c647fa584c19d06320c3c17980e701b214ac0f98089161237bc8d3847708f611f41f192cd1c01186630c80caa40310d42784e0183e6022402f80f923fe389472b8239051e354a6f7c05f1cb2389c07c8239051e35269668d529613067418a80df0a5607cc6f7419d8ca206745848d490a5607cc04486dd0db21b3c250849f1d363a0c95e8d2524aa03e408a84ef0aaa4b0458a82f50af6487472c4d498a5607cc328808903261b7c36e86cf01b6127c7418e3f01f21eac1608e270482382414591fb1cb2356c90e8d491bc2077c0dd891096134ba470082ff250a14ac0f9819d0112017c692811501f2032c39a87370e72210442188310fca1d543c187d1033e194407c80db01c203542508e9b0876494458482ac9c0314ac0f980891c02480404a849f005611ea942c069033a480417f92e9250a1942981c0f900be10ec257855308314a16044852b01f207cc02f80cb0e7220c43e8873710861e0c3aa873510821f9438f806901b603542508e9b087649441568b09033e499e0028074a4a3017c1198017047210549288e26961306dc36e86db05862c2424880b696131b7436d86cf092e352404d8b090aaa12a2900c52b03e6022470092b91bdf37bc96e4e018d9e38fc04987ab0582366c1198241250914b601580e8833b14b4044819d012a127c23b847b08fa0f8c90082f3063638042925201a5d2067211ed2dd1b1610ec11e419d8a5a14ac981819d0332045c3678d251d060c6c1e183c516b637849008e6e8a5b14ac367838524ce00a4012802b01be0384160852ca60701a493393110a4a0c6c98153118a5601a493392bd012a127c23b847b08fa0f8c98182f323fd4c0e29592bd25d3127c32852bd9d060d6c73752678a56066c04486cf070a499c97380930f560c54160823304824a1495cc6cf01260c541608037093e11ea942c05f1d36389c70484a101f2) (q (ReplayFast.packedGroup 6 0x1cdc42187550e8e49d40b58eb29abf1cec41188030e6e210c3ed81f1033a02246af87aa884710b403683e3084538ae39b88430eaa1cd4420871f03e20674044805f1c5639f61c28e3ba4ce0692715c19d1b0e1eaa702cd871d45351e02f80cb0e6a210438f8077000e354a50bc1bd033a022402f86c501b6039c50b8cd71d0207cc8d384a11d0622f42db80cb0e6a1cdc42088430e561d543c187db16d6002400a801707da0fbc0d28d471c720e1c30e8c8f055e11bc37b8637090245ca6a3c6cf042a0af46a182c3090a02825b5c47108d638e424282151a852a2e8d38e8307ce39f250bc1bd033a022402f86cf03e22a2c45e80cb0e6e1cec42188230fb6200c50b91a71a8e33445b58e3b1abf1b7436d86fd0ac612942358bf725ba085424b4b6b837a017c0ce8a8b011207c445e80cb142e1cdc42187550e76208c40191a716d6351c216873910621dcc07083e3002e109c2d7827e99a31cdc42187830eaa07c40448a570f5611a46af4b6b83e202243628cd11c4e38c437e8c8f0ac615bc2b584eb16d6373a6a3c19d1a8e357c6c3c6fd1925357e39b88430fb60674044920d14ad159637e85649a8f1cd4420871f1abd285e0ce86cf1c4a3a8c37e8b23070a38f454e8e050516285a545c1f101ce036c04486cf093e128474d8e250606032c39a87371082210c39587550f061f6c545846b001211a471e8215057a351c16180a0951711fc74841bd833a022402f867f0cee103421d81bd199e22f42f38d871c3a16dc0f985bf0196322439a8739108220c43f287d1095e155c5454d87837a333c45e843b033a02240c9811700be1a0c33b81f101961cdc39c873b108620c441187550fa2200c5458d87021638ac04a847b005603a4184923f230538ae39c88310fa21cdc42187db0cee103433f85e7033a0224715928526064a942df846b08e2121470a82151a694c0e0ce8677081a19fc2f38e2b0e6e210c3ed80891d564836235847f1d3138ae1f484111d56366e37e8c889b0f333c39c88310fa21cd442087e50e3e1d1c21d8d5f250a16fc98f8dce8e8f1b6436e857b033a1b3c6f487ab0ade1d1a6afc05f24192a2e206841308320f8c1f492e7254a3aaa0dec43b081a0674044805f0cfe19dc0de8e1d03e62a2c2db88bd0bce16fc0658c890e6a1ce442088310fca1f44257855708312a2e073819d0112017c24f8e8307d22a2c59ace0124a92a2e3e787d1108620c43ed873908d6032c24282fd0faf350c10a8e38837b10ec18e808900be07c43eb88bd01961cd439c884110621c7c3e88d9b037a2a2c0af8075001200fc9428d7f0b7e357a545c19300be1b7c36e86830cee0db40b1807503ba010454541bd811207c402f80cb0e76208c401873710861d5407380db033a064c3679183037a2a7416084ef1b0e08cc59a8d889b371ce441887d10e6a210438f8beb8876017c98147d783e2022402f8beb0fae4c84065830309de138c5b5cd8902d638aa3ebc49f03e2039c06d843b0112017c367932d01960bfc1818d9b1c2a0fa410a82bd082634d416187d7090a2dac698532d80be1cdc39c884310621d543e8931108252fae24f81f1033a022402f86dd0db21b6c2bd932101960bfc1818d9b1c2a373c10a856f092e34d42428beaa643127c07387370e72210c41887550fa24c447009284a6371a0c33b817106d94c460f8819d011200541f481a5070a366a95ec67f0cee389495e8e56a61f032c39a8739108220c438f87d1260701d40048412924f064c0f3892706ce376a973c09508f54af62f3828f25172894514864114614a1e17d83051c3148a602f806f1c6a385414785bf250d4896035830b01d1480622384a8a3ff0c6499651df861619426e6c05f0b5e354c14782931b993a360f88089256539e606a80e70669356e18c8650966b017c2df828b1aa51eae39a88410e3e391c04987ab1c624cc48ef4b1b85f20c0c70c45bb80be1b3c7128e3d1cae024c18a82c1051e08cc13c45298d9e2cfc3208b368a4711e423e84aa89e3483420a43b98d9e2cda10ac3091ab5067607c84f1033a148c1dc85bb0b6e0c040f9808900be032c39a8739108220c43f287d1042a0a945848524842b067404481f309e2148c1dc85bb0b6e0c0402f80cb0e7220c43e8873510821f941858215234e1b7436c86cf0a523a34584c09500be2c22417c43b012a017c4174215811207cc18081990616017c065873510821d948d38117042a017c065873510821f9439c88310fa20254584c43b095e12ac2a9847d08260f8c23c482fa50a10641f18553261e11e21dcc0f9033a148c278882f077216dc04a80e708f60f8c17991a703e6022402f80cb0e7220c43e88b35061a2c6c58485bf15a92cd60ce85b700be149470e8e791cf90ee604a80e708f60f8c17991a703e6022402f838507722c5e07c80ca87730bcc0f986cf265e1cec41187b10e7220c43e8805f1d463a641dc84350ab6104a417c0f909e2067458b8523234e07cc044882f163602240f985b70602017c065873910621f4439a88410fca2cd42df9302966b387456acad51c352c6e2db8e250c8e395a417c19d011207cc2788b170b6e0c0402f80cb0e7220c43e8873510821f9433b8523234e19fc2f386dd0db21b3c294882f166a2c6c746ce81243a377c2bd9228963710ec2df931f1c3a48746e7482f8112) (ReplayFast.packedGroup 6 0x106435283eb22e51d1e0ce86cf1641148e71c8d871c8d05660f9849f07da2b2c073843b037a067402f86cf0a460d9c3a3815905ea1edc62882ab1625056621d808900be032c39c88310fa21d2c0ac87cd1cc11ede2778d8e8e8f103471f8d8b07d2489c277875123b6104a291c49f01ce06f4044805f0f6e127c1f68acb01ce06f4044805f1c7238d417c874687db10340ce867f0cee0fb42f38523166b07c42db89279926322c3208c868a4706f41f688df0112017c06585230e7220c43b9892702764b6c56a4927837a0fb446f852308760a8c0de88df033a249c59a8e1d23c638c259ac08900be032c39b88430eaa1cd4420871f033a064c1478d4700ee16fc00285b725be0692493ce4f23c6399246fc8bd250e04ea291c1bd01ce036c367819308760fb446f82c1006e1034044805f01961cd442087e5094610ec29148df881a19dc33f85e72452391a1f6c1f307d91be607380db0d9e0b0415e82330586468a1f6c1bd07da0a8c37c88a5a5620bf470c46f987da045c07386cf0df20f0c24f808900be032c39c88310ee61f349928e268f9b022402f80cb0e7220c43e88b3487db1b3c07386f9093e036c21d81bd0112017c1f682c10466090445288df05ee389c6f68041052a01dc38f88410f9a2cd246fc0e7037a022402f8e191cb237d41f48041051601dc38f88410f9a1c24209801909de138c0898d8f1cba05946b348a581ce036c367843b022e0f0c1e283ed057a0b0c24f805f01961ce441887d10ee6229432691e90b5e0a3c92a8e26914b039c06d8e191bea0a2c93743ed9c6a385417b83ec8df3127c07380db087606f4044805f0d9e229437c82c10482235c70e8e4f1bfa0bdc14780410c31235e0de808900be2c6c3a348a5893e039c0de808900be1ede8aa87479bae032a37cc0e7037a022471a8e391c2a0be41f6c28f1c02351a0dec1f303790e0e2b788d6837b0fb40de830b06ce0d641d5838315961edc75943ed8112017c1c181bd0616229437c80cb0e6e210c3ed8acb033a1b1436789270e8e0fb2452c383037a0c2c565806b033a022402f89270476032c39b88430fb61d1c71c85b708e23a0c04a92628e8f0e0c0de830b159601ac0ce8193022e1b3c3a3810b01d2229446f86fd25bd1d1e39d8823100606f4565819d0d9e1d1c37e8b230ac60e142b78dd0924f0e0c8ef81bc87df0ec457d4383837a2b2c1c183ab243a0d64493836707de1eac8bd87b78112017c71b830101961ce4418874b0f6e364a3d5c4a11cd9120e592821687df0e0c0de83670756487449383591596120c1f7917a88e30fa42384159882600541f481591b410fbe21d819d0112017c1f7830101961ce441887d124ae1eaa241c383037a0d9c90e86d90dba15ec1d5892715960674044805f07de120c06586f70556323c63c855718a11bde3678b23163a155c5894483893e0e0c0de836707564874493805f0e7220c43a584831b42045492044838e7220c43e881bd06162cd21f7c6d90dba15ec6e88d8b0ade13bc626438383e60e0c0de8acb241a08ec0ce808900be1b1436780cb0e6e210c3ed8cd107db335c71c8e810b6e469c741861d16d62c7c647846f07da0fbc1c386f70902120c8b94cd1837a2b2c906823b0112017c065873b1046200c39b88430eaa0e0c0ce8cd109d72b2c04486c50d9e1bf45918c8f0ac60e142b7856b25ba334c2758dd11c8205ac6c54383837a0e0c0f881ef24f2365a1c1c1bd1596483411d843b241a06f40ce808900be032c39c88310fa20e0c2db92791b2e13bc3d5cc510832190462b43838112017c065873710861d5439a88410e3e1034251843b033a39f439d8823100611940de819d0f5615942748382a41b06f4565819d0112017c36286cf093e12840f9920d1d02336471e8e9b070a0bfc58f8b230196185c30f86fb0e6e210c08dc7550f061f6c0d181a508d2046c235520d8112017c90680cb247e499c17f8e66a4cf06f4565923f1c6d0ec636e86d9041215bc2bd83b0a41b127c906523f893e03540de830b1596022402f923f241a032c8c08ddb05fe374291fc1bd15960674044805f0dba1b64104857b241a032c2b783b18d9e2c7463f8c7905560ec471c520d837a0c2c6ebce011a831ce441887d10e6e210c3aa9255250a4c4474141bd9a8206f490e819d0dba1b642bd8dd71b9e460e2b78c7a9baf07cc18683ab1bae3ace32885b69a8307cc0de8d4122f61b3c186811707860f3c70d8dd79bae045c18686cf07860f147594dd7822e0c3436783c3079e48746eb4eb38112017c18280cb0e6a21043b28e918ade085a6a0c1bd03e61284367830d022e0f0c1e78e6d037a1b3c186811707860f3c6a08e1a9c570bf48f94d41837a127c367830d022e0f0c1e780891c560bf47008e6f07d24954367830d022e0f0c1e7819d01121f3c42187db08d6121471b82151a8138ae02f80cb0e7220c43e887731c564a1400b827e9c570c347004e058b6e387433f8677081a179c2df8c86823b2c8c0d181a508d6185c30f86fb0237151408e811b22e5357e3e78a8b90861f6a50bc093061203a2211c09508ed06f60ce808900be06f450b84231d0207cc8d38e83199e22f42db80cb0e6e210c3ed8a8b16d5108e50b81bd033a333c45e8e05234e02240f8805f019606743678e2b08a2108c6af838516461bf40f88089033a))))) (q (q (q (ReplayFast.packedGroup 6 0x105447d87d110621ce458b44ed81ea03b4276482f8f9a07e445e86830cee0ed407c811b1b9236cc6e185bf09d51cf636f86dd0d9e2daa2ddc11b1b51128e6c58b5b1ba10ed673a8374832f039c07080db0f9a045c02f86cf01f2065c0fc882f15962cec1da8e75036a00cc087811f050e2bac2d78acb167607e407c805f0946174c2108b130116032c39a873d1082201438f88250b7603e402f8d7f1d6e00fc22980749627391c72286fd08a62f22417c19703f21f3445e80f901ce036c08b805f0d9e0ed473a81b50066043c160882f15d711948d392dd1b3e022c92e482f8236062402f84f10116032c39c88310e961c3c30e81511b411c3e02f81511b5513c607380db00be1d1c04680cb24a64b521dac0f901ce036c08d818900be1b3c6e08dc9234e1c3c6e18a9d042a0af40468db11a520b0c0658041090a4a44050423d887603e407380db00be13ac3a38d77011600fc8f641978f9a0ed473a88d701c21b3c06d8117036a00cc07382870b5e0b0459d843b01f2017c0fc823d032e022c06587350e722104418871f0fa213c211ec40d094607e436780e701b6045c1da81b500660b0459d80f900be08f4045882e847b1b3c07380db022e0ed40da803305822cec07c81f909d639d4087823c91af39d4971456983ea36ac6d085658c3a362a2b1c0cb23921cd2276cde9247635421dac0f901aa039c08d818900be1b146668dc9060e235c565924f1b6a1c3c30d861503f2032c37e87350e721cec420883110461f943e887b110062c241da85630aca0e042b484e989da13a48b948d782363724206867f0cee179c6d985bf1b36046c6e48db30b7e103433b867f0bce0c1c07c805f03f2128c37e88fb105f032c39a8739108220c43f287d1105d1f3608d81170dbe1b74367830f01f21f346de8091242206d4013811f1626046c9798dbd1c96017c24f84a11d063a041f48aea8f9b0c3c32888d7023607e425080db01f20c3c08b805f0d9e1f346e0808b05fe39d40da80cb1b3e043c90148d7823607e424f80db01f20c3c08b86cf11ae1d1c6e1808b05fe2cd246bc8d7159607e407080db01f20c3c08b805f0d9e313473a81b50066043c14385af24aa13ac3e982ff1046362c3a69240989b235c565811b03f203e41878db505fe148a46bc11b03f2127c06d80f9061e045c36788d71c4e1d1c6e1830301162cd246bc1f901b60c3c08b86cf189a06d401982c111ae0bfc642c3031c29235e07c88d6989b046c0fc80f9061e36cc181852296d7024490881b5004e047c589cb1301d12cd673a81b51b42043c93e4b13820a042c0f14aeb887613bc03a841315ab488c38f46f98236045c3678dbd1c72024437c48d7861e148a3e6c11b022e1b3c6e086f91c791d1e08d81170d9e370c71f86f9a4e206d2291ce0109d7017c046871924a9046e07c811a87db38742db867f0cee179c74085bf190906f691887ce833b0f1c57c4159a34e179a09dc05f051e1be208dc1bd033a046c27582a5027628541478ad4827705640de811b09d60a9409d92bd11be022402f8e1907da07cc06543ed80be1b3c39c88310ee60fb471a809306260b046fa8233051609da1f6d1a71cb206741f644eb823605640ce84eb03e6046c45e87cd02b20674044805f0d9e1d1c2db8e1d0a46249c14780930b5e4a846a982c323dd1d1e0ce8d87023622f4044805f01961cd4420871f0f9a38c4147874700ee111c74c4747800e235a275cacb0476148c0f884ea8a4716dc7408e39234e148a275c08900be032c39d882310061cdc42187551596046c0ac819d032613ac3a348d78112017c065873910621dcc14782768e8f4b7c3a347cd837a046c0ce8e4f1b0e39923d5c0cb0e7a201441285bb8dfa192208dc159023616ec6ad83590f5516ee0de85bb2412022402f84a11c4a0a3c17b81f323f6032c91c8e3c8b77395c2509208823705640de819d0112017c36286cf162616ec5658d5b24e6127c25081f319b23a6c7408e3d01960e1439b8b1f1646210c30b861f0df6046a2ddc1f302b22c4c59a81bd011216ec70e922105ee235c71c45bb82b22c4c17c8aeb02b22c4c59a864b0b5e194418a808900be032c39c88310ee606f42dd87cd0b9a114c7224b35837a022402f80e7094207cc7128e8106060a3c065873910621dcc7008e2500be49ec2dd4b13837a02247278e5703e2128491091ff1c6a386458d88d784720fae6e6864a82b306f40ce867f0cee10340ac83eb054a04ec2f3892687d707cc0ac88d7159608ec0ce83ea95d70e143a348d7837a0564206819d0112017c33f8677117a179c46b8b350195235e20686770cfe179c21d873510821c7c46b892700be2bac71848d7881a19dc33f85e71c9e386473287b78dfa16fc644415982b248240ac8d5b03e610ec0de808900be1edc8aa80cb0e6a210438f88d70e8e0e1470e8aeb851e01ea46bc08900be06f48aa80cb0e6e210c3aa873510821c7c151819d15d638ea3dbc1bd0f6e235c58d82f71c39235e3db81590876022402f80cb0f9a4ae418a92591a811f360448e15051e4b346a347b7837a393c71a92b9062a235a0acc1f302b1148e74183ed8c3a322a0acc19d037a0fb45658159054a08ec1f5c43b0112017c36280cb0e6a1ce442088310fca1f442918747070a0e1c2db8cd71926322c25784ab0c361854320853d250a) (ReplayFast.packedGroup 6 0x65c08b86830cee1b3c11e82f307860f1427880911cea48440da92a706e206dc019810f079e0b0445284a289e31b3c0cb811705e60f0c08d8db305ee4b846db423d847a065c153831309e2022c0468e3e89e3046c0c4823b032e08f415383130636149c8bd805f01961cd4420871f09e218743238e26854f1b3c0488117036a043c0199211036e39d40cb805f07864a9c16083c50946022c06587350e72210441887650e9608440a88d82847b08ec08d8db71b660a3c08d8dc3011a065c02f80cb23f61ce491b8db48477065c08d81170d0619dc367830d07860f3c9768370832f046c08b805f0d9e065c11e8dbd25e602440da87cd006600d41538e83234e11ec23c8e8101ce127c23e86f9058208ec04581f70e1e032a153c11b047a4bcc6de86cf0122045c0da810f032e1f3404682a71c3a2b2c29181f7076b017c32142a7811a046c11e92f31b7a1b3c0488117036a047c6b79211036e065c3e68e4b1c9e4aac39088430e5a0a9c0f48ddb2476350c242809e854f065c11e8e4f023636f43678091022e06d408f8d6f0f9a4aac38f88410e6a0bdc046805f019508f60cb823d076a2b2c291847703f2469c04a84650236045c02f86cf054e295c9348dc125ba03dc0da808b006a11e423e80cb0e6a361c37e884118ea1f942a984ac854f025408b805f0d9e184c2b481b50f9a00d423c847d0e1e032c04580871b1634e491d82a68e1f1cd442087e5087612aa2b4c11b00be36dc92780f701961cd439c884110621f943e885688c27046c02f8e751b6e493c07b80cb0e6a210438f86128ad3046c6e48db701ee2c246c34477893e356a1dac1f9032e2c6c11e91a708ca046c1da92691b82389407b8e75051e2baa1dac197047a1a0c33b83b516360fac232811b00be37246db8db3253e03dc1478dbf086a351c385800f04f10fae8d3811b022e017c24f92b925ce00d452c8dbf1b6e37046d98db5008610d407b828f00ee1c7c420877125b108f608d8189047a11dc56585bb1cea15a411e8477159616ec3678091022e06d408781970f9a39d459d805f07d6368471f808b0c87032c276c05f24050fae11e8477159616ec3678091022e06d408f810f006a065c3e68e75023606242938b3b07d6017c04680cb02360624565805f0e7220c43a584ed0c3a4b52276c73510821c7c035805f1afe3a8c01f807300ea0a6c2168eb70ba6109a23bc1f9032e08f41f588bd0c861f3473a8477105e49a223bc23d117a065c32184ed23ee0b0c04686cf0122045c0da810f242206dc3e68e7500be032c39a8739108220c4395871f0e961c3c23b9329013a34d403982df252511de04684768e1f017c0a88d8e89db1c3c2764643823636dc6e18db3011a07e407b805f01961cd4420871f051e03dc08d805f00e6010c6df43eb847a065c08d818907d62b2c2dd8e750f9a15a459d864291f70f1c10846438b761b3c0488117036a043c73a811b0312017c321808d01961ce4418874b261615962b28daa8c87017c71f8da1011613bc95f45279cb238d430e8e6487d708f40cb88d707d511de161828f00be4a821f5c40d0cee19fc2f3811b1b9236cc2df811b1b6e0a3c37e8a26847b08f46ad81f9032e08f423b83eb0122045c3e686cf036a009c3288315006a2c6c02f85271c3238547129329011610ac2e680cb1c5e1cd414d92048a4f065c11e847707d6024473a81170f9a1b3c0da80270ca20c5401a8b1b0a4e0a3c3218aeb11f610aa575ca6d1b3d23ee11c808b1b99149e0cb8e591cae0234293842a8c8729b46c545279c6a08e46e643eb9636046c6e18db3023648846da8239011a36dc07b81f907d51486293852122e511de11e8d5b047a11dc73a81f9032e1f3458d8651062a190c72c882f9c4e36841478a6c8f9b045c07a80f724d637ba321c3e9011a2c6c3678091022e06d40878e7500be032c39a87370e72210442188310e3e1c343a5877309e2190c9208d888c871b3c0488117036a047c087805f0472006401f8d67051e47ca278c6cf0122045c0da811f1c6a358c9558e1488ef08f408d8dc31ab6065c08d8db7023636cc1478651062a36d411c808d05f203dc02f81f91a9108f60cb811700be1b3c06d80e7094203e40fc84771cea06d4019810f0582148c11e8e9b1b3e023492e423d832e1b3c07380db022e11dc0da80330582148c08f81f901c213c414385af0479148e8aa92731c6913c636780e701b6045c0cb8477036a00cc160811f021e39d40fc80f900be2c6c278808b01961cd4420871f0a46396471392ab1aed148e0cb8b1b03f203e4073852288ef046c0fc80f90942039c6db8dc31b820be429141978236062402f87cd032e36f497985b71c9611dc04583010c3a3a0c8d38e8101f210ec0fb91ec88ef065c37c83091c71065e3e681170dba1b6c0cb882f15960c2c39e85bb012a11dc3219224905f065c08d81170d9e20bc47d8095234e11ec6e08035036923ee3e686830cee0ed447d470f8d9e024408b81b5021e39d408d818900be023430e8d8b02a21d34411873b019603d40768dd1247634e2276c1f90d9e024408b81b5021e39d402f8e470e1e022c3a688230e7613b406548fb823637246d985bb153a36c414586fd146120be33b87cd0cfe10342f388bd032e046c08b805f03f220bc232809508f600d41f18a591b7e372494f84350dfa)) (q (ReplayFast.packedGroup 6 0x21ac0818ce30162044c0db819e823b0e141c041178d0619dc367811701ae038c0f2811d1b7a370c6d9808d00c60c0c921826f153a085415e8db11a520b0c0238189064603bc6d781fd06e906262448dbe823b045c0f280e301ae031c36780890312128c6828e1d00c6475c23d88bd0b6e047471c87d7153a0b046fe85691d1616cc14680f31aa5047608b84a303123a0c23d85b70c3a04740638d05040e05fc733411d83fa0472251c6830cee0dd408b81fd08f6034407186df0db2128c0b683db0671128e36c86dd0af6031c68d89c919da1bf42b78c7e88f7490c08b43ed8a3215fa1c0c6d90dba15ec06386cf139233b42b78b1c8313022408b80e524fe333c0c48e831c3a16dc74091d707d216fc1c08d97022a0fb430e8e390fae2a746fe804700321c3442187cf24ed0fb60728ccf0a560fb21f5c17903b90e0670e80e5199e16dc74085bf0cee19fc2f386df0dba07f46ed852b07da187471c87d7042a06ec0ef899c831319dc3418375022e039466786830cee0fac27841178d0619dc1ba8117018e33a40b68dba822f128c367811701260c2416080290042031c1c08d050b6e04240748189081a148429289268313062408b438181121b3c08b809306120af41618215153a1a0c33b81f108f60e022b4c10900520084293c45901051486084842101050e060638d0f018e33d4031838089e319dc33f85e7018e33d468d8d0d13921eda251c0c70d0619dc2518ce908f711ec1ba44a3822e128c25081898db61b7410a84970546031c0c48d051d061f5c740847b090a14ac6cb84ed89de2f7a251c3090ca106260448189022e024c18486cf057a0b0c10a8a9d24fe128c253c47b25c5128e06383811a1d11ee341867707d705b41b64381818e33d46788ce10606011c24280f3064732bc0504117822e06260f981f91b79047620685250479045e3418677022e0dd208dc6fb0702148208bc189022e09bc08d81670312045c1378323081a04747418525070716dc30e823d9bb61b7436c857b0ade31e208ec26f070a047411e83850d9e2a2208ec40d16521b7436c811c8647046c0b386770cfe179c08d86df0dba1b3c1918e831c3a3a042db8e050b7e18745988199251a26ca191c385054e3aac37e85b8854f1b7436c852b023b15ec08e426f99aa082a11ec6fd26550476367838523c62c742b78de88237031c3678d051a1e346c1c2861d13922c7a08bcccf022e031c08d816719d1046e08b8cdb094249fc08b81890236493c08e88430e6e1f3c06581670a56128493f80c70dba1b643678d051a1a0e141f48b23047a2c740b58574847b155c11e411d82ce1f6c3c187550a56031c36286cf19ea34146638239070a11a408e82b2822f046c1378daf01fa045c667426f999e062408d8117047609bc07e8de084df0e1436c86dd0af614ac37b423d894e104a11dc0fd1bb5065e06380fd19d906260638cf902ce38fc0c48e1500c636d408d924f1ba2065c2958e10832f03f40654189818e33e40b3830f018e33e40848db51c7e01a408d86dd0db2374407e811701d215ec29583828237046c17f82fd1c39046e6428e38822f128493f924f0196045c08d80d502770c3c19c411b8db21b742bd80c70dbe0f6c5a780c7023605b4682411b818e0e140b689c90ded045e39d8823100638fc6da8e3d1ba214ac2b7856109c64c6c72040c7832e031c08b86cf062e0d641e18acb0dbe1b6408d813b07c248ec915818906464bec3894189818e065c09d8367047a07dc6c7413b8236065c90e826e8237065c27880c7832e045c36780c7012a046c73a81b5006a11ec07382a68237031c04a823b047a02fc06481970236045c3678db31b6e06246da831307860b041e28037027611ea0c4c23b023636dc6d9828f018e469c6e08465047a02fc064819700be06248bd929f24f64c343854189832e0c6c97440c7832e045c36780c7012206d4019926d0d9e031c0488117036a007c0198e750476065c08d818907d645ec29384a3247648ac19182650e25128e11e811b03121e5430e89d087d7065c73a831b054f4a9c137ce75047a07dc0f68d82818f08ec11e80bf0192065c08d811700be1b3c6d98db7051e031c049826f06260b0416183c30466482a063c28f0236370c11e81970b7636d418d80c70eee19443268805094216bc3ea92551b8108f60cb823d01f20a9c1f5847705490fae0cb823d01f20a9c08b86cf062e0d9c1e183c51596025490e83eb242206d4276873d036e043c24f84a3060245ea1f5c19701f213c4153c23d012a045c367823b07d606d401a847b01ce127c46f82a687d708f411d91a7032e046c02f867f0cee36cc6e08db7051e0bdc1f5917b0bce16fc8ec887923f508f607c8197047a045c367831706ce0d641e18acb0dbe1b642b486132422190c323c22307c1190e309819700de487453c4613832e046c0c485bb1b6a0bd41558db7243a19446d78d810dba1b6436784a10af620e46e04569832e08f408b86cf062e017c2b48091036a043c30980cb011602343a3461380be1ce4418874b02a2065c1ac811b25dd13b63678091022e06d40879211036e065c18b836707860f14565805f243a128c0459217019613b46c14569832e08f4278c359023636ea11ec1970d0619dc11e84f11cea1f343d083cf06e113c607b80f5032e046c98a8dae847b) (q (ReplayFast.packedGroup 6 0xe063678e5d09ca15b45ac8b15075a31820a8c061021e0e040a843eb82a60e063a688230e760e02065c08d03462b2c29186d90dbe0f7408b8e751b06363c1e380cb1596019445c8d9f0b76159208dc08d1cea031c67e92b719ce33b403081f5078e046c671811124b9046e0638cf919fa331c36f86c50db61b3c5228ce105da0b1c9728a47149a28f430b861f02350ec627292be870703ec04692bb0ae6486c39a4381811a128a065ce751b06363c0f580fb078e032c39a88410eca085c2b68da4855b04440a841a3822e39d4341867703460dbc1ea877c834706540d18e67018e3414137c109061606d20d1c1171cea1a0c33b81a306dd08ee17781b1820a0ce20d1c1950616068c08481b48347065408b80c71a1e068c0d88d1a836b0ddc19c41b1818e2b2c67c861d05fe39d4673806119da07ac046830b032e032c39b88430f061f6c0da81b105860abc00b823708da33c4242878719c106d639d88230f620bfc0638ced03d60f1437e83b68347031c67681eb011a0c2c565806b01221b3c2dd81a3047616bc32a828701ca00cc0da419d8d9e330a0cac8d7022d047612d916e822f045c565811d1b8609bc2dd8dc107d206542928acb249e36f46d781eb0b7637040328db505fe36dc07d80cb0e7220c43a587d10e6a21043b283c70db21b7c1ee8319018e33a403586830cee0ab411f819d050e0dbc2d7821702de105420d84fb1b890ab66db8319159636d436f86db1b620ba416289c30c9a0a5c2e78dc6833b16ec6e08065018e33a40bc816d23d5065608e8dc3022e2b2c13785bb1b820fa418c8dbd1b6a0bfc0638ce9249e068c6e38439032a36bc0bf8dba832b01940f580fd1c4104760ca8e67032a15a408e4195823a1a0c33b8381033a0e1408b8acb018e0ab40ca8d00855b031c68782ad1a35065606385bb1a1a1b3c1ae8ce7139206521c0c16702fe0dba11ec1fd01d1068e18585cf0c99067608b811d018e2b2c67c817f1c6d04760ce8e83022e2b2c71c924f023a068c2db861d018e341436f86dd0d9e2cdc64581991cce0fac4dc41a39bb6079c72780fb1596148c2dd8e8100ca032c39d882310061cdc42187db07d238e466b86d90dba1b14367857b0a5615bc11e846b163a158430b861f09020e1c274419d8db21b7c08e83dd022e2b2c367819d1cb2378471f83c703450a9e11f826a833f08fc134419d822e047436c86df07ba2b2c0ce82a70701067608b85bb0632047436c86df07ba06740f88acb0a46493c6ad80d5033e0e04309847b009e128c39b8739108620c43aa87830fa211a43268acb0b76184c0f8806b0b5e0e0c2168082870710546ef852b01fe0fba0cecacb033908ee0638cf9032e343468b82ff00ca0fa421c9282823b045c565924f03e604747418e390a560e0c0638d051bb62b2c2dd823b1d020ec42b7806501961cec41188030ac213bc2718d9702de3a1a08ec11706162b2c08e81090b720ce2309c6d90dba15ec36780651c7a377c1c2856f114d16ee25091fe8b731b7c36c818986ee0f6a08ec0c7023a33e208bc117031214966dd80c702fe33a208bc117031236f46d98b1b1b6e36bc07d8dc3011a07ac03180cb0e6a21043b283c71b5e03ec7484189831214947338569818e05fc682452583123a0c2958ddb0dba1b642bd91828a430c5432a44f180ce014c04142ad818e1b3c6658cf8831349840c4421581961cec41187b1076d068e1c28afc8313045c0d186d90dbe045c1ee8189094e031c68d8ced13920f1c37e8b688347031c2538cfc8313068c0c48315139d068e36d86df022e062404983150d9e0af4160824105e208540818029163607c404480e9094249fc15681a30d9e0c5404982c10482031c67a80ff259e380494d421583121b3c18a80930582090415e82c3022e2c6c0f88089042a389c72c8e091bc2018c14483c701f647a210ac11703120c544e786db0dbe024c18a86cf057a0b0412082f1046600a416186d90dbe0f7458d81f101121b7423d84f1020203a4250857b24fe148410a8dce8a431a0c33b8375011207c458d84a30e7220c43b98e0104f20a240b68df889e3031c67a8ced256e4b3c03183c723d111ee36e86d90d9e374c295857b0ade2d8c58e83ad18fd062608b80c70312343c23d817f1cdd11ee71f83851cb21b7c36c83dd1bc20f1c3678af90eae2bfa156c0c7034633f2103c16d06e9067e36f86dd0db60bb40ef819f070a081c29586cf15f228fc1e382c71a59081e3678dd31a7a06ec2958946833f38d469c8dd103760f1c2958952833b031c3678cf919fa33b44e483850339062608b8189033e081c0bf8e1a840f067c70a8385022e386436f86d90d9e0f746e783c70a562be20cfc1170312067c0d1c6830cee05fc1b6419f822e062458d86df0db20f74103810100c607c40448381070a08e4251873710861d543c182ad05864a3c23d81b70346067c08a8d248947032c07f924c88f7040436f86dd251a4a3a1c0c6d90dba15ec71a8dd1042b0f1c295856f16c5081e36c86df022e0f7436e86db092e077c36f86db05da1b7436c86cf0af6081c1c2852b128e2c0458e8af9147e026c1078d2c840f1b6436e857b1c6a34e46e88485078e15bc5a34189963607c404480c719ea33e467e806301fe0e1411c80cb0e6e210c3aa8783055a0b0c16382c519c233c40478057023a) (ReplayFast.packedGroup 6 0x2cc639c87e69653163c2c68038964b0e8437a4b1d826e072258dc4f915f11dde3bb872c962f1b5c32b87fe962b4c1c358438d867e0e32589c24105752c26046808b15d52be698387fe95d716143134ad580c61f5494091f92512003c13c4a9d811a47923b3c08f020603a2108c01f04c90276108876701392a260f981f903ee3f9a53cd2a30f9d296620a8ad500ed295e17d83071efd2936022806101de293415691f50e5529360e0809c87670be41e383b2948f1a641354a4581e2122402480a0947f152c0f14a35808610d420a8a2795aa01d24e8c9d1221e112c88449d1886a10fc88549cf8a9206bc00f80b29393013c05949c3840204940d649b38c7a12622bec5190aef15f43728576933b02743b3821292a707d496148d781e6012424580a0917b014c22d808291730d5c1b083f387ea0fcc34548a78fbe09e2403c235100e4cc2452c069040a03a243cc03d088e122c03a886d906e027a42ac753095d21361e183a3109921461878334847b01a411e484f8a9a1bd2426c3432341212e1e7830d067121262b984a8908f0f9420948438426027c3b3d2a30ecd210613c80170829191617b85b30c8920e63a2872e90630cfc1c4482f842620ae3b4925b055920a6245809e904f054c8fe827e904b15b42728213164a054a411c2f70b66469413c482189de054a40ed1e52431206e266813c90331e6c19548118b5e0e02404d2c700ed201e38f923304ed20162da880387ca10523fec4cd16a10bae25080e885cf0bac37882e68feb1cbc92d92c28fdf07cc8f247e380e6222438947db8e3e1f668fa92c28faf0bd41628237255e0aba1b9c5370e690dae1b5867d06e50c8e04383228fa3018c6a944bb80c64a6a25cc4b90975174603685d08e17019438547a381161e8a3e6c0f924011f2e17c932288e3023423847c586063a323e0c06525b51efe0438a348f6f1b1c8af47b58d2e463a3d9c6cf23550ab60f482ac8a4f01b429347b183d24bfa3d4c0871a611e86366886c80ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d46298d9218a2313c6c90c4d188e36486228c431b24310459f8d22167a13bc06304ed028604380a0855f022c15741a1811206820d2c0890349105e0328416882b019420a409d810e0272236c08d08d9104e03284128837019420d441980ca106213dc06304f509fe031827e84f3018c13c427d80c609f20a9c06102a50556030815482af01840ab446b811a11aa237c08d08dd027e043809e8147021c05143518d2a0d421a7c695069d0d4e34a835289af1a4c26b44d58d261352269c69309a50d3634a834c8567022c15946b38d1e1aca1c4c6cd071114be365852e871b1b341c6438b8d9a0e2a35bc68f0d6d134634984d08dff1b1c37f42b181160ac22d0c6910b41166e348859a8b3b1a442ce473590921cd23c5c8490f151d7e424875e803320c400c474590621d12384c8410e111e4642087d88f1f1f043df47878f821ea23c1c7c10f211dfe3e0877e8ec71f043b1477d90121fd23b0c8090ec11dde41488208ee720a440c477190522042335c8550cd51dae42a881c8eaf1ed441347558f6a201a3a9c7b50fdd1d363da87ca8e9720144124747900a206a39ec8230ff91cee411876a8e73210c3e246d790a21b5a39bc84f0dad1cd642386d68e5b213436b471190961b5a335c82b0cd5006638880188e131c2400c472380c638aa389c11500c248f2387c695248d1c3635491ce8df7024c8db46f9812646e2361c6970d851bde34b918a8d83024c8d446bf8d2e463205cc08f017102d604780b48b4f1a642d34475812a11d223cc09508f10a1e03582868583024c16042b981260ae215dc09305750af604982bc8d7b024c8b842bf81260afa1cbc6cf072d1aee34b86ba89b71a6c26d442580da1092059c08f016502c604780b0816f023c05b45a58d3216922d6c6990b5916a634c85a88b571a642d544e18d36138226ec69b09b9136634d84d889bf1a6c26f408380ce020a321c6970d79187e34b86c08c2f1a5c35f439d8d9e0e721ccc6cf07310e5636783948c2702448ad41af812206ba0d6c091035906ce04881b2884f01b4213442980da10a20cec0930339031e06392c48b730fc48c845b780a646122b4c0c71a3515960638d128a4b031c68644e9818e3422251c0c719f912060638cf888f7031c67a4469818e33b2215c0c719cd0fbe0638ce887d7031c68243df90521e3a1ebc72310621e5c99141db81ee4aaa0ecc1db0de607621dcc63d05d10ec631e8490870301b4215420b900a1eca0d1c6e50de60f620cac3df0dce0f5a0a8c20b124e0ee40cc89b882371ed43f141178e5621043a940cb822e032c34186771cea0dba065c1a3022e031c065817f1a1e341404681fb242207340db923b1cea031c67e8ce725a6338467182f900c207d4022811b013a1cb442187372575046e06382c3058e47dc67c40cb8346045c0c980c7032a2b2c29180cb25e634147418ddb1c9e01840f48179011a03ec6b78111030a0ec474340cb8db21b7c0d183dd022e39d406386dd0196343c72c8de11b420f1c0c28ea50af213942b68b588197068c0ca8acb0a461b6436f83dd022e046c0bc8185019601840fa81511aae379408884e507d5054636c86dd0af207d41c080fb078e018404680910d9e05440d981b72429)))) (q (q (ReplayFast.packedGroup 6 0x457c7898e4101c20374067802b004e006c0c1882f1d4615242a581af08ea02cc7698f1b1e463afc08bc04b022d20be720806700da3c4c8af81831dae03f40348ec903d2159c02e882f22be1c14033806d00d23b240f4856700d63bdc72080df019e006c0db81c11d7e02cc23e8e3901fa0bdc02e88590e2d3a8e720806700da457c2b38ed701fa3a8c6858525019e006c37a9173036e070475f80b30c7a02c28b9ce4100ce01b407e80691d9207a48af856700ba20ba751c06700da01a476481e900ba20bc036806703823afc06e80cf00da019c013801b036e06e475180b0908707044214839808a03bc41c51718b4a45b634284dea2bf019c0368f1300d23b242728f2503063b5c2b788e29dab01b40338ed5085e3b5a8adc06d00ce456c78d84451e4d456e21c9155885e3c8275ec42f1d79424e2178f08a08b01a4033842f1d8d3eb616780a08eab162c2d245618ac21d543a847178e2e12b27d5c23504ed3dfe1d181ae9ec31e1c1a94f1d8d6647341a74eb381ee0a3c17b91e525821c7c00280729c833acc21d8e409e1f08e43e84e419c823acc228806d1df7111c89f4ec385fa4a5a403c28b100d3ace720806d00ce3acc760cf251d6f110c78d4eb380ce10dc752c42f1e3d3a8e76983a1035938461448e109c8339047518ea500ce10bc0be8f108053019c02e80291e02022c17e91e50e56184407080cf00ce00ac00d86390c76168c05a84751dca3af478e82cb090a0282014c0df00520aec31d86109d57037c06783349d4b3a8c720806d00ce05f47894ea39c8201b40be8e3e9d3710ec8404e998cba0d3a748c7d32502465c944800d02a53a362c2862d0b393a2e2c585a69c4f389c77d4e878c22183c2c585aa9d07037c06786110c760cd2740d1cb06a539f60f48f2e9073070441c4e6f8a9a137a736c30319a5399e31e80af093539961f4846a9cc307bc9594e5d906a39668e5834c9073027c41c813c9c9710bc7884e479c7e3c4a52cc017000e2962722c04300ea102439c87208b4318d42d04e4180da390421d84471fa9390603680671d8610bc7604e3f8876111c88e4da58d560de46d24e3d8c761bd271dc4b509a138e619c8f0a946b0f9451a4e37a1260a548614e3585120a2c7864e318f4a0d32717c60504d538ae27388ce8bcb19442f24e2785123c3a665c3a9199538961488ede9c43037c06783389c3b0a3c14590a29c3701b40358e158b16178a6abc6ed1aad2fae39287d317d50ece0f583b29c230bdc3e8470b8e1609e2704c2c105760d0c0d0c3a1072d045e07981f3037e14ac4148117034138161f284310825380611a8dfd860a09e26fac4a9101320243f44def804600ac018803722a613726f6c46b080e1f1c3ee4de9894210926f2c5d31a2d0b6e18882db0669068608981bf034137861d19174834b14ac0d24ddb83de04540a94dd780c207dc97a4dd187f21a2a6e7c2fd04fd37360808082999f0e7c6674dc780d60a1c01780e88ebb1d740e34dc58d9e0e7c37a4db18c6636c26dfc705233936f62c2859a8fef196c32e87f69b77152c2bd4db1880217d42cd4dafa2f60c6c3264b638d3a1ac2332c40316c5131e33284c70b3d366e2c58d9a9b571a546b74da99de2432c21a90cc9b4b1c0c3214da1811e024411181d8914f229c03b4d9f8a36185a6cdc6010b49365e1678f728b4309642d04d93890a11fc7a94d8b85fa47926c4c22d07c1361e3be84d09b07150457c48c58c6e2312447c62f111d3606047809305da0b9c31d8d429aff143426c47a58ee21e926b3c3a7011e02446b34d77a37a1c3a476c8830bee23b20e4c1c90dad35be8c9870e912f20d48e5870e90ef225c12b825d10ed225e4388259112d35460498d511ade06ec0df8fac9adf354404780931e7206e47b04d678a96089c0ef48c58c6223126b1c5ff04d5356e23386268fef134c1a787870fed17162e2868a9aaf291c1774d538e5a1dc42cd4d51811e024c0488f5d208a07047d54d4985da036406683389a870074017826a9a83240c31888929a5b1e1c6964837807a01d441b87a89a7b023c0488d398a9608940ef4d3581b2033419a47f38fe61c42698cc4d09a134b641f86b29a530c4412382869a4b1f6c993424f8616345a126c24d049e1a2a68dc08b05ea4bd268bc23f050d344e2df84189a1f0c0c0fc92889a1b15ac2b790829a13080c1c981ac9a0b1a8c37f4d0183fe03a267ec447223d20b6250842885730c2416b824105710e1e3668387105933e62fa8bc099eb17c42f58bbc99e345b43594ced890a11fc7a04a27944e104a3ebc61d0fad33a622884472061002e30e830101e6121404f872b0f021e44236846f0016005c54e819b0565206e025881a99cf024c18980e899c7044408a8f3099c304ac40b45918b22336e356868a99b303540698650817316ac31c863b0171335e2d8841499ab039c06a82870042020a63fc49d18fd334e0f4925f02ad33461c986f88677188c1d582a307290cce19d80d306651eee8de87ba999f0eec666c3430729332e2a880af03c5331e57789db0bee2b7a661c22d0a8e15fa2c1c5830b3932262a384d8990b2d1c26c4c7f87e210920e4c763039131363be873696d718b45844b638fe220342cd866509a12d3e3828574968f1a142d2483d89f2134c3be883d0ffd1fce3f984d296771a743ff4b358812) (q (ReplayFast.packedGroup 6 0x1a4c69852038df63a0a6e8c3f71ba13d867b086d6a40313e42818c58a3ff161c3208620a3fb0e7c1a183bb072d47ee2b78c96a3ef04dc8c64bd1a3ee2f444b3853d12fd2f4629f854517a147de2a0853b0a8625b25a2c057016525465a2854512a147ce27e897aa31b1fdc8c64b618d3a1a844cb47a78d422d8226ac7a70f0e1df436b866109a93b0676084d4989b1a5457c44d7989a135a8dbd1b7193547be27c898ea3db0d0c8f5c3c1072947a636485850c5a478e407859c964b1b3c59251df81aa4b9a8eec4fd18a147368e686b6a3b31a3c3488ae098b7141c27f8c5a91c724244718557119d475e74385ac871b064c1c651cf82620d3a8e4c6970e021bd28dfc31d079946e627e8c1495d718b457551b789ea319a8d5c21901d10fe61fc92e690630eb435a91bf106146a697591cd0d6946962f98a08a34713e42828ba4a33b14145da519386de46461008125035d463e12985aaa31b1ffc764c83523961fc47644e5d9cba1ada76bc6c71dad3a6639a8711106a46f474c86b2a317154c63a47558bfe1d528c1cc4d09a945d63208c9ea2e7190461e515f8aaa155c608515b89fa141c5c950939d0220d282ec0ff0ac504762fb811c9e3312d478c4cfd99fa3c5241ec4b51079411620785c09f67161c32086289f5b0eb45974f238d422b4278cc137107b1a8441e4f1384c616aa780c9bd026e311a77dc68f0d262afa76bc735106a1ad2669c06119a51e861d687a096c71b1c39a883516c50c4612383110581083e1078b7e974f140428184f5174d3b564dc862d13613b4e3168c989c2315ac7084ed18ade3eca764c4d31d8319a41a741c98d2604dc0e44ebd8d8e1a7457c4eb7a60e1ada755c8ff0c5a23a254cc6cd0d922a62733c50309ea2b3a708c56f1bc537d62808503155537363638aed8d922bb26e4cadf0c5a2ba26e1c0f91be92676077899c904b07b4412482181de20826abc6e91aad2fae07c8bea865703fc1954d0f80c6343a6e0c0f50425208e148882289d703e42754047808e3eb20d2c1f3034933e62f58cf8905303cc41449cf8a96273a43cc0f310f11e8e17f87a29b6b03f498f47cb81f61f2a3e0c3010f8136ce03292768f7f00f43df47b78d1e1eda6bfc5471afd216602288589613154473342ad80c20ab2480c1090a4d1ea607687a887bf02240468dc3234e37040458db5159636cc95c8dc90cfe19dc1ef48f58d9e06cc01a920f01ca4b9c10180ca91d71724708405d86260172447c637111d22760278dcc8d7b0c4435e48918b7e1c2a169c90105a622721efc5bf0bce23d2169c69511d61b2431588910e5a021c04583df05a6095c44048eb8d9218ac31d88eb0eee2c22752c13106a53a8e28685749b77089c6dd4e8386860db2720c033003e09aa71cd30f000600445134e378d120dc2715c88900e937a602991dc94b30f9420b4521893e1482385ca590e15373e11c8dce99eb01640a64bbb8a6a2eea65ed129225e18748784bbf977e32b43198c06977f18bc3168c009777150c2a0896a89b7151c26d4b978d4e1a843528cbc954f10ec74d49c98d5a162c2ef496182120ce249dcaa7172e04dc4b0492b977e33d45dd49238202272248fc3e708fe11aa487c5cd1bd11bee12386fa905f38dc147882e921b0134222859708111936326890d1246096c495490d84ae096449d464d921a247c12e890e8c97192c073864c9c2319e4338867f0d0a47446fec30b050d210e044806509c607cc38c8e04805716fc6fe4029805600a421d9044905714d425b84d09043011442147f5846a3842360c4850fe90e3e3a984ac80bb0e3c36040298056208475180671d06424c17b8e2b1c72060c76a80fb22b61ae40f4842d00ba3a9475e882b085e15bc10b92130116000c780802916f63a1a415c06710423a0c01590931c5638e40c18ed5078e3a9475e8ea305ee03ec0f48e4101ba033c02e8027003610bc2b78f191056084c0db81b901623b4416181ad1a120dfc78082391a371c543c48d1a905701744154ea58056208475180671d06424c17b8e2b1c72060c76a80fb03d2390402e80870382484c2b782129d0720847158e39030600ac720842d00ce3b548ad81e90d723a0c7558e211d0e0b0c1e282e31d7a01140e0809d81de0272751c06b00ce10bc77a4e2b805610ec7518e2b00553a8e01580671d4938e601580671042392a3fac045022207a43fa8858904310ec01541db83ee2082015c06d005638fc0ed802b00da060c71c4e9b888e114c8a04e3988a23bea0eac1d50de92d6e2268e8e83b700ac0ed806d088e3a6a0edc02b00da01a471c8b5b03b607a4223902c83b700ac72080f500da01ac223856f04261da49638ea303b6435a751c06d22112d6e720802b1c72111c5ad806d00d240b25adc1111c420f145ad4e399c8206dc01584471c72037401381ae9c7306e4036905c905f0a2c853402b80ce01b40348ec91c823c4c015882f1dae07a4088815324b61da407e856f042606dc0e08ebf00ce01b40348ec903d204440a9874f0f363a8c71c8f029d4703f4033806d00d23b240f4811100d63bdc04582fd258138e6067801b01620b0c035806d00ce3bdc71c82d91dce3c2c14482f701f60c9a42cc1c110b138e6067801b05be02c242cc0ef013d20be0368067105e060c792482f80da019c75b402b80ce01b4760806700da) (ReplayFast.packedGroup 6 0x43e637e9146a15f039c9974f8ba1f23e2c16790aea66315bc839532f81aa0cc2414c04910510afe12082bea65b080c40b4211806608425b1c68f16c54cae2c685aaa65300348f253258222054a991c31305814c8630e82aea40f00dc0198817240e039498fd2e701954c6e1fb8474a483143c2704c7d8d0a16aa62ad24118aa155c63e53159e2a440414790d09df71a5477d51ab86da05c41ba5119862e0a1a0d3c1a703ba07f40974ee1875a0f2a70ed1190dfa44b2625cc4b1dc238748484e3984ae1c3a1a3c345068d312e6258e38868f0d1c01c507986320a1a37fc69d0dfd3ace0318eb298970a541448ef0954b3c5c881828f21a508660f181e10432205a280c50120f22a925e5c68906d914065e58c4b0a0232a283cc5050a062ee2783d11922020f1c83c4389875a0e2271cd0c11c3a3c1a5b7c0651c712d9e5b3855516dd048e2a591c882430484091868a844308848d55311a42a43041498f06936715444d9530f912e1ad2986c6a1142548de35986b5246d31b634f8c6ca42b0a4414d8ef09b071a3c27c8d8298574854615530b844a15f25e2cbc509fe31c26d8c5851b614c1e34e86a118e94c0e2a584e126061b8c24d81d30aed4c0e2a585748c4f0a8c313524fa316152c927462788ca189a310c5850c4114b624f852c8bdb17b465c52ff8bea17dc4fa52fba3161c1411383a307760622979caf115ae156c56652ef8d5a1782976cc270a6e2f62974c5f713d94b8e35492e2a5cb156c5d252e38e02145c30186ba97eb2fd429a853717b52fd6614854117e94b866488535188d4b7e11283eca5bb153c26f51c18d9214dc8e04e319c62167263bc55318ed4b6e65184a8a5b303fc25552d58472346e17a8d1aa47f0d0c91f8e82a5a731ec29a8c2e8a5b02542965175a2ea329a4ebc25d13ad4b3e0c981dc93af275c51d52cda55e324a5b4c55316d1498693086310c5a2a0a5abc55516ad188e2c28622a58b0dec30b480f8d92203a8d7c53b235d320636586c9190147a624f8dd125cd0bae03682ea94a317e4528515d87e60e026c3c69123d11ffe2028d868dff1ffc8ae86fe9d7b1a3c75e52bf8e3a1f3a35fc6cb0d922fc21bec51d06fa1afa95ec5551791457e8af8c48a577324c19d8c86a5730dec32152b78df60d641ca52b38c721692958c37b0c3d46be2998c26976f00dc5db47858a7a14ec556471587fe46ba00cc23700321e1438a529b84824a7a384c7090f8610225f4c58b0b512c6e2aa855317d1299e3508b1a94b7296c31b862f14cd296e5eb863114b549b636586c918f1467632d8d3099b71a642c58cda962f1b249364af9962e1e1c1a686630cba2be252fd19d0c5e18c452f519d97f618dc53f515ba52e1cd26facc410c6229a25cec6cb0d923092055c5510c7202aa552cc330a0e2e721e4c32107912a865508aab15ba140455f4aa1954a37d42838aa0954b2a942828ab8974f023c04a8496804b02440128398972b2e545d3915b256130c62b7908a976f00cc260929a972b2e548ce8bb6972b304c61884ff17292ede5db84f718bd4ac660d84fb17354abe2ab855518a54aae4ed85fb155123063478eb687330e5c1cc8093069500a601488c0a0ff15bc83f434b86920d2c01c52a78122023c0f052a58b1e0942646c6cb0d92323258bc83f162d4a7e18482baa38321148e09164a5371a6436783490b1e1a2a937ccc10c622a528c5d291231649ba5d4c4fd0a0e2ea2933d2670c5e18c4531526580c24992682c4a517850cee2c386410676341294bcc8b0c6229ea948d291252749bc2ab8c52a5231554937528f8bfe187a946c54f028e4a1e28984e0a433051c90c527d89e613828e7c4b30cd2473a5abc55716ad49ee19e834ca4f3095c1a64a818c622a0293bc4b309b149d62f185e10942466a939c6391b3549c62aa8a7aa317462c64951cfa39e137a122c24504c949be63d8ca70ab631721e6c695079949b636386cb191d0f3639a87b9079949ae2c585e90b5149a631c85aaa407333c1dd9202a4cf301c31b8a8ca4c714fc29e8972a4c332b431a8a8ca4bf13cc9274e59a2de20d43338e589c631974718525780aa02c2929c53f0a66267a927c14709c12e8e27e85071745272e12e825b1395493635685930d15491e12e825b13a949062ad855518bd268e4d18c7d0a7226b24d1c5330a7e268a91fc6fb072948a6342867b245147b68f6811f234102ae055849aa47b46841cb8313057548ee3478af8a4731a743508c56a46f1a7c3508c6ca4530a0c2f34b158d1e2c521a8d22906a148c627f8c58a457095c50c52298262137a5fcc343077e0e524d3c9a70a7a14fc4b7491d8a8a24724d3cbf90a8a269a5f1c62f17c52ffe9148bff0a8a26ba914c53d0a7e25e249cd2291566151449c52298a7a14fc4985227864245da611cc230a6e2f52615cc2b0a6e2f7290ec6950e69307e60f85330a7225fa60fcc1f0a7e25f238dc71b0d65486e1a1839c99e318b46788dbc9b0f36f4409cd871025485e2a1921697db14d42a08bec901f203c6de52198446078a909c7872425485e29a853b133137863678de0a42b14d42a08bf6a42719741a6521189f23182906c5030fe547b61a191a123da06ba905c66d0ce2177a4ebc25b13ad481620785f109fe1ffc41d87730b8141162c38641208946e68dc8c2c989b1b1c34e8c4c9a63))) (q (ReplayFast.packedGroup 6 0x74049802f01220d0c1cd826d111a16d4437888b10ee0a1c76d486f9d7e16d400e802f04da09a42f780d9005e0a1c438886f04ba3b6a446c01d005e024c0488343073609b466780d9019a239c44c888d04ba0a1c43d83311c4a3b6a134c2691d7e13bc46945e581b60364328446b8376084a134c46b04d2036c06c85e90d5a0d9c2f2446b8b5e3afc04a80911d8a3b2c29583e9114211ac3ee9281082a10cc76348a1812a3b2c0478ebb09123b1a134c269120d2256940841484d31aa406d80d9019a023c00e8093005e02442f48da524360dec32186e30dce194419c82ed04d2451c77f8f050dfa228243ac01d005e09ac0498091075a22d444a8db310e9228600e802f04d6024c04888f11162221c4508db384b63b3c1c28edc837b36cc0de81a4a28f023c04982e70553224c48182a9115d3afe483808f01b2033400e8093005e17a46d2826b1dce3afc781c33905cd3afe0478ebf01263c0c165914710de0a5c78552538bee096c84986b4a2db15348b69268a4571b2431785450e693dbe36a8f138bee3dba585cb0b0a7214d44a24b0b928e150c58549498a7a15144a44c798c763c4a62cc58f04c249a25f0d253135214e463c42e38d320b8a562c40501e12aae5378d1494fb111c74a4a6f88763a7a507c16b06dd132e9bd84cb0d2e31ca265c4cb0a064d22505d2250bc12766088815484f708d4145827a939730e412d8a0a92bb01d442ac8550e51132e2658acc901f272c9158a7c89974dec09b86eb0dc2132c55585050a0625741f68ac489974dec34b84cb0a0631ca265c13126f613344ec869914de2f84632937b099613344ec868d04b627e4319880f141d2f8634c8ccb17c2272c62c4be18dd61a64370869726f929be5f08a6ea6fb0fb43088e9497c313cc37586e10afd29be34c869718b2317c71886350c6629bc6658be085c70b8c13346678cce0d329bdc69b18314de634c86970c214dde34c805304d6090413386ed0dd222742db82eca6eb488c3fc4c2d8d321a6c6168a0704b62ae2863c635218d1f0e3e1840aa6e713cc7084b9ba4461f0a567c0f9144d2aae34b8ace92cb1a5c34d8b9b155604dc4b24c1b8c5a203a567cacf0d2e1a6c60d813713294d2662e8acd044a04dc4c949d994221a5c63986990bee3192489c9d9026e244a115c6eb0dc208ac2bf4c1380964d22562c69b131e2b1409b8c12865703fc195536f8d5a0dd28e6c25b261d04860908038a1bf04c497584f32399431e12e8e30a1871a2c1b185e6a12f0adc1cd4f6f84b638c2775c4472215389e7b78e271dd53dbe7b7828f051642b27b7d097052a431a005d0df2186002c7b750478a9606ba05ac04f0169298624482cb14c13d7e9b790471ebd4dc631c85aca6df07047af4bcb8cf62f2a9b6c2cb0912298a9b3c1eb01fa1cfa8a4c315058143862a684e0a1b71a4c2a187349b5b36b486d85b121c136b62da85b32291349e9b38dad0382349a9b3c1bf037234aa7afcf6303723d7a823c1bf208d17ae2f59367145d4dae51089dd04ba27529b4c25704b22b822f5d369143e17ac51253698be617dc655424580a609129b3ccb10bde32e22fcc5f919614d9614d807aa6c7010403a47998e761e629b0c2470b9e0a1a9afc10f035d3f9e0f58fe6a6bb23d41f7535b807a01d29acc36706ba0652195c2fb23ce0caa241c1e909064b0a3a6c74d0e654d5e029826b04ca4d5631d85a4a46b03f491a507f8ad641fa8bec10912793ade24e83f107012b5656a84150022005c3e84e59861e16f48be48eb91d6093c2d54849886e2122718ce590cb238c272cce590d6538ee09b854323192cee10d83bd03291f861bb822303291e2634785451d6d145e38085170d7511be27c8e3b16750ac63178a0083af07ec0d641d583ae0752005c61d05f6121400582c70012001c23682af0f121f82005c485058e187417d80ff0016028439587810f220ac40cc846e8c33017c30c490d88fe24329a9c35506be45729a8c1f709ca4c929a7c4e71c094d361f48412a69715b40f68dc0a6930f942189347899a101a9a2c0f700ed4d0e31d8d9a89a703d4156803f1c55046608c811109a50e2e19f838aa683472c366833f0cd61cd429891ce9c7720d43f88e3aa67f18ec8b685aaa63b0c541268e08a42f176c83c432b85f60caa4d9c0af1365188631686208c4718b43114dbb8e0a36ea60fd217183d36f631e8f1281e318b46de404781e2011a591c6c71645476634a91d8a40f1b3c9034d9f8d561c041bd8d9ea33f0fcc8cf525d860e4c72736c0631cd93a46030925c99871c14661449580c23a42249c4950dde124a5f5c4cd0815289e223804300e91ec65f5843b232e1ec400a8005144d135e34984d6a67b0cbc19680e8a67714dc38850638a1a15e27ffc13725d51c562a0871489b7143c26d4fbb997e18bc6064f6985e20bbc19682c0909b418c7dd8f69149a3ffa012c3a30122024c06b80d9109a009205ac10101694ce62c685a4a66f1a1c33c836ea66b01140f5809c8bb3176434553338d5a178a636c1fb102d0e6601c81ab07312e5e5cb8c6c85a30aa4168532f867e4cba591c6cb0d9a2c8a899c4bd09bd43e604880932341427e37381e2a13b43e48994d97a1ca365c84e4f779eee43b47c282cb21553dde84f82c5059e3dda84fcf69058e427a997c3ad0715451e06680d90661) (q (ReplayFast.packedGroup 6 0x9dc3ef807a9d770a2c74dcf3d06ba3cda713c0431e8135ce6d68ced01fa15bc25487e9250235ca712c2f305ea0bdc17d8f391e6e4d847a54d6785ee019407f849f1e8a02346b38f3303da4a249408d731b5b10dc4484d73a69a13bc2718f2f1adf05bc7a34d67811a01946b98d6f25024a240fb8d6691fb35cc79d80ff052a010403b871f246623f479b82f71f5523f66b98f3b01fe0a5402080770e4e1e6c38f922311fa16bc6d68f4b093e3d149a684ef09c63cbc6d9c16b1e8d36b679d829501fe0bec6948327058a3ce21c8c247047e0b9c03282c3185a3ccc07e8dad074a0bbc37781e30722230e1e78f3c8723091c79c808b049208cc0198f3f072a0e4417f81ad1672230c7984dad848e08fc8be82e6939b092c1238f3904a603540848f3b05ce0b146d684591e9216a42f78297139936b601b919a9b43466c06a80829b070f5479e4d6fa69a359c2738d6e9b0303fc2574d73887610dc75c8d6f83023d1a1c8c1eb03ea0e426b3c1671e5d35461ae8f3c91fb23f49424d4186b23cf266bc7131e6133460458f0e985b05fc79e495d8b7e03fc3fa8eb91e7a06140bf8f471e66232c21b895d0fd1005e2df928125ae105400b802a91233d1c411c1851e791fd607f8305051e1be621d889080bb03ec0f6805c8c8b16cc1488ec30ef21d5c322861d234e3d121c8cf2f02ce3cca02ec5b3052201740458089001e3ce4798882307260c4c16182bc80bb0bdc03187d10fea4a8411982391e6a0b0c79c805d19a21be41c8923c97ab455c51748a78006003c4534b91811a351a5bac5b91e892a9603d8eb892cb29b4797495da50224ee47e841492273cfc1b38f2e920f34a479c48fd87ca3d0247ccf3d11ef05b40b88eb9087e3d1a2e5c16d1e7917162e585c491e310bc21d8f1e91df3eb45ba4871874221c2476c48b08fe3d122f2cf5f1b2e179479e48e7878e428a404c0f9101222a245dce0b1b0a380c45d8d5891cb0f9466b42a78d320a9a469c1e909ce055a465c573086e12ba462c02308490866045821891874a643d148bb89ce132a45bc0ed106d22d602a814c910f1a6434d8965127617dc44348b188fe22a430e88ab8fce2a2c23648a988fe12aa450c6fd1721227e07c845112b9223634b869b113e223427a84fd157d223644f8697111a30b244fc6990d2e227c61684f91936096c50d489f8d321a5c34d84f509fa272a44ccd9d1d3a35cc449c4e50995223e2508380911b13e456e488b994612aa443c91313e12216694824f05dd220e960849510eb005420948718736080c1ca4869a6222a9225bc28d05263bb219bc12b035909a671384b704d20cdc71384b704d23b7a25bce27052e0a641468eee866f0a4476d43318d564ae2154c43b22a909b62a1854517a9036e31791c08017002c47688dd0d96002c34780d9019a0254047809301b621c46a0833108fa14dc4658903112612dc233826d10ea0aa44348f75113e220c16790eb066e36846b38131241a2392441c87101b60cc446e890308ce09b445785371a821b2c005868f1add09b644988cb012a023c016801d1106227c0a68869013609b2441c3a31a7a462a198c8c9110a49cc1984871910a4d0c198464f8ca22722198c00b110617cc47b40db81b60cc445d864f0f6a237404888c3251a21a48fe887486630cc406dc5e90c76221428980da866321c40a3813100160f143da88dd0d961a3c06c80cd012a023c0498331066e227c4648903112621a429b846701361c447c18f75237a0b141a948718bd221c4442c8c30c9f193c00548718a2621c4270487b8d42360a43bc6cd0d9222b243ac893055221d446447b58c721ed243ac095011e024c048809b1eea3d742338199115921c637780db81b600c46cd838108b91ed62a68ba68c9f17ec441437d8a8e14342704331918a223c53141df8bc217aa005c9070016036c01881df0701086617f8e9083bf036c018800b233617a41be81df0bd2144435492b083bf193c354833101b2035c066808f005a0074049802f0bd2147435d861f0dc61b94373833905da09948a381df043208c46a8886883bf023c016801d012205340ba81de8c9f002c2f4887301b600c4373851d0f69179616582c71f6d0cc600580db0062241c8cd92e3070109b609b8f44810b17a42208e9a8017002c06c80cd120e09b4327808506723602042c88304da033406c833105320a6c02f8095011e021400e8093005e024413285e5214642a482690a71ece426c143835d06b20fa422080ed0b5e3fec852841503de0bfc38c464f8d5617a437392b88bcb0364066801d005e0cc4132826884db17a46d2426985260a6c14c908e801709a42f289070bd209b406d80d90c9e00bc06c828711ee002c4388efc90e70d0c87c400b812621cc04a8dad011e02442d985b100164142439c8730b6616c485e4873a1ea16d485f48718b6a3ca2437c09301220d0c1cd45e581b203342f483391b4a241a134c2690bd217944e445ef9e6a165c7a0426984d217a4483826d8d56033400e80830a3a4ac2134c26901b2035c2f4826d0bde23e447e88ab1b4a0f0c45b83ad01b20074017828710f609ac779828d1dc517be13682691d7e17a42da886f0bde221406c80d7005e36941e18287110e21cc43a8ef290df036406b802f11de23c44548da5078622d41d682871de509b61348ebf01b2) (ReplayFast.packedGroup 6 0x254a3b0c2751e6603740388f370ec23d24149807b0e5220163a98db48ec309d479980dd0e9e3d0c0388f370ec23d2c2e68f41100a0bf479c8521144e23b476d48059e8203740388f3700c607943edd2890ec74b1c513476181ba01c479b806303ca0c1420bd289258e0b365138f4084eb03740388f3703ca07f40fd81ff0ec63cba06ec0f901fa0372060c5af0e9e3d0c0608eb9185a3ccc13a845908ae3d247a08f470ae60b343a78f431d6e01c479b806303ca038c7a288ed07ce12a43f487e50f8e479448682fd05ee3cd479c8f3b04820b5c15d42758e9e3d0c072842881831d840388f37060609d479f841701811d867a080711e6e018c0f28a270e3e47d48f28089001a3cc496182011e5d0b3604682cc8e9f01c479b806303ca0394071874f1e5e081410081fd1e7e3cc47998303011203f494492810ec23ae421d87db1e96496449d47db8ec23ae421d80711e6e018c3a78f2f03fa3ccc07e82011e6202240f282051e7e0c0c94492c7250216fc3dec075001210523b0c74f1e5e1d840b787bc8f8b10bc42347bd8e9e3cbc0fe8f330ade3d1c2bb843709c62e823b0c74f1e5e0804798808903ca01c479b806303fa3ccc07e82051e7e0c0c944928101ca038c21687611e8e138c20c8d130b5e194c7a5474f89de1d3a3b1cf3f1e62338c18190a88ec310b422d8f49100a3d023a7c7611e6603f43d88eb90e9e22423b0c0711e6e30b40fd81ff1d723cc479f80f909de1f123a7c0711e6e139c7d58f33185a07ec0ff8eb91e623cfc07c87c48e27172c75c4417911201ea1dac24d05810b3675b8f4484df114c30c424981f603dc06ecf33185a3ae206bcf2900f10306102820319ae3cba038cd5101ae3cbc75c80c100e1035e411826e80e33ccc0ff8f3f03f63cc403880d7082e3d2c38983070e9e0ed410580f721d5035e79981ff1e7e07ec798807101ca038c06e80d71a3a3484124823f048e3cd479c839d070a0874110821b13ca24444f0853f03961d8c3b086d70f7a0b344e091bf05cd030675c807101ea1f6c7a58417047e3cd402080730e3e47d466980c1228d334e0f28203209a338c0a947db9d7203d40f287db000600140208e911e6a0bec1808de51e76339c79c47db80e203d40f28cd300e600343ed4cd380be01c40f280f50fc64914798830704063cfa137cc2d1e6601c40c5835906ee3cfc7c18f3b078e27b2038c26f1e5e172c038426f84de01c2469c75123b61062137c26f0b5e234c2e785d31e963d0c7a08c2d1e660f9407e842f19a6105479f87d30406465c67181da91a70a0c7a48f831e760a5c79a843d80a609ac2c5935684df03440718d17050e3cd40108037010610f47a482971e7a09bc79d443d985a3ccc22d8ef31e8e3d047a188d3083746649a7407183ca038c75c80711a2e34a479a91551e723aec7a5808b06023cbc79e8359217a3ccc07c81fb19c63a42038c43d1e923ae402f81e50b5e173c7a580711e5e081410081fd1e7e3cc479983070dfa022407a8d5480e310f47a485cf0ba63ae47a184ef1e9616bc0f281570ea2476c85f841b00e2004400a8e9114b30c1c7fd443d9d720344071829b1e7a3cec1ae83591e5e03048c08f32882f038c14385cf242e3d0c21e815d1e5e13bc071815d1e5e3d2414385af03ca055c3a8919723b61c944118eb9088201e40048416887b038c14385cf1e92485c7a185af03ca3d1c21e815d1e5e139c0ab875123b629647a051559e6a0a648a3d3191e9143ae92e8f3aa17f13bc20c50bd81823d2475c80f51e7e03946918d1f1e7a4c647a58cd31e86174c9a94cd383ca0c1c2778cd2a15302247484cd3892a334c04590a580223ce420d85af1a5137960608f491d7203d40718de51a2e3d0c2d78b6f946a3d02060ceb91e7e03047a590a505322dbc79a50a581823d2c75c80f503ca429479a804100e61c7c39091f50e72055c96184ef002a3d0c2ed8eb71e8224347a250a581823d2c75c8f3f16df42945b78f4281833ae407a80c103ca017c7a093271a4a4ca438f50a581c6176c68b4b6f81ea079406880e3088213bc5b782f905fe3cec79c909b85ae0cd21dac115011207941da40c19d720304180830705f63ce479f8f3b040a080c7978f3119ce3cd402082990fc5339e1e082b88c8b01b400580e919ce0c5c1868f391e6e191479d508f860a0a4c24e86491e8a114c07c8b910ab212ba828c8231d71413682885db2099414601b888f209b13bc7a14ffb9a823cfa7d6c1f51d953eae07e88d311961d4c3a84f8382120c2c0dac1b51e7908f6085823c9ecf0f9c2364f5d87ca03f403287e90ea64a0420a85af1a523ce404583011e0a1cfa794c44d1e81209e18d890f094200c4074401383ea0184007928925824b5c009827e801f003400788269e0b07a47824f0f858a0c9a782cf2f03d60d9c79f47df8fbe01da77fc31d041202040864ef388b2174c66a84249ddf007404a80cd00163d147a4808308b235cc7a14eed80ce042407448079e66017c03780eb03220d741bb835b1e6e3cfc18181eb23ca201c0458f351dc73ce476fc2d70665343e68784e31d8a3d1a687c8f9244603ac209801100123cf403a835d06b64b1c79b8d0f1e7d3b760858f3301d63d046768a27088e3b6e39487530ade12a2767c1eb05f24792765c08b05fe4a22763c1691e793b160b88f3c9d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18417f80dd25823b2c852400f80563d0c0b48f4b0b7e005c79781f709de0bfc08780dd001e4b020b4c0171e5e07dc0158f4309de0bfc08780dd258200d40468f45093e4b9a093c0171e5e07bc04482ff021e0374748411b87263ce2015c02b002e3cbc0fb80dd021e0bfc24e8f45011a3a42015c0352336046c8cb8725024e3ae40158f3b02530924166412782361d443a9842d185a115c7998f411e8e15cc258882280ef01dc00382768237005c79781f7002e3cbc08792c2805b0a4c45384ba8057005c797806105fe00d4016830b061a0c2479b8f3f1e7207d4045802b01ba4a22016c0171e5e0bfc0878035004e00b40098d231a3e03a477680eb02163ae479981e925863a448cb808900061c947988075025604b421684530ba23d22015d2d71022373a00bc035002e3d2c01585d90236005c7a5830f1e760c6479b812706363cfc12482ff1e7a05b475c88f702d201ec1eb8f32824f0a3c389402b8236005c7a583191e6e0c5479c830f1e76092418d8f3f024a3cc409481271a46347c2d785c51e920a443d140178056046c00b8f3b06163cdc03181251e620b0404482ff1672172c79e8eb901ea2222015c1251e62046c00b8f3b061a3cfc1848f39070a0c2c79b823901ce0bfc01a9299056618743ad40179d36046c069801f002e0a3c4ae82911d723d0c2938f48802f018c12482c10236049479880890252049c17f803525ea1e6c8fc802b1e7e005c75c8c2d0f963cca00bc2c100c60494798808905fe4a2408d80e7006a0aec7a188f9002d0aee1c0919b0b5e10b46a3402b81ce034c1898f39047200ac15d8f42858304940f98f308577004c6918d1f0c8a3d242e383808237046c0d2cf3f06b63cf208dc1251e62049c08780330756046c16087590576127c0d242bb823603740928f310756354479b8129024e00b40198d231a3e19542d785c51e921cfc15d87a383e20bfc668475ba5ce3d1239fc01305220a4c79d8eed1d71195632a811a834b3d140d28385057517664478f42858303740928f3103e2354479b806301120bfc965411b81ba046a15dc2bb1e71046e7a585d9024a3cc404482ff03e2354479b80630e7e046c16085bf1e863adc7a2852b138117662d782c1824a3cc40f883ab1aa23cdc031812705fe00cc15d8f3904720b043d18f3d058605b475c8cd10516084479a42c181120bfc90f42bb8582068415d43698bae177434542ff8eb60bfc52c8f4a85ff043c17f84a1093e3d0c7a285d506d23cbc27781db23324d321b4c75b1a46347c092812906d20d9c79f931d13c9175621d8dad1d710bfe3ad82f3006617541608f3905fe3fea2eac02d05e6009c3ad8035003e00cc6918d1f0696334c14385d50bb1334e01a837f0eb60bcc0878129025a3cbc9738f311e8a19542d785db037a3d0a3adc2f3004e00b40098f37060a3d2c3ad8cd901d11d6e79b82fd1e720bcc01982c1060a3d2c24f8f4505fa3ce41818f3f021e0dfc1c98f310a5606943ad811b1383247c7a0491383f20d6c79f48ab83ee07b47978ec71e651f6e02f80dd0fb509be7a288ed104618741f388aa849700dc1c08eb7111e109c7a28f4b011a270479b82471e721874125845508b23d1c75c8f4119da15ac1f388ab0f99092e1238f39060208fc79a824b01ba3d246698eb90532010413781f703f2244a669cf49185a115c79985770b5217bc8fd49c1811a10b406e823300c60c144e08f490eae3ae46168f330ef307b457d47578b660c1414982790ef21d4c3ab908e938310b422a84591e8e3ae47a08ced0ad60f9c02187cd1b861f9c1458a8b1e6a11b4120861d1e71240631f8233004216bc2c986ad0506178479b8901060a09fc75c92330e3e27025bac345245249324f2c2ff1e7127860fa92c700c203747658f390e3e488c006801523ca0c0c17c8f371e763e0c75c8d290b5e176c9428f42920f07d403080dd13821c7c963922323ea4b0c006801512a63d2c2dd8f43250a3b2c2d7890693830374166400983ea018406e80030012001402092c31e6a1d4492d824f23b616bc9428f430bb63d2c4a9c307251124ee0318f3901161c7c8f28f3d121b3cfc0fa8f2f03d622260b48f3290eb16fc20a48279e8610b441385bf1e6e3d746da48279e860f94216841525021fa46da44b181ba12c44658f42896310b42b980dd096211f4239482381ba23b425448058942004c1878eed003a002c4808f488707023406e84a1185a3ccc033801309ca39b479f831b07063cec0848eed104e002c7a4438389ca018c04681ed01ba004c17b83831cc24b040db935f1e611d8617b80fb046a09e48fc8dd7011a2dd23a7c89101ba3cdc7a1823500561de43a98c2d11963cca24acecb1e710a3607a807484eb21d40ed420586024c82100c4950825054e00982f305f63bb479d40c5851a0a4479a85b71e75004e0628eb900263cf40c28f4708863d02062c013088e3d02060d1970e4a0b32038c4570b71004e0f282751e66004c79f820504063cbc67180711e8e13940a988050ea101c63b090508027037406087611d72004c13a8f3300e23cdc03181e506064b2c39d856f042e034407183c5078e0ce479d401381ba1d3c7a180711e6e03940468089018a3d1479883f10402080c7978f3f002613948cd84571e8d1d8606e87610112000c0068f310402080c7978f3f1c56) (ReplayFast.packedGroup 6 0x1600580371d72004c06b80050526091c79b8f3d244a0d6406e8f41089a0ae451a8f4285733d0479f8f4b093a108424988ed1141001601b8eb9000a09fe1608f3684df4744143400581ae3d2c0058037002609bc50b80e91e72001476192330e3e00dc75c8f29006e2a92137c305006e3ae406e826f1e8612747a2845317221d5c0f981f904723cc479f8f3907260ae411a8f3484df110438540d78016004c18780d701d1091e01b8eb905260a6479b824f1e69035e01b8eb9093e3d142508f4324aa476c394845301ba01d401b8e271d7101761e98f32806f09fc2d78327006e0cac79d4037864e09fc2d782471e8601747a580371e92002c0338013087209bc18c80e9093e035c7a287e907d22252193c0371e92042479d82471e8610e413f85af064e36043f4928105fe3d02193cc2d0ade3cca13fc2471e8600dc7a4800b185a3ccc13f8f370b6a0c9c06980d501d6042439f8f3b07060bdc21c83d71cfa2b52193c2471e8600dc7a4827f1e6e16d402e8f4b001630b4799801304de0c9c79d426f9e6e091c01b8f490016019c009829104de01dc074426f806e3d2414882471e8616d402e8f4b185a3ccc18a831b1e723cfc1378ec28657091c7a1805d1e9600dc7a4800b185a3ccc0098327861e12c419c8f45078a037421c83e9082a07b42b787d30e76085a13fc2471e8601747a580371e92002c6168f3300ce004c18c8d2920f2345c7828f3900423cd413f80e9010610b41c88c2d1e6615bc06e808b048e3d0c03284af15f61fac17a873b1e76085c1e290ae84ff022c1238f4300ca00dc7a480eb02123cec17a82c5052e4a82123c27f00ba3d2c12384a1010210a213fc0371e9201747a588051e7609240058067001e16bc2ed8f3705ee0a4413f87970f3a4b5c3a98279046608d479a805300720fc47a08f45088a22a213fc27f1e7201747a588051e7600dc7a485db1e6e0a4417b85af048e09246168f330b960c9c79782c31dfe0cac3b08f348657014c5b8427f80ba3d2c4028f3b006e3d242ed8f3705220bdc2d78249185a3ccc2e58f2f03d23342123c05d1e96128401b8f490016019c009824701d109be96b87970f95091e6168f3300ba3d2c18d8f3f03d60c5479c808b100a3cec01b8f4906323cdc148806305e609248f387ca80bb00dc7a4800b00ce003c02e85af0b6616c479b8f431a523ce406e826f1e6a014c11f8d170072034c1f183f1048e3d047a2842d116109be01b8f4900ba16c47a185b31e6e16bc13780d3139a0a1a137c0371e9201742d785b11e8603742d98f371a523ce4180800b185a3ccc0098247085a115c7a08f470ae612bc13787ed093a1e6c9128f3b052e3c3a123c08319aa23120a9cf3b1e6a0316184909a80bb224402e8f43006e3d2421c80dd185a3ccc46587e92502138c20c405d806e3d2402e849d1e8a054c79d80c5084216dc7a0849319da2fa42f784451715031602e80371e92054c79d8247185a3ccc2b78c9f0aee115c0628cd51e6d091e512849d1e8a00dc7a484210b6e17bc2498ced17d227fa0a9c05d093a3d140468c2d1e6607b42b780dd05f6054c43e8ced0e2d054e18e80d501ce00dc7a48291052e3cdc79a8247084213c202ec0371e92002c033800f00ba054c79d8291052e3cdc79a8053047e00e41fa935682a700dc7a4800b02a630b479980670026042450b8eed244a3ce41868f37011608e479f806303d609fc06e92d712a5017601b8f490016004c02e8f3706563cec08492248657017479b8c2d1e66350479f81eb078e220443e832a80bb00dc7a4800b02a630b479981ed00ba3cfc2938f3b049212ec3e54527985a3ccc0f680371e92002c0a980670026042450b8f3901ba334202ec0371e92002c6168f330026017479d830d1dd912ee03180371e92002c033800f0f2e1e4c96b8a9d04f238047a282331e6a0fc4029803887070bdc21c85b51b021fa494092d7108100de2e58f2f09763d2c2938f4308b217344878c7f006e3d1490b8f3707062242293c5271e7638942e58f2f185a3ccc06e8891062707a421b84e7062600444414313886e0c4a2e2c4590ba633542144527985a3ccc77785271e9612ee25d8f3c8a4f30b47998013100a12c47a18d731e8912ee25d8f41185a3ccc22c882689773d042e58f2f030a3d1c2728f47088630b479985730aee2e82258c49f061e3bb21ebcc2d1e6615cc6b7431383d2139c10042ff885e200a06bcc2d1e6636b42b78d8080ef3d0c79b80771e6a0bfc7a587f50e9e3ae203bc2f700ca037406a895d1e96127c7a2808d07d2175406b8ad525ea479494485b523f21c7c9408f490826138c7a38077117a3ae206bc1ed03ee3ccc7978c2d01ae3ae49a691db0e5201ea17fc2f7063a127c7a285d5011a03746b38eb9008223f430c81ed1e65091e79d8249094212747a58f45050e08fc1238f351e720a5c3eb42c19e7a0aee1ae83591e5e241c79f42b39e5e07d44b241698632173c6e340d789c636ca05fcd831e65001675c80f51e663b1c79782491e760c2c79b8293061e3d2c2d983091e723b0c919871f0eea465c05f92c3000a035a093c1ed153900ae0458017a3e2373a007c00f1e6e05a400b8f2f03ee00ac7a184ef024e3cc417f810f01ba4b040458f3907260c420b4cf3f00563d0c08780171e5e076c3a891db24b6003c79b81f709de)) (q (ReplayFast.packedGroup 6 0x2e2a175d2e709250b363828dc4859715b4271841326ea1422160c44b26964b2414642bba46a1d0c40d42b98e22197c2cd42b3823e06ba13fc11f03f606ba13ec055016509ee1f9842684f331546544007800e09e42fa85f1195509e62f68cb084ef1c64472424b8496438c85c828b1e59092e25b8efd05324262124c51d0d56187a123c65f22dd08d6372849a842b0ea40ee420580b2014c0c641b58cae23020d2c6fb26dd066e7bf83948027004c7c38f6b058a3de20b4c6e30de20f620a9ca1d143227f45038405213904ee5f98633190504a69668c7a8237327c2aa8cba821b0e7c1ed40dd86863382067c67b0d120dba062c8f1088e3c92061c63b0b55030633c867b236102fe07d92a080f31b94039c6e309210106343867906d900de0fc91e4805b0c6c68040178a5613b2009c01321de0b2c8564013859e0b1c850400f8dca427a004c0fd23c9001e4958cf9178d0016016800f1e6e3fec002800f1e6e01e400b8f2f006e3ae400380c901d60c1c0048f4b00e61c7c4f087d8801f3cf400b8f2f006e3ae400280eb017e3cd4020800706063cfc17e8f3900f2003c00987e31e620e4c40b40bf800e0c0c79f82f71e760f3c17e8ee280f3001c01b8eb9048e3cdc17b830305fa0a2c79d8f3f1e723cd479e83cf1dbd00b679d800705f23cfc17b802c800f01e4003802d9a823cda003c02d000a03ac0608f3b000e0f1405f88190e4d001e0168079002e3cbc00280d30026030c00381ef1e6202fc38f923307861c8c08d400781823cec01680171e5e001407580d5006e3ae402f91e525124914759871f25ae001c03d8279085a103c2d784291e85030e00b8f2f000a03ac01b8eb9018629b2060c02d002e3cbc00280eb006e3ae40858f3303d229b2016c0171e5e001407580371d72017c1478f3b02163ccc0f4802d23ca1c7c05f402d802e3cbc002810b1e6607a401640bf800a03ac01b82cd1d7101e600b8f2f1e7e07d400280eb006e3ae402f8417005b001400b8f2f01d600dc75c800d01824b0a00bce9b005a3cec00b8f43000a03ac01b8eb9051e10ec03d8d0f0e3d00b60d2800502163ccc00b8f4301d600dc75c805f03d6354479b802d0b5e16fc7a58f411dba289c7a292c70a421252016c00501d600dc5b78eb8802f3b147a3800501d6035401b8eb91a46347c22880791e96005c79d810b1e66064415d835b06c20d5c79b8f3f22ba0c0c0f585af0b9a00b47a4409189fa140c5a6407980f2005c79d4079806e3ae47a38451001e001407580d5019e03346918d1f021606441b08357100e45741f9871f120200e401d8074802f00dc002831d1d8e0432002c0171e8600141238f3705ee00dc75c828f00f21c7c919827704fa001c2d78eb71e8a08547a04079806e3ae4094800480ef10b42dc405d8086111c03c4017881a00141238f3705ee00dc75c828f0492004c3fa807708763d2c00b8f3901260c5407480691e5e07dc42b805f245d005e1238f37047200dc75c843b000a091c79b82f7051e092475f4005806e3ae413f805d000a3ce417e808b006e3ae406e8f3b017e017c00b405d9e7a3cec425890c800b00dc75c80050516054a002c0dd1e76001403680bf00263cf40628a1700ba12742508f351e8a3d2c11a808d1c020c148fc80910fa1031679e80dd1e7602fc01b8eb900be3ce404582fd1d8647e497a80919226375c797405d818a3cea002c1b51e8602fc009824b1e8a001479c8093142e489479b82b300d23cbc01b8eb900ba13ac181827a80bb07a40fa805c800b3d0c05f80371d72092c7a292550faa47e40028dcf1e6d001609d82a31e8602fc01b8eb904963d1492a87cf151606d40028f49002605a49128ccf1e960244180861d08e23cc4275819b115904ee1258f451e8604ec49e8f36827702fc01b8eb924aa1f3c94c823905fa13ac09d8f3d1e962434102830d25f9092e7a180371d7203740da805f002602549128f3704960acc79c833902763cf41868f4b1e7e243476592d70f810ace0098e21142d092e0da8013012a489479b8f43017e092c7a582b324423ce2159c0371d72037402f8f3d079e3cfc4868ecb25ae373a125c0371d7210ec06e80bf00be0c14125828b1e6a3cf41ea83cf1e663cfc0f580c51e7224ec76592810f7906d607381b484f7230c79f424b806e3ae406e86f8842b111c404405d80ba3cfa05fc0bf02763d2c1238f370b7e3d0c1238f37017e04ec7a583051e820854009806d142e3ce42d78eb701ba00dc75c8f4511da0f9c30e846d0ec61f7210ac49d1e8a023415940bf848e3cdc2d780371d72085442883351e96039c179830d061216fc79c8f431e82010c05f842518fe0f8c7a280371d72037422388b0817f00dc75c842d01ba24ec14680be842b091c79b85af042a09ec7a1824b1e72022c17e82b39e8200dc75c88ab0fb5092e0368037001e004c16b8a1700b61074125919484f7091c79b85af04f508561238f37065a16bc10a8f4304f716fc3258f4a842b16bc1238f37002631fc13d821509423d2a10acf45011a03741e280371d72017c18288c31e7e1bf40fc821484f701b407480310849001601b8eb9000a09fa123c03705823ae2002c0050016004c2d985b51e963d0c18782ea81af09ec02087de800b3cf400280d701be45fa06bc0371d7201ac79b829300d2037479f83030565) (q (ReplayFast.packedGroup 6 0x8fc47c828701ce082c07181d50d560d7c33c867d0cf60c9417980d9223234a46fe8081117a17142168567062e00d41fd819b102e108c544847d23a60edc118808b0ad623b481c431780ce0ecc18b43b78ad6404a1d9c72309b90c5e2b389068463210480341d5847e014c47c9119064a09ac132863b1c5e082c2b3828701c634a46fe8081117a0a9c18b83c50e0e24340bf823106de0ea434181d505d90c5e11f90792232159c14380e31a5237f41d983770fc2333c0d1831706de136419b89011bd22a24161856b2086404c7f486fd08e21eba1d9c3b7076613f45ae43b7a086409c37e8b80864b082c11f88f9050e036488c8dfd010222f4029806702ce05840b6935902b609ac01c86051bde0c945ae8b5716d10ece2b387d0864b159c192420b847e23e414380d9223237f404088bd00a6019c459826b0c0a082c0b3816d26b2056c01c8def0afa2db4192c8411e0d082e47c8053047e22cc13586050b2a0a1c17991191a5237f404088bd0b8a17a4216825304e201bc466826505861f0c49e820b11222472105c0fb03d60c9410b829f0eda1dec3bf820b239620fc1d983b70e1e1ad4577489181f624ea3e1c891202240348098fa3200a403c07e81eb0096022c1f284cd23ca1f0a49ec0fb078e24ec48e48cd91f2014c11f88b304d616546fe8081117a171421688cd02fe3fb47d08ff51fee3fcc07f804b07ca13342578b310815233680580ff119a24ee3e387e9095d233680d9019203a23347d2492b899a012c205491d9f4e40948139023119b012c1f28bea916708fc47c828705e644646fe8081117a17140b9816102f210b42be88b32036138c4668fef00ca244e07e8778916706547fb90391e0e409c07e81eb00ca22cc57d48f980a623e2486c56b1219243e7f685732025229e18882ec882b105407980fd1e99105647b84a90fd21fac940873b082a229c8168f55148a40da486c56f1fed241e420901c8f5f03fc3d749019082409a47ec23f0879045e8198f591fd63ea408b903c91f308fc91643279b260c9c2458f5691ef1cbc39992810ea6105425490390ae63fd22d9d017202216cc80748f18c7a4622476c06520b923960f492c28f2701143c948d3949a3f2242bc23f223234a4029885704c9232e2f989ec918b0f1c81348c3977622c62a28bd8837b402c87e9055037a43fa455c96712ee25a45dd8644914f443c83890571f0215cc23548a189f2140c5064897937218bc4ba4895847e2724135489180c20194808488f91a6055a444cb7325d22dfa10cc1f5043122061618de890fb014c135485787423332428c05704d514f629e891c909f3ffc61b484b8d8e1b345a04841a2ae329463984f5188d0c961e38324873b0e740f781e903ea41221cec39d03ce07c47f8439d9fce3f920cdc19b0739209e3b18975104714fc5fe481994f2235a3f7c0890fdd20462728dda824f03f409393169013225c35848078d36213a402c39f0729200e8948f9121e244848598cbd14c11ffe2b58c308243019c02881208feb275c4ef825904b628ea3f9c16706e11fb656884f91581076699681d88fc7022c17a928888db11b466247df9cca357c9a647dd8c7a126a3edc3050bcd1f668e9868524d11f5e28990e08fa71a4460d47d196ce2e0a3e5c68f1d311f0608384f08f7b180474543cb875a0f2a3d5cc410c5e2f62214c0fb08511e8e2c580c287970f2c98986b48f3b18bc55a479b966e18bc5834799806a008c0a64027960e18cc596401b8036009c0338798862f033c18b859c8f3305340c6432583d603ec1928799042d1e5e76c816d1fed1e4e24283228eeb2c0c29f89428ec714f42a289aa84df1a1c1374761878e408a3adcb0f0eb3253409b8a9a841f329410789bc8eaf06e4770474f988238ec4dc474d93622b7c61b91f719610ed633e86750d061a241da424d8d0e19f43418689049a0c448a485e08e87121445b473f98aa3252391c141029200e2235c1e708d51136351844c8583010c160438385220e0a189c0fd06250aa621c82a885a318c416847198bee473207bc0f726c91c4e28693028e17150c58e46f988fe3d9a124c37b04911b06076935a84571464115466789c63812018c3771675009601880248bab1abc2ea427f839a09fa32ac547248119163498a6687330e8c1cc4619874a3da22fac62d0ffd17be34a8af889ab1a4c26a45ed8d4248120e4c543039117662878cc2804b007401245d58d3a2e5a2e8c54907d90296052849a8b972e7c5d88557175515862b093248b8f01648e2446b81de11aa2e1c28705e63a42039c54900e615fa18ac315162516ce21988e48b3b19ec71b459b83f21eaa062c0c5086e23c2062c0c50886114478d40c5818a44fa2b6c5492365149e28a92c48a4301042d544eda3b60bfa128c28304a113ae382854b0afd12ee09892ce896f1a3c76b44b18c7a2c9224ac6991c7911c66498199137d11b665c8641197d04ae1a1812b03ad11362c386410b8510a604592ac84df0dbc1b8831704dd10962a391c8883b1a4c3f944178d1e4c221fac25b07210f5e02484070e9a027a1c8c6950e5a1b5c3b8878707210f3e31a825d101a472c1c8c6670b3909de032827686c301042f043579f7a41947b590010d8242da181c44506050cae0f48212864f364c8174319812e0b1c6cb430587e6466a181c48b0b2e) (ReplayFast.packedGroup 6 0x124c1c98016837b014c0088083019a08fc03380d31a2e22541008acb0b921ab415390c322a60d6417d8317029e0b8416e85af01aa03442db87c1113a05ec13585ff0a3e28fc8c486132636229c1bf8415022206f220acfc707f310bc048435f85f60c1c52b906d220e29340bd8fc4862f014c008808301a6345c44a820115960b0c06485b7062e0c1c17d835f07f20d9c0b7910687f3014c008808301a6345c03380cd047e22542e486ad0b6e1f0444e82a7202640347f68f4f02f6430c1358fa322a617fc02281c10a3e159c4ce435f862e0bec18380530022020c0698d17019a08fc44a820105c20b7456582c30b921ab42d785b70f82227415384f306be4034487835906c610dc0c58121023e0f8c4538327072610521afc2fb060e032400885b70f8222741b3816114ae41b47e28573008a07044ce4317802216dc18b901702da441218bc0530022020c0698d17112a080456582c305f20d7c18b836702da446a18bc31700a6004404180d31a2e033411f88950b921ab42d780eb0f8222741538f5b205610dc1ac83630316048408f83e3207e0c9c47b8a4520690d7e0b7818520410c5e82183672279080616180110b6e1f0444e831707ee08041af816d02de44b21fbc3f706020bec8348f7121da29340bd8fc087ef0fdc17a90f71ef641ac0bd8a4d1f850fde88b8f8920ea05ec5268fcc86bf00442db820106bd0c5e02980110106034c68b85af0b6e0754100831706bf402417a9016862f13cc02980110106034c68b85c9047e1ab406685b70f820a9c033836706ca148c135868b0bfe0bce8a9829f8aee2e52100c0110b6e0c1c18082fb200a0d9c87341d58192071e27381570ea2476c21b84188023014c11f82cb00220bcc9168d1681bb0374888830121d1037617a82fb21e90046165823f00a600449169118812307dc044c4ef111d0046165823f00a600449168d2880230b2c029823f245a0b2c2e281d503ee02440e38173085a08fc6fe828701c6037404484ef0022055c07f80fd0ea241cc14f906e8113022407f8316811307dc03080892096414c0458afa8023220c008820081130224932411f812a1a2c1fb812081bb047c06e819b8336205a192d167056507be030808903de045482e8e91062f03f483842cb812205e40ea814f047e23f488c8316824f15bc093409da0b6448483d8f9103de027214fd1db0ccd08c627c8c4884332a541908b80802f443c885911320b211fc00b41c782f6024204ec049037602720aac2fb0c9102460ea814f047e0d7c143911901a6024445e8185062d02461af8053047e09ac0aa86050bd20244037821882ab02440ea81c7047e0d7c029828704d6036488c814f04a6019c0aa421988da1754129827104321aca0e4c3a10729055642b8249062e0d549ab868516521374097819306490246118823f06be41e4694828705e644646fe81d5085a02442e2815522223f7489c81c921e905562738155083644d488690f303ea03fc045888282ab27640ab81f51fa5024611881c7047e0d7c83c8053050e09ac2ca80e701b244646fe81d5029e10b4153806704920c5c0bf93570d0a19fc59484dd26a6043c0488fcd20ea443488884cd07ca0b2a048c1551fba44e48a19089099a0f1c07d809116a5055627381550e921d4439c91db269a0a7c89a9085078e03ec5af80918122120a14fc3e512560fe47ef4231838e08fc1af90791a52014c143826b01b244646fe81d5029e094c033823110ae092418b817f06aa4d5c3428b2909ba043c0978193064a445c89e90f7211a07d404580fb0b8508c611f835f00a609ac6fe81d504a609c403785e90c0a08c483c91191a52445c89e8fe321ee03fc0fa81110116170a118c46d0baa1ac410cc83b260a0a7c94541c7847e0d7c83c8d2900a60a1c13582f3223237f40ea814f085a09c41bb87e1199e09940ca80cf062e05a40d183a50412060411684dd0bd2171430282ed012e248c23e849108ca21040e38219032607bc23682310e9e31ac3208c748433445c89e8fe321ee072607f81110431071e5918841038e11b45778c47137a04dc7f141c78baa1ac441a883b0ebe207c3b9874f03921b540e389b5089a26fa0e4c79323fe30f44da81c915c91d3e3a78ae88f2731244df81c915e11dfe1908a928edb121425487619946028233ec08b010e02347ba45b39f3e454489d8fe1229e03cc18387928afb230c4c3440b8a8e13821fdd15309bd082e1f2820a876f3e148398a4d1f950d7e11f8053245a23f2118c84100c213bc82f910f011241720eac23f03aa08c421e823f00a6019c143815b04d6036459493568463075411f823122320d7c0bc831686bf07541188249047e44646fe831702fe0ddc0c293570d0a13741db83fb06be3e8c7d383c71f410fee7fc9029078e40521afc06f03aa08c411f8dfd0492014c1359119062e0ddc0c293570d0a137483c817f076e0d54143867f06be165407382a707f6102c23884cd0ec23fca238c8c50f2d102e61e91a5188d0fee2169013201e1334025919f202216cc1f287cf0e72102a1dbc3fb20660edc7d443fb96ee232c5bf43b796ee27b45bf85f30ffa4102192c46d0baa0c941db864115d22de43d08b36876f2bc46248a3118ea2cfc2f984f910110c965bb8cbb16661e845724317a66e4d5a118c1d511f9082e032928283ab)))) (q (q (ReplayFast.packedGroup 6 0x466c24980d501ca020c02880171b3e0cc437b86e30dce003c279816f0a2a0bc45e8836f0df648fc5919261066e19f41ce80130076054c5318693064e1cdc1fb877d02323a44048864d1ebe0264002409181fe428a01dcf8b0bca19344ab88e720c1005e006919b01aa020c028803b003e039444e85b9092603742e285db0bba0044142803117d206cc048801702de0dbc1a186bd1005005e3ff91212166440c7c880ff059e005a048c2850506227400682e7033e024417886ef03c606bc704412180a20484066808281bb00342e28be90022060437b81b302ce17741b783430cea176c44e85b9049a124c1738802806322745f48067006236943f08195034606cc0b3810702e6060411684e106de020c1a1812b003a03a424e811715122e541da80611eee16ca03ec6e10dda0f82009c493100500460c2816d02fe05e41bb837b0022227400685c517d245f40d982e7002622742dc83570aee1ffc4078a3280230044339807d0df6024637986e70de22c94188407d86ee00446d0807d113a003404886ef01ba1bea048c37b06ee0d6444e818502da05fc0bc800d0b8a02440a786fa836706cc97f8bbd0bf6287a0d9cbc70bf228ba0a9c9c514a229920a7c6e3113a053a00bc48b002d024618886810ce61bd416d85db03c613845f4857901221bec16184b117a20b4c5ca8cc717a206cc426815304b61d320d9d07f121a3b4499881f502220be407f8e90812318ac37d8579058612c40488bd1154214043ff84b70d8e326c1fa8a1a802316e4008835901960d541b440119b420d6400f889d030a05fc0bc800d0b8a2fa437486ed0cea1bac0f181bd05de0e548d381b309360044693864d1bfe38347058449110d06f644e83770df6067e37686e9029f003406ed17d05e100466b08d75000a35c49b68d58801b014c11f80110106034c68b800d0b8a10f2064d145085e452a048d04121163e7c5268fe0802f1d84256400d8022014c041800d01a6345c2e788fc801b014c008808301a6345c2d780eb0f82227444a801701ba071c0068065086e02440648ff31ea6021c3bc40c9886e0bfc0cf92811e9a1fa42b984ae812310dc048400d80a6004404180d31a2e225406e81c7113a005c07587c101923d547b28f9500c207a42b98443095e1fa43f2925b23ca003447240c980a6004404180d31a2e225406e81c70b6e005c3e0814f205a110c2458ff50192021c2b981bd117e41720e3c4f300a6004411f808301a6345c06687c100ce05840ad826b007217fc6f7829e837b40448848161091620847e440c9829e014c008823f0106034c68b889504d617fc2d181bd01ba014c008808301a6345c03380cd047e22542e486ad0f820a9c7fa8ddf06ca03220dec14f01ba004444e857303d606f48168367226106f6221848b171e46245da414f810e03742798053002216dc04180d31a2e1ab444a85c9002e03ac3e082a700c2053c0de8ddf2102110c24580490956158c0f787e703ea412c951907d013e0d6486181b7064a062a0dec01100a6020c0758017038e03742b981e900c2021c8f2872b0fca06f47ea8443095d06f60bc8de90586235c88e40dd837a03740bc817b224503760de8011113a03747cd81851f1d03760de80dd002e014c008808301d61f04043820103aa3ec2100c1bd01ba018402980110106005c07581e9038e3f54245804911020c8a0e3c1e9010e044474841bd81ba014c008808301a6345c2d783f9037a004444e8f97030a3e320dec01100a61f0404180eb01a6345c2d7801701ba021c0cf81bd02f606140e38faf03ab04440fb8e90838f07a474881111f9d06f684181e91d2204447eb8179223d067e17f81c70f9e1654951819f0586235a08fc42f0415037602980110106034c68b85af0b6e1f0444e80dd023e06f47f68f4f202605ec7d181c1201e20a453c82fe838f122c024842f07ca0bfc5cd8408837b037402980110106034c68b823f112a06f413585ff030a047c2f486ad04a6071c1b7833d03aa10bc80c41d5978e397455441c780ce014c008808301a6345c066823f112a09ac2d185ff030a005c06e811f00ca172435680eb01aa227415389c72186454c28f856723124c6c1938bf3118e1c5c2ae8be6837b047c00887c100de06f40bc901c837b062c1ac837708e240c42178b42823f00442db87c106ce05b40b793591e0e15dc5a18b6d085e343206ec88101ba40e40c2901a81bb00442db87c1113a0d9c0b0816d02de3c1c7ed8f9b226e421c0e09334802f00442db87c1113a005c6f482c301ba06f408f836702de44dc17c910e837b06f417d8f9d229a4224526817b1fb906f688790711f0205ec46940dd80a6004404180d31a2e08fc44a8d6301b9047e81d82fb2021037600885b7002e0374029808301a6345c033823f112a17246f482e105ba2b2c35687c1113a0a9c08f88a6819313cc064411f89e603341a180c985e61a2a00bcde90192014c008808301a6345c2d787c1062e005c0ea811f211a05ec7da8111210a06f4961411f8022227402980830586034c68b85af023e05e40bd912c823f047c52682ad1f3206f62768750823f00147ec881905fd005e18b80530022020c0698d17019216bc0e382fb062e014c008808301a6345c11f889504020b8416e8acb0586172435685b70f822274153835f06c606f41db811f114e) (ReplayFast.packedGroup 6 0x136e5f68bd30a6e30821fdc4db07f5157690091b889071a14241829e87f70fec4c0453d84da260a297c9150c5e2482293c7851572150455945118a22262c2a089788a23150c2a28bdc8a0325442a18541129d13ae29e89fd0a7e245226dc5430a8225ba26ad26313510e76280854307390bb617682e8895f1abc5ca44ad895a293c3178a54895b18c431b8b8c895712ac4ba8537134112ae2a2853917e502160428439088a3c6a231c66109a1106e36686c914810ed6350869f15910a1e694828687031d6c1a9436d977615f2169c79d15d1016602b805903c5088611081e2856332dc3178c0482eb152c38291ba81bf0d0c19d40c18c7636fa00bc3810bd2462c158801709b60df42868d7f063203043448463001a05840bc8370802f0e04158918b0a1e162c2a3800b0bd2005c37182d3250e35fc0a4868903aa037c0ba857a85a718ec2c585470bd249ac1da8a9109c1005e2a3800b0bd2366c99c82d3095e005c0ea841a869715045f942b1856217cc1a58cbb0be631ac2ad8c8686970e0425686390c560ac48c585fb069614642f484d507010d2e5cc8ba5031621ec5c742b18a4e0d2c26d918b0bd21464158836d0cf21444231800d09d6081a1b6c381095618ac31c836c895712ac1c042b1870217a49b88a2905620db6288836c8a4f0d2c26d918b070217a434383450b524d5c28c846286970e041a5918b0bd2146426ac4d508c50d2e1c0834b0959144650484f9142114064fb8545122d0e762a0891486db14044ed434b8c7218ac9558501073a141450440df8d5a0a0c06f834b06360db2280ca01146228242a08c4c89db1bbc943411b8236321a18cc5a90b5a1a1418c44eb875628c494586fe89bf1b245164287850e0c2c17444db89b627d42f98bc089b717ec2f88a2487c322841f044d58bd2162c2d486ad001601fc0068e150bc2108420f92090402081a258c2cb0b5112be2c586ad24ea466c142864e802f162c356801701be128470a44ad8702162c255c5e90b49106e15484da85a7007c20d85e926721a6400585a50d0a19fc33c82d28907050c96e44718b1e0a1c020415d86ee0ef40ae836a887b30cc27e8c1c883b47bc4bf42ed968a0bb220dc5e90b5910662a08970882b04dc20e43fb8a8a2f4a1a7c6cd069d0fe61d3921887ef2e8c5d943f58a6e25f20d2c343077647f4667919103490b2e1658460840f081c1b643e1940613f450343bf86da0dc41df88a4876f153426c854d097a0aa427043b58d5a49d425e8c8887670ba442882ec873b27cc27c89f0873348ac091897c85a70b4c26f438186be17dc1b4ca11142a156c518435586860d52086c3bb02190d962a18f1886c31ab4186830f06c10d8e38787bb14910d7e6328cb30ab6320a1abc51906610d561dd919323f90d3e3648b2a86971ab42f093330842194218cc6ef09b10c5e18c831712bd0d1e2e585550ab62e8219bc7051b110cc611384ea864f1d742974325826249f2191c80b0ed6188a18cc5390a8a2e1a18bc53712b50c0e170918a85e713cc02841bd875206f211dc23b05d10b9e34286890fb50b860a3850f00a10b763508416816f041405b401b80360fea16dc01b07650b4e00d85c68553006c391402d803600b214fc01b165109ae00d933c849b006c1cc422180360882100c01b068d07e600d834a83df006c50b41d980361d9a074c01b01d100e600d803883ab006c8a941c7a18e294a0dec63d015e0bba0d6c5031181067e30785a683171b2c5d741538036023c45a915323a504861c9920e81c31ab41c040df85064bba036c1311e3901a689190d10b7e44b2014c28919e5006e00d802901c2037c47185190ca623cc48488cf00d2190447f406980da01a409084e309ca40ea00dc0290d5a006c3008e1a8037006c1bd887f11363aac4748f131209048e365933a80d70ea4057863d05e1019e1d4863b0245006e471806700d200a428c818f044a006c03580690b3a32220a7c5471d4504ae2a38574824301b4034914d09de410a08cc2951df1045e55382a91e4d037631c854d22e1027626a834f0cc619a48c140998c0a144435d86e30dca3212048c6ab0a4d01462a784e0807719e433d85112361005e2c7823f0b4d004e4cc898f0ab626ba008c923249615241d8400f8022177400685c517d222741418285001e04248be833501060f146d282c3003e01440d9801302de06048cd80e5093a005c1dd81d9035a027408b4017874a0f6c1b786e306861862009c3a5058600448cd85c51b4a17742ed849d0026062c2bb87ff06ce0f6c37284e1172a44ec8458f9f228a3f8424581f91041004e6d2816707a608b4111836f019e04ac26e8a89022e2e5403085b2801f227400885db001a17145f4801306ce003c0b981810dee06cc89791031f223f44895901f002e0bec043811103ee1394960400f8bb6004c15282830022175c2ee800d0b8a2fa4007817b02421bdc018c1b31ce5003e009889d002217140068367001e00c48818f911fa2407c83d82cf149900c62dc8356801f0d9c2ed8be903660cc42dc86e30dce003c24982f10df619f400b80310076428c7dc90611ffa0c64526403b80761932018cf5103ee00c201dc30320ee07047e740319f263e347a88f731ec61114030830115f5005e07980ff1ef9004e142889d002217742ed800d0b8a2fa401880dd0b72)) (q (ReplayFast.packedGroup 6 0x2ee21eeca5f0a0e12b210fc7050c760e9417883bb07b2087c1ee43f98a9e0fe20d2c7ab0fee0b4a04dd18b1b76026c2c580c301360694933801716460f442ec809b034a2c8c9338017066d026e35788e90135052e2558b148137052c04d85d9002e499c41388ed199e47f494f86fb006605740d745ada3220daa04dc6af11d2026a2d4cb2324ce1cda128c3db0de216ac2d680b791d6010204dd2670296094405b80170d5e183c04d833786da2302128c14b0d5e333c94f858f0b51052e0a583a70d5e0ddc8eb86e30c8d052e0a5858b0186052c00b81a51646094493383d084a31abc19b91d6833f0d14128414b8d5e052c37191d68297052c1d383770c8d052e35788e9029617642ea86af24ce0ddc00b819f16461ff2476cb230e6f175458a414b86ee1abc39b851f002e052a0cfc39f077648fc0b48679033d23a631d91d68e6f0cdc39b85ac866f1bc41bb833691cf08b41bb819491cb1d8c46148e389fe3182469c257261d233e6828ca0919b153c0618143267d20ae649882b1891232e3178cc0918f04dc3fbc7f71d921ac2462c66111810f4641388c085b718045f4422f8a260b6a0cccac3033224d210fc63b0d320b341d2821f045e0f4406189cf0d0e0e5a461c53d09fe0c5a45fc95f09fe263245ed2f7106a1a3c091922b175a13fc62848238d7e208c39a48b58d1e1cd45b186c9181513462688a5b16c63122231c4630e690a066948281047522ce37a81e3044a1c1a2d4c60f0b5122c6282882a8ac307dc2b0477592921dd2448c89114851dfe3bf8a2e914f147c06240d98126023c06680d91e0522864178ef705123c2a3bfc77f16fd0c8e1918e8c913721c40d748918c6e2c1a2fac891143d12d625a84f50be922568db8c38912318cc500488f9d6e11723c2c7850a72150c5024887935a262427a8994910732fc3168cb0910323bc65a487f993218cc5fe43998b4e2eec41a92f707311d268d18748846308c463a4857984614d42a08bee901f196440746d18da21242426cb5109f22d72424cb070a822c3a3b8d1af25a51cfe39f8a928e5b13dc4c444d78a6a150c4c643f387e646548ae44c7989245cc620444f909232c221cc72d09ae34c43b884c6819303242278443086e4502064c0c9088a10e489f48498c66303240cc81918720ffc2018c02903310042018bda902f1c0430b480f8d22478a405c47308b91cfe31a8cb084f3315413c8c770e7d1ff64138b148fa31ff43e8442b885611442218f0888573bac78643ef83ce07a41f78e750855114e405844f08a5202e229844308a23c82404cce91d99114e2298445088e3caa403c58b19b61b6c2d248038a8e36fa3ffcef708623bd23fec45108863bd2229d14508a63c7a08cc1191c6a3ba414790aa8233431408c90948fb7176c416420389de080a3e8cef9088e436221acef921b210d486e47c3891622da2e5c2d725350c161f9919506090d1e1a385cb257a2ee210bc03f007a001208bc0f5042d021604281168f8313cc225843f13a20a5485a452589d210bc29247af8f5e391a3ddc639100d1ec678b843b22491a963529044894b129460647af9c7e392a3d0c09509250d2e1a592ec89071ed4241453d97be14e44b44057a2da1ed42a686392266126c02b801b18b202c406a92e723690e661cc853d12cd1c5e2c3864109c617022fbc7170a8a17da3cec79d0a8a14dc494479d924a14e452e47978f2e151429b89468f2f2c0429c89428f271a8491c85390a6e25a23c4c789126e14d449947898a8614e455b4785923614d448b477d95d60f9c6f64757a65e1d5c975475b8eb64cfa15cc6b3106a4bdc40682b88ef3024c0478d488ecf227417847618a2616ac34284dc83170ffc0c5475da2da31643adc26300351d3e44e8ef08ce716143398e8c873318bc1cc407f88ce006202dc07f00b5188661d84f918d10fd636a83f480332dac3108aeb060200623a6c56309fe2e3a3a4cc1909fe2e6239cc6390a3249cc2b691891d6e492c22f47378d5e183a391c62f0f111bce37988348e2f24c429b89368de71a3c49f922b15690ace0a383a121f20acc15446d38f6a31641db46d19d6e117a1a4c6c90b0a49dc33542b386920adc8d0887105651af631c8e8726e11aee1e48a8c8297183c89541438296050c14f467d8c62292a339c2530bf1106620c896a86c30c2c1b042478cae091a334c0fd1091080e07a87b08243080c090403b8c0a00ea329c58d2565193e25e8e6e8c9b079c6db81e91cea363a0cec6df0db60bc40ce82ee8c931a549a042b98d220ae2313c2fb20b9091e36882468c4703ec767400983da002206bc28b01ad18662298a7c8bf71b346d545f58a8217d22fcc1bd0c4e26ca2fbc5391561140e890842f2249107620e850323e517ce2dc84908be34b9c24845e592b215145a545dd92f614e460845d78d922e7427c8c7089ab13544cf853712e5135629c854517e1106e93184d50a8a2fea04dc6cd0d92106c6a6894b01362c122e4c2a30735171e37186e705d10d2e29a834a8b8b30dc2fb8a088b8714645a745b38e0a08b42e843f5977622c41fa453d8a722f3a20cc53312d909b629e826d0831169e2d389850a8225ca2d3c5430a8a2f5a1fac6d317760fd445544df8d8e137a2d1c5451361167661b84f918c915f656d85031579158e5f3862f18dd10f621e85032421) (q (ReplayFast.packedGroup 6 0xae432c86571aa509de09b82318f96195c3318f1c833f164c0cf4099897a474a01dc03b0131054647a815084434a9c11041538a720c9a02ac05502a50856183859a834f10cc13b41918a0a231a0a5d0c713a5009e00b802681b34c3420b402781b2009c0a5812b1e2628c2095c633181d036601380411965009e8c5802705c204ac35a8835101a052c06c8a0104b63a3460340d9825601045df86b525ee20d4363814b01b21a3c7898123140904ae0208bbf025503662a08190804f009c02081a7177e12dc06c84ea834f1a743638041134e105c0cac041177d0646319921c804f052c02081910bb2009c0d381950e322c1a013c6b5106a472c1fd84b7004e213c4d841958bea06520c8c705045a06420d3c633032b3c4c1ce84b68297052c578419186ee04320aecf23082d052e02086af198e052c020819102ba2ba46e48195156a1ad441a880d1b624a3455441958a4e12da0aec14b03221ad441a880d0e0a089c2a58ab502ba2ba46d890631551057635a8835101a0574574419195d21bcc35a415d958a2af20adc6111ce5052e0208ade825f091c40784168257136c25b40d9896e3c4c49c4085810a06142814041804a1e8c01282db0082005c93380d9046204ac279924f11861e4c0a586b282571a3c3888417096e46f432e86a1142629dc93c8ad081b3005c0209267162e23048c585310a1e13840a384aa816f150428283ff0329010601282db0e92009416d80170696010202dc0d519b20b9a020d26702561adc41a87f1118a1342012d18b016e0b8405b8025075218ec188854b008234f4097805a804b009400b85d50d6620d4933834b02b9009618880b70a96010401282150c760ea406c805b8502030c2c786790d0e1a141d4863b00b60a7c09f815b034e064202dc0a9028a016a140c281050d085600b802516460ac2012c0b70082005c01282ed025f152c112812f01860a7c0a28214825f0e8c1a181ab027e056c8b1812e863303cc3b64311862218ec35791d68623005c3a482ec842b0e8c10a81e3035602a414f42ed962e0ac6933834b118109b65838537164108c636386c91789069636586c923ba49b20a5c68f25ee22f409188be816f02dc00b868f029609b42ea86b3106a08c458b84170ec60692118c0410c56499c158823084db052c05b80170baa09b458b826f8956105a136c62b046231f46bf42318e9a18bc2b184ff1785052e05b80170d6e20d40a5823104de09b4020862b24ce0ac62d580d90d0a163c2c6822e84df052c00b85d504de0ac436483d08563106c58b923a84df18bc46585630aae3282136c8271169052e00b80b7046235fc34285d5162e030c933814a846308c4607826d09563af2136c2310562301c2c386410ac617b45c74231802e1adc41a868f0462330491589be8463175435780170d6e20ec3b982311d7a15144dc8317132641144da42318c56475a0dacc5b07ed0696411841883471b1c3648c70832b1a3c0ca88350d62195c8ce41958fe2118a0c5c6cd0d922c3205bc0170d1e1754359883510761dcc05b818b0f5606540ae85a704da1c5c288418b816e175400b86b3106a13e410f815d0a82150c4b440b7802e062c05b419592f62f349158c1683230dd4991879f05d1062e36a81a482bb1a3c39a84b70bad050e34786b30732105a05bc36d016d04ae4608657025502de0da80b682571ac441a8b15116a062c5ce40b7962a2d8c3648dcd173a231c4dd40b5905e2284773409b8d0a050c96e40418082026c1ab918a8083026c16d809b02ba01041dd80b5002e0ddc05b863b025502de2898a710d321d842d5814902821a1c33c858f016e0fcc0b0845e82bb01042ea80b517a20eec00b823117a20cc205bc6850cfe09ba020c09b0082057427980b68257064441a9236816f0c6416d8377025602dc37186ef250e136406786f1260102de05b85aa83232c8c347833712722ffc3ba84eb11a61e720aec09b00820b6c05a801706ee144c18c812b029a057441385a882bb18ec05b80c28257068c0b48c7d09b1010605a915701360b6c02080b517a20ddc00b812b02ba16a41968471018505761bb814d999e47f469485ac82570ddc0ca816902d64cdc2d54041816a2f4404d8017008218043de8eaf0c562302020c0b517a2005c347812b00822c8c2ea86b1106a069439a404186ee0e7c4398ccf1a520574020836b02b6030c1848e79253e3bb411e8021029a0642095c0b506ee2f4400b868f032a05a4114812b164617543588835066e0e9417683110a410cde933873482570ddc0ca80b517a2005c6678d290baa0dac0b3811909be04ac58a40b58bb202d400b836d0463087c25b8230843f1eac27c8562816b176410f863b01361ef400b80b507762c8c1ee869f05620cda1eec36d06632c8c58a81a58f560b4c0d28251826e225a10fc09b002e02d41dd8b2324ce0db45b18b150cb61a7c16d8c3f15ce10544db40b5816a026c3828377045a0f6c37887bd04a102d604d85190e0a005c05a863b074a087c17482f10622248c2b28119092a14c4591833702571eac169852f026e069205ac01724ce239c1dd8b23066d026e35788e9013613cc0958331016a12ba095c6af11d2026c09583dd002e191c256412b87f21c1404d84f302550fe63a4809a816b0ddc0a3822307f202d40c8464791ca12da256cba911c6) (ReplayFast.packedGroup 6 0x1840f48cae843b433421790ca840f05bc80141ff90b205ec7df41fd862a42ea0f8c6c11de10286050809f058e06dc68490ba835b35f46bd86f4832f478410884c0818f0c8412b86d5106a20fc3c591cb018e0b520a8c2d11aee1e3208fc1e105460e32063d27906a60d043c783c9151e07ac41c853b104102e61258e5904d1022e7808aee805b19fc31d85a50dba18ec016808b05be126a045c6830cfe19dc3408564805b19fc6de86df161218ec01680b905dd00b636e863b0936047c0538b09253a18ec36e8ba70586124404581ad005a22749398daf094d00b68d3927f26ba120425180ff08f615a411c849f005a0fac1c281f11a35022e36e863b0922469c232811f16124a7431f8151054a0034274935d0902128c1f58525018e03fc1c281f10115054636e863b0922469c2328b09253a1a0c33b847d02a205fc3f941518c7e19dc33f85e724fe23d41ef86cf26ba128c063847b03fe249c2df9294823f029c58481fd0d0619dc31d811f02a20fbc006820682a32c2494e863b03fa029c161811f0dba12448d38151035a49fc25384a326ba12041f5819708f60e1496a41ad88ee00342b44151a53a148c36e8491234e119447a83df02a2087400684e926ba12041f58525032e031c1c2808b8a52022a0a8c4a31cae374c7298e4f001a01941f2842f26ce38648ed8874823f1b7424891a7253a23d41ef84eb22f60a9446f81511cae374c3268e531c3216fc07e811e82a345ec36e8491234e17a433f86770d8a1a042f3821d02a21e5430a83ef113a100430285d1183e131c23681ad22e90fbe1f7846889d70c6c296421d8dba12448d3927f11ea0f7c23e81ff113a10b431341ff8a4a189a0fec63b0dba03940fe80350be107f631d86dd174e13ac0fe918b0dba15ea0fec1ff03fa087433b80cb07e21a0c1b7818302fe031422f8346813b1a4c04e40f581ea20722b2c6990b561b6c34540318c2200c2193c327147114fe1338e0d0a6714cc9b5405980b20992299c53326d2491c51c453394424da4542452f8d524a3a293c2a30c51148693480408a231b5c90984168a0713cc870450184a61af21bccbc925ca2eba086c6ab0e060de408691c687ef1aa41fb40bf8a8602fa1f9c3f316e513ae13182610071085e10b8074883b1074443430188fe22a41f38b348117022c180820a846b1b8c11a44e18dce1b8c199832903de0bba26fc2f3118105668f4815889b7005c09744d1802e1a7420b448f8d2218dc406878b0e6a168424782d488371c1434c841a89771a547b044af8a1a4382256c2d704cd12962e6882c892b11fc3e644718116362a13ad1f5244613bc13a446394d20c845a842e585ca0cca20cc7c1083210c4784443981ce16f2214c1d509b9106e31c91688833228485344158d56205a012d3710049100e69683528803116c26c43fb802e1eda1fcc8c90c5e240a1fbc5ff0c850fce50f832115050e761ce83991afd0f7615b819e87a30e742a781470eb50e7e69491190729036e2aa80da873b18ec2c782610b550e663428c7903a90e2e44e849286fb151c28781d509b10dd66bf860e81bb03742c792b281bb194c15480dc86d71a8456342498c0a09221b2c67d16f10d5e349869515790d562f5860921590cde19981b30c2242b2198d24b0da105361dd814d0d5a0d52193ca6b026e24ba188c691062109761908a3684b3096492489d284b3096412e89da864b26f429c8c90821b0d0c1dd8a0f02190c5e2dc8498862310e432f86611026167a176cadd1cce2afa173cca5094a2f1a15cc54d09210ac644783b08557172c3f042559b0e2ba20ccc54b25bd06562f384550bc1057697584bb071504ee7b78784826704cc2998539135504ce63d853f1341036e2ab898c81b3100c458406d808201b4600804100da036c0ca89a7002e04ec06c40db808201b42d1804100da005c0ca80db026604ee3508c81082d04ce00b8ac7046204c409b86551829036e00b89910d42105c365899a81b301b40208c6480db01b406c80db02763c4c2758f130d7e04ca09dc06d156904ce00b84170d4227e206dc0d900da010443f8b1b0275036606c806d0082036c5df8133002e151c4bc8c0b0d9205740cc4133802e2ba4364813283332304192823082bb14e45fb4133955e17dc16e40db80da005c0208bbf096e25d429c85f71ede27ea06cc6af07ea01b400b86af01b2036c4b986c90c5a22aa06dc0db1e2608c409b89f681b718b45eb836517c903665568ae90d9218b43228aae817f04dc1a985991d8101fe3508acc80db01b429b8545134100661a0801880db01b400b80bf002e18cc25b837f0d1e431c7188231050e097c1fe8b17082e2114350876b132e23546388c57026601fa05fc633096e2bb40ae406d81b618cc00b8027017e066406c90c71c62151412a879700da0aac5b08cf08557005c4dd88630d3a20c41d683cb0f6e1c6c0f683010851066601380db017e005c0cc85450bca25544a0869d00da33c20cccb230c66005c25b87a7082d02fe319801703323c4c06c90c70a8a15042d38511128a217442f869d10620eb41e582ab0e3607b405f41998c66140425b8aff12b22d545be8ac50f4a3ffa06dcae9153217dc31980170d1e105c32d86a1152e2b0c0cc80da80db10043b1833f062e1e4c036837c81b318cc7898017096e2c8c06c42878d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3339351080e433480183e3093a270c0708201077d028e868809f1eda06dc23280651246432c221803d1f7e012c23e924b0ad6064c05e80bb01fa03fc83390c102ce0b6494e90032176424427282370ac212e40a9409f807a3efc04f801520cd027e03291a7219643348688431013d02869a891990ccd027e86690d101e6059c801856b04ea4be203bc03d1f7e00560e0801480cb434401e8fbf1de200fc050405d82ce419a022c43700ee433200ac03d1f7e432c43c88291de21cbc92d8015088643440c0816f20ce0ab48014015a19620a4395879110f23bc4245803d1f7e011404b809f21a200542618065219a115c00885b9174a433c249891f0aa62e2200ac8290e5e1d14079804500ba005409e409f90521cbc3a280f3099a206c00a805c80cb122c2178064810303ec47d4049a196199c95f881a808f138c277820721a1004602390cb0ace004402481811de101262238acf01f22152008c0472196159c83380111de201cc02490ce8023115c2dc82072196433c23f80fd0ace00f47df81e910423db400881b706560e3c3b74073959e0b2424a4047807a011c0c68073008e400c86590d1088600f47df84cd09ca2e4a039d0cb21a200f47df84cd08b2434c3618017188d011e2bb81672196159c7788acf0e521d4c051403d808e3bc401e90ca808f011c07b81730aed012628c85b8807b00f40238567019a2b3c16487cc807b011c2b381b700923db40e981d120ce413c0f390cb01fa084c3b492c7159e3bc401e817b21a100f602380491eda01cc86581d320ce074482781e70ace06dc07e82130ed24b1c5678ef10ede1d4c94084430102433401e87c4810311cc254847f219d01ce0248f6d03a6419c0e8904f03ce011c2b381b701fa084c3b7875308fa020486880730cd2021e8d390cc8103432c0248f6d03a6419c0e8904f03ce011c2b381b701fa084c3b492c7159e021a024d0cb009203b407780811de1012602490d102f606dc43c8ef08093041c8018049014e413c023856708961b04392873b08d6057c8334049820e400c0db809f219a10c42458049011a029a04fc1cd20ce01240db80470ace040c23e809e820707348338049036e011c2b38103013f027c398873b03da084a083c047009206dc2b3848b013e1cc439d832b044a419a081c48908e6433a046c6c101da21b203dc57d05d9011e02390ca80073bc46da81ed01fa1fa43f58003258e1cec360807b26c6045c7b6831f21224a74860404781ee4344046842d0ad6040c8338047200605847788acf05821ca40db8753019a1f32023c1ed01fa15ac2728047209e045440888250ea206dc3a980cd0951011e02380cd09521fa492d8156808f06dc0e880471ed9040e081827f209d040e07b90d102be400c40891970e4a2b3c0b98ef081ef05dc0bd816520ce3bc480190cb159e1ca43a987250e7603f42b7832b0f9a06dc066c00108fa122c13e8f6c811b0334865808d06f1033686890cb019a3bc42258346819b432c0b0900309ca110c5d240a782c23bc2051c495219e11cc23e87cc814315ac44f408d888e021e0bd8ef0810305cc833406581e6222c04f406182d6400a02ec48b07ad011e24592db105100f62738161200500de23083788013005c2fe40018002034406980d50ade419c0ec8f6d043a034406980d50ade419c0ec8f6d0216430415280d101a603542b7906703b23db40838ef103fe03ac41b4001800243340048f6d006e419c0838ef1007a042c860805d03fe03ac10e84a91b861f9c62592a30f520b0c16381fc806f021c03281ff122601740408ef10212430417c82f5219242ec01b87e7254603ac069821d008e42441208b1322920b0c1c980a10145017686a805d21820424778810b20ce07fc6da87e9258e1b0202ec08700ca07fc17d8d8112261fa483392c7020e07c2004c001219a01940ff8105020643048338009219e023402e90d505f6244a02ed0cf07d2040c833810521820404778806503fe18fc8658043092a11fc6e187e90fce049c90a82950f8e2a2c17a840906461be2004c05d0e521d4c004405d820a43040ff805d1b0100260ff800880bb040c83381011de207fc075800301aa108c08290c105ea42ec17d90d502023bc405383152196312c02e4001800201848d390ce810307fc0758855010102860dd904e810307fc360406183fe01843f487e7258e1f1c54592a301024304082810903e23db2040c2f905f60bd486490bb01023db4865891f105214ac0db8121209d02060ff81011de2020407b90d2810307fc2f490cb008611fc02e83e70df2102414a832280c307fc07584a9090a3db4004c1051b024302000c0011eda04040828103218200dc778906703fe03ac001c05f0fd21f949638009000601d201bc1ff1b0100060ff80eb010e0004801806103ee479411c4001810e03ac06a80d3019a00048338107047a3bc402f824b0fde00dc82790c9024a3bc401e90c103fe03ac3608721254608740504001810e07fc069824b0012017c0008ef10212430404090cf06320a9616182cf058e424458990ba8103017c77880810b71092e0ff80eb04731f94254821d8916432a0ffc1ff21a2110c86541ff83fe434c22290ca83ff087421684a521aa087421680eb0b72432c8678447011a11fc7788181021204040b7906721823db480181ff05f6) (ReplayFast.packedGroup 6 0x13403b83491d1a0cf4129806d06f2030664484bf0d0219ec205869b01820ec447891a723d2015422e8b750c1101de00b84d510ca258c04c83b7095e03041a2813113760acc57491a91295013627f84f3002e14e402684d5175a026425791d3018204c4647868905662ba48d48b1e809b14e42a280170d421acc41a881f101a13fc26180771d1a01343be82a3002e1a843598835101a3a34129806d09e6102c27f814b0182071c551414b89e61a8420580170d6620d44068e8d04a6322425e868f0a6220cc1a4833d0b0a20ec3b9863d05662e9c1db819f02962b4c0648ad882971b547b7864913c504f609e853918a504f609989351ede2462099c127026604f40a5898d132214dc038853c829704f42a2853917be01c4627413d89ae1772099c12709f204cc29c8c270a7212ac0388c828267261c25580711361049e0938132825f48c41bc41278ee20496298925e8243154c4d2411f85123b9208bc62f0d9214dc23386251d521dda08ac61309b9044e0988e81020f096c1b441038c5a134207dc7d9008103de28e91c6809f1a9c027408183d60202079c06308e1037634d880281771ed405d40cb8f6a037201ad17925e21b3c63686831cea19dc1b7817f07d600d498f80e701aa07ec065852d0dfa15a2064c6a30e2d021604280c881df0ddc89540ed8d1e1442071c62d0ce500b636c802c81c31dc40c88c2e81bf18bc6ad40cd9346083c6468b7f079a2bba060c50d029e08d44358576817b086451840bb8a9a1d72059c50f0f3102c63d78378814f0e8406f409d826e0272051c5450c6e1c42050c7f514462a1c12b8ae2813f14cc859409b8dea19d41ca40958a86231a046d2b30f6a026a043c0170d6501fe34c80c080ef005c678407180ae18e42a6850f029202643698065893602c48ef82b880c331641cc850f23a501762a883a9015e047c0de404f882216242e0404b8c2a01261d683fa808f005c16e403f8b0620543c3834d0cc60e4201ec03d0012099c199803f07e62a0c5b98a1f15be095c6f98a8324c2319464186a10d66105c29b80c6807f00f40048259007e28dc9308e30807f002401e803f04b2091c1338635008e2a7c12e812f066e10b4024807f0d65012631a8835107620fc406878b091e4c143c785a105aa0a845478043038a0232023c009007a431a01fc14b13b500f600b800995260ccc3bf82670a660cdc0048cc71be61cfc8ec8889007a0c9494692e0807b28bc36b916b244e17ec3c787830f0e0a8c1d58b3d151e0b541a9834303820e541d189bc80130ccc133877f0a6637cc19b83550e7e00fc658803d15261dfc19990a30ace10b45778b7f145e0f3c662877b0f720d8c150829d151e0f2459e8271075607ac1a1936f02c63edc0e18008807f099c3bf8533066e011c01f8cb0808f1dc494689a2807f0ccc133877f0a6637cc39f803d87222bba00ac39104a900465408ca08007034c1878a0a80030004216801100063bc2000c001219e432c0088ef1088e2b3c039871f0f224af448f40118022434400a8001219e00f47df90cb00960f9c221847f099a101c3e4873d007e116486980170ad6142a01fc03d1f7e432c00090cf08fe004486884cd088600fc1c58b84807f432c00090cf00224344221803d08fe4384205856b17110046008818120cd0056866803f21a20054008906702ce3bc421f8002807f0044833816b0029000e00190ca802b005480190cd0022419c01e8fbf0302434405090ca802b3bc48658da9000700048678acf01f2000a008d0cb002201dc7b6856f0002433c039874e802315bc07e8001219e00f47df842d00224334865804b07ce11fc03984a91de21fa422b87c7268e4342008c42d2196000486783e90ade03f423f807309523bc43f480472502104a004c03f051a4b246e040038e521d4c4544001807a3efc0009067000600547b64003810e000c865842f0002419c07e847d007a3efc00481ed0ade084c25481b703721f9482782752322400a001c00120ce432c07e8423093a4334004842f03da15bc10981b71246000a004d0cb00221da49638acf1de2002403890cc8013432c3b492c7159e3bc494080470f8900068658011012a00040248ef101f2013c02e90cd093a16e422a90d302d6400c00480e903ca3492004c01100920174866849d1d6e16e422a90d302d6400c2d790cb1de22b3c3938747258e111c07c805f00c221a4004406181c6000418681ef21923eb485d405d80220184008804f219601247788acf0e3e47d40ed404f807a3efc0888060809306040084045885e076c277875123b6211a008d0cb002206dc0328045209e07cc01e8fbf0226434440d874123ea4d4480182bb00b90046024809f1eda01940278045209e434401e8fbf000202cc87090cb088615ac26680a30a12142c27286af0022400c20e81670372419a051c03d1f7e044c3fd87f90e3a47d440d93510372028a024c09f1eda019402790d1007a3efc00090cd09c60124059847d21961f145cd8c1280934344866803d1f7e01148278113036e0122051c05d2005011604f8f6d21a215ac05180a7039e419c0f680fd04261dbc3a980451b69029e051809f1eda0194868803d1f7e248c86590e1099a261a051c09f1eda019402790d10ad6025401e8fbf000206dc491847d2196012c2668443014612a43f4928124b6)) (q (ReplayFast.packedGroup 6 0x20d48e582530e1e005c44881ce82174bcc0a988352396162c29082530e1e02ac0ec86990d5a09841cc810b0dba49ec34541d9802e1ed443b88ad1146216c02387228217162c29082610156094c9798153106a472c1cc810b0d8a00b40a9883523961c3c3cb879b03a7005c07640ab8156162c29092f302a620d48e582530e1e22bc1e8410b8b161a64356810b0d1502ae0e987b525e6153c0a988352396162c290825303a64784108810b015600e475282830d5a162c34c8e6f0d0205648da41d3808e4bcc0a988352396162c29082530e1e224413685ee82171a2419e835080174bcc2c58153106a472c00b92730216366c315800b251a1484129870f039f1e5c0e1400b8216366c378858b2686148400586010d5a0d0c95b88070f66178494692430c25042e9a1810b0b161484005927325e6073c0e8c6cf0686065c66d41cf82a620d48e5825306ee1c3c51e8af515e62bdc1a686370cc621ea085c6010b164d540e792f3008e0f142c585210c0249cc0858153106a472c1298353002e499c19981c30ee214648a79115228a133c243846313ed073e0a988352396162c290825325e60d4c09884ed1b3507360a98835002e1a3c39a84b70d96324a0e5cb7b0931071e1318dbd0081021e3b8870f06a604c42a08225010e332c42440878e1e27a41a6865d010e1c3c57e870f018e290a0e2c227074e05d40ee920700b1070e07686570cc64ad20a5c14b0e1103d60a580f4837b052c10541bb829608520d3c14b034d06e60a58622836b052c4a941878296189a0b5c14b1d2105a60a592ca82a305ac738410b88e6272424f91e108e9002e16d858b0c024d540dc82bf0b4a1b8c1fb81b5002e002c939815105060a1400681bd084211cc2ed8cdd0376042c1b383bd01d22a44114818682171bc4371816907b64b440859224837b18042c584b083771dfc17290fb21ca43fc8828f7d0912187460441518c02162c0da81b90b4a1b8c1fb86db26aa0b6c12980170d321ab470a85e1084248243288bcb06c209140b488690efe28ac4ee89d502a227aa0dcc58b0c02169437893550d5a48fc0dc83671c2a178421092088373162c30082db0d5a4d541a18371050609941028519231506d616d858b0c0206d41659332836b18049398473225210b42ca81b508ae448478b83e708fe03e472241b58c021bdc0da927308e644a4890847f181906d60da858b0c0212c499941b58c0249cc210841f008e10b42ca912b08ae448478b8475008603e4180912881ef182407b860a834b031c20b41a3802e064656b8a7b218e320a0c6c047118105361bb8ccf07760aac0a64177808202ac241852082d7132c6b44163886e0de20afc12f10f9055e22f860e80bb04c402e414b9216052c46d4153802e011c35b414f84ae0da20a5c55b11a10526367868b072e374409684c0828f146c8e34133802e04ca09ec00d000104be95482f0824f00e40fc90968183030401c412589a6369a090cd691ad61bd2064c23f10a103061218241113646b2009c0130aae0482038c25704b62a0a028c3a507b20b5c402404d886a1ffc225843f21ad011e0648051009a13cc00b8047034601c407d82530182158c09e40c18da60b84032407180e231bc3168c6480e30324028804d09e6005c25b8126808f01340388b17008d01c627f8051019213cc357837900e22efc1fc839d24cd01c62a3871323a61a2403880c08193049427c8c410192049427c8b9d009a18b402340c9824a13e45ce80c9009a30d40978046824b0324026801718de049409784b6824b04943f6412f8c5a1672092c621183a18b43e984cd046103260978051009a005c3a49307024a16cc2b6863924e646244268465012e1acc979883510761d7c8e587f1103e1dcc0648c19132631bc63a8c6b026e1c2c2c386411f6611342e081cb1d820bf410688428193005c27c8c491882032461e4125962e04bc026801700da087c1298124825f1d249858050824b03b4979405180a2455a032c54d0132015c31c814900c9014602684f3002e01440988147024a2ba41188c6f09fa1a840978f1d04a60cf419f80fb00da2c9c64b8099056618d453f412580a204c402680170d92049431684b7082e08c47914125824a1b240288131009a005c0a58c6509fa3b4a0a5c41704620daa092c6c900a204c402684f3002e03ec129812f024a04f625b80ed15a104963188124825f13f4350840315b504962b186d314e5014627981a5009a005c09e814b029e094c02881b5025e18b426f8124829f052c09e8adb09e60694026801701da438443f414b827a2b6c279814b034a013400b80fb04a6140c0768a5f10de098c1308428827b13cc0d2850709fa2e9409e80fb04a6053a09ec4fd0a0e2e943eb81a5009a005c0288253027901463eb84f300a201b20a5c1a5009a005c179814b0a0e13f45d287d700da094c0a7813d82a603b409e8d8717c5054e5748d87158d053e3eb804d002e4a1c2b186ef082e03b46cd83b482970bcc0d2804d002e2b6c593850300da094c076870f0f0e20fc35986a10ac504f6631863317c904ee1a992f2824f102c098823115a10496870806c809b049c092804c824f1d24093930b009904ce86392f2809b04cc026813b0f1101de6128539130901360998595024e14c427980170d5e1a3c09e86a109fe1acc41a8833101a) (q (ReplayFast.packedGroup 6 0x1a64346888316fe45dc44080c30029014602891d5061a0c2c336867524a101461ea800300f6014467f407b82ce116422d81731b2239ac73884e702a1014611183d307aa10b437586990cea1bb4370869b0dd201ec6fb82e304ce39040288cf51a7e0b0c0eb81210f7e06fc6dc407b845a0f4c1ea866d0cea00245078e7080131a6434b869b00f62f54446825b0aba319a001c00301b6041400486eb0d2e170c13c4105821e002621686eb0dda1b8437480171ce6042c0c281830011036e0848460800710b437586ed0dc21ba40018047002e39cc756818308ae00260be81711bce345409281ac8007000c34c86970842036a001c009020a000a06fc6971379000e001832d01d20ef410d86ed0dc20622001c6990ce219b434b92d11cf20cd406f80030bd5041634c869701a20354082832f01c214cc06f8d2f0bd6107c1758473027e12147034009885a10e40878109020a08ac004847307e20baa004c6eb0d321a5c3748497089e1bac37484970d361a5c34c80090586045c6638c47027e1a5c34c869b0ee20da4658884104b61014188413f8d2e3032096c7bf116e122c04e41179a2a3a9c3a18d4a821f10e419486990ce219b434b80e90006036e2f580da8217011c00b8eac81c31a646a1826b04cd037e34c86970a7d036e34b864b08da3ad2062c6990959030e08392f28073051409f830b22fa06dc37686e905861de40d88885050600e4061817d018a0de420f845e818b10b49bc8452818719b433a836f19fe34fc0b287bf08a239c2058c3cb04120eb40ae408d8c1e0232054c153106a005c3b8868f177e02a439a82870d9a1b240c58405160902a61a78734813f2c8c8ad4095802e011c04a408185a61c3c3cd407f84ce027a033c5050129016e005860e80b30a445ea4057802e063200fc3a1068618ec02b801f04c60164438839b05de02a40d740598546015c1318041004611e402d86cf0102192c263805900ce2f6c6218117185101663d58b9d0161015e03f886f00b20a7c2c08343173a207c367808103560e6c151805700ce1dc406186950f561cd2061caad15d2037c55b4081973a0e84367863b01861eac05891c90a620202061cbdb18863bec915898881631dc4040c3570e6901fe02d8343074201fa02cc05b06860e8402c807f82a620cc429868f173a01fc3d5881f0e6a215c19d8c2a80ff311460b855b1849016603f86ab17b6310c77d8b9d0c5e016203fc05b103e20041a1807f0d2a02c45ed8c430d92020461440b187421b3c31d8b9d0f561cd429891c90ee10206317837280ff1a64367868b09662ab455d8ae90b0e2adc8b280df0326172202dc3430d9e18ec66d801300b62afc2ff8b4680b7004c31d8b9d0d2a1d543d5805997ea1cd202bcbdb1886037c614401183d60be4040873b02d1002e35686990b1601fc36783430d16002c1618057002218e42c585ab00fe002c16181d100af1ab403f800b0586016c34c86af016218e402c8153106a472c979858b0a42094c1a9813100ae02c62c5852104a6002c9798017060602c425581c281630b0c93340ab81560e62005c58b0016148412992f302a620d48e5918b06a6021e098865480b3378417087068017002c058854900261ab403f858b176e021c1d1822500b249a2043d2f30026021c00b80c3002629a2061c095125902c600986ad00fe1b3c34c858b06861a2c008c1970081002e00992f3002e1dc4005804104a6499c0e1400b8026002c97980170ee21abc35e8253038649bc938801080b70ddc90140138d5a162c03f869906860e8431d80870d9e1a2c00592f300b62c240098549018602c41e0861323422dec8c440b187420d0c0a481cb039102ae13083dc80272c2400b8347002602ac05880db012a3062058c0e1131d02ae4cb8e3b1839004e58480170156324c2a9801281572c2400b855700270384009405b801602ac1bc807f00820534979804116f61ab42c5807f0d320d0c12986cf001618ec3458b47010e054c41a91cb002e1abc02d85d3001a229c3d7835901621b3c1d086af034204b40d490471d4a22ca02dd2f300822dec16b86ad0b16071c03f886f0d320d0c13086cf00160e84043868b002e1abc02d84f10162042c74191ab26de093445c80c482171ab41a186cf072634e428f8cfd0fa210ac062835b05ee03fc1828809021e07dc0b540b18d5e2c5c1fa88c10f56025444b40ab8d5a162c03f83430d321b3c0e3804104c2002c345808702a620d43f8839b039204b41d583050156035427883790f5e0d648b08c0f10560ffc62440ab87422fe41a181c90d5a19442f3800d06b202c2043c4f30b16002c9798153106a472c043852104a60d4c1bc813109fe141c2058c5c810f002c3a4407f821618e42c592f302a620d48e5807f231e1c3a03fc10b00fe2c245218087029e4bca043d2f300fe042c05581d9161e054c41a91cb06a604c43b88551161218e434c8087074e071420d83771bf10766979807f02162c2400b81c3039f290c3188b3682174bcc0a988352396042c02082530e1e2c1a085d2f302a620d48e5804104a61c3c055800b0fe22c3c58c871506f101fe05592f302a620d48e581cf0082094c085402d8a9200b403f41cf8c72162c8c780ab25e6054c41a91cb02171c3c1c040aba5e6162c0a988352396148412980ab02160d4c098805702a6) (ReplayFast.packedGroup 6 0x39a422d8e7108b239ac0018e490dd61bb437086970d361ba403d8dd500fa15cc61784cd024205846c88bd50626139c18f8b588047008c7398029094a39aa014c379085e39a2011c0010d2e0de434d8e690892147c738400180020de401184451cd1008e00086990d2e056a000c0070dd61b840008e7308b601ec2bf4001800639242b380070d321a5c01184571cd639a41c18001001a37dc2cb80171961008e37586e10ae9007634c8697006100562218378800f0da4014801d0b5e001c34c86970d36008c1298037007233246798cff19ee018c00a8d150c22341c0218d0b08aa344402392f3188e220c26684c90975010e07f840d05fe117c940817103061f8c67281e919d500e637480030dda1a6413383b304661a5c14d828f1c5a384c308842d05ea38b416185af0d321a5c34d8e1f159e1c7c394878124461d4c15782ff1c46115471492d91b02011c6238cb1096a31ca01bc02900061a64003801d0d2e33ec7198e1701f2005472f86111ca2010c21685af00ea1c7c9198dce8053000c34c802904ce2dec161803719f634ec01c8e50806f0da4014869904ce0b0c5bd8007006e0a3c6998e1f0073122c22388b6806f00a45bd83690d32099c16180070d2e33cc66f8d07002a235c2458d150e6618443a9842d25b100a600383690047008c0148cef051e37aa014c2950051008e0018cfb1be20a2c70b401d800e000c34c86970c1217ac68a8e5f1c5a0a3c1b4400780061a6437686970dd2007430485eb1a52345472f8023000e3834174829513a5001e00186990dda1ba411f800680471a6416182670006397c70682c51c85007634c8023003a099c01b8cef25e601c41b440378d32008c00e8267007203e42d78369052a380c51a8dfe804700e401186990ba6176c68a8eb500be0da414a8e731c1a1864064835906ba3a546a58e89006e369a00ec039004616bc34c8697003a34542e786111a320bec2168d0b01fe341c17f81bd0faa4a043a587e902aa15646c0401d8072008c34c869700be007474f85cf0c223a842168369052a39ac70180c906b20d747478d451cfe367401bc48b03ea061a00ec023003a173c5558036803b0b0c01c85af0d3219c433686970bbe184421680511d2e010c17f87cf23b64a8c39488d7003a353c0648e0e80a303e42d78051146a39a2028c359014a017c0dd4039804616bc0018e5f19f6174c2e780f91caa398c21d8e4906b20d747268d8d060e07d40de8e508047000c37586990dd2008c02880c91ca2126c01c8d3a80a3000c0118cfb1be20a641b4402380461bac34c86e906d20a5c67780c90936337c68380398916005c09f402385360da200ec295268900560018293052233ea007c5b51971001e1d982668007007400186990d2e18440018007002a1f6c007401580a2000c338866d002a00e493a8d150046461200ac00700061a6434b882d0c1a003e00a8e9e800f014400183790d321a5c007860d000e345408480831d2a008c2138e9f08623ab40c28e72801f00e402880030d3219c433686970bc2482c00781b31a29003e08480830046003a028c039000601442dc806f06f21a6434b869b08a6147c2b381b31d4e01cc74a405180060de49bc806f14de01445ad8d0a80a310cc2208d068073000c9bc401d80061a6434b81b2802b0de42178e948007000c00e8093005e023c6ab8d348007014400a83771baa00e437686e107b60d9c6c881e9000610b434c80f70b5e174c0448e6a807300e400a80030d3203da01cc0030cda19d4054803908b2116c1b88e711cd605842718150807302a42d78015085a00e406880d501d603840008cff01ae37da01cc051015200e437680150dc20f6c00185af018622942108dd519fe39a473580fd1469030e0c784551baa33fc73582031b2102a61bb8014814b340c51a8e7a813b1a5c34d88408137157444a4039802a014437686e1061a0622015c6eb0dc20fb200ac0510dd61b841f6800300560c2c34b80510bd210b437586990dda19bc370869b0dd21dc44b08609067200f40d885cf01d60b0c01c809d018a0a9c0528bbf01b60d6404d80a9002900e634b8699007a0c2c0d882c3087225840048039018603cc06dc0db1a7d03ce1ac835d02fa35b46ec8d0309a6365206dccff0f8639a2061ce8506b239c201cc0db04a61a5c18e8699075600e4061844f0199036e37586e90935030e37586e9093601b201cc30b0dd61bb401c8220813b372c6fb8cef1a5e383c1ae835900be1b046c28dfb258e07a40da40158d321a5c346884b0dae00543c38ae10e1e2cba015c0030186014421686990d2e0ccc16189610c120ce40d885af01d608ac04e80c501b633ac6798cf703da018c17e802a81b71a6472080db0ade34ac3e18ddc81b71a6c3b88adb185e036c69588b7091a04b206dc05f03da036c07a87bf1a660bf469b40db8d3606dc09b8cf51aba358410b80f30e3d027634d80c306660ce41158771036225841618051085a036c6e58cef1a5e15bc45b87bf15b630bc245848d0139036e0618339045603ac34b80030d3218242d7843912c210b4338866d0012036c328819481b7344406b8e2881871bb433a830d06120e54187866d0dc219c437480e700a2000c2f486eb0d321a5c34d86090bce06542bf841f0ee2030c2f880a881870c3434b86ed0cea0c241ca8b23063a)))) (q (q (ReplayFast.packedGroup 6 0x1b8c048803d0bd618241bb807f008e03ba00cc513251a1534198849a801f144c946800d0a9a136404c87d70c7a003c24886d125ce05e40b080e701ca033c3eb85130a9a0ac404c84d90d120acc07b83c2801f0004289854d0c7a2e9c1db84d90d121a14340867b05060564248400d8da60192002d18b1b3e322c6498005192200340078b090082094c1d481531066214c41a881f23962b5c5f9870f0c5e0d34590833d0676002c6434005a5e6003400783a9058632440028153106a207c3d691cb101a20cc00b868f19262c5c34e8b6511b2322c641862d1c621614078825f0206038c2988bf30696473c05883fd090e0064335400f95ae29ec0a78c9119164a5c0a9883310a620d440f91cb001a0d34387833d16420e8c95d8c91002e002c0c84005992200140a98835101a005c007802704a63a34645400f801e32440028153106a207c4068017001a038c645400f992200142ca81a2800b320c0078c9119261a3c00680170d6a20d48e5801d06fe2b5c9878253004e05dc0028771013d007600692fb1641003e000863b001a3244584804104a62b5c6498017261e2c843678175252500360068c911b3e04a2006c9a1001a309c04a8ad6801b04a40078153106a00340368253003a17dc558863309b500760438e80801b04a4006850f11ba0eda006c01d001e0d1401785950252143c00681a2803b2c840078153106a2b5c008d1cb020e1c3a007cad7134204a4641800f00221ed40304011801e04a4036826304c223741be400f801e01b41298153106a4bdc8e5834d0cc61a3c53d80a317e5003e09486af01961ce402d400d876e00cc010809905660adc09388710229002630286ab0a2d001e00b80fb21be45b2002c0010a9218e453d8369059a38e459040039cde3164001858d0551000e367834319b64acc1ba87068003001c001817f0dd6000427986e10afe027400040038dc21ba4001800109e6001c37586990dda1a5c34d80311cd200ac0cc807b02e64bcc73981211e0213342e240038d321a5c9bc81b3003a001c0bc837900021bac34c86ed0dc21a5c34d86e91d2a06b421880231d3e206444e831680031a6434b80010c220004002800708b605b47384001800a000c0078e5b1d5a0024002800f1d5a000400386990ce219b434b800d03bd003e0b780068013382c14b8368800b001c34c8697000a0044004800f0002001c34c869708ae3a7c90585ea80231b84375857523150016000840d000a482c0088eb11b463ab427785b118d500460028007030a00040018e771b2239cc7348e4905f607dc07f81a6801f001c37586e10d2e1a6c28f81810af5001600386990d2e0014004c45b0c21001637080070dd6368c2ba84ef18ba38440bf8e708003001c000800502da06140bc800908b2226400780291b4600dc749400f8002001c0c2817902da00140048459113205fc37086eb0af2004434b937309c6317a004c009000e000437486ed02f206140b686eb0dc206b475688931b4d00262f480070002002434c826702f2000c0bf800d000a0044338866d0d2e1a6c01585eb188e331c2f184a10072003c66580df026e357401480591ac900e600186e90d32002400382670dda014c523812f0dd612444918009000e014c0008a4704821ba40bf86ed0d32099c0bc86eb03ba000c09781011c82350c33a924301d20c6c0cd400f8002001c0028185101500260008007030a00240028011000e1a6434b869b001e00e402184591c1a3a5426689cb157d010e0048039099604c400080070dd61b840bf816d117615fc4464039801e00240028001000e3ab422c8e9d1d2605b46d1803782220112007c0110002001c00186970bd200e40218e5b1c16003c14b835902fe0ddc01b89ee808700e400480110002001c0b684cb026222ec0218e8f09ce366201cc009002200e403185bb00a1018e34b869b099a311a028c0030dc2001400886970d36387c728829117aa066404540438d321a5c34d84cd0b2e30e201cc6990d2e00e470540098002002401440399d26165c658400f9c523ab4338866d0d2e3a742f1800e8053001c0c2802880130014000800702fe05e401580091ab1001600380030dda1ba401c8767000900e69bb8006800b001c44e8007000205e40c2803906f2004437586ed0d2e1a6c0f18043000a01446e58d2f1c16070439684ca80a3004434c86970a6500160018d591aca0b3c002404386f21a5c34d8a6b064e35e427b8a74807300040bf800680230004003817f002100de0018e851cb60f1c6f1402389fe132a008c001000e008c00881850d36001c34c869702f235e41f0809b007215f2014c1791af1004600880070dd61bb409881e3113a00040038185085a00440db80230d3618fc00186990052010c72d8de301fe07b47088c2f04261d943b78753095210144708c9d03721bfa008c001000e061400080230d3618fc0018029006e010c72d8de301fe38446178adb026e21844d780110dfd010e34d84cd26e630ba01bc0370d361a6434b8d7926e62b6c1f0809b0073494c21e40299d264dcc014403782f2001a014c69b22b1008e00080070dd61b840c285788003001c0008023005200c422b8e730006392400386990ce219b434b85eb06d2178c14b800d1bed00c60148e730006392400386970d3639c45ea8009052204f46fb4029800e) (q (ReplayFast.packedGroup 6 0x204020825325e612ac07640018012000497980030daa001c0088759107a2c62008c0170d6a20d43d691cb1ffe0cfc4dc801b12ad001e01092f30012005c35a883f0f1e20d43d691cb0022001c01080130f35000e01092f30012000400b86b5107e1e3c41a87ad23961a743638417000600442a28007160e004e0078b0e800f001c3ab8b5080232534003898680071a743638017082e1ad441a87ad0d1e436c4dc8957129a46a499780491062131430d83868003008400480170d6a20cc4298835103e1b1c00080130006004486d89b9014e26d2008c0210002000c97983690012005c35a8013002211f441d87730daa02544dc8867136a19042268273008e264c8c686a508de013c09a81390295004643780170d6a20d48e5869d0d8e0104129801106f20e7400f8143003b04ec12892f28023010400b800125e60074001836d00ce225c25b400980420004004801126160de401280030026008c00b86b51066214c41a881f016e301c0538c04804b00840208253002e4bcc98786b5106a472c34e86c7010209b420b4013805e004a011c02b0ac500460128009a61600840db8b0925e60014008863908fa152c00b86b50d3a1b1c2b383690052009c00c8031006600246fa81a516a1002600b86b5107e1e3c41d930500120d94318855f0d760c8454783af00460a82019c0051612156c53940318d5e1402014c01700421abc280930e804f073c0048b0e804b008497980170d6a4bdc1b4868f0082499c129930f000a00940918a62804b001493380170d6a4bdc34e86c70d1e105c09180c704da4bec5a4402380be03d2010c00106bd006e0258388800f1c3c129800680231abc0068022801f0034357800b0c1e032a003c00700810006000863325e63c4c1b440018002303c34e80010b2a2efc603858525e604741b44001801e00c4012837925e6054c41a87f12396005c2ca868f0002006c008862d00423b5200dc15325ee1a3c2828b9d0e2218b462040118cca2e7439a400f8a9a009c008863d001e126c0578028801f009c584854d004e00441d0886f25e6054c41a863d001e094c74081310c9e39bc24d84bf015a0302007c0270c7a004436783a10a9a0d0c4378025002e165435782f1077202b415b81d50036474c0bd82a906f2003c0be85f3006500c60088027074221bc97980170c7a1b547188253006200d401b806b05e20ee405682b703aa006c8e9803901662f8201cc0270c7a0e8417880ad07720adc00d886f055100de01a8531004e004458480298c7a0d0c1d0849b05b200a201ac02700221dc401892f3002e1b547188253004a0de40a988350fe200d401b806b000a036403b4037804e18f416c9188806b18f42988771003200da018d2f3002e1b5471882531ede009c0a98835103e00c436a85850bf21e12018c153106a207c36a8585004e4bcc00b8e3104a617e40088531068600c2019c6070f6100c601383a10c7a12442328aeb054600a68f6839b23d6184c737401180524bcc0a98011106900a6979803304b600a40138031164600d44f3862d00ad00d60028539122100ce00b8153106a20347468b36806302bc2a687dc8053054c41a87f1004a0de400280d91646207c4068017004e2c34588862d01c62c2c268401b8a9a2e9c00d4025800200349798153106a1fc48e5880d002e0da412d8e8d137200860128c4080034bcc0a988350f5a472c4068017004e18f43578551075202bc010802919960784111803104a63a340008035230d00c666582230aa20ea405781e10c7a0004903819c80534bcc0a981131069009e0998153106a203400b82591d1a2a32012c0bf0a8609da004c5350399000e01883a10686000c012842d001230bc9a18c3d0b0e0924623801702a61a7c41a883b10663124263881f0ee6214c3db8557067617042aa83ab0c5e1f7c29381c88013000c0048c470026000c61e83a10686311c00b8153106a20cc62484c7103e214c3db833b07561eac0e4856d054611947d940258062000c1bc8029004e30f42c38d9f188e131c01240278026009c62340298006457c61740258bda3062001c003003b098c017803310de0df48c5400390de00bc01983990c764cac001822f005e18ec36780dd021a183c9b8802505cd000e31d932b10de00bc019839907420d0c1b4839f00060bc400e8029045e2272014c269045e183a00ec3430d9e1aac01d8379003a227462582690d7200a2001c00301221c048c540038c7600bc01b82b512c20c741a1803307420e7c43783990d9e00e400187ba80730da40208fbb00720e7446680cc8073183c23680b8806f0e845fc823a806718ec1d08343006500c61d08343195a310431d802f006200ce13082b7254a333c140403190de0e6401b80bb001a00c40988cbf25e6140401940378c760e843678037007610944678c06806f31bc4378cbf0082098c1be8ca10aa60012019d09302a500c628a91d2805f21bc1a186cf0156336a015c55b000900a60268119016a10643e08431023d009e31d87548047002c04640218e1e4bac129805c80030004459401d800209ea00cc0010599003e0008590801b0004289928d001a003c133854d09b21a2434286810cf61f5c00c801d0506067c0ac849300f2495c8e1870d01a6184c01e91fd0579007604c8141055201543d04019801e144c946800d0032) (ReplayFast.packedGroup 4 0x93c00240039d6e00a400f86e30dca447c893849108fe000a009c5e900410046009801500223c42009d11f00263c5200bc163002e3c52010c0290041002600484e0806700241f94031801210e2000c52f000100be20a8000805b1bdc000402b8a360002014c6ab0001009e3548000804b180c00040238c0a0002010c61f0001007e30b8000803b0dec000401b80120a02003c00704cd00660048267014202f419990aa801f003c63a40098002051c8c54005876608fc2e34001800a00242ad8000802f10ec1bc4013888e0de2008c45106f1003e2078378801713ec1bc4001800231ca004c0011989001e44e85b702bd000e60792af17f900068c58021000e18e48c4809700060024000836902a620d43c592f3001636ec05e400ba4de2a5412b82d480070024003800300410026003800100422c240078047189226fc71d92f2800f008402082530002303c979800511962c5c29b81d28003005c363869d00120004003926704dd001e00080210012000e35786390a92000c93991892366492c8d384610a32055a001c549004218e400b86af06f2002c2f9860f0109000600480170d6a20d48e580210c760004016804104a6000c367801901ba14c4003801d096d001e00b87ab096d000e0108001005a01041298009002e1ad441a91cb0d8e))) (q (ReplayFast.packedGroup 2 0x1b8c016802500020da40038017262a174c8914007a202227400390b105e209640194005800600b40128027003e00c400881090b6e227400440038236192c8968003224601a40028e1d0c820d9c80e84ef18dd0016009912b001e00143718014800b001400ac029003d003e011800e800b1b9c69480190036) (q (ReplayFast.packedGroup 1 0x32cc6538c7504b613d4624800d0256001401f4007800e00060178000800f00bc653800b18e900162b8800080070094016400180060014013801f0dce) (ReplayFast.packedGroup 0 0x748c5802b005e4a440108007000632ec003802f004617a4000836915e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36717 : (runProg 6 (evenMask 217) (s36717,get4 s36717 0) p36717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h56 h64 h76 h84 h90 h91 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u39 := (R u47 (R u40 (R u7 Z1986 7) 40) 47)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7213,(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z5740 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2695,(R Z6372 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7461 u98 98),(R u76 Z185 76)⟩,⟨(R u91 Z954 91),(R (R Z5295 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u40 Z1926 40),(R (R Z5824 u109 109) u117 117),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2959 121),Z6576,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7693 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5534 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R Z5992 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z6821 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5015,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1458,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1458,Z1458⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3517,Z6985,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7256 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z5181 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,(R Z5762 u109 109),Z1797,Z1797⟩,⟨Z2740,(R Z6420 u98 98),Z2740,Z2740⟩⟩,⟨⟨Z270,(R (R Z4312 u90 90) u127 127),Z7510,Z270⟩,⟨(R Z996 u28 28),(R Z5353 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z6650,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4917 u84 84) u117 117),(R (R Z7746 u28 28) u98 98),(R u65 Z421 65)⟩,⟨Z1193,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1193,Z1193⟩,⟨(R u47 Z2297 47),Z6031,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3352,(R Z6861 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R (R Z5033 u56 56) u109 109) u120 120),Z621,Z621⟩,⟨(R u126 Z1535 126),(R Z5673 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2586,Z6212,Z2586,Z2586⟩,⟨Z3564,Z7038,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7288,(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z5231 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1828,Z1828⟩,⟨Z2836,Z6480,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4502 u56 56) u120 120),(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R Z1075 u117 117),(R (R Z5381 u90 90) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3121,(R Z6740 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z470 76),Z4966,(R Z7801 u98 98),(R u76 Z470 76)⟩,⟨(R u57 Z1245 57),(R Z5586 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2365 62),(R Z6064 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z6893 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z5059 u84 84),Z663,Z663⟩,⟨(R u91 Z1591 91),(R (R Z5699 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2634,Z6268,Z2634,Z2634⟩,⟨Z3620,Z7107,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R Z7401 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z5264 u117 117),Z897,Z897⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5801 u107 107) u127 127),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u57 Z2943 57),Z6528,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4649,Z7622,(R u71 Z329 71)⟩,⟨Z1109,(R Z5406 u90 90),Z1109,Z1109⟩,⟨(R Z2188 u98 98),Z5956,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 Z3200 126),(R Z6796 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4996,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1377 91),(R (R Z5624 u107 107) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 (R Z2423 u39 39) 47),Z6122,(R u47 (R Z2423 u39 39) 47),(R u47 (R Z2423 u39 39) 47)⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z5102 u84 84),Z703,Z703⟩,⟨Z1658,(R Z5718 u107 107),Z1658,Z1658⟩,⟨Z2661,Z6328,Z2661,Z2661⟩,⟨Z3668,Z7168,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7237,(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z5154 u56 56) u84 84) u120 120),Z758,Z758⟩,⟨Z1735,(R Z5748 u117 117),Z1735,Z1735⟩,⟨(R (R Z2714 u84 84) u120 120),Z6380,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4224 u109 109),Z7473,(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R (R Z5304 u56 56) u120 120),Z971,Z971⟩,⟨Z1931,(R (R Z5831 u109 109) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6594,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7705 u98 98),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5541 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2264 u12 12),(R Z6000 u98 98),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3317,(R Z6831 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z594 76),Z5019,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1469 u30 30),Z5656,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2521 57),Z6184,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z6991,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7263,(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1816 u107 107),(R Z5766 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2745,Z6434,Z2745,Z2745⟩⟩,⟨⟨Z290,Z4400,Z7516,Z290⟩,⟨Z1032,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1032,Z1032⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z5852 u127 127),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨(R u121 Z3046 121),Z6669,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4929 u109 109),(R Z7757 u28 28),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),(R Z5571 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2308 47),Z6040,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩,⟨⟨Z628,(R Z5038 u117 117),Z628,Z628⟩,⟨(R u126 Z1546 126),(R (R Z5679 u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u98 98),Z6228,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3570,Z7051,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7298,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z5243 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1832,Z1832⟩,⟨(R (R Z2850 u39 39) u56 56),(R Z6494 u28 28),(R (R Z2850 u39 39) u56 56),(R (R Z2850 u39 39) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4544 u56 56) u120 120),(R Z7588 u28 28),(R u7 Z314 7)⟩,⟨Z1080,(R (R Z5385 u90 90) u107 107),Z1080,Z1080⟩,⟨Z2147,Z5875,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6757,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4972,Z7822,(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R (R Z5605 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),Z6080,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5065 u84 84) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6292,Z2643,Z2643⟩,⟨Z3637,Z7121,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4112 u56 56) u120 120),Z7423,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5274 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R (R Z5806 u107 107) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R (R Z6538 u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4682 u56 56) u120 120),Z7636,(R u71 Z333 71)⟩,⟨Z1124,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1124,Z1124⟩,⟨(R u47 Z2200 47),Z5968,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u126 Z3204 126),Z6802,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5003 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1387 91),(R (R Z5631 u109 109) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u40 Z2456 40) 47),(R Z6130 u28 28),(R u47 (R u40 Z2456 40) 47),(R u47 (R u40 Z2456 40) 47)⟩,⟨Z3471,Z6955,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5724 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6348,Z2666,Z2666⟩,⟨Z3691,Z7184,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7241,(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,(R (R Z5753 u107 107) u109 109),Z1779,Z1779⟩,⟨(R (R Z2718 u84 84) u120 120),Z6400,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4243 u56 56) u120 120),(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R (R Z5309 u117 117) u127 127),Z977,Z977⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6604 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4907 u84 84),Z7717,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5550 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2282,Z6014,Z2282,Z2282⟩,⟨Z3321,(R (R Z6840 u28 28) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z598 76),(R Z5023 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1484,(R Z5662 u127 127),Z1484,Z1484⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z6999 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7268 u98 98),(R u65 Z30 65)⟩,⟨Z808,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z808,Z808⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z6448,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z294,(R Z4420 u127 127),(R Z7527 u28 28),Z294⟩,⟨Z1047,(R (R Z5365 u90 90) u109 109),Z1047,Z1047⟩,⟨(R (R u40 Z2056 40) u56 56),(R (R Z5860 u56 56) u120 120),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R Z3092 u64 64),Z6698,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,(R Z4941 u90 90),(R Z7769 u98 98),Z440⟩,⟨(R Z1229 u84 84),(R Z5577 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2348,Z6048,Z2348,Z2348⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5044 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1568,(R (R Z5686 u109 109) u127 127),Z1568,Z1568⟩,⟨Z2619,Z6240,Z2619,Z2619⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7325,(R u65 Z63 65)⟩,⟨Z859,Z5248,Z859,Z859⟩,⟨(R u40 Z1836 40),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6502 u98 98),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7593 u28 28),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,Z5902,Z2157,Z2157⟩,⟨(R u62 Z3181 62),(R Z6771 u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4981,Z7851,(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1312 u28 28),(R (R Z5614 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2394 126),Z6100,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6907 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R Z5069 u84 84) u117 117),Z683,Z683⟩,⟨Z1638,Z5710,Z1638,Z1638⟩,⟨Z2647,Z6304,Z2647,Z2647⟩,⟨Z3645,(R Z7135 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4128 u84 84) u90 90),Z7437,Z160⟩,⟨Z917,(R Z5280 u107 107),Z917,Z917⟩,⟨(R Z1897 u39 39),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2951 121),(R Z6554 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4692 u127 127),(R Z7650 u28 28),(R u7 Z337 7)⟩,⟨Z1128,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1128,Z1128⟩,⟨(R u47 Z2208 47),Z5976,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u126 Z3208 126),(R Z6808 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5007,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1391 91),(R Z5639 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u40 Z2465 40),(R Z6138 u98 98),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3498,Z6971,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z5128 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6358,Z2674,Z2674⟩,⟨Z3708,Z7193,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R Z7249 u28 28) u98 98),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R Z5172 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1790 u39 39),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨Z262,(R Z4296 u90 90),Z7500,Z262⟩,⟨Z986,(R (R Z5336 u90 90) u117 117),Z986,Z986⟩,⟨(R Z1975 u98 98),(R (R Z5840 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6628 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4912 u84 84) u107 107),(R Z7737 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2286 76),Z6026,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3328,(R Z6848 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z5029 u109 109),Z609,Z609⟩,⟨Z1497,(R (R Z5669 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2579,(R Z6202 u98 98),Z2579,Z2579⟩,⟨Z3548,(R Z7015 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7274,(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z5206 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1824 40),Z5777,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u126 Z2815 126),Z6460,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R Z4453 u117 117),Z7566,Z298⟩,⟨Z1070,(R Z5375 u90 90),Z1070,Z1070⟩,⟨(R u57 Z2100 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3117,Z6713,Z3117,Z3117⟩⟩,⟨⟨Z460,(R Z4945 u90 90),Z7781,Z460⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5582 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),Z6056,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R (R Z5051 u56 56) u117 117) u120 120),Z653,Z653⟩,⟨(R Z1579 u27 27),(R Z5692 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2626,(R Z6254 u28 28),Z2626,Z2626⟩,⟨Z3615,(R Z7085 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3963 u56 56) u120 120),Z7349,(R u65 Z69 65)⟩,⟨Z877,(R Z5257 u127 127),Z877,Z877⟩,⟨Z1854,(R Z5796 u107 107),Z1854,Z1854⟩,⟨(R u57 Z2939 57),Z6512,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4637 u56 56) u109 109) u120 120),(R Z7608 u98 98),(R u71 Z325 71)⟩,⟨Z1105,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1105,Z1105⟩,⟨(R Z2183 u98 98),Z5926,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u126 Z3195 126),Z6789,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4990 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5618 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2411 47),Z6114,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3446,Z6915,Z3446,Z3446⟩⟩,⟨⟨Z699,(R (R Z5076 u84 84) u90 90),Z699,Z699⟩,⟨Z1654,(R (R Z5714 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2657,Z6314,Z2657,Z2657⟩,⟨Z3661,(R Z7151 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4171 u84 84),(R Z7449 u28 28),(R Z165 u12 12)⟩,⟨Z940,(R (R Z5288 u109 109) u117 117),Z940,Z940⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5819 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4704,(R Z7688 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1137 7),(R Z5513 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z5984,Z2245,Z2245⟩,⟨Z3229,Z6814,Z3229,Z3229⟩⟩,⟨⟨(R u76 Z586 76),(R Z5011 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u91 Z1427 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2503 u111 111),Z6154,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3506,Z6980,Z3506,Z3506⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5139 u84 84) u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2682,(R Z6364 u28 28),Z2682,Z2682⟩,⟨Z3725,Z7200,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R Z5148 u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5741,Z1726,Z1726⟩,⟨Z2700,Z6374,Z2700,Z2700⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7464 u98 98),(R Z190 u84 84)⟩,⟨(R u91 Z958 91),(R (R Z5300 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u40 Z1927 40),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7695 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5535,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z5994,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6822,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z591 76),Z5016,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1459,(R Z5652 u127 127),Z1459,Z1459⟩,⟨(R u57 Z2509 57),Z6176,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z6986,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7257 u98 98),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5182 u84 84) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1813 u107 107),(R Z5763 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2741,Z6422,Z2741,Z2741⟩⟩,⟨⟨Z271,Z4380,(R Z7512 u28 28),Z271⟩,⟨Z1023,(R (R Z5355 u90 90) u109 109),Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5849 u117 117) u127 127),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z3029 57),Z6652,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4921 u90 90),(R Z7750 u28 28),(R u65 Z422 65)⟩,⟨Z1199,(R (R Z5565 u109 109) u127 127),Z1199,Z1199⟩,⟨(R u47 Z2299 47),Z6032,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3353,Z6863,Z3353,Z3353⟩⟩,⟨⟨Z623,(R Z5034 u109 109),Z623,Z623⟩,⟨(R u126 Z1536 126),(R (R Z5676 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2599,Z6218,Z2599,Z2599⟩,⟨Z3566,Z7042,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7289,(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z5232 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1829 40),(R Z5784 u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2840,Z6486,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4504 u56 56) u120 120),Z7581,(R u7 Z308 7)⟩,⟨Z1076,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1076,Z1076⟩,⟨Z2136,(R (R Z5871 u117 117) u127 127),Z2136,Z2136⟩,⟨Z3123,Z6741,Z3123,Z3123⟩⟩,⟨⟨Z473,Z4968,(R Z7802 u98 98),Z473⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5595 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2367 62),Z6068,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨Z665,(R Z5060 u84 84),Z665,Z665⟩,⟨(R Z1603 u127 127),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2635,Z6272,Z2635,Z2635⟩,⟨Z3632,Z7117,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4105 u117 117),Z7407,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z5265 u56 56) u120 120),Z909,Z909⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5803 u107 107) u117 117),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u57 Z2944 57),Z6530,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4662 u56 56) u120 120),Z7632,(R u71 Z330 71)⟩,⟨Z1114,(R (R Z5407 u90 90) u127 127),Z1114,Z1114⟩,⟨(R u47 Z2194 47),Z5960,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u126 Z3201 126),Z6797,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4998 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1378 91),(R Z5625 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 (R Z2425 u39 39) 47),Z6124,(R u47 (R Z2425 u39 39) 47),(R u47 (R Z2425 u39 39) 47)⟩,⟨Z3458,(R Z6936 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z704,(R (R Z5107 u84 84) u109 109),Z704,Z704⟩,⟨Z1659,(R Z5719 u107 107),Z1659,Z1659⟩,⟨Z2663,Z6334,Z2663,Z2663⟩,⟨Z3670,Z7169,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R Z7238 u28 28),(R u1 Z11 1)⟩,⟨Z761,(R Z5155 u84 84),Z761,Z761⟩,⟨Z1736,(R (R Z5749 u117 117) u127 127),Z1736,Z1736⟩,⟨(R (R Z2715 u84 84) u120 120),Z6386,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,Z7484,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5306 u127 127),Z973,Z973⟩,⟨(R u40 Z1937 40),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2964 121),Z6596,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7708 u98 98),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5543 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2268 u12 12),Z6002,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z595 76),(R Z5020 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1470 u30 30),Z5657,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,(R Z6992 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,Z7264,(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z5188 u84 84) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1817 u107 107),(R (R Z5767 u109 109) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨Z291,Z4404,Z7518,Z291⟩,⟨Z1038,(R Z5361 u90 90),Z1038,Z1038⟩,⟨(R (R u40 (R Z2053 u39 39) 40) u56 56),(R (R Z5854 u56 56) u120 120),(R (R u40 (R Z2053 u39 39) 40) u56 56),(R (R u40 (R Z2053 u39 39) 40) u56 56)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6672,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R Z7764 u28 28),(R u65 Z430 65)⟩,⟨(R Z1207 u56 56),(R Z5573 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u47 Z2310 47),Z6042,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3372,Z6879,Z3372,Z3372⟩⟩,⟨⟨Z631,(R (R Z5039 u56 56) u120 120),Z631,Z631⟩,⟨Z1553,(R Z5680 u109 109),Z1553,Z1553⟩,⟨(R Z2611 u98 98),Z6232,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7300,(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z5244 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5788 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6496 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4580 u56 56) u120 120),(R (R Z7589 u28 28) u98 98),(R (R u7 Z317 7) u39 39)⟩,⟨Z1082,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1082,Z1082⟩,⟨Z2149,Z5886,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6758,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z484,(R Z4975 u117 117),Z7828,Z484⟩,⟨(R u121 Z1280 121),(R Z5607 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),Z6094,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩,⟨⟨(R Z678 u30 30),(R Z5066 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5707 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6294,Z2644,Z2644⟩,⟨Z3641,Z7124,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4121 u84 84),Z7433,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5275,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u39 39),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2948 57),(R Z6542 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R (R Z4683 u56 56) u120 120),Z7637,Z334⟩,⟨Z1125,(R (R Z5413 u90 90) u117 117),Z1125,Z1125⟩,⟨(R u47 Z2202 47),Z5970,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u126 Z3205 126),Z6804,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5004 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1388 91),(R Z5634 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R u40 Z2459 40) 47),(R Z6132 u28 28),(R u47 (R u40 Z2459 40) 47),(R u47 (R u40 Z2459 40) 47)⟩,⟨Z3472,Z6957,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z5113 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R Z5725 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3692,Z7186,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7244,(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u39 39),(R Z5754 u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2722,Z6402,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4244 u56 56) u120 120),Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R (R Z5310 u56 56) u120 120),Z980,Z980⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6614 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4909 u84 84),Z7719,(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5551 u107 107) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2283 76),Z6016,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3322,(R Z6841 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R (R Z5026 u56 56) u107 107) u120 120),Z599,Z599⟩,⟨Z1487,(R Z5663 u107 107),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R Z6196 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7000 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7270 u98 98),(R u65 Z31 65)⟩,⟨Z811,(R Z5201 u90 90),Z811,Z811⟩,⟨Z1821,(R Z5773 u127 127),Z1821,Z1821⟩,⟨(R u62 Z2789 62),Z6450,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,Z4443,(R Z7529 u28 28),Z295⟩,⟨Z1049,(R Z5366 u90 90),Z1049,Z1049⟩,⟨Z2083,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z6700,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R Z4942 u90 90),(R Z7772 u98 98),Z446⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5578 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),Z6050,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6886,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u109 109),(R Z5047 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1574 u27 27),(R Z5689 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2620,Z6244,Z2620,Z2620⟩,⟨Z3611,Z7078,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7336,(R u65 Z64 65)⟩,⟨Z864,(R Z5250 u109 109),Z864,Z864⟩,⟨(R u40 Z1837 40),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6504 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z7595 u28 28),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),(R (R Z5392 u90 90) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2159,Z5906,Z2159,Z2159⟩,⟨(R u62 Z3182 62),Z6772,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4983 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5615,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2402 47),Z6104,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3441,(R Z6909 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z689,(R (R (R Z5070 u56 56) u84 84) u120 120),Z689,Z689⟩,⟨Z1640,Z5711,Z1640,Z1640⟩,⟨Z2649,Z6308,Z2649,Z2649⟩,⟨Z3647,Z7144,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4136 u84 84),Z7440,(R Z162 u12 12)⟩,⟨Z921,(R (R (R Z5282 u56 56) u107 107) u120 120),Z921,Z921⟩,⟨(R Z1919 u109 109),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2952 121),(R Z6562 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4698 u56 56) u120 120),(R Z7666 u98 98),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1129,Z5510,Z1129,Z1129⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R u126 Z3209 126),Z6809,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5008 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1392 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u40 Z2472 40),Z6142,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5129 u84 84) u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1700 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6359,Z2675,Z2675⟩,⟨Z3710,(R Z7194 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7250 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),(R Z5176 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1791 u39 39),(R Z5759 u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2732,(R Z6412 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z267,(R (R (R Z4302 u56 56) u90 90) u120 120),Z7501,Z267⟩,⟨Z989,(R (R (R Z5337 u56 56) u90 90) u120 120),Z989,Z989⟩,⟨(R (R Z1976 u98 98) u104 104),Z5841,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6632,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4913 u84 84) u109 109),(R Z7740 u28 28),(R u1 Z404 1)⟩,⟨(R u71 Z1175 71),(R (R Z5558 u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2287 76),Z6028,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3333,(R Z6856 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z615,(R Z5030 u109 109),Z615,Z615⟩,⟨Z1498,Z5670,Z1498,Z1498⟩,⟨Z2581,(R Z6204 u98 98),Z2581,Z2581⟩,⟨Z3550,Z7018,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7277,Z35⟩,⟨(R u1 Z828 1),(R (R Z5207 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1825 40),(R Z5778 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2816 126),(R Z6464 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4460 u56 56) u120 120),(R Z7568 u28 28),(R u7 Z302 7)⟩,⟨(R Z1072 u117 117),(R Z5377 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2102 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3118,Z6714,Z3118,Z3118⟩⟩,⟨⟨(R Z461 u12 12),(R Z4946 u90 90),Z7792,(R Z461 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5583 u117 117) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),Z6058,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z5053 u117 117) u127 127),Z654,Z654⟩,⟨(R u91 Z1580 91),Z5693,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,(R Z6256 u28 28),Z2630,Z2630⟩,⟨Z3616,Z7091,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4068,(R Z7360 u28 28),(R Z87 u98 98)⟩,⟨Z879,Z5258,Z879,Z879⟩,⟨Z1864,(R (R Z5798 u107 107) u117 117),Z1864,Z1864⟩,⟨(R u57 Z2940 57),Z6518,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4639 u56 56) u109 109) u120 120),Z7612,(R u71 Z326 71)⟩,⟨Z1106,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1106,Z1106⟩,⟨Z2185,Z5930,Z2185,Z2185⟩,⟨(R u126 Z3197 126),Z6793,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4991,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1373 91),(R (R Z5621 u107 107) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2413 47),Z6116,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3449,Z6916,Z3449,Z3449⟩⟩,⟨⟨Z700,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z700,Z700⟩,⟨Z1655,Z5715,Z1655,Z1655⟩,⟨Z2658,Z6316,Z2658,Z2658⟩,⟨Z3663,Z7154,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4172 u84 84),(R Z7451 u28 28),(R Z166 u12 12)⟩,⟨(R Z941 u27 27),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6570 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4707 u127 127),(R (R Z7689 u28 28) u98 98),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5517 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z5986,Z2247,Z2247⟩,⟨(R u47 Z3230 47),Z6816,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5012 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5648 u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R Z2504 u104 104) u111 111),Z6162,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3509,Z6981,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5140 u84 84) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1706 u98 98),(R Z5734 u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2686,Z6366,Z2686,Z2686⟩,⟨Z3726,Z7204,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7227,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z5149 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5744 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2706,Z6376,Z2706,Z2706⟩⟩,⟨⟨Z194,(R Z4184 u84 84),(R Z7467 u98 98),Z194⟩,⟨(R u91 Z961 91),Z5301,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 Z1928 40),(R (R Z5828 u109 109) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2961 121),Z6586,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4722 u56 56) u120 120),(R Z7696 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5538 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z6828,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5017 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,Z5653,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z6988,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,Z7258,(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1814,(R (R Z5764 u109 109) u117 117),Z1814,Z1814⟩,⟨Z2743,Z6424,Z2743,Z2743⟩⟩,⟨⟨Z286,(R Z4392 u109 109),Z7513,Z286⟩,⟨Z1025,(R Z5356 u90 90),Z1025,Z1025⟩,⟨(R u40 Z2041 40),(R (R Z5850 u56 56) u120 120),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3030 57),Z6660,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4926,(R Z7752 u28 28),(R u65 Z424 65)⟩,⟨Z1203,(R Z5568 u117 117),Z1203,Z1203⟩,⟨Z2304,Z6036,Z2304,Z2304⟩,⟨Z3355,Z6865,Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z5035 u109 109) u127 127),Z625,Z625⟩,⟨(R u126 Z1541 126),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u98 98),Z6220,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3568,(R Z7043 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7295,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z5238 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1830 40),(R (R Z5785 u117 117) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2848 u39 39) u56 56),Z6488,(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4540 u117 117),Z7584,(R u7 Z309 7)⟩,⟨Z1077,(R (R Z5383 u90 90) u107 107),Z1077,Z1077⟩,⟨Z2143,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2143,Z2143⟩,⟨Z3124,Z6748,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z477 76),Z4969,(R Z7813 u98 98),(R u76 Z477 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5598,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2368 62),Z6074,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨Z667,(R Z5063 u84 84),Z667,Z667⟩,⟨Z1606,(R (R Z5704 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2640,Z6280,Z2640,Z2640⟩,⟨Z3633,Z7119,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4108 u117 117),Z7409,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5271,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4664 u56 56) u120 120),(R Z7633 u28 28),(R u71 Z331 71)⟩,⟨Z1115,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1115,Z1115⟩,⟨(R u47 Z2196 47),Z5962,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u126 Z3202 126),(R Z6798 u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5000,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1381 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R Z2427 u39 39) 47),Z6126,(R u47 (R Z2427 u39 39) 47),(R u47 (R Z2427 u39 39) 47)⟩,⟨Z3469,Z6939,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z5108 u84 84),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5721 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z6336,Z2664,Z2664⟩,⟨Z3689,Z7173,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7239,(R u1 Z12 1)⟩,⟨Z772,(R (R Z5158 u84 84) u107 107),Z772,Z772⟩,⟨Z1765,(R (R Z5750 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2716 u84 84),Z6394,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,Z7485,(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R (R (R Z5307 u56 56) u117 117) u120 120),Z974,Z974⟩,⟨(R u40 Z1940 40),(R (R Z5833 u109 109) u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2965,Z6600,Z2965,Z2965⟩⟩,⟨⟨(R Z386 u104 104),(R Z4904 u84 84),(R Z7711 u98 98),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R Z5547 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2279,Z6004,Z2279,Z2279⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5021 u107 107) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1472 u30 30),(R Z5659 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z6190,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R (R Z6993 u28 28) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7265 u98 98),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,Z5768,Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6442,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z292,(R Z4408 u117 117),Z7520,Z292⟩,⟨Z1044,(R Z5363 u90 90),Z1044,Z1044⟩,⟨(R (R u40 (R Z2054 u39 39) 40) u56 56),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R u40 (R Z2054 u39 39) 40) u56 56),(R (R u40 (R Z2054 u39 39) 40) u56 56)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6694,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4934 u56 56) u120 120),(R Z7765 u28 28),(R u65 Z431 65)⟩,⟨Z1210,(R (R Z5574 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨Z3373,Z6883,Z3373,Z3373⟩⟩,⟨⟨Z646,Z5040,Z646,Z646⟩,⟨Z1557,(R (R Z5683 u109 109) u117 117),Z1557,Z1557⟩,⟨(R Z2612 u98 98),Z6234,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7309,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z5246 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R Z5789 u107 107) u109 109),Z1834,Z1834⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6498,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4595 u107 107),(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨Z1083,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1083,Z1083⟩,⟨Z2151,Z5890,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6760,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4976 u56 56) u120 120),Z7829,(R Z491 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5608 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),Z6095,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6902,Z3427,Z3427⟩⟩,⟨⟨Z679,(R Z5067 u84 84),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5708 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6296,Z2645,Z2645⟩,⟨Z3642,Z7127,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4123 u84 84),Z7435,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),(R (R Z5277 u107 107) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u39 39),(R (R Z5810 u107 107) u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u121 Z2949 121),(R Z6544 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4684 u56 56) u120 120),Z7639,(R u7 Z335 7)⟩,⟨Z1126,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1126,Z1126⟩,⟨(R u47 Z2206 47),Z5972,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u126 Z3206 126),Z6805,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5005,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1389 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2461 47),Z6134,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3473,(R Z6961 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u1 Z1677 1),(R Z5726 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2669,Z6352,Z2669,Z2669⟩,⟨Z3694,Z7191,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7246,(R u1 Z16 1)⟩,⟨Z782,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z782,Z782⟩,⟨(R Z1788 u39 39),(R Z5755 u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2723,Z6404,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4264 u90 90),Z7497,(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R (R Z5311 u56 56) u120 120) u127 127),Z982,Z982⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5837 u109 109) u127 127),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6622 u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u84 84),Z7728,(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5552 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),Z6022,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3324,(R Z6844 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z605,(R Z5027 u107 107),Z605,Z605⟩,⟨Z1495,Z5665,Z1495,Z1495⟩,⟨Z2560,Z6198,Z2560,Z2560⟩,⟨Z3546,(R Z7009 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7271 u98 98),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z5204 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5775 u117 117),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,Z4448,(R Z7539 u98 98),Z296⟩,⟨Z1051,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1051,Z1051⟩,⟨(R u57 Z2086 57),(R Z5862 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6710,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4943 u90 90) u107 107),(R Z7775 u98 98),Z450⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5580 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),Z6052,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5048 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1577,(R (R Z5690 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2623,Z6248,Z2623,Z2623⟩,⟨Z3613,Z7081,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7343 u28 28),(R u65 Z66 65)⟩,⟨Z873,(R Z5254 u117 117),Z873,Z873⟩,⟨Z1852,(R (R Z5794 u107 107) u109 109),Z1852,Z1852⟩,⟨(R (R Z2877 u117 117) u127 127),Z6506,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4617 u107 107) u127 127),(R Z7596 u28 28),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2161,Z5910,Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z6785 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4987 u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1369 91),(R Z5616 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u47 Z2404 47),Z6108,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3443,Z6910,Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z5071 u84 84),Z692,Z692⟩,⟨Z1649,Z5712,Z1649,Z1649⟩,⟨Z2652,(R Z6310 u28 28),Z2652,Z2652⟩,⟨Z3649,(R Z7145 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4140 u84 84),Z7443,(R Z163 u12 12)⟩,⟨Z924,(R Z5283 u107 107),Z924,Z924⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6564 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4699 u56 56) u120 120),Z7672,(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5511,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,Z5980,Z2243,Z2243⟩,⟨(R u126 Z3210 126),(R Z6810 u98 98),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5009 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1393 91),Z5641,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6146,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5730 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6360,Z2680,Z2680⟩,⟨Z3713,Z7195,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7253 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R (R Z5177 u84 84) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1792,(R (R Z5760 u107 107) u127 127),Z1792,Z1792⟩,⟨Z2735,Z6416,Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7502 u28 28),Z268⟩,⟨(R Z992 u28 28),(R (R Z5348 u90 90) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R Z5842 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6638,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4914 u84 84),(R (R Z7741 u28 28) u98 98),(R u1 Z405 1)⟩,⟨Z1182,(R Z5559 u109 109),Z1182,Z1182⟩,⟨(R u76 Z2288 76),Z6029,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3341,(R Z6857 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z5031 u109 109),Z618,Z618⟩,⟨Z1499,(R Z5671 u127 127),Z1499,Z1499⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3551,Z7021,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7281,(R u1 Z36 1)⟩,⟨(R u1 Z830 1),Z5222,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R (R Z5780 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u126 Z2818 126),Z6468,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4467 u127 127),Z7571,(R u7 Z303 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5868 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,(R Z6723 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4948 u90 90) u117 117),Z7793,(R Z462 u12 12)⟩,⟨Z1235,(R (R Z5584 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u62 Z2362 62),Z6060,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z656,(R (R Z5054 u56 56) u120 120),Z656,Z656⟩,⟨(R u91 Z1585 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2631,Z6260,Z2631,Z2631⟩,⟨Z3618,Z7093,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z4081,(R Z7370 u98 98),Z88⟩,⟨Z882,(R Z5260 u109 109),Z882,Z882⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u57 Z2941 57),Z6520,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7614,(R u71 Z327 71)⟩,⟨Z1107,(R Z5401 u90 90),Z1107,Z1107⟩,⟨(R Z2186 u98 98),Z5950,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3198 126),Z6794,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4993 u107 107),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1375 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2414 47),Z6118,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3451,Z6920,Z3451,Z3451⟩⟩,⟨⟨Z701,(R (R Z5086 u84 84) u90 90),Z701,Z701⟩,⟨Z1656,(R Z5716 u127 127),Z1656,Z1656⟩,⟨Z2659,(R Z6318 u98 98),Z2659,Z2659⟩,⟨Z3665,Z7157,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7454,(R u76 Z178 76)⟩,⟨(R Z942 u27 27),Z5292,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1924,(R Z5821 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z6572 u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4708 u127 127),(R Z7690 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1141 7),(R (R Z5518 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z5988,Z2248,Z2248⟩,⟨(R u47 Z3231 47),Z6817,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5013 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R Z5649 u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2505 u104 104) u111 111),Z6164,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3512,(R Z6982 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),(R Z5141 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R (R Z5735 u56 56) u120 120),Z1718,Z1718⟩,⟨(R Z2691 u56 56),Z6368,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3729,(R Z7205 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,Z7234,(R u1 Z6 1)⟩,⟨(R Z754 u111 111),(R Z5150 u84 84),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1734,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1734,Z1734⟩,⟨(R Z2713 u120 120),Z6378,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4188 u84 84) u127 127),Z7470,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),(R Z5302 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1929,Z1929⟩,⟨(R u121 Z2962 121),Z6588,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4724 u56 56) u120 120),Z7701,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,(R Z5998 u98 98),Z2259,Z2259⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6829 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5018 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,(R Z5655 u109 109),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z6990,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7261,(R u65 Z25 65)⟩,⟨Z800,(R (R Z5186 u84 84) u127 127),Z800,Z800⟩,⟨(R Z1815 u107 107),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2744,Z6428,Z2744,Z2744⟩⟩,⟨⟨Z289,Z4393,Z7515,Z289⟩,⟨Z1027,(R Z5357 u90 90),Z1027,Z1027⟩,⟨(R u40 Z2048 40),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z3032 57),Z6666,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R Z7755 u28 28),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),(R (R Z5569 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u47 Z2306 47),Z6038,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨Z626,Z5036,Z626,Z626⟩,⟨(R u126 Z1542 126),(R Z5678 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,Z6226,Z2608,Z2608⟩,⟨Z3569,Z7044,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z5239 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1831 40),(R (R Z5786 u56 56) u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2849 u39 39) u56 56),Z6492,(R (R Z2849 u39 39) u56 56),(R (R Z2849 u39 39) u56 56)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4543 u56 56) u120 120),Z7586,(R u7 Z311 7)⟩,⟨Z1079,(R (R Z5384 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2145,Z5874,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6756 u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4971 u109 109),(R Z7814 u98 98),(R u76 Z479 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5601,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2386 126),Z6076,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z6897,Z3422,Z3422⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5064 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1614,(R (R Z5705 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2642,Z6288,Z2642,Z2642⟩,⟨Z3635,(R Z7120 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4109 u56 56) u120 120),(R Z7413 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5273 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R Z5805 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6536 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4676,Z7634,(R u71 Z332 71)⟩,⟨Z1123,(R (R Z5411 u90 90) u127 127),Z1123,Z1123⟩,⟨Z2198,Z5964,Z2198,Z2198⟩,⟨(R u126 Z3203 126),Z6799,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z577 76),Z5002,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1384 91),(R Z5630 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨Z3470,Z6948,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5111 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3690,Z7179,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z7240 u98 98),(R u1 Z13 1)⟩,⟨Z774,(R (R (R Z5161 u84 84) u107 107) u117 117),Z774,Z774⟩,⟨Z1773,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z6398,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),Z7490,(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5308 u117 117),Z976,Z976⟩,⟨Z1942,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1942,Z1942⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6602 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4905 u84 84) u90 90),Z7714,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5548 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2281 76),Z6008,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,Z6837,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z597 76),(R Z5022 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1475,(R (R Z5660 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u121 Z2542 121),Z6192,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R Z6994 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R Z7266 u98 98),(R u65 Z29 65)⟩,⟨Z804,(R (R (R Z5190 u56 56) u84 84) u120 120),Z804,Z804⟩,⟨(R u40 Z1819 40),(R (R Z5771 u56 56) u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 Z2780 62),Z6444,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z293,(R (R Z4412 u56 56) u120 120),(R Z7522 u28 28),Z293⟩,⟨Z1046,(R (R Z5364 u90 90) u107 107),Z1046,Z1046⟩,⟨(R (R u40 (R Z2055 u39 39) 40) u56 56),(R (R Z5859 u117 117) u127 127),(R (R u40 (R Z2055 u39 39) 40) u56 56),(R (R u40 (R Z2055 u39 39) 40) u56 56)⟩,⟨Z3071,Z6695,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4935,(R Z7768 u28 28),Z436⟩,⟨Z1222,Z5575,Z1222,Z1222⟩,⟨Z2320,Z6046,Z2320,Z2320⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u109 109),(R Z5041 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1562,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1562,Z1562⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3606,(R Z7074 u98 98),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7322 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5247,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1835 40),(R (R Z5790 u107 107) u109 109),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6500,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7591 u28 28),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5388 u90 90) u107 107),Z1088,Z1088⟩,⟨Z2154,Z5898,Z2154,Z2154⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6765,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,Z4980,Z7838,Z493⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5613 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z6098,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z6906,Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z5068 u84 84),Z680,Z680⟩,⟨Z1637,(R Z5709 u109 109),Z1637,Z1637⟩,⟨Z2646,Z6300,Z2646,Z2646⟩,⟨Z3644,(R (R Z7129 u28 28) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),(R Z7436 u98 98),Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5278 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1895 u39 39),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u121 Z2950 121),(R Z6548 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4688,Z7641,(R u7 Z336 7)⟩,⟨Z1127,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1127,Z1127⟩,⟨(R u47 Z2207 47),Z5974,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u126 Z3207 126),Z6807,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5006,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1390 91),Z5636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 (R u40 Z2463 40) 47),Z6136,(R u47 (R u40 Z2463 40) 47),(R u47 (R u40 Z2463 40) 47)⟩,⟨Z3475,Z6964,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R Z5125 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),(R Z5727 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2670,Z6356,Z2670,Z2670⟩,⟨Z3696,(R Z7192 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,Z7247,(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1789,(R (R Z5757 u107 107) u117 117),Z1789,Z1789⟩,⟨Z2729,Z6406,Z2729,Z2729⟩⟩,⟨⟨Z247,(R Z4292 u90 90),Z7499,Z247⟩,⟨Z983,(R (R Z5331 u90 90) u107 107),Z983,Z983⟩,⟨(R Z1974 u104 104),(R Z5839 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6626 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4911 u84 84),Z7729,(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R (R Z5555 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2285,Z6024,Z2285,Z2285⟩,⟨Z3326,(R Z6846 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z606,(R (R Z5028 u107 107) u127 127),Z606,Z606⟩,⟨Z1496,Z5666,Z1496,Z1496⟩,⟨Z2576,Z6200,Z2576,Z2576⟩,⟨Z3547,(R Z7012 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7272,(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1823 40),(R (R Z5776 u56 56) u120 120),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 Z2792 62),(R Z6456 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z297,Z4452,Z7555,Z297⟩,⟨Z1054,(R (R Z5374 u90 90) u109 109),Z1054,Z1054⟩,⟨(R u57 Z2089 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6712,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4944 u90 90) u109 109),Z7778,Z459⟩,⟨(R Z1232 u120 120),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2356 62),Z6054,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z5050 u127 127),Z652,Z652⟩,⟨(R Z1578 u27 27),Z5691,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2625,Z6252,Z2625,Z2625⟩,⟨Z3614,Z7084,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3903 u84 84),Z7346,(R u65 Z67 65)⟩,⟨Z875,(R (R Z5255 u56 56) u120 120),Z875,Z875⟩,⟨Z1853,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1853,Z1853⟩,⟨(R u57 Z2938 57),Z6508,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4624 u109 109),(R Z7605 u98 98),(R u71 Z324 71)⟩,⟨Z1103,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1103,Z1103⟩,⟨Z2162,Z5918,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6786,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4988 u56 56) u120 120),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z5617 u107 107) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2407 47),Z6112,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3445,Z6911,Z3445,Z3445⟩⟩,⟨⟨Z693,(R (R Z5072 u84 84) u127 127),Z693,Z693⟩,⟨Z1653,(R Z5713 u117 117),Z1653,Z1653⟩,⟨Z2655,(R Z6312 u28 28),Z2655,Z2655⟩,⟨Z3651,(R Z7148 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,(R Z4168 u84 84),(R (R Z7445 u28 28) u98 98),Z164⟩,⟨(R Z938 u27 27),(R (R Z5284 u107 107) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5816 u107 107) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6566 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4700 u56 56) u120 120),Z7684,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5512 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,Z5982,Z2244,Z2244⟩,⟨(R u47 Z3228 47),Z6811,(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u76 Z585 76),Z5010,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5644 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6148,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5138 u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1703 65),(R (R Z5731 u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z6362 u28 28),Z2681,Z2681⟩,⟨Z3715,Z7198,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z7255 u28 28),(R u65 Z21 65)⟩,⟨Z794,(R (R (R Z5180 u56 56) u84 84) u120 120),Z794,Z794⟩,⟨Z1794,(R Z5761 u109 109),Z1794,Z1794⟩,⟨Z2738,(R Z6418 u98 98),Z2738,Z2738⟩⟩,⟨⟨Z269,(R (R (R Z4304 u56 56) u90 90) u120 120),Z7508,Z269⟩,⟨(R Z994 u28 28),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2019 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6646,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4915 u84 84),(R (R Z7744 u28 28) u98 98),(R u65 Z418 65)⟩,⟨Z1187,(R (R Z5562 u109 109) u117 117),Z1187,Z1187⟩,⟨(R Z2289 u107 107),Z6030,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3351,(R Z6859 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z5032 u109 109) u117 117),Z620,Z620⟩,⟨(R u126 Z1530 126),(R (R Z5672 u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2585,Z6208,Z2585,Z2585⟩,⟨Z3563,Z7032,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7282,(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5227 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5782 u127 127),Z1827,Z1827⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4501 u56 56) u120 120),Z7577,(R u7 Z304 7)⟩,⟨(R Z1074 u117 117),(R Z5380 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,Z6724,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7799 u98 98),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2364 62),(R Z6062 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R (R Z5055 u56 56) u120 120) u127 127),Z657,Z657⟩,⟨(R u91 Z1590 91),Z5696,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R Z6264 u98 98),Z2632,Z2632⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,Z7379,(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z5261,Z884,Z884⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5800 u107 107),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u57 Z2942 57),Z6526,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4648 u109 109) u127 127),Z7617,(R u71 Z328 71)⟩,⟨Z1108,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨(R Z2187 u98 98),Z5954,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3199 126),Z6795,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4994 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1376 91),(R Z5623 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2417 47),Z6120,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3452,(R Z6922 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z702,(R (R (R Z5087 u84 84) u90 90) u127 127),Z702,Z702⟩,⟨Z1657,(R (R Z5717 u107 107) u109 109),Z1657,Z1657⟩,⟨Z2660,Z6324,Z2660,Z2660⟩,⟨Z3666,Z7162,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7457,(R u76 Z182 76)⟩,⟨(R Z943 u27 27),(R Z5294 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u40 Z1925 40),(R (R Z5822 u109 109) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2958 121),Z6574,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7691 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1143 7),(R Z5520 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R Z5990 u28 28),Z2250,Z2250⟩,⟨(R Z3233 u64 64),Z6820,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z5014,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1447,(R (R Z5650 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2506 u104 104),Z6168,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3515,Z6983,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z739 71),(R Z5142 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z5737 u127 127),Z1723,Z1723⟩,⟨Z2694,(R Z6370 u98 98),Z2694,Z2694⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36717 ok36717)
