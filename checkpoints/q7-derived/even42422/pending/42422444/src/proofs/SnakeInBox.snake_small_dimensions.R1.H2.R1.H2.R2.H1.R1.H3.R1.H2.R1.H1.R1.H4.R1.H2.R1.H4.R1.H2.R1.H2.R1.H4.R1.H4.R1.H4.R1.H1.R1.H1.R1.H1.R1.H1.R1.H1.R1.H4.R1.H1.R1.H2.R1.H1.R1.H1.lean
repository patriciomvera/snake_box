import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s22188 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 137997836648456) (lf 155653) (lf 155653)) (node (lf 7046832137) (lf 101165002424340) (lf 7046832137) (lf 7046832137)) (lf 15101272265) (lf 3227927)) (node (node (lf 113261375897744) (lf 1130525562327777302) (lf 113261375897744) (lf 113261375897744)) (node (lf 417827) (lf 972878685722574886) (lf 417827) (lf 417827)) (lf 61029942616135) (lf 3490145)) (node (node (lf 12416360585) (lf 1103478677137915946) (lf 12416360585) (lf 12416360585)) (lf 1597507) (lf 15906676941) (lf 116559775957036)) (node (node (lf 999887088878043286) (lf 7969714090555602108424) (lf 999887088878043286) (lf 999887088878043286)) (lf 14832738507) (lf 9187586568371679461560) (lf 139651667968076))) (node (node (node (lf 1409392645) (lf 1130494775330652172) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 82467935993878) (lf 24741897609229) (lf 24741897609229)) (lf 14832738461) (lf 3457321)) (node (node (lf 1450129) (lf 1130531060154433562) (lf 1450129) (lf 1450129)) (node (lf 101167016493206) (lf 1071957878195994672) (lf 101167016493206) (lf 101167016493206)) (lf 131407143526567) (lf 3408249)) (node (node (lf 10404224882845128286226) (lf 1103500667773452336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1630279) (lf 1144045712428351662) (lf 112162668904506)) (node (node (lf 15101075617) (lf 792708305771692040) (lf 15101075617) (lf 15101075617)) (lf 1958095) (lf 1941725) (lf 9150611997831264501844))) (node (node (node (lf 13490004101) (lf 1103472078591655956) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 1044936279357980704) (lf 1433647) (lf 1433647)) (lf 15101321437) (lf 3277119)) (node (node (lf 1946329107) (lf 1130534359092019232) (lf 1946329107) (lf 1946329107)) (node (lf 1126003273486450858) (lf 130854232637508) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 8121032807) (lf 3383707)) (node (node (lf 88521223397517) (lf 134704670638142) (lf 88521223397517) (lf 88521223397517)) (lf 40136939708425) (lf 2023603) (lf 9150539929242110165056)) (node (node (lf 8338730055520019054755) (lf 8560181037701221892104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 113263389507728) (lf 17249067233) (lf 2080894))) (node (node (node (lf 774704907479523460) (lf 1130534358286712852) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 7969786163542802956324) (lf 16040452263) (lf 16040452263)) (lf 15369789603) (lf 3490125)) (node (node (lf 152834129715218) (lf 1130496976098770982) (lf 152834129715218) (lf 152834129715218)) (node (lf 11732696719070832476190) (lf 1044943972181000260) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 7449976907) (lf 123155772080156)) (node (node (lf 2214846491) (lf 1103509465611436106) (lf 2214846491) (lf 2214846491)) (lf 128107668906121) (lf 16712130791) (lf 126457259802696)) (node (node (lf 1368103) (lf 8559955859918876213260) (lf 1368103) (lf 1368103)) (lf 1098997070630109332) (lf 3326217) (lf 1130485978969063432)))) (node (node (node (node (lf 1161964990027153412) (lf 1103500665089097736) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3959791659) (lf 8781559987581718446100) (lf 3959791659) (lf 3959791659)) (lf 6376022091) (lf 3162395)) (node (node (lf 3288473613) (lf 1130491477735243802) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 891803990382641190) (lf 1466515) (lf 1466515)) (lf 61029808136231) (lf 3457381)) (node (node (lf 14563942537) (lf 1130512369530224682) (lf 14563942537) (lf 14563942537)) (lf 5570617411) (lf 8523735143) (lf 125355869110316)) (node (node (lf 10625756950164884652048) (lf 828752500516749320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15906480269) (lf 3113068) (lf 136353133035596))) (node (node (node (lf 4630683653) (lf 134702523580428) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 8560262110191096102934) (lf 97318390292645) (lf 97318390292645)) (lf 140202833862863) (lf 3457325)) (node (node (lf 1812127763) (lf 1130494776672829472) (lf 1812127763) (lf 1812127763)) (node (lf 135252279607446) (lf 7969885249331675054128) (lf 135252279607446) (lf 135252279607446)) (lf 131407143297191) (lf 3506553)) (node (node (lf 837756402579759250) (lf 1130531061630828592) (lf 837756402579759250) (lf 837756402579759250)) (lf 1468229558850879559) (lf 974899) (lf 1523770)) (node (node (lf 2885984291) (lf 101164197068808) (lf 2885984291) (lf 2885984291)) (lf 14966972615) (lf 2089087) (lf 125359358771296))) (node (node (node (lf 42334217805837) (lf 1130500273425743892) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 7969885240535582031904) (lf 7449485359) (lf 7449485359)) (lf 15101321377) (lf 3522881)) (node (node (lf 14295408787) (lf 1103478676735262756) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 1044943977549987910) (lf 12953559227) (lf 12953559227)) (lf 7047258185) (lf 8412490002516081475612)) (node (node (lf 88521223348365) (lf 134704670638148) (lf 88521223348365) (lf 88521223348365)) (lf 57730333745221) (lf 1859795) (lf 126456722931776)) (node (node (lf 6778298403) (lf 5903624713299868942348) (lf 6778298403) (lf 6778298403)) (lf 1728595) (lf 17248821441) (lf 126458870415456))) (node (node (node (lf 253969) (lf 1103473178237517846) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 1044936279626416164) (lf 4362477613) (lf 4362477613)) (lf 57731139018789) (lf 3178841)) (node (node (lf 10134659209) (lf 138001058676774) (lf 10134659209) (lf 10134659209)) (node (lf 175926222913568) (lf 8781623065464292442182) (lf 175926222913568) (lf 175926222913568)) (lf 6644391979) (lf 125354795368476)) (node (node (lf 2080595991) (lf 1103509466550960216) (lf 2080595991) (lf 2080595991)) (lf 5167996995) (lf 2023655) (lf 8412724213885960978504)) (node (node (lf 15503515811) (lf 828753600296828940) (lf 15503515811) (lf 15503515811)) (lf 53332287332425) (lf 3260685) (lf 1130491476527284232)))) (node (node (node (node (lf 1335443) (lf 1103512759717183496) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 828753600967917590) (lf 102816082649251) (lf 102816082649251)) (lf 190221820510234) (lf 3490077)) (node (node (lf 9731940489) (lf 1130500273828397082) (lf 9731940489) (lf 9731940489)) (node (lf 20669939732) (lf 8560289140584953397286) (lf 20669939732) (lf 20669939732)) (lf 128108608643271) (lf 3457387)) (node (node (lf 972865490509791368) (lf 1130534359763107882) (lf 972865490509791368) (lf 972865490509791368)) (lf 14161633475) (lf 69826438291535) (lf 123156845821996)) (node (node (lf 12953329823) (lf 8560027915313891016712) (lf 12953329823) (lf 12953329823)) (lf 6375989323) (lf 2056381) (lf 126458065109076))) (node (node (node (lf 11074084997) (lf 1130514566540247052) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 891813891624452122) (lf 103915728511117) (lf 103915728511117)) (lf 139653010940062) (lf 3375413)) (node (node (lf 14161191059) (lf 134702523744288) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 12348588094) (lf 2039993) (lf 2039993)) (lf 9076843046387410583718) (lf 3375485)) (node (node (lf 102265185853586) (lf 16443179076) (lf 102265185853586) (lf 102265185853586)) (lf 113263121064130) (lf 1666396739890462770) (lf 125356808634426)) (node (node (lf 11476967587) (lf 972878683709308936) (lf 11476967587) (lf 11476967587)) (lf 15101190349) (lf 1720444884563640382) (lf 139653010145376))) (node (node (node (lf 9887797121271134814221) (lf 1103490770289606676) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4228243495) (lf 8781623044573571514400) (lf 4228243495) (lf 4228243495)) (lf 15101272225) (lf 3227973)) (node (node (lf 14295408773) (lf 1103490771363348516) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 1071975470918910040) (lf 12953559197) (lf 12953559197)) (lf 136904835915977) (lf 9150422815860589019164)) (node (node (lf 121506572181645) (lf 1130514570432561222) (lf 121506572181645) (lf 121506572181645)) (lf 14564270279) (lf 2040053) (lf 126456722931776)) (node (node (lf 6778363941) (lf 6493920523659648335884) (lf 6778363941) (lf 6778363941)) (lf 116562394103954) (lf 3252619) (lf 136354743648356))) (node (node (node (lf 647215) (lf 1130500273559961622) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 828759099599880230) (lf 106114751766673) (lf 106114751766673)) (lf 13134568226422339960868) (lf 3391835)) (node (node (lf 12416458903) (lf 137999849914406) (lf 12416458903) (lf 12416458903)) (node (lf 141300197695665) (lf 8781650096957661364312) (lf 141300197695665) (lf 141300197695665)) (lf 1630362445313294378) (lf 7084387488397454164012)) (node (node (lf 6375596055) (lf 1103512766159634536) (lf 6375596055) (lf 6375596055)) (lf 113263389532354) (lf 206716307161176) (lf 125357748158536)) (node (node (lf 2617548809) (lf 5903633724897170210836) (lf 2617548809) (lf 2617548809)) (lf 1549291054346960968) (lf 3260687) (lf 1130496974085505032)))) (node (node (node (node (lf 872488965) (lf 1130485979237498892) (lf 872488965) (lf 872488965)) (node (lf 102266259726498) (lf 8560081966206000955414) (lf 102266259726498) (lf 102266259726498)) (lf 15101305037) (lf 3277089)) (node (node (lf 11879456905) (lf 137999044608026) (lf 11879456905) (lf 11879456905)) (node (lf 12416606359) (lf 101166881472560) (lf 12416606359) (lf 12416606359)) (lf 131407277777063) (lf 3359091)) (node (node (lf 1269787) (lf 138000521003056) (lf 1269787) (lf 1269787)) (lf 97926090784102505085681668) (lf 139654017630414) (lf 126455380754476)) (node (node (lf 15100813469) (lf 7305658325498614562824) (lf 15100813469) (lf 15100813469)) (lf 7449862223) (lf 2105533) (lf 8412724220483030745172))) (node (node (node (lf 1122313) (lf 1103464382010146836) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 828753601639006240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1843297) (lf 3522869)) (node (node (lf 12013756563) (lf 1130514567882424352) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 111063023042628) (lf 34638576050203) (lf 34638576050203)) (lf 66527500755045) (lf 3473789)) (node (node (lf 15944730714125) (lf 134706147819630) (lf 15944730714125) (lf 15944730714125)) (lf 126457663250626) (lf 2007219) (lf 139650460008506)) (node (node (lf 12013854883) (lf 891787497708224520) (lf 12013854883) (lf 12013854883)) (lf 15101173905) (lf 1153061709118619886) (lf 139653278580836))) (node (node (node (lf 95118293049477) (lf 1103503964429336596) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 7969741127546529169444) (lf 11879702695) (lf 11879702695)) (lf 827491) (lf 3227975)) (node (node (lf 152834129715218) (lf 1130525563267301412) (lf 152834129715218) (lf 152834129715218)) (node (lf 69823350956091) (lf 1071965570347876414) (lf 69823350956091) (lf 69823350956091)) (lf 128108541542600) (lf 109961632350236)) (node (node (lf 8117414157133615939724) (lf 1130531063107223622) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128106595147913) (lf 8523817079) (lf 8412670170690432434248)) (node (node (lf 125355869642914) (lf 7305577262904345001996) (lf 125355869642914) (lf 125355869642914)) (lf 1531272257522515988) (lf 3178761) (lf 1130480481410842632))) (node (node (node (lf 1695889) (lf 1130512368188047382) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 101166210334758) (lf 105564995960976) (lf 105564995960976)) (lf 1099005867797004452) (lf 3277151)) (node (node (lf 14564139159) (lf 1130525563401519142) (lf 14564139159) (lf 14564139159)) (lf 1153027620096901280) (lf 892973) (lf 109962706092076)) (node (node (lf 14966595743) (lf 828747002958528520) (lf 14966595743) (lf 14966595743)) (lf 1679437) (lf 136904835801273) (lf 116561923440716)) (node (node (lf 7046750217) (lf 828747003763834900) (lf 7046750217) (lf 7046750217)) (lf 15101272277) (lf 3195157) (lf 138001058430984))))) (node (node (node (node (node (lf 548869) (lf 1103490769484300296) (lf 548869) (lf 548869)) (node (lf 1333122666856742920) (lf 891813891221798932) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 16711950553) (lf 3277079)) (node (node (lf 1187857) (lf 1103509462121775126) (lf 1187857) (lf 1187857)) (node (lf 417811) (lf 999900283486847014) (lf 417811) (lf 417811)) (lf 61029942616103) (lf 3514795)) (node (node (lf 14563844233) (lf 1130500274902138922) (lf 14563844233) (lf 14563844233)) (lf 4765294659) (lf 15906676909) (lf 116559775957036)) (node (node (lf 1318945) (lf 8560009900915381501960) (lf 1318945) (lf 1318945)) (lf 15906480331) (lf 9445854496202495295672) (lf 123158993305676))) (node (node (node (lf 2483134469) (lf 1130496974353940492) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 972859988790198294) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 3162411)) (node (node (lf 1204243) (lf 1130534358689366042) (lf 1204243) (lf 1204243)) (node (lf 135252279705766) (lf 891809487940780080) (lf 135252279705766) (lf 135252279705766)) (lf 127008828350631) (lf 3424633)) (node (node (lf 102815008792731) (lf 1130522265537675312) (lf 102815008792731) (lf 102815008792731)) (lf 1468216364308684866) (lf 1144045712428351662) (lf 116560715481146)) (node (node (lf 8265006124671624773776) (lf 7305703361494888349704) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13893198023) (lf 1941693) (lf 126458065109076))) (node (node (node (lf 13490069641) (lf 1103473178103300116) (lf 13490069641) (lf 13490069641)) (node (lf 3288719403) (lf 891800691847757856) (lf 3288719403) (lf 3288719403)) (lf 15101321433) (lf 3309887)) (node (node (lf 5704491029) (lf 1103473179177041956) (lf 5704491029) (lf 5704491029)) (node (lf 1126003273486450842) (lf 909835988728627270) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7047274569) (lf 3408255)) (node (node (lf 86322065875085) (lf 138003608223806) (lf 86322065875085) (lf 86322065875085)) (lf 57730333745223) (lf 2056419) (lf 9371900858127027437632)) (node (node (lf 1351717) (lf 8560262102494514708488) (lf 1351717) (lf 1351717)) (lf 123159128408208) (lf 17249067201) (lf 139654620758136))) (node (node (node (lf 918820095555379332) (lf 1130488178931875862) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 8560081973902582349860) (lf 1450033) (lf 1450033)) (lf 15504007363) (lf 3391829)) (node (node (lf 1237139) (lf 1103478676869480486) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 1071965570347876420) (lf 1581121) (lf 1581121)) (lf 7449976875) (lf 125354795368476)) (node (node (lf 2214846487) (lf 1130531063375659082) (lf 2214846487) (lf 2214846487)) (lf 1044953874296258696) (lf 2040055) (lf 1638472)) (node (node (lf 6912532515) (lf 8781316788803793485836) (lf 6912532515) (lf 6912532515)) (lf 1098999269653364884) (lf 3178765) (lf 1103466580228128776)))) (node (node (node (node (lf 1204357) (lf 1103503963624030216) (lf 1204357) (lf 1204357)) (node (lf 10994520702001000833058) (lf 720658408315027478) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6375956507) (lf 3195163)) (node (node (lf 2214731785) (lf 1130493676758532122) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 972868784883269670) (lf 12550824099) (lf 12550824099)) (lf 108203214782563847118798886) (lf 3506533)) (node (node (lf 14564139169) (lf 1130514568553513002) (lf 14564139169) (lf 14564139169)) (lf 13624729795) (lf 7449927759) (lf 1409068)) (node (node (lf 10625756967207516225552) (lf 738665110243147784) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1062970472097464460) (lf 2105595) (lf 139651667968076))) (node (node (node (lf 4630814725) (lf 137998105034764) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 828750302701420570) (lf 97318390292621) (lf 97318390292621)) (lf 140202833862815) (lf 3522861)) (node (node (lf 10134659219) (lf 1130496975696117792) (lf 10134659219) (lf 10134659219)) (node (lf 135251876954262) (lf 8781541988576371720240) (lf 135251876954262) (lf 135251876954262)) (lf 9076870068535266394310) (lf 3539321)) (node (node (lf 86871888846994) (lf 1103512762401538096) (lf 86871888846994) (lf 86871888846994)) (lf 1468229558850871362) (lf 811091) (lf 139650460008506)) (node (node (lf 3422855203) (lf 101164197117960) (lf 3422855203) (lf 3422855203)) (lf 16040714439) (lf 69826975096895) (lf 126458870415456))) (node (node (node (lf 9887652997286160605188) (lf 134702523645972) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3154468903) (lf 8560181050895361425440) (lf 3154468903) (lf 3154468903)) (lf 15101305049) (lf 3547567)) (node (node (lf 117108525670547) (lf 1130500274499485732) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 1071965575314260038) (lf 12685107373) (lf 12685107373)) (lf 8121032777) (lf 94568469331996)) (node (node (lf 103914654638221) (lf 138003608223812) (lf 103914654638221) (lf 103914654638221)) (lf 48933166948361) (lf 1859763) (lf 1572928)) (node (node (lf 368677) (lf 6051198665889813790732) (lf 368677) (lf 368677)) (lf 696403) (lf 1157564758855778496) (lf 136354475212896))) (node (node (node (lf 385041) (lf 1130494776001740822) (lf 385041) (lf 385041)) (node (lf 4362477585) (lf 972867685371592740) (lf 4362477585) (lf 4362477585)) (lf 13134568226422340206660) (lf 3277145)) (node (node (lf 12416376981) (lf 134701314981926) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 8560289158177139441734) (lf 106115557171377) (lf 106115557171377)) (lf 1630363545496207434) (lf 126454307012636)) (node (node (lf 4228112411) (lf 1103512765085892696) (lf 4228112411) (lf 4228112411)) (lf 630859) (lf 2039929) (lf 123158724870216)) (node (node (lf 15503581351) (lf 101164465553420) (lf 15503581351) (lf 15503581351)) (lf 66526963769429) (lf 3162383) (lf 1103472077786349576)))) (node (node (node (node (lf 1597587) (lf 1130534357481406472) (lf 1597587) (lf 1597587)) (node (lf 95669055742114) (lf 792716002353086486) (lf 95669055742114) (lf 95669055742114)) (lf 190221820444698) (lf 3178785)) (node (node (lf 10805715085) (lf 134702523695130) (lf 10805715085) (lf 10805715085)) (node (lf 169328146415636) (lf 8781650069469870669862) (lf 169328146415636) (lf 169328146415636)) (lf 128108608643239) (lf 3285391)) (node (node (lf 972878685320429716) (lf 134702523875376) (lf 972878685320429716) (lf 972878685320429716)) (lf 15235375299) (lf 13503584176538181550126) (lf 9371954890327439704108)) (node (node (lf 15100813471) (lf 6494001586253917896712) (lf 15100813471) (lf 15100813471)) (lf 7449731147) (lf 2105589) (lf 1736788))) (node (node (node (lf 10000375941) (lf 1103500665357533196) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1044936278955327514) (lf 130304007577741) (lf 130304007577741)) (lf 1144037465621381278) (lf 3391797)) (node (node (lf 10403111059) (lf 137999447212064) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 108863999754302) (lf 16711688377) (lf 16711688377)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 1286173) (lf 134703463465030) (lf 1286173) (lf 1286173)) (lf 1035941177416278210) (lf 2023669) (lf 126456320278586)) (node (node (lf 12013838499) (lf 999900281473581064) (lf 12013838499) (lf 12013838499)) (lf 15101190345) (lf 1720444884563509310) (lf 126459138850916))) (node (node (node (lf 9887797121271134789636) (lf 1130512368053829652) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7449468967) (lf 6494001601647080685604) (lf 7449468967) (lf 7449468967)) (lf 17248821409) (lf 3342661)) (node (node (lf 117108525670533) (lf 1130512369127571492) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1044957171689521246) (lf 12684992669) (lf 12684992669)) (lf 136904835899593) (lf 105563585773596)) (node (node (lf 6936696433977169445004) (lf 1103500669249847366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 15638012103) (lf 2007269) (lf 136352327729216)) (node (node (lf 125905692565667) (lf 828743704692031500) (lf 125905692565667) (lf 125905692565667)) (lf 1744981) (lf 3260675) (lf 136354877866086))) (node (node (node (lf 1216014783430770704) (lf 138001058545686) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 864788446912544912) (lf 7305703377987562766374) (lf 864788446912544912) (lf 864788446912544912)) (lf 128108474425509) (lf 3440987)) (node (node (lf 14563942551) (lf 1130512369261789222) (lf 14563942551) (lf 14563942551)) (node (lf 141300197630113) (lf 8781695136252470034526) (lf 141300197630113) (lf 141300197630113)) (lf 1941613) (lf 102266124582956)) (node (node (lf 6375858207) (lf 1130534363923857512) (lf 6375858207) (lf 6375858207)) (lf 13826097355) (lf 206716307046488) (lf 9150611991234194735176)) (node (node (lf 7046750245) (lf 6493929535256949604372) (lf 7046750245) (lf 7046750245)) (lf 1549304248486494280) (lf 3293455) (lf 1103478674856214536)))) (node (node (node (node (lf 1409359877) (lf 1130488178260787212) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 8781442895090918227990) (lf 1417261) (lf 1417261)) (lf 15101304989) (lf 3162407)) (node (node (lf 1187977) (lf 1130512368456482842) (lf 1187977) (lf 1187977)) (node (lf 12416508055) (lf 891813893100847152) (lf 12416508055) (lf 12416508055)) (lf 135805324288199) (lf 3391859)) (node (node (lf 1946378259) (lf 1103490772168654896) (lf 1946378259) (lf 1946378259)) (lf 97926681079912863791333380) (lf 139654017630382) (lf 136350985551916)) (node (node (lf 123705863938193) (lf 7969741112153366380552) (lf 123705863938193) (lf 123705863938193)) (lf 1695947) (lf 2007277) (lf 123159530176596))) (node (node (node (lf 4899020805) (lf 1130485979774369812) (lf 4899020805) (lf 4899020805)) (node (lf 8707709976289488486540) (lf 8781442900588476366880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53332690018337) (lf 3359035)) (node (node (lf 14161240211) (lf 1103500666699710496) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 118759604551748) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731273498697) (lf 3506557)) (node (node (lf 18143888187405) (lf 16844881982) (lf 18143888187405) (lf 18143888187405)) (lf 1646665) (lf 2056439) (lf 112163071557696)) (node (node (lf 15235080355) (lf 972852292208853000) (lf 15235080355) (lf 15235080355)) (lf 15101141137) (lf 1153061709118619870) (lf 1884262))) (node (node (node (lf 112710479093893) (lf 1130525562193559572) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 8560036937906308562980) (lf 16040468655) (lf 16040468655)) (lf 843875) (lf 3260743)) (node (node (lf 152834129715218) (lf 1103509463061299236) (lf 152834129715218) (lf 152834129715218)) (node (lf 11732417495893935505438) (lf 1044953867785797694) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1117020816129425608) (lf 9150485866255372320796)) (node (node (lf 8117414155484147122316) (lf 1130534361642156102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15638143177) (lf 8121147495) (lf 9150539933640156676168)) (node (node (lf 1026915284114751620) (lf 7453151215494289850380) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311307530389) (lf 3211529) (lf 1103463281693196296))) (node (node (node (lf 1433759) (lf 1130514567211335702) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 101166210383910) (lf 105564995944592) (lf 105564995944592)) (lf 1099008066820260004) (lf 3318163)) (node (node (lf 10805747849) (lf 1103509463195516966) (lf 10805747849) (lf 10805747849)) (lf 1153027620096835744) (lf 7315693645) (lf 7822338316140471222316)) (node (node (lf 10671579287) (lf 828750301493461000) (lf 10671579287) (lf 10671579287)) (lf 42336231399437) (lf 9445854497302812360920) (lf 123158993305676)) (node (node (lf 3288637449) (lf 828750302298767380) (lf 3288637449) (lf 3288637449)) (lf 136903762026697) (lf 3227925) (lf 134699301715976))))) (node (node (node (node (node (lf 286739) (lf 1130512367248523272) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1044936278552674324) (lf 1400875) (lf 1400875)) (lf 16711885001) (lf 3293463)) (node (node (lf 1140957193) (lf 1130531059885998102) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 1044936279760633894) (lf 1532083) (lf 1532083)) (lf 57731273252903) (lf 3391845)) (node (node (lf 14564139157) (lf 138000118300714) (lf 14564139157) (lf 14564139157)) (lf 5033730115) (lf 15906480301) (lf 9371900847131911159852)) (node (node (lf 53330676293661) (lf 6125057697579801018376) (lf 53330676293661) (lf 53330676293661)) (lf 13758980237) (lf 2089211) (lf 125358016593996))) (node (node (node (lf 4630618117) (lf 1103478675124649996) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 1044917583901868054) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8523620447) (lf 3195179)) (node (node (lf 1543675923) (lf 1130493677161185312) (lf 1543675923) (lf 1543675923)) (node (lf 135252279705750) (lf 972874282441408560) (lf 135252279705750) (lf 135252279705750)) (lf 135805726941383) (lf 3449251)) (node (node (lf 102814874558611) (lf 1130525564072607792) (lf 102814874558611) (lf 102814874558611)) (lf 12027736546106405347394) (lf 974947) (lf 116560715481146)) (node (node (lf 1335331) (lf 7969786148149640167432) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 1810621) (lf 136353669906516))) (node (node (node (lf 109960827576452) (lf 1130494775867523092) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 1044923081460056096) (lf 3288719399) (lf 3288719399)) (lf 123710025179297) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 1130494776941264932) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126003273486385306) (lf 972886383511928902) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 66527500738633) (lf 3441023)) (node (node (lf 103914386186389) (lf 138004682096702) (lf 103914386186389) (lf 103914386186389)) (lf 48933166964745) (lf 2056403) (lf 123158187999296)) (node (node (lf 303139) (lf 5534689831825006821388) (lf 303139) (lf 303139)) (lf 123159128375440) (lf 17249018081) (lf 125359358771296))) (node (node (node (lf 918828891648401540) (lf 1130491477466808342) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719405) (lf 101166076166180) (lf 3288719405) (lf 3288719405)) (lf 15504007331) (lf 3490133)) (node (node (lf 1302679) (lf 1130500274633703462) (lf 1302679) (lf 1302679)) (node (lf 35738356162593) (lf 1044953867785797700) (lf 35738356162593) (lf 35738356162593)) (lf 7315480619) (lf 126454307012636)) (node (node (lf 4228128799) (lf 1130534361910591562) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 17114783975) (lf 136352864600136)) (node (node (lf 1324114368627269666) (lf 828747003226963980) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1098999269854716052) (lf 3195149) (lf 1130488177992351752)))) (node (node (node (node (lf 1335429) (lf 1130525561388253192) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 7969714098252183502870) (lf 102816082665643) (lf 102816082665643)) (lf 5570650139) (lf 3244315)) (node (node (lf 3288473609) (lf 1130494776270176282) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7969885243834116915238) (lf 12550824083) (lf 12550824083)) (lf 108203214755541699262988326) (lf 3457383)) (node (node (lf 14564139145) (lf 1130525563669954602) (lf 14564139145) (lf 14564139145)) (lf 14161600707) (lf 7449927727) (lf 136350985551916)) (node (node (lf 10805829789) (lf 7305649318299359805448) (lf 10805829789) (lf 10805829789)) (lf 1695823) (lf 2056429) (lf 123159530176596))) (node (node (node (lf 9463472261) (lf 137998105083916) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 828753601236353050) (lf 95119232770189) (lf 95119232770189)) (lf 139653010940110) (lf 3178801)) (node (node (lf 10403094675) (lf 1103478676466827296) (lf 10403094675) (lf 10403094675)) (node (lf 1581241) (lf 8560262124484747264048) (lf 1581241) (lf 1581241)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 102265185861787) (lf 1130534360165761072) (lf 102265185861787) (lf 102265185861787)) (lf 127007083520195) (lf 811059) (lf 123157785346106)) (node (node (lf 2886000675) (lf 891813890416492552) (lf 2886000675) (lf 2886000675)) (lf 16040845519) (lf 69826438225983) (lf 1835104))) (node (node (node (lf 9887797112474236461060) (lf 138001058529300) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4228243499) (lf 8781541979780278698016) (lf 4228243499) (lf 4228243499)) (lf 15101304993) (lf 3178821)) (node (node (lf 10537312389) (lf 134702523777060) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 999917876880851032) (lf 12685107357) (lf 12685107357)) (lf 136904835916005) (lf 7527109337371195686940)) (node (node (lf 121506840682637) (lf 134705744511044) (lf 121506840682637) (lf 121506840682637)) (lf 57729259970569) (lf 1728691) (lf 136352327729216)) (node (node (lf 303109) (lf 6124985642184786214924) (lf 303109) (lf 303109)) (lf 14295916739) (lf 3195139) (lf 139653010145376))) (node (node (node (lf 647185) (lf 1130496975025029142) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 891802890871013412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13134568226422340206628) (lf 3342681)) (node (node (lf 14563860629) (lf 137999849865254) (lf 14563860629) (lf 14563860629)) (node (lf 106115557105825) (lf 8781650087062056714310) (lf 106115557105825) (lf 106115557105825)) (lf 1630363545496207402) (lf 136349911810076)) (node (node (lf 6375596059) (lf 1103509466953613406) (lf 6375596059) (lf 6375596059)) (lf 647243) (lf 1693419988264484952) (lf 9371954905720602493000)) (node (node (lf 126455515504802) (lf 891813890684928012) (lf 126455515504802) (lf 126455515504802)) (lf 66526426865737) (lf 3211535) (lf 1103473177297993736)))) (node (node (node (node (lf 1597603) (lf 1103463281961631756) (lf 1597603) (lf 1597603)) (node (lf 102266259734699) (lf 7305703369191469744150) (lf 102266259734699) (lf 102266259734699)) (lf 190221015138330) (lf 3211553)) (node (node (lf 11879456909) (lf 138001058578458) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 1071957877793341482) (lf 20669825044) (lf 20669825044)) (lf 135805726957799) (lf 3309935)) (node (node (lf 972878685320429704) (lf 138000520953904) (lf 972878685320429704) (lf 972878685320429704)) (lf 1017928978064261315) (lf 140203773452495) (lf 125355869110316)) (node (node (lf 10805813393) (lf 828753600028393480) (lf 10805813393) (lf 10805813393)) (lf 6375989319) (lf 2105581) (lf 136353669906516))) (node (node (node (lf 11074117765) (lf 1130525561656688652) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 8560262112390119358490) (lf 103915460010125) (lf 103915460010125)) (lf 1144037465621381278) (lf 3424565)) (node (node (lf 12013723795) (lf 137999447261216) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 118759604551742) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 18143888236565) (lf 134704671424600) (lf 18143888236565) (lf 18143888236565)) (lf 126457260597442) (lf 2056437) (lf 9371981919621785370682)) (node (node (lf 15235063971) (lf 1044936277747367944) (lf 15235063971) (lf 15235063971)) (lf 15101173961) (lf 141304358887647) (lf 1867876))) (node (node (node (lf 95118293082253) (lf 1130514567077117972) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 828753601907441700) (lf 7449600047) (lf 7449600047)) (lf 9445746397716005191840) (lf 3162439)) (node (node (lf 954848892909928580) (lf 1130514568150859812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 1071978769453793374) (lf 35738356244527) (lf 35738356244527)) (lf 1117020816129425608) (lf 9371810766343270563868)) (node (node (lf 8117288054694580748428) (lf 1130525565549002822) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 13490512009) (lf 2007253) (lf 139650862661696)) (node (node (lf 125905692565637) (lf 666609714825691148) (lf 125905692565637) (lf 125905692565637)) (lf 48933972254741) (lf 3285391) (lf 139653412798566))) (node (node (node (lf 1302673) (lf 137998776123414) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 7969786164642314584102) (lf 105564995961004) (lf 105564995961004)) (lf 1099008067021611234) (lf 3473755)) (node (node (lf 12416376969) (lf 1130514568285077542) (lf 12416376969) (lf 12416376969)) (lf 869298094524989600) (lf 893029) (lf 105564659515436)) (node (node (lf 10805829787) (lf 5460866824533992112136) (lf 10805829787) (lf 10805829787)) (lf 13691871426) (lf 141303956300009) (lf 126457259802696)) (node (node (lf 3288653833) (lf 675621312126959636) (lf 3288653833) (lf 3288653833)) (lf 1549304248956297288) (lf 3326223) (lf 1130500272620437512)))) (node (node (node (node (lf 2483101701) (lf 1130491476795719692) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 101165136642070) (lf 26941055131685) (lf 26941055131685)) (lf 14832804045) (lf 3260711)) (node (node (lf 11879587985) (lf 1130514567479771162) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 972878686393663536) (lf 16577405095) (lf 16577405095)) (lf 128108608413863) (lf 3252619)) (node (node (lf 3959660571) (lf 1130512369932877872) (lf 3959660571) (lf 3959660571)) (lf 97926681115941660810297348) (lf 131407076245678) (lf 139649520484396)) (node (node (lf 123708011454621) (lf 8560036922513145774088) (lf 123708011454621) (lf 123708011454621)) (lf 1695943) (lf 2007261) (lf 9371954912317672259668))) (node (node (node (lf 4899086345) (lf 1130488178797658132) (lf 4899086345) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 101165807730720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 193520556818520) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1130525562998865952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 122058139484228) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7047274597) (lf 3539325)) (node (node (lf 1279039888305586188) (lf 138001997414462) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 48933166964805) (lf 2023651) (lf 116561118134336)) (node (node (lf 12013887651) (lf 1044909887320522760) (lf 12013887651) (lf 12013887651)) (lf 123159128408264) (lf 1148555360443678942) (lf 139653412798566))) (node (node (node (lf 112711552835717) (lf 1103509461987557396) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 828759099465662500) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 3293511)) (node (node (lf 18656452626) (lf 1103512761596231716) (lf 18656452626) (lf 18656452626)) (node (lf 96114251527134608856825886) (lf 1071975465952673854) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136355080093896) (lf 112160655638556)) (node (node (lf 8117414157133615890572) (lf 1130522267282505802) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14564270217) (lf 8523800679) (lf 123158724870216)) (node (node (lf 125355399856260) (lf 7969660049559096819724) (lf 125355399856260) (lf 125355399856260)) (lf 1098999269854716114) (lf 3227913) (lf 1130484879457419272))) (node (node (node (lf 1695903) (lf 1103500666028621846) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 891813892429758502) (lf 1466419) (lf 1466419)) (lf 1099008067021611172) (lf 3408225)) (node (node (lf 12416458901) (lf 1130531060959739942) (lf 12416458901) (lf 12416458901)) (lf 1153027619828400288) (lf 7315693613) (lf 8265060173910305767468)) (node (node (lf 14966579355) (lf 720650711733633032) (lf 14966579355) (lf 14966579355)) (lf 59928551661581) (lf 9445854497302812360888) (lf 1671244)) (node (node (lf 7046832165) (lf 828753600833699860) (lf 7046832165) (lf 7046832165)) (lf 14564368585) (lf 3162391) (lf 137997836599304))))) (node (node (node (node (node (lf 548883) (lf 1130514566271811592) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 8781541973183208931348) (lf 3154485291) (lf 3154485291)) (lf 1117015867454554312) (lf 3326231)) (node (node (lf 2214731789) (lf 1130534358420930582) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1071957877524906022) (lf 1466531) (lf 1466531)) (lf 65428391780423) (lf 3424613)) (node (node (lf 12416458889) (lf 138000118349866) (lf 12416458889) (lf 12416458889)) (lf 5033746499) (lf 1957999) (lf 123156845821996)) (node (node (lf 10625612834976808796176) (lf 6493992579054663139336) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14832738445) (lf 2056379) (lf 126457528238156))) (node (node (node (lf 2483200005) (lf 1130500272888872972) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 1044917583901917206) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12913288357932668928030) (lf 3244331)) (node (node (lf 1812111379) (lf 1103473178908606496) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 1071953475719954480) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 135805726941351) (lf 3473785)) (node (node (lf 102815008776339) (lf 1103509463866605616) (lf 102815008776339) (lf 102815008776339)) (lf 1468229558448218178) (lf 974931) (lf 123157785346106)) (node (node (lf 2617548835) (lf 8560081958509419560968) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 9445858999802391134396) (lf 139652204838996))) (node (node (node (lf 1155085) (lf 1103478675661520916) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1071944679626932256) (lf 4228259887) (lf 4228259887)) (lf 17248821471) (lf 3408193)) (node (node (lf 10537312403) (lf 1130496975964553252) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 999907981276201030) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8121032805) (lf 3539327)) (node (node (lf 103914386186381) (lf 134703462531140) (lf 103914386186381) (lf 103914386186381)) (lf 57729259986953) (lf 2056371) (lf 125357211287616)) (node (node (lf 3020202019) (lf 5682263784414951669772) (lf 3020202019) (lf 3020202019)) (lf 123158994157712) (lf 17249018049) (lf 9150612004428334268512))) (node (node (node (lf 918828892453707908) (lf 1130493676490096662) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477615) (lf 891813892295540772) (lf 4362477615) (lf 4362477615)) (lf 1876069) (lf 3539285)) (node (node (lf 10805764245) (lf 134702523793446) (lf 10805764245) (lf 10805764245)) (node (lf 175926223028256) (lf 8560262136579375169606) (lf 175926223028256) (lf 175926223028256)) (lf 7449698347) (lf 1277980)) (node (node (lf 6375612447) (lf 1103503968992739416) (lf 6375612447) (lf 6375612447)) (lf 5302231115) (lf 2089207) (lf 139651399532616)) (node (node (lf 11745419427) (lf 828750301761896460) (lf 11745419427) (lf 11745419427)) (lf 1777753) (lf 3244301) (lf 1103469878763061256)))) (node (node (node (node (lf 1597573) (lf 1103509461182251016) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 8560009908611962896406) (lf 102815948431523) (lf 102815948431523)) (lf 190221820510282) (lf 3293467)) (node (node (lf 3288604689) (lf 1130496975293464602) (lf 3288604689) (lf 3288604689)) (node (lf 20669939748) (lf 8191246172719034187814) (lf 20669939748) (lf 20669939748)) (lf 131407277777123) (lf 3359083)) (node (node (lf 828750302433935496) (lf 1103509463463952426) (lf 828750302433935496) (lf 828750302433935496)) (lf 15235342531) (lf 8523735119) (lf 139649520484396)) (node (node (lf 123705863954589) (lf 7969732104954111623176) (lf 123705863954589) (lf 123705863954589)) (lf 5302214727) (lf 2056413) (lf 125358553464916))) (node (node (node (lf 10000343173) (lf 1130512367516958732) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 101165405077530) (lf 97318390243469) (lf 97318390243469)) (lf 123160269275294) (lf 3309873)) (node (node (lf 12013707411) (lf 1130500274231050272) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 8781623053369664536624) (lf 16711688377) (lf 16711688377)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 102265051635858) (lf 16845832254) (lf 102265051635858) (lf 102265051635858)) (lf 127007486189767) (lf 679987) (lf 9371954898024021098554)) (node (node (lf 11208532131) (lf 909828288926007304) (lf 11208532131) (lf 11208532131)) (lf 13893214409) (lf 1720444884563640414) (lf 136354475212896))) (node (node (node (lf 9887797121270329483268) (lf 137998641905684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449468971) (lf 8560262115688654241824) (lf 7449468971) (lf 7449468971)) (lf 17248821465) (lf 3195205)) (node (node (lf 14295474325) (lf 134701180813348) (lf 14295474325) (lf 14295474325)) (node (lf 12953559213) (lf 1044953873154637912) (lf 12953559213) (lf 12953559213)) (lf 128108608659657) (lf 102265050841116)) (node (node (lf 103914386137229) (lf 138004682096708) (lf 103914386137229) (lf 103914386137229)) (lf 57730333745161) (lf 9224480056518695862450) (lf 125357211287616)) (node (node (lf 827429) (lf 6272559594774731063308) (lf 827429) (lf 827429)) (lf 14295916691) (lf 3227907) (lf 126459138850916))) (node (node (node (lf 647199) (lf 1103478675795738646) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 828755801064947750) (lf 106114751783085) (lf 106114751783085)) (lf 13134568224772871192612) (lf 3359067)) (node (node (lf 10805764233) (lf 134701315031078) (lf 10805764233) (lf 10805764233)) (node (lf 106115288670369) (lf 8560262138778398425162) (lf 106115288670369) (lf 106115288670369)) (lf 1630363545496010794) (lf 139648446742556)) (node (node (lf 4228112407) (lf 1130534363252768862) (lf 4228112407) (lf 4228112407)) (lf 113263389532354) (lf 206716307161192) (lf 8486529204579442917448)) (node (node (lf 3288653861) (lf 1044936278015803404) (lf 3288653861) (lf 3288653861)) (lf 66526963769417) (lf 3244303) (lf 1130494775062216712)))) (node (node (node (node (lf 106663500726404) (lf 1130484879725854732) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 7969786155846221561878) (lf 102266125508770) (lf 102266125508770)) (lf 15101305045) (lf 3244321)) (node (node (lf 1187981) (lf 137999044558874) (lf 1187981) (lf 1187981)) (node (lf 12416606375) (lf 8560262121186212380714) (lf 12416606375) (lf 12416606375)) (lf 131407277777095) (lf 3482023)) (node (node (lf 972878685320413320) (lf 134701986119728) (lf 972878685320413320) (lf 972878685320413320)) (lf 55531042054213) (lf 140203773452463) (lf 9150611975841031946284)) (node (node (lf 12953329821) (lf 747672309497905160) (lf 12953329821) (lf 12953329821)) (lf 7449731143) (lf 2105565) (lf 139652204838996))) (node (node (node (lf 11074183301) (lf 1130534357749841932) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 7969732118148251156512) (lf 130303739076749) (lf 130303739076749)) (lf 139652943691934) (lf 3473717)) (node (node (lf 14161207443) (lf 1130512368859136032) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 108863999754308) (lf 34638576115755) (lf 34638576115755)) (lf 1908841) (lf 3441021)) (node (node (lf 18143888236557) (lf 134705745166440) (lf 18143888236557) (lf 18143888236557)) (lf 126457663258823) (lf 2007267) (lf 136351925076026)) (node (node (lf 11476983971) (lf 1071957875511640072) (lf 11476983971) (lf 11476983971)) (lf 13758963857) (lf 9445881521099734106334) (lf 136354743648356))) (node (node (node (lf 112710479126669) (lf 1103500665894404116) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 7305658340891777351716) (lf 11879702699) (lf 11879702699)) (lf 1859683) (lf 3211591)) (node (node (lf 1237015) (lf 1103500666968145956) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 130849266237502) (lf 35738356244511) (lf 35738356244511)) (lf 136355080093924) (lf 7822320292945868685340)) (node (node (lf 8117414157133615939732) (lf 1103509465343000646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 119310502125705) (lf 2023543) (lf 116561655005256)) (node (node (lf 94569074278532) (lf 666609715228344332) (lf 94569074278532) (lf 94569074278532)) (lf 1531272257522516036) (lf 3318163) (lf 139654620758136))) (node (node (node (lf 1433745) (lf 137998776172566) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 8560081975002093977638) (lf 97318457409680) (lf 97318457409680)) (lf 9003074085041039229092) (lf 3490139)) (node (node (lf 14563860617) (lf 1103500667102363686) (lf 14563860617) (lf 14563860617)) (lf 1153027620096901296) (lf 893005) (lf 9371810775139363586092)) (node (node (lf 10805829783) (lf 828743704423596040) (lf 10805829783) (lf 10805829783)) (lf 13826089154) (lf 141303956185305) (lf 136352864600136)) (node (node (lf 7046832167) (lf 8559964871516177481748) (lf 7046832167) (lf 7046832167)) (lf 123709622493385) (lf 3178773) (lf 134702523547656)))) (node (node (node (node (lf 4630585349) (lf 1130493675819008012) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1044936278686892054) (lf 26941055131661) (lf 26941055131661)) (lf 14832803997) (lf 3309863)) (node (node (lf 1319057) (lf 1130525562596212762) (lf 1319057) (lf 1319057)) (node (lf 16577405079) (lf 1044936280431722544) (lf 16577405079) (lf 16577405079)) (lf 131407143526599) (lf 3375481)) (node (node (lf 3959644179) (lf 1130514568956166192) (lf 3959644179) (lf 3959644179)) (lf 97926681115943859833552900) (lf 139654017433774) (lf 105565599039546)) (node (node (lf 15100813457) (lf 828759097586614280) (lf 15100813457) (lf 15100813457)) (lf 1827023) (lf 2007229) (lf 125358553464916))) (node (node (node (lf 1188989885118226436) (lf 1130491477332590612) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709976289488437388) (lf 891813892027105312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 193520556818464) (lf 3162431)) (node (node (lf 1220629) (lf 1103509462792863776) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 127555697705028) (lf 102816351084699) (lf 102816351084699)) (lf 66527500755017) (lf 3359103)) (node (node (lf 88521223397525) (lf 138002265882686) (lf 88521223397525) (lf 88521223397525)) (lf 57729259987013) (lf 2023635) (lf 116561118134336)) (node (node (lf 15235113123) (lf 7969885227341442498568) (lf 15235113123) (lf 15235113123)) (lf 1008919579920498832) (lf 17249067257) (lf 2031736))) (node (node (node (lf 112711552966797) (lf 1130531059751780372) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 7305703376888051138596) (lf 16040452267) (lf 16040452267)) (lf 15369789635) (lf 3342663)) (node (node (lf 18656509975) (lf 1130534359360454692) (lf 18656509975) (lf 18656509975)) (node (lf 11732696719620923834398) (lf 972886377069330500) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 136355080077512) (lf 116558702215196)) (node (node (lf 1302559) (lf 1130525565817438282) (lf 1302559) (lf 1302559)) (lf 15638012041) (lf 17114800375) (lf 125357748158536)) (node (node (lf 125355869642884) (lf 8191020978444014092300) (lf 125355869642884) (lf 125355869642884)) (lf 9003002018649834406036) (lf 3260681) (lf 1103464381204840456))) (node (node (node (lf 1695919) (lf 1130522263792844822) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 909828290939273254) (lf 483379) (lf 483379)) (lf 1892455) (lf 3440993)) (node (node (lf 14563942549) (lf 1130534359494672422) (lf 14563942549) (lf 14563942549)) (lf 9445602263833815416992) (lf 7315497005) (lf 112161729380396)) (node (node (lf 14966579351) (lf 7305631303900850290696) (lf 14966579351) (lf 14966579351)) (lf 1495254455082844172) (lf 9445854497302812229816) (lf 136353133035596)) (node (node (lf 7046733833) (lf 8781442893991406600212) (lf 7046733833) (lf 7046733833)) (lf 16711885013) (lf 3211543) (lf 134699301765128))))))
set_option maxRecDepth 524288 in
private def p22188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311e12a89109813139c60449598952310446981ff12b131161a08324987f11fc0f6488583be05f44408c3510ea30fc4358c0d10da09340ba88650116057c03985f10d261904622887105ca080416f88850b5a31044434c4583be05f44408c3510ea30fc4358c0d10da09340ba88650116057c03985f10d26190403e807b0b0a2fb40af807500f616b416f8c4385c609e2620c07d00f6161424c8522987f077c2a3853b03c20aaa61ec08b176622ba61dc399169d30e645c8b37116d30de3498640914b22ac61188a496ef057c2c380d9030e028c5bb4c3587220e5443d8b3710f12dde099812e96df057c03a807b0b22163411e88a516ee09ca5b5c00900e62dac2e648cb8b0e232c5b78902986330c44514c238362308a619c07f078930c615c8910985f0ddc48f460f82d6183a328c69d0ca130b60d8823a8cbf191432f4c2b8b0e08ac10a4c2984b6147a307c2db0242190c33d860e97432e840394c27806a08b40d881d6984b17b40394c238b0e08a410b4bcb806e2f2a610c2b90241307e042804b007e30765dd85e6983702a406c4c198572082a60bc51f1259300603d8c00982b2d1c056815c982709a41744c118b22163c2c3800b006e00d4097813102ea0572607c257043130362c38bf89817077c2a3853b0549302628f88c08d871b0c31ec6b50c79301e0458163180b061c06c8c038c5e185a600c07504f12ffe04e827897fb12745fdc353066d2e9e04a822f174d2fe60db825d04312fde1a0889897eb10e42164bf38ade2fc62c486a10d6a1aca310c6970c412fbe005802d02ba04ba5f6c51f110d2fae2ac856e8ce31ad43384be986a60f02351c6a50d452f9e2f9807297cb225c0ef88748cc71ad43314be384fe0a425f0c5470a760aaa5efc27f051d2f765da893e97b724fc1c9894497b3161c10b8215002201ec5a341df82f6077a5eac58717a92f5e2c38019003620ac4278bd5815a050c09746bf8d821afc2d945f98bf21abc2ed4bd3911e139c44e443188621f925e8c585075a147a5e7c3a1010123160fd88c4973f02445cf4bcd8b0a147a5e5c1af03ad2f2603a8b50907b2f2441e8817026a206a41ec13b026e20f25e4c83f111204e440e4bc780f2147a5dbc5850a35231e45c816310f5187613f8bb68a2317c430e80730a220792311c6ad0c450876463821d10452f164858b3712112f0e1b98bb506f200640264bc181b221b25dfc08d01121f62463c223043e231a5dec61717771a742ee4bb9900e2cdc4024bb7851e06ec15e4bb5966e0dcc1c2882e9767023c04687e897630a3c33e856e843b087440f4baf91ea12244a84bad8d5e17925d5cb5b10412ea6446889d09122cdc44d4b018a6216245808698974f00d40304ba58d5e18925d1c161026e01cc0268ba18bd61ab42f14b9f805a01825cec5910b1e00b4017815a96b70e6c5ad4b9b87260e5c4a845d18ba22e662f78072972f1a7432c4b95923a2e4e183832a9723161421b4b8f802208625c6cb73115d2e2e1c983971713247c59b891c970f2cdc4aa4b858c0203625c1c58507322c444864b8180622c725bfc39b01012df62eb807296f71754039462f8d3a18022ebc6010d3a17ba2eac5d50be109b603985f304da175c3174b7989ce21ea2fec6ad0bf92d560398b550bb12dde17181868bab175430180d896eb05a406c4b7382822d9a30dc6ad0c352dc6357860a96df06c410c4b6d874a10da32ac6ad0ca92dae35785ec96d3061c0398b550c252d9e2c3812c96cb01d41394b638c061a4c30e4b618bfa1ab42ec4b5f8c2a2d7635785f896b70e141b9461f8bae187a0efc58716ad07660ec800d03bd2d6621b896e96af02cc0984b558d5a17aa5a9c133026a04dc430883716a300cc0304b4f872a0e445a6c95b166e25925a5c00f002a075a358c6b10b112d262c785450a6a0f725a3c58702612bee1d484368c77156457d46318aaa10741ee41bb8c6218ea0dcc1b90376153a2d9c5590b652d065a0863a8cfb1a84319c6b50c6510fe2c4843f0cfa1aca5a2c5630aa2171c157857e968706cc00b467d8d6a19f2318c6c10c6118d614881b58b1206d431a466f8d8219ba5a0c6c10d3d2cfe2c382c3058a0a2c1094b3d8d4a18d259dc1bf04be084a33fc25d04250f1e21e86a30d4a19fa1dec3bd00f20f1a59cc55308ea16841ee436f86160dba59bc3a306160dda2c1c5c50b052cd603a8079085d18b6123826d05ba18b431fc6ad0c7d128e2a784a306712cce2c285c316630b3c2d34b2f8cb62cb6349860296570ccc248c4910936153a594c5890d0e06d635286b6836706cc0da854e964f0e8c1984b25873e2c8e0bc842e9643171c2c14b1f8ac2160258ec35f00892c6e2a8855f0afd2c662248b17873e0f1258ac09900892c4e04e852185de09e2229c25b0a410dbe1d1836e889b114c22685a6888f111c22085a68863201c205880c885b10c403e842c96130e745844b1182f21124587c39f08652c361ce835506652c2e1ce835506612c261aa83c4960f108416985a6960b10842d34b0386d613dc20785890cde2c0636086b095ff097c10a44ef89ee0dac27746858ade11b435086b50d09089611286298b1218a434b86b895fb141420c85a687770dac20a43b387660eec0404afb8ade16c434f8af98d821afa57bc0bb02552bd63d683eb0f250f3e1e683cf002d) (ReplayFast.packedGroup 6 0x93445e820710c605fc44f894b182e20d2431c24d117a081c5ee88771032218c60bc01f17452f7610388bd02be093403985ef0d3a18042f586ad0bb2306c44c8b8b803e0d0401f48bd98220c840008c0d040e057c1cb83951736228c488896f16b625140bc817f106e0ae44608887026e302208fc11f122a047c03e807b0b0a22f45c58c16917b0004606811f120601f403d88bd123a2cdc48f8929170b139c49649298b0a313a45ec001181a047c481824d02be01cc2f7869d0cb201f45c28929068e22f41928301060e30ba45ec07d00f6161423f848111792e162f886930c8217bc34e8601040e047c448800102be31044968b85124a05fc60d8870970b3034481824d18690b862d682e0969f16b4395411f80fa01ec2c2851f023d1d561c9875484db01cc2f886930c820b6a08fc001181a2d4c08f820702be01f413688a3118205e44b78b4f00e617bc34e86590816259459b837712b60c0446cc3230682253a136c2070002047c6068b5304da057c03e88d909ce1d5403985ef0d3a19645ee8b85113a2cdc1bb889b17ef0c045fb832297bb1d5403e85ad0a12232c0bc88b9166e0ddc45b8301064a0d0445a48cb80fa257c59b837712aa0c04465475598720e643aa4b858572057c5c1c073125f17c4349864105c123660af88ab111e2e0c0bb887580e621b42f780a910b71a745c24755872e05e446c450f966e257a136cc531166225c4a1817710ea02a40af885b16f5047e2c585910306000403e858500f6147c17d8c0d040e161c13682690eaa1c7c1048911111e24142d6811f023a24340bf8c0710d909b60008c0d00fa161403d851f16a6162c2c8818305f6081c0af858f0b1a09b4172892f112e011c09b815904761b2a136c5850b0e09b43aa871f0a1e30c44a2492f80fa0b944a2892f07260e5c5ee492f85ca081c44b800102be01cc2f7892f0d3a21d43008c1a97372e6c4ad838f12c931162f58072970f2d6c49f4b6f85ca0ae4378492f853624ba5a9cb77048e2412000c07d00f6161428f8000915f24a424b891c90b70e441ca893f166e24f2000c001007700ec129825511d900ee47f825112890006457885b02ee316c03d8587007623fc460894512de00044888219036207c446f4001840e228c0af8b4f00e617b435786250c1601f403a82b9035a082c10d8b5302420004205896506e60de45d1881f96b620da01dc8af18b600ec47c881f07260e5c46ccb8712bd207e40f890d02be01f403985ef0d3a1964273895f166e0ddc4aa83010912232e622894a903f01ec2c38219036207c446c403b915e057c1cc881f0076318403985ef0d3a196462e8b6f00f607d40f888ca98c3081c611403b903e081c01d8c23911a07d4448481f873222bc103815f00fa207c4468c23111e2f4c03984e7166e0ddc2f78ba911360c0434e88990cb23112611c207114b308c0f8888a903f216c0bb803b103e22a40f888a4903f0e64457815f00e617bc34e86590076317440f8b6f881623d240fc39902be01cc2f586ad0bc601ec2c38c61042a30ac611821b03e22dbc40f4c618816242a62ec07d00f6161c1b28377002a0c0410c890711c2317c5e2403b873222bc0af80730be21a4c32085ef0d3a19642f586ad0bc6216c0bb807d18ba2cdc1b9837706f20c045ad8c61105a00ec4178137178520b64788821003e04dc026403b89120c9401d8341174620b2630c8a9116e22d462fc489188931760af8c3518af102c49f4c358b5a2fb615c82e0915f216c0bb807b0116023404288c1115e20746158b5b115621ce27388b890b7216c03d858710d621cc4368219036207c4433487390b601f403d858517da216c435824b18b6220461a820710c621cc205887a90e7315c103886302be01f459b837710f20c042448877003e0d0419286570cb21abc34e85cd0bde002403980a7011620ec43280fd10e5316e2a3853b18b305fc1554c5780f6161c0d281ad043221b261cc393072e30e262ac07b0a3d314e0bc88b28d371ad434d85309893086c1054c3d86a20f12608c07d00f62f32604c0a902422fd62c2860b0d5e18545ebcbf503112dbe00c8137009522f6291892c90b7035c5f042078a8e14ec0ef82ab00fa01ec2c2885b1892081a442cb5b1215081e606817502be081c48288ab011622f4606807d00f6161412a851f1221081e5b7888502be081c0008bd701b209345be420796de22140af807d00f6161c103812f0022004c051837701b2180c34985f10cb601cc126824f03da24fc4a2847f09522e4c49e4b6f810a2dba103c1750072081c61e820716ee057c45ec8bd00e52dde12682431229081e0af807d00f616141038b6f117a01cc126824f0a3e251245ec88502be22f42f74b6f82ea01f403d8585011620745ad8c091171081e0998c0d02ea057c023808516ee086c103822100e617ac356861316de06bc60881d696ef0214442815f0096179c45ec69d0c02037a42dcc0d110a05d40be815f00ea01ec2c38943117a2434045824d18a601cc2f585ef0d5a1a742f186130c022ddc06c82e305ca028c00080a5124a04bc42d827302662f5410d804b1069314e0be807d00f61614628895f166e25541cb851f12dd314603e807b0b0a0e3c1c9895512de313e2548522989b139c4af48458032006c4108bd51089312e00f834d007d31261cc851f169d)) (q (ReplayFast.packedGroup 6 0x23644ad47558c4a00043aa818102391d5602885d1105e25141278625166e30ec0b6800100e617ac2f786ad0d3a178c429881d16b60e6c1b9837706f20c040408755013e122441688a890a7144c312482f8ba2189402885850b0e0ae45a788530a2700040c0c39b01420202028c05103023034482418180a20604289825711da20ae0fa89148a2706043128587105d060648280518c4a174461d816d0b221634415807f04820dcc1bb8379002a003c1808051181a09644a789071206007c1a0808d030201cc02385eb04761ab42f1864d009e0c6c10e846703b50146312882b00fe0ddc00a82410b0e144c12b821700a204765ad881880a3086c2e88625187605b42c2858710a616b45ad873900e617ac35685e306e60de408e805117862084244872a90a723fc0fa892c8a2717444888513010a0602415c6250ba230ec0b6883b105630344a788cb00e60e6c483887706ed20ee000808316fd20ae2e8803b0c4a30ec0b6858700e617ac35685e31056144c417c219002a1a561cd83768be7006402745138b5a174461d816d007601cc2f9867b0d2a253c47084890a2520ae2c38911042a086410d801503620dd446f8379070a007402788368c4b102c49f840b1056242c31282410ba2259461d816d057216b44178259123e02345c1482f8ba2102c4b2882b121618941208c3b02da20bc039808b1172151c29d8831855603c4151482f8b5a0ae40b6892e9057174461d816d0c4a09042058257123e023460688f512ca24fc2d6807f0e5611fc2418baf17f6258a395c0730be619ec34a85128c4b1744205872b121624fc15c8624904f01e413c472b8816161c606821911ea06c40f888d48ba31744002825b04c224940fa88f88ba30014130825b048201fc205816d0e562cdc5ad8377060220642c2851908fe174440ec8f303ea24722e8c3950ba21d5240cc08d010a209a3aac659064a0d0447881f512311cbe48181f511c11cae130825b0bbb247c103c1f511e900161d08bcc8003161403d807d040e0014042800110362d6c28f8c2e823f11441e240019822047c0bc8005010a0004606818105c20ae439585dd0c491cae40f860b0c832d6c41a462592ca257c305c5ad0e5517760008c0d000a021408f817903023044287c40b09ce25ba170c9431056102c5c34181921a208c2058884823f00140458085103a2d6c45c8001181a22ac60884e711810016000820700fa01ec431800511362cdc4948c2e80e317d4039400590c60004606815f00fa01ec00281791886182c4a7850f00e617c43498641182201c459b811f0572139c170895e823f25bc2058b4c80e330344a782b912b60b844aa400590c600040af807d00f600140bf80710c1617743128181166e24a45ed82b90c4e302408f4627910e0e4c43d418182fe218c0008c0d02be22dc5fa81808c4b303448489290c49182e305824d049e24f449489448c17303448289091252232a2eec071000a05fc4318001181a057c03e807b00e617b4357860b03022cdc49485dd0c4e04840548b79110d189e00280710bba17ac356861302be161415c8bd7116517762f7869d0c022e2a0c0c879121224f40548c2080e306046088071023f1d54460407180023034431862500e2046c08e8133023e01f409a81370e5e0e4c5da8855106225445d38bc911aa086c00e81a90416189c34e85cf0bba002401f830106760cc2397c36d169918965e28393122106060008c0d0302189446588bc8c4b00140bf8181023a218c08f815f00e617b42f786af0d3a1894300872f105e2cdc40c88731181206608e813302fe047c0008c0d02be04d409b8c1b107620645d38866905f04cc45b8135026e214c4178ba7179230e4469472f800230340af8874830304cc431811f000201f403d85850a4624a445b8137105e2e9c4ac4005840e060400088630a1e30344a7815f18860ae412680730e5e17b4357860b0c4a304409080050416086c623815f00e617c4349864110c6047c03a807b08162d342d68c3105b9143e03e807b179a30ec4aa8c510a1d1cbe0008c0d10c6253c621824d02be01cc2f886930c8230443978c4792aa25bc59b8c4c8e5f310c12682b908162d342d682dd0e5e22dc59b88728e5f163c2c2858b0b0e04d40c2872f08aa03e4076884c988724f44a18b3718ad253e4a78bc4917b2414127894490c7218c6088001181a24144a288bd09ce24fa45ec001181a22f40af886318222514482824f00e601f403d837710ee24ea620c37906e5219e436881910ce2f2461cc1a918912f7605580d490c7000460688bd02be304446580730bde1a74300886318722f744854c399822218c61782b90002303445e815f119601cc2f886930c82047c03a807b181a232c62182da986b01d403d827698630b8c1394c2f800230341038c1797a6228a5c5c20700023034447815f17152f760008c0d040e223c0af840b121a2e2e0bf8c1b10d9253e205890c919709346234863917a30440008c0d02be01f403d836506e60ddc5ad837910c62444483825510ee01ca431c015117a3044103800102be01ec126807310c621dc4a788990b5a0ae4395c5850b0e1caa43bc5ef0d3a19641808015068230fc1924863800222f40af824d00e617bc34e865900f6218c0bc8c3f1195218e45e815f049a01cc2f586ad0bb2218c5c588b490c7) (q (ReplayFast.packedGroup 6 0xbe241bc8950002041c3f2482b84be148a206c031008906962068b00823b04742a3853b18b20692411c2b90e3d04762c2811d0349208621c818a903f000439ac8130e5f139c3f8460180fa31522ebc355008917562f88072834b069415b45ab81ea0aaa289c0a108130e74040436d81420b861cf8080856f000421841a597c2151c29d80f5054506065d0804e823716ac15b840881c3139c4a2405184b609e2000c0510002161c07088970262004c429805101c22f9444b8587000204c405181810e5e046c4768c0d120a206c2738945034a2dec0b88943040f0eb417041a5871a0e3c305893c8237060441580e183020144000858501c2175c606881b034a046c59b80510002161c103836d1135081e0008587040e0db609880130d29081e0288891114602341cb80730bde1a7432c839b17ee0dda0d2c3a705c1046e5b6883a81c3046c0d28c0d0e6a077c43a811b034a303439a8587000204c405181810e5e077c465858501c221ec2ea8073071a30ec21b895e81c3046c0d28c0d0e6a161c0008131015a028c00981810e5e077c2ee88cb01c216141038073071a0e441c98b58840f30342f7869d0c02081c2738bc0840f17ac35685d910c2256c00d803f04020cec4b9849d06690696070818100a200042c2886703be06940b7883b15f621e20d2c18101c206941038b88834b046c01d818110ce077c3978587000204c400880a30a2606941b68bd90436161c000813101462d9c099872f03be01cc2f585ef0d5a1a742f18601103e07d4422804b104208b4462481f81b221c20d2c823034a20da070c11b0302175c606873503be1cbc43a88cb01c12066172818681c31cd42c380010262028c0ef83211736206403985ef0d3a18040708873110d20665bd887a8bbb247c5c289028baf060443b88668a27161c03f82190bad046e1d082e103020e8408d85dd0002161c09880130a2623944798339092e080447e451383020e8408d85dd0002161c098801303ea060448e851306711776028888d0b0a207a204c4091601046e1d082e1074221b440c81810e5e2f3412f811b0bb9206602880010b0a10dc41d472f8002022c0468b8d1031046e183838f0236161c00081310146077c03985ed0bde1abc34e85cd0c021cbc42480db10d521262c38001026202b405181ad0012006c0fa884890db0e84170818110cf0144611481b96ee2d4c481418180a200042c385d10302225c4a281310026206c27388538d2a24fa40dc18110a6095c48241818ba200040c0881b181a096443388a89037060402880010b0e206c44f8b3706ee226c00981309047161c00081310146077c1c984e710da036430186930be201cc045808511562dcc411483780a220ec2c380010262028c0ef896f110a30ec30186930be220dc039481b830200042c284370ba200ec0c08051000220ec44f836506ee004c1808b471132228c5d48341072e0c9432c869d0bde01cc0428b5b103520de0458085106d219e2c8858f0b0e219a39ac051182d0606452807f0ba2303445481df0b0e000409880a316ce04cc2a3853b054a060403c807f162609e417188af117a139c39a48bd910e301c46048af90da301c45548a980a20004451818117a5229603f80010302227e2e885470a76227c0ef82aa913f0144451888d114a2f4a2ebc38d0bae01cc2f7869d0c02221427380d910f5221606c88868baf0e3403985d7178121de0ef8be090eb05bc443887b10e7139c436483791822dcc41b486796ce04c40568081012a02740ae48638caa17622e8c3a10ba1214e02880010b0e225c4828b8f026120ee0b781731102077c44f400584c2001240fc5130a311d5632f832282db05ac40f875502d920d6601818a82db05ac0b68942905f0284416c2570101000e03985eb0bde1ab434e85d90cb200fc0018322903f0584459481d812a18923aac58516211cd645c8c0710f519062c387328c4b0964040460b84c224a22e8c58518510b862c282e08a2707d40fc88ae86d301e403f827685c3098428f41a580022e42028c0510002161408ec39f086d046e123825111c901462e88051023604744a182e102d60ae40d242e1810a19020d2c96f049e0b8459b8955072e06942c285870a121ce20d2c0730bde1a7432c83250606252a08ec0510236243460688f9034a0472170cb3712aa0d044a541a58002095c0c0411b8ba201444b7895f023602340428925106a069412b8c2a823701444af89430ba201444b7811b181a069208dc5d100a225bc08d81a589ce243208dc05111f217444b7839302d60954039811b023b07d4492411b8bda1abc2e685eb0d5a178c028858704ae30ac10a8219106a086c0d280190be6012c1b4811b001101462e8862500a21cd408e882d00a217443128735023a25141278c3b02da01cc2f586ad0bc6144c48a875505c1144e3128735000209640c0411d82da0ae42898259023a144c12c860a8a2720ec289860b8c1630ec12680730bd61ab42f1892d103e1d5610f839b188217ca39ac0510c4a17443aa8735103a20b604282e0903b174431280510eaa1cd403f83770602090461d816d00e617bc34e86590ba2251462188ed18be24ea39ac07f06ee0c04120853b166e150c25a8c3b02da16142c382b9103a01cc0428bb5103e16b439a8489175520762c28587169e17bc34e86591876) (ReplayFast.packedGroup 6 0x52c226827904f601fc02f83c2846708cc359483f85d6169a41ec03f106f3074026482384b609ca40fc25b04ed206e05082789027093c5cc480d80fe0efa403c4490345201620e85a690030ae40b581208ffb0c0c19147f9975a18523fac3a9066d1fc62fd85e68fdf0ea419847e984fe0aea3f2c09b16391f861ce83308013036c59680088d830e741df4151812e05441c380628d7b110c1e246bb87aa031235cc39d06711ad61ea873e8d670e2403246af90b6179a356c09700c11a965b087d88d3b16fc58d42a98bb217f406c42a185421504154451184a6144234bc08717451a4e1c88b928d23058c32c46878d4a1a1a341c6b50d65173e34e85ce8bf71a742fd464b8d5a3112324c64b0c9118e632586388c57192c31546818d061a0233bc6830ced199634186648cc31a0c33046118d061842347c6970d211a3634b868c8d131a5c34445318d8214c2336c6c10d1d1916322866c8ca7191432946798d2619e2335c6930cd5186634986188b9b1abc2e6464f8d5e193a2c4c6bd0b111ade35d85888d671acc2c446998d7216222e9c6b70b1114c634c85308013174c00445cf8b9e00222e6c5cd00111f7615c816b049a0b6a3ecc0a916e913a60b084e88f630e745fe45838aa2160a3aac551163d1d162a88b208e6b026c584472f813e2c6223bc55308ed16f62c285bc8b7316142dc42c38b0e0b0a2dbc5850b6d16ee2c285ba8af715442bd43df8aaa0f7a23ac55308e911f62a9847c88f3154c23c447b8aa611ea1f2c55507c90f862aa83e087bb15541ee43e38aaa0f8a2bec5510af916062a885808aff15442bf42c78b0e0b1a162c58705890b062c382c08e4f00045dc46f786162c9a378c03116291b3604d8b808cf70004409464380022012313c0011001182e00087f48c1300043f8460380021fba2fac0010fd117c600087d88bdb00043f245e580021ff22eec5c10b4d143e28085a689d3029c09a812082ab0e24226415382aa16940a942fd8b920b3c57e42f582d6306a103c4491649077e33d8642823b0bf42cc82f480e71ab43044005800a01cc605411b8112088c011804a80e7143c00280010236041c40387fd02ea2d9c09f813316e6077c00085850fea1f845df87d90fba091c0b78021023a012c2f286af0bda01cc1c88b1110190476000821b043e2f643f8411b8a1e001408c8001040e303440d811b17ca1ff449f88b3122a058c080808f109e029408e817d0d9a2dea08ec00502322f94459850f122a023c49f80010ffa04740b18c0d103616442c78b6702ba024402283550676182c49d893d00e60c143aa85f48237162c2c8850f05f60014000858f0236201c48f88b90202023c172810d12ba13a40be895f08aa10ec3a244e983be21ec42a80a51172231c5b381331809046e2878207181a206c2c5859105f6001408d811d02020434274816f0bba01ec03a817d008a0cec36685f1107e029431345f18b16163c22a816f181a046c301808f05ca17c2366c39118a117c62c385f1025e04cc5b446038b0a161c491892508761d1439382d90f6117c600880a303da11fc06c86030d2617c432d8073011e0d545ca45dd800a143c2c5859105f6303440d811b09d205bc08e858f0b0e2d9c098815d01460244022833b0c161774313c0db0c061a4c32d8355116a22dc18283228c170e34040826106aa2e6a2eec00516ce04cc287858b0b220bec606881b023613a40b785dd011e17ae1728b688bbb00142c8858f16ce0574048850f181a17741308bce89d3143c606881b000a077c2f5838f0c4e182c43c411b83be00043fa8bb30fc21fa40b782e502361f7405284e902fa20341c88b7a89d300042c28b670266061c30c86930be201cc1c68391086e203208dc0010fe21fd42c885850b1a161c5ea80ad0fb208ec5a3821f02fa1bdc37884e509d2046c40645eb83be21944388165011e0b9403985eb0d5a184c0c5818710fe10ec099888102fa2d9a32cc0a501b117be04c8259056d143e00281df0a8e14ec28782a48a6b08f404a82788a1f081c12c843181420ade1568278843b00043fc420790ee001208ec02f0b22163c2c38bee81c3073c3424005823a3034002889d182e182c44d838f060e038441b8c0d112e22240b2860b1136223c1268891011e01cc2f7869d0cb2098410381af03da11fc1954207912209844458bb703fa126445040e1800a047460685d1182d001600285470a76038408e8c0d040e000439a8806840f00041308bd108610386077810705490016103893f023a3034482800501c1081e2c585910e5e0bec08e8c0d0b0e081c48f88b912160b944114207823a1cbc2c5859105f6081c366881f05720adc10e820705720adc04d8c0d0b2214d42a185850b1a01141af84750a1e208411c8065076a10b2410c1af03b908762c88c0d0b1a08ec04d85350a8601141af84751042139c2c8858d0476161c49688c1043a2dba410c1af03b5207e606881b1222303448188ab05ca102c486808f072605ac2c280730bd61ab4309882108591b36002811c856f163c2c68587005e00b45ce883d07160dac3664207981a0adc103881e8e5f0474000872f108a201a397c849023a1cbc422c09904b22112397c00110260004606872e9093212408e825917a1212608e8259056e0264422c84504f1182e1d5860a908b16442c5883b855a)))) (q (q (ReplayFast.packedGroup 6 0xa945dfc17b016604aa5dcc1c308f52ede2b883d98d4218cc33183d8976b027c1e2496592ca15ca5d9c6a10ae527e634185d30d422cf44fc856e827b061409e483f899a20fa5d7c57912f52eae0c882b305f12ea628487c88eaf0fbc3ab44b389661a8235fc4250d7d038626380e09747003c0ee48978aa2225a5d0c2d90e512e760d8847a9737075423d4b958d462faa5c9c6ed01861e925c8cb3d05212e3e0ba8080971b1a0c3508bea8c3b0b6430e477387d20fac3b94b8b86a612d426b455f8abe16ea5c4c0ad01a91d961f483eb0ec92e1e0ba81a2970b13d43cf43d987b214bc1484b838ab221e25c0cbf10ae5245620d89148ff3021c3fc4ae7811e2b9a548c08b03111a4e0b8869294af09345f6402380462a424e0c9c114ad22ce04b88b2917312e445c4b7d814222f2435c02110d52de61268c1896ef006460f48f5882e23d2219c17d08652dd60be812a955300845544b7384b62c4a237c4f508dd236604b88d8900f05e44034233812e08ca5b7c587025e004c0968b6d80fa0ddc0024b698b8624a258ec49316392466016891896cf05f457b4151806605425b0c52b08292d661d6825f01012d4e05f8294969f0a141514b4d8022002c0ee4b338a9a0a9a598cb61007d2c9e1818326964b0e9c12f851c923b06b448e4b218b8216ea58fc03701a91e1627b84f50f090f7e20b83de916f15a422e84aa8edf1dcc45b876e90ab00b41af89188123024442a41db8362076a570c465002d256e24b83328cff06dc33f46c992b607d45704433874a10ca28dc1cb039e1b2228cc51900fe146a58ec53d0a6e150c2a481b9163709640f64b1988420572573c13b15cd2c560a080629613110c2174b05878a2bf62258afc9607058c0478b7a9603075c23d4afd889e169a576cb2f06551abe01080a502c61abc5544aeb82e2036a573c22300952b961a6894695c307c452f4aa982762aa256fc1ad0b992aa6043804c8fe3008404387f0954b11d4551c54907c52a4e59680de9523088c027483f88ba11d2178c2f1107d2a3e166812a94e718e414a49b986860d244dc4a5794ae2b7c1a78ae094af0d2c1a68ae693830d041a3834515c91afe35f8bea937b270419e89bc93f7200c19e87fe85d70bac40d49f98a520a424cecb971731253e4a7899c934f137c26e845d08f512ce3198294895f12cc29e84ae8fe304ec3f849a5883a0f8a4b9c5590b5d25be12888a08b670b642d949658d42258e319828e91f323e42b947f1809a1fc4062431b803e00fc18d864f0bb5257e2818b32920b158c157890492bb140c2d34861860621824adca5703f629ca4acc1ef03e2269231bc637051d25564aa8a91151e1204549495592aa2bac2418aec92ab12142448af292a32b1c2448ad48d8f1924363494f83de269a44ec2d31139252e0fa81f114b9251622e84b0928707d454d42db82ca0b6a49fc219042624f6142893b85960b0a497c303067a0c8a496c00f002a0f3c1f0433387560cca494c5670b71249612480891731248e1668b04923f0c4c2a7491d8496079248cc09100892456169815910ca244605681308aaf149c2ab855b0f7617042dd85b9084610ac21485171222020233ac68f0ce9244658183b90ef92436164889e9217172459846b98d720d8a235c45908d5199e29385290ccd23fe2b388ec8d17117447f46618cc21a2a207c425081d2426169850500be08ea483c99514f60d0453e49058b8e15f2481c4030afd23fe267847491fb27ec4fc813713a523e6350863317c523d61fb83dc8c6f1a2431b41b5836a2f7a479c6a10c662f7a478c3cb07b1199e1ec82910c72199a476c5c30b75123e247854e8c6b09fc31a4665884a10422f9c019007e30742f943d78cca0f5a472c5a505fd238612e81b703d90aa61548c4a837f096446f41bd837a06fc2a748df835e07b246cc88b05a6018a46ac0750785234e1c8864a9197080454248c7812a08ac032409d813a05e404048c587560cda460c25704ed22f61ce83c0917313143ba48b7897e12e43b846bf8d7e1a7a237c45908dd04860b480a902411aee01486ba8bf30d2c1ea85f9007d22d605280a9138d17e62fc80c491670e241e148af817204c2455c463115315a42a7406788f614042818066914b0e5c2408324914701fc03c81ed111b003402243a387462232450c16316fa037a13dc09500c909d613d807704e9227e14282c0913b108402f815c9137115420083c09133068417c48978b8e169a44ac41707b9224644383dc911f025c1e1488d86160cca445c09700c9199633286b691131a6434784f0910f152423a419d833a0be2442c425082522062ac857090ff118422f801683370b2c2d3418f8336063c040487b8362084a43ccbf10ae121de1c9864a90eb002c0eb4873806e0772403c09f100d21c60bc809f05c11a4e3498b2f01b521b6010808710d61a442fe85e290d704ec02542db848e0b9416d426d848e0b94136486781120dec012818090cb106c0ae4861803e0d041928863007d216e42d8aa906962a8a42dc341068a2a9242ac02d00c5214e12d884f87421472424c17b016604a2422c50507151fe602587f903111ace0b780d8894b00c41b08044893f058c05280db07e61914303444d814209da14fc49f094a153a14cc299053e0bce187830d0a9d05360a6844d05db0bcc17685a6889b) (q (ReplayFast.packedGroup 6 0x174c358866f0a4e109437d81190e1a10440e883c9185d149e62484ed083e1f0c3a68963146d0f5e276846f0a4e13d41eb45278e0a131c60d44ed989204943e88c490f960a1462484ed09ea11bc3eb86b10cde1bec08c866489db31243d2446f88de13b409287c489db11bc092870914d60494237879f059a0fac27c8567180a227c08c820510f2149429384ec94d711bc0928c490fa119b627e81d1181230343b544ed98461ac433b866d082229ac27643d787d61dac34183d708d22eca535c4230a0e16f2237c8a908de04945308c65039e31b461085d294c331243e5446f824a31943c9846f07d61dac0e8870a88df29843c98c490ba62cf43438a370e1a074423783d5052928de6248125059a0a142b38b91182e31a407c870d03b209d40e88a3714d529863c98c6f024a0fac1668567172231a407c829b01ea076413a81cf14b2263e4c781f514c131be624874c98db2bd443c4c6b873e10ba634c28518762d3a02dc05b16312ea65d487cc98cf04640ab4c6589f213d438a4c63856215fa630c0eb01e2055a1dbc3a5085d0ebe1d783b698a70bcc19c48858b0e22125cec07d077d2cee2b285b886e70e6c1b943e987d21d8a580c2b10af9222622e871d8a0211d237ec2b10b010eee008801507a10c462d787c8824b049418886fd0e3a0eea3c0c45d08f11c761668553180a04641ba86b70cee2c04211871d16750eee3c08375050a0f2c35b86770df604641dd478186ea0a1435b86770df6046433287808dfb1bf41e582cd0d6e19dc3c18c5307751bee16682c286232e7418886fb059a301444f8119040a22225cec3110ef10f1e1e385708df713dc27c86fa96030f2c20848a9921a19fc2b38c1091130dac44447958aa61174454476b8b1218e4147852910f119961e586648dfb13dc27c86fc8ecb13e4381475788421404007805b0d29084610887650eae1e5237fcc5b058108463c6876b0f5d049628083111602108428082cd0d2a049402d854104220b02092c4210a021a54092805b0dfe3172108cb9d04223172092c2cd0a9a04941e84b01802a003c22f8b0098bf060c0ae4c5d859a316c00b8125824a0b0a60bc56717220b040788c1698b70a2c146801696bf11840e04a37946e0b945304b3f8586150459f431196be0c4234ac6950715316604b83c496bf0b342a98587050a159c60282c1024631641098b5f0379316614282c100fe097c21787e8967f170c59f82c5188b097c2dc4b91850a159c61d82aa96bf153429f841f059a311259dc587050a1fa42b3888585822cec2a740c5818a2d7c0c4471d8a9a1fa4160825f0a9a14fc2dd82c10b2a2e7237fc5530b0e0a2c230854e896713e438e431186221f021bac4f709f21bfa188c4b306220dd420f84f30aa60b342c385a7110a034c5ed847b03ae0a2c0d882c086eb13e438d43118f5a0c4421282cd0d6e1a045c8837506d61df25c8c41f059a14041c5843d07ce0f741f2854d02860b0a259c7ad172213cc2594b9197221eb2615c41f019e2f561fe83e49723109420f82cd0b121ac431c866f17222f542a6868f98561042259c41f059a10942ac868f0d4218cc3388bd508220464161854d0a9612ca5eac3c90a5e2f5262bc27d051d2f6e20f854908c2117c5ed83e298ab072c147488587ca0f8c2bb88868e2313e4388468f8ae215bc1f384b7112113c625884ad07560cc2207c5010d150dd6358866f0d321a3c442840f023214ac278820505890c466248311050a107c16685530b0e172c2d3850106e60dd403f8015183b084c1604bd597aa0f8a189c1b303ad0c46486831106e630741ba43118a02107c4868b9d00ee01fc1bb831106260f7423a835b0789105608c841498a704646024c51880a1d52323c6830c8e0ba2627c45d096e11e2624c2cd050a158c160867f18913136280847a97230f8c1ee80bf07ce2e424b1c3e7189912ce1f183dd017e0f9c25984f3172112ce23d8475038612dc25946858d0a1a8429689628c6f14a431b44b3896615ca626c0cf07c931261588b4e988f10942d74c45858219fc1558b4f019e310e07c83e4988310943d74c3b8cfe0b0261cc5490a7e30e2617c52f185d30e60f484b49863174c617cb3d052730bc1494b9190f2174c2948b90985f02fc1f146738ce62214615c119058530a62a88587050a158c2a74b9d973a084a608c2ad169d2ca614282c684c7098c608446b965211aa5cec4611739307e31c8c1e9247161c4914c2389f21ada2d7c5090aba16ba1ebc3cb07ad308659e8c1f8a520a3a60ec07f002a084a60dc1d117dd306629985370955305e33f8b4e9823060c1744c0d87aa11ba48fc311123d29ce539858898170fac3d44c0983a20a52603c2c9180b0a141614c0387d62ede0618bb697fb00d40314bfb87d62ede3338bb68cfb19f42b64bf78ace16ea5fac4f50d052fbe22c84f5165211b25f6c3110176005a5f2c41d07360f741e683768337161c0cd4b9580ee01e45ca4be180f20dda5edc0cb002d2f6633e85728b7f0b3c44b455f8b7e157a5ebc07b00fa2e525eac0bf05210ede1db808097a706340404bd186260dda5e6c5c30b6d1fa62b385bc837706ec3f44b4185b22fac5a087e896c319d420a48898d6222243378b609793159425a4bc586ee0c4c23a4b95843200541bb46c5972a1b125e1c3ed0ec51dae1f6876a9783) (ReplayFast.packedGroup 6 0xc8a37dc6fb14d22a140f889b48df71bec0fc81f313111bee52a81ff1329064e0c984548c6f18dc37d498582fa04b24a7c097070e0efa3bdc94f13261dec4c2894f13261dec4c3475988d21d624c9c94f03fa07fc0f98992930b07dc4c24a5b8ac62c02529c2b105411ebe28f88b68bbb106c2ee47a9882e0fdc1f247a1895a31f23bfc505160d1dee0fc820103fe294a383c13703111b8e20e8aa318991b662638a5a8bbb16142ee44ed8a062e6a148c46103a63132141c2d909da252a060c28301820a42296c5530a59198607982a486ff325c1bf85510f7d0dfe1bf83eb17b114ae31284ac88e3029406e437f992e030c5b0837f0f421b8c1f683eb039e1b6429583b50ef50dfe64b855106fe0fac3df437f817e325c1ea8b610aa60dfc0e787b486ff167c2ce815d008e154c2a8870706fe0ed426f894c86ff154c3da855106fe1dec3bf437f89f60dfc33084708ef7074427d877c8e0f154c2a887a90f5e074427e84fb0e0e22743bd452d845e0762147c52d051d325e2aa8792992b154c2a884de8a3704ec28d4c218aa600c40ee81b103b2167c2cd89190de208ea5c9c6550cd1218e4318c2e96df0e1404b8b6e8f8f2eb455446e38aa61b8a235c4f508d51e862a8855517251dce3d087730f8d1e661f687988ed31da43b987588f330fbc3cc46e381861b8a5ecc7ad0332030c3734b618aa21efc2a9878d898e1ed2370c029184114ae2aa86e101861e32277c56905550f5e1eb836b09de14ac5b043d789ee0dac1eb4a77815a2dd2531c0bf17c60f9c5ec4a5b839e07424c8c50308ed02761d6809c929f296c4a7899094b7296c0fa81f114c5296e52d81fb14ed324e0d7887292e710944b940c5814a058c0624c8d883604aa515c035111527966468a2b13c93246280847c991f167c2ce8156991b04ec4f246c78a7e1b1a645c5190a3a0eb42dd4c8984be0862643c39d066d32166428a69153e07bc5424c85990a07f40f98a70990b29740fb8a54990710741f24ba18e962e843e04c818fc2279e007804493cb279c09a89e48daf0cf41ea86d6945704e45154c7d98fa130426387ce98ff00c41894c7d8fa212f43e944c989921f4263dc019009531e60d98872982f058c60b41b7836e12640f64b6f87360f022f6cb6f0bd931de00c803e906b01d403e83c081b3058c41a80d898eb00c40ee81d718e7140c23a4c7181360d7c1e28919077a0e6c1c54b1d974e08ac0e0468584b6209c2294525963a06fc23d41d18d0a14940e846858d0a15ba41fc595107d31be15681970239223e1c2888e98db08340704c6982ea027c5bf4c5382ea04a2624c1430255160e2c183c4988b0a5c14e8c52988705c432c4c31872a24ba617c38f060e0c8a41ec34b06f620f2548c43b02ce2a42611c0b316e917e600d85f898430c0c19e83d50631306e1ae809b08860efa1b8c09707360e14031800f06e12cc6045869100362cc260bc08b030e2ef401f453184fe14c260ac995091226b2608c503154611ea5d5c5c717552b9e0108ae694af05ac52b467580be19d2606c5051735008e044802296fb0d4c5be486b810e21aa5c8c503172128de2c38a369207158c2e282b11205128e17984a284db0594136414d812e0532138c27104de0202604c463066111662b285170b710b160618be2817316e412f8459058a02e409543df87f20f7a04ec25b01392f1e16482f8938708fc11e826f043126ee03b8bc6922b27044dd891513852f4e22f84749767152c29e82a4894f129c2a74b9d8ad212c25c8c46103a611da15ec27f057907360e68bde96db0f341f14b658b320572570cab1157a16b456042bd85b20af2568c5a7182a056255ac07517392a7603d8b6494d7152c23a4875802221d2530c45f08f528de00a801116da04c251ac3f907c926fe4d88a9d03ea2a024b1c2a301f20aaa4a5c2d905cd245619f89be84132ad456685ad15a106ee10481ba915315a4389854e8f97006c01f46c58d8a26244a58a548f7b072c5ef479d854e02dc2a74713850e1c4a380c0e302211b1638086c48e270a2400b43bf873e0efa384c26103d91c1654b8adb057228d2380c1fb03de265237dc9b5153e07d454246f982ba056c0c681308d8f153415142bb85b20aea362ca711296267a358c17f05411a1e05780b10a9d19de0ca8bd28c6f18dc53881f9133d19d621088448cdf0ac415141bb97be0b640dd418f831e020402a89148cdb156c3de463783ee08044ca460f8d8a25ca2d8c3830b4d14be2ac87c0897712ec3e945278ad212b2276c6c70b6113ae16681230585116662282c0824b0ee41d8808081c304943da828501c1104e12a80a70c1d0f5e275867508250f2620f83e283a318dc23640e187ae13d422c80e103a21f3429383c888df118c57043d783a229821e4c45909ea13b423781d1079203862ac80e0879313d43ce87130ba62cf4343866c83a30f2435882cd07ae10940e883ef0df219ba0e8c4f503a2174c35b8b3d0cee0b0c14781190a5e10421ebc3c90d620fbc1eb841f0df61be661586f88df713d41f381d10ba62cf414a80bf07c91ac61e484f5039e1daa347c3cb0d4219c4347466f87d61c02293c41f059a2e442b380cf188631a21e4c4ed083e312427a83c911522434603867f0232304429f87c3084a1adc33b870d082207442978c30879313b420f8c4909ea))) (q (ReplayFast.packedGroup 6 0x5ae06f8512816702cc0b589e304b6274413089cd03ea07920d6c1f713c105ae059816b13a2095c4e7807f0026139c14f416b993e32a205ac491067102ce4ea80b3138e06b405a83ad074e129a05ac1ad1946273405b80b5102e20540b5848f04262782199c38f053f0ddc4ed421381be07dc0fc89d1197625d20b5c1ad0166271c05a816b186e00441098523139e16a452b416b802602d405b81ad0166271c0b5824b1946273449f85d501be0e34040829f13be0db404d89d103ea25d214fc817102a0e544ec80a1053e0ccc65e89d0927f037c0418bce835b02cc4e380df035a020c040839f0736129e4ef840b13b506b64f180b3138e05ac65189cd016a004410989cf035a129c5bc89d3043603d44ba81f110ea272a253c24b174a30941cb839319322762109c2191276084a129c20112e9092e1258cc313c5092e1208011049608644e7824d13a9092e120824b0026002c0088817102a316c12981ed0943128425342538482004405d893f1651092e4e6825313c6037c1d0824a906b0d4c3f0462389ae31f44f0451d8a262762288c9d104c208044f0849911be3332226c5d90caa176c19d835313aa27644eb8251060612544e781ad15be028c226825b13c60e5c2448324889b12544e789d50bbe18642ec862301be206c2268b1305c6086c4e4820b16f2059415a89c70252061a24ac25719890aa61af80a101be114c4f18cc1139a32844e4824513be059c154445384b62f3a185cc9f13a10bf6046803e85eb022c01f42eb930e2baa16fc25b0a39091664e824505be27444f0809b081a07f44e542df873e026c06f89e10c4a069c4e6424581360e7c65089c901be09144e880810c4a096c4e689d513c60594154c9e5092a2712122c6cd01360e7c12289d901be275c181833d0102274c0db8ca11392023c4e580f5138a058c154839713c609840f789cc8553267419142458fde026c4f341a783e607dc4e586f113a105de30f891c81bf0aa44e6807501be25d465089c902ee27840f989d31396103407a81a7138a196c5968aa283cb27944ba41a782ee278406f89750552273419d835513b2275c2428b2682ef037c4ba8ca113920aa44e68817102a069c4e88245011e05da0d3c35f00fa01d403d827710360f1417e883482ef037c4ba835f034e277c0af8176834f069c0bf89c4834f05f44e389d505ea2d8c0d3415f872a057c4ec41a78552273406f89750d9a272c0d3835f00f607940f7847f13a62744175881b175613720bbc0df12ea27944e280df12ea32844e482a9139a25bc4ea40df81be27520afc3990722278c18589da81bf32ac4f082a9139a057c03e807500f6094406f89c502fe05dc4ef89c90116114c4e8851112b6184c16f495b82be234c32589db07320e544f189d906a60c2e185895a8a230b8c40d4453855232ba16fc18b087210ec1e2835b13b9037e0af80df05522734128815f00fa01ec3028b2d03be187c0f881f5139627444e9844d10362c4c11482e31392273c16f808b035a24742d4851108fe114c4f14cc584521132655c2a9116b07e44e6472b9896275a2f7c1bd043110c6047808d139232844ba42a9886227144f282a888630aa42f7872b093212744f189d91942272403d89d5116a023c4e9843113a11cae0f489e1198227440fe89cb0cf300c40ee845d18e917be03a807b11be07b44e5800d008a0d7c4f0852183fa274c2f789d0855301ec4ba82a911be272c0fd8cab13a2271433c881a85530aa44f0897502be11fc24c849d13c627641cb8521138a05fc0bb89d513be272412a85ad01161caa290c2a913c212644f1849d13b20e5c29089748cf325d44e981fb13a20bbc66289c88a4327644f1847f02be037c303865f06520cac01e800719862dea154c97500ea01ec10089d313a20a6c4e282a90a422722213cc31084e19e432d4ccb872e0e4c4ec89db19930d4437b4cc5855227844ba808b13aa01f440b881513a633144f188b513b212746224cc580fa01ec24c851c916b09541cb88a0855325d404589d502be33144f181ff1396332c4ec8cc913be05f445a82a8999b07ec4e54cc592ea022c66289c702fa277c1cc8cc302be275c5aa8c4a999701ec25488de9993022c0af807500f60d1c1ca8003048e09344e889cf198f08a413b4cc58152057c4ba82a98552275a661c25513a9330604c8259056f0adc4e94aed95da037a586c35513ce2c325f3c2e50c96184c5f381df05360b6c3ee89c5056a271c5bd8b9b014604a265fc16513a932f604d835312ea08044f0449593ae026c0228cbd13b21254549ca930cb532f60078b0a997702640404cb9856a04a60998128996f0594123864a996b09345cc482f81f2274a125c2450496274441789ce99670bcc5854cb1853632be0fa89cc995b0c2c5854cab83e232a64e9829b1399090e00f89d6836f090412182450492273c4e681b713c5329e4e581fd13a1329617789d299470a6c4e94ca1820e274a64fc1f703de07d44f089cb0d9a25d264ec9dd021a274a64dc34113ad326659b89da992f1bdc4ed4bd9859a2c624f2c0f513a512562448303072e0caa247c495091d0156169805502b923f64f288fc9737022c0c34b6185960b02583c2e50ff52c0618188a49043154c4104aa382c6037a2f9c0850be5254e01980d490a3254c1bf885093272dec4ce8987800e) (q (ReplayFast.packedGroup 6 0x16da19bc4b90ab62ec2199c5c305f20bdc04e85b8861f0bcc198430b872a10ec1918b9307e10bc62b285ba85c3195c2ed832300da00fa16dc34b15222ef417a42b7814e17e2154c0ad02550a7e0568175025509b6019806284af0bcc19a406980d2095c26284bf0f9d095e25d87d084a721fc23c424b880a158c2c04245951e0b02115c7c9084a1f52109c17d076d07e614288ae83ef14fc2a682a4833b1724168819c837f14141e041b981422c5a0dbc50308f5069e29e853f167105de063889c8253165c2ca86ad0715045e2a5853d054502ce0568c48812b023c16d40718b2e2d92034c76f11721dda008c09504562302001c11713a2000c12389d48007000c008812913990046008807112ea01a44e580a103f62742034c01100ee02cc4ec81af00d201c40f684a913c6332c04f8110816701c41cb839513c602cc4ef40038006275206fc4450425000e03489c502de0044041864b1732184c3178069138a05bc008808300e225d400180df013e02844e489d10fb20b9413689c719722e6a094c30b022f02840084069905e00440388975013e028408b8cb113a101461f5873c802301440bb8051002227840388252802300443d889d8802301c44ba801104c2278c12e89cf13aa014409489c913a6042c1b6401180a210c4038897501be2dfc4ed806913b20e3c183820103f600444e589d313c6237c14d824908fe27544e2816f17322e5c64d832480d3037c204405193a2037c03489e100a20e7441689cf06a600444f184e7192d01460288069102e20544ec81b70022278c0df81b90782092c19c8257139e069c1c182448373275c181807112ea275c00f833b072e0c9432f85e1037107ce1e0824b078a141448541bf93b201c44ba89d70682276403489d7060600444f1839700a201c44ba8325172e06fc13c89d51392095c04582e0837f2764034801113c60e5c02889d313aa03c44eb89c5060605bc57641b780fe0ada0d3c817102a0bc44e94051834e273423f806913c206dc02889e3091227640df83a316fa0e7413a824b108906de0d389cd08fe01a44f081b7103e09dc4f1807f091227640df84d907462df41258501071506fe034829e83730bd419941b7834e2734034826f01be00444f184890a39069e23f806913c209640df88e1103609dc167823d0a061364311835b168901a6034847f034d01a6038897501be07e44e689d30c4a0a6c1c6806913ae0e7443089d8835b06e40f641a780e225d40fc81ff139a06fc4e54071834e01c44f180df035a05ac4e841ad939a06dc0d641a780e2278c06f826101362f3a038c1b713c201c423f848113b2026c5864071834e27641cb81b713c2275c19f8303064a197430f8071139a026c0db89e1123a07dc0f989cf13a2272c12b8cc680e30c3c0d389d9072e06dc4f089d7067e0c0c192865f1942272447089cf049e32fc038843113a206fc154430f834e06dc2838003095e0c3c01881af002e118c2b484aa861f141c0db81a7095e278429089ca85b709245cc42a9836e278404d80df139e329c312839b048b139c4ed41a7873a06dc4f08003034e27440fb81fd139a272c01881af002e0c3c63a41a7836e278406f80990c4a27341aa81a684870d6424e88a3066d06de0db82a913a106de0db8431096e00444f1835f13ca271465089c9048a277c1cc88a082bf0284312412993a604a44e8824d01160a6c4e288a10142037c1c686248253093465f808b01be08044e989e117ce04a4121803f02be275a094c2e50bb204a431f82b505b5057e19d834102be27644ef849d0fe904a600180df0bb2177c31f86190fba2e6c09489c6874b0a6c08b436d872e0924218817713ba0d144ea829b138a05bc4c942e1939e059465a401186da026c4ba82e100210db617089d10742037c0bb826101010b864f083a1102e2054050825b10a60b841e0824b0673274c050881b05e2141413b42e18932273415489750676275c00f89d316e6272404582f5089a07c44e5424b878210641e24069938a00e417080691526092a199cca513910b864ba843113a2096445a424b81be020c21889d108a6278c289808113b20e6c125830713b5092e1a388a483cb059c469416b8142114a059c0df0166096c1b640b392ea00464e881f50a222732001c01302d62764001838d0665000e00889df0166000a0bbcc9f139902ce12581e5139a05ac4ec80b3138a028c034843113a2096c12b80db13c6273c302848902ed07960f2825913a210c4125c0b3138a27540b7833884270e9459141e58022277c001c1e50166271406f8871073e27240408163013625d40b589d90496326c00141e581be020c170401183ca273400882130862274412c8c3f074d084e05180b3138a05c410941e5892227440b589d9094e278c24481e5016627140b8848e83cb02cc4e280a304ae273c0f28aea894f12444e880b3138a05c412580a304b624fc5bd4491816627140b8824b014610c45bd448f8496028c5bd83a782d6276405989c50146037c0418081073e0e6c4ef869313b50dde1cf8b088673028c109c24b16f505ae1ce80130662084c59685df06aa25d40b589d108620d4c39589e0853f0d4c4f0421393aa02cc4e280a30d6505ae05989c50146004c0b5825b04b2095c4f189cd13aa273c198835313c2120c48e861f0c0a1aca0f2cb631239) (ReplayFast.packedGroup 6 0x1dc03f83c28b57132c2608774865b12dc22e84790ad201040288945065a1c4c2d5493f896e11d4279876a9183313c3c647af88ba15a4278833103d61eba0f0c45d0ad2078428883ab128922de460878c91131e3422e84b718e612dc3c6893f08ba222420783c300ee26ec04f809b0e1222dc1a88479074b2f2c1d28110927f0e741d088b69183117425b8474911312dc44483bc8f9f26ec20443df8d260f7a1f1c00b0f9e12dc5e9855308ea15242a1853d07c522e625b887f08e91e463c883eb09821eaa45ac10502021ae23c8c4c10f21224615680e505411c065d980e310fd031e0638700910b12dc5e984750a92118449147cf896e11f20d1c07900fa068a215c567085616ea0d6c1f703591dde07382a08b5716ac1514771883a0f7420e875d879a1a4c1f247518ad213c41e68894895f12bc25683a91811148611c87d704750f1e2ac8425078d0f8e29083e28e9b0e7418747419196064a39ec8ff075a2da2391c2850e45064e20085c103250ece156819c8327064c1d947239782301a384c569095a2e74197851e8e0f16841ee46c3884a1d7233ec05f084205620adc42102b5085e11d81b30fad06f60de82168cf32efc15541938856064a199c567055a0cca310cc8b0b71187627a86d88b7f1594237854e8b7b02fc33e424b84960382131c0bf04c5129638982a684c7227413184a48b6709842de45358a6a08e22bdc5490a9a1f3a125c0cf07f2092a146cb6702560a3444245278a0a16fa20acc890b71056e169805f0cea056c1b284148a2307a429344c986060c620abc15711b2054a252c2d300be141411f449f8b822cea248c1fb13350fee4708b4e87c3140420e8aa48653134c1fd857b0b2a165c448429d8ac61242125c41f07c9080e29e853f07f62ce20f0c461035e11da0eec02f0089037605e893681b327bc09d8a40817b02f426384cb0ee102f6264877680a300c4028809b0089028e0b88a93065101461af805102020a7406b81af127d014614e80d7035e19e40f6807700a21294086893e80a306bc33c870900a207b42b385bd00fe01ec21b40518cf200c40d781dd0146134c25b8051007202f2051c051053a1b0c0d786790062077406b81c3014502f621885c903860784101856e814722e449f829718ea152443f80bd02321872028c35f0a221b0c0d786790e1200c40f681dd08ce01fc58d829d01ae0cec41088b9049624fc083829718ea15242a1887f07c2311405180bd023201444ff8a3b154e2aac1ea83030e46127c18587970b661cf2028c0d9140e2b645718a4d07aa0b9404780510e81036606e85ff0c0e193c32f8c2f0c422b5c52382e5011e1d34028c05101b1188618188f317a22822288c6c3035e19e4384803103da077403f807b16360a7406b882103860d7c45c893f020e0a5c63a85490a8621fc62280a3017a046430e8aaf15ba2ba4528816f011e0b9428880d9072a10e421a8af084071a9c31082028d8706bc14e80d7055a0d7c49f46b584d21c6a251c41707c90c761e783e2853b0d7c14e81af0062038c0ee887f18e90a761af81af053a040449f429d86be19e412581af163624fc08382ad021a31d42a483e10d6a0c7414e89f313ea0b944f8431d941e28941728a18853b00e41af8679035e2c6c125803103ba24fc156810d18ea15241f08709020e1ad414b81ed0a860a74233807f10420c7425186c307aa1c1c50546c3916a1b0a251c7a309821e9218ec33b142e284c1ea80290946285446083030cae193c18e46b58ea2289c35a89f68ea31d4426087528d6b1d443a984c10d6a28a230ec61d0a121f0230ec7510faa1874399493f976631d233cc35f0cf1248e34983e0886f10dc21748f387aa00a418e48cb8b82116233cc1af0cf1230650d8a150972284a45cc1af11c200c445081d6886f10dc2e085b8916b0b9451146dd89ee1b72451c74f098e1d4a450c2cb113d226e40d807f10291f5e01a81dc8f9b1f343eb8c030f4d223e2da843490c3030c5394245848a0b1a429c07700fe226a417c07500fa0f123b3c4250ecd20162aa880490470b24160481f82ce05c45074817872e218240ac0a1078910c621887d68fbb017c28286948f9f0c3c25a47c98c62152462647b187fa320a33ec67d17c51de627b87788f3b11740db476f89ee1c823a1c013001e0352395c6170c5e1f62361c98101ea28322d9c5b30d860af2027c087009d060604481808e0f0b9451046d58e4a1ace06186ce84a309441268a6e8d3304d44a546938192034400b451d82c2147216dc01f05b50ca61ca83288d1307d446544a98a6e12a2125c2b104951106220894e8cdb0284411465d810a31da314c39b111d0ce62e08338853f04fc14f462582f62d5a311c4171469187e5c584de8bf30a243ce45d5859e270a2e4c5590cd9148e1648b3e8127024c58a4521806e2d0a28ec0870e0d14460f6824116f512fe10f8c7a8977097c43d44b9867e2c02255c53f166512a629e854b0a86095a253c48f01c112461ff8c62891f1414491446d85621112231c8e1058107060f481c088a70f2c4788411017e319a226c55312b911162688c50886314243e9440987420f121dbc74301861b52024c0490c52089a1d3c875163d0e8e53782b914f10cce19988ec851f1a642c486890c720a3c236436d91e622021acc16303110ce62b284290a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3154387457b80f226ec2bd47dd859a227a3d9c25f0f021f722b7c5c1109e16da1e3c56f0f661a820f3c1e7078d1f5602087d48fbb01043b487d586ea2e0212fc2a300821f545f942458ace0a1449481e10c42038c12f82448d631ac421a43fb8ace0b2c1fd889e8fab156c3dd46c987b22e021e4c6c90e422632065c54901960f220fcc62503f11f0e2e1878f91fe1cf43c7842e842b243460388e104291ece1ba868287b31de41ec867f81861b721ecc3d90ef108565df82a083830a1c0e041bd8ad219fc10a8aff037a01fc2bd47af83420ab408e466786ea174a2b6c0c307b3199c1ec856c8f03133c3c047a987fa248a29ac5a5047d079e47081e70a6919e633c893a8f33169c0ae81990b9513fe27f86f28f232e7c399478f8ace01ec31047218d9226640f789a28b7f16142df46b58d6a1d4a13dc03504f513fe27f87208f1b02fc148477788421f723b9c4f50fa11db6096817d0b751da65e187928ecf156c3d9475f80f6307227ec4fd0e351d4643f847a8e6716942d1838b105e026c5bf41a383462ed218ac54d06291c663b487990ee517162e2857e8e1310c456a47078eee047227ec4fd0fa11c0662087c28deb0da440a4677922a27044dc86768dab0f742d0847a8d870e741e243ab87562f3235cc41d0715121620b890a8907266419e89968903120424184851595120653e8481150d12462488959131d124653a849114b10bce64382f31069088652a89e9044229ba34cc99b15160d04546449b873a2052179c49b05e51a3e36187670ed91a2e045818a8cef27044de460187ce0d2c1a2885b03f629b22a5c6010f590c562a583148c8f07cc13b4601884a1f0218ec983175e2602148c6e3083a14045b68695006a0c7414886ac88df22ac23788a8857b0af434c8be281931b8c62680c901a221fa2b8c571182116ae48c823e8ae3075418e456588ae11ea0adc8f1017e056a291c919132914561f787aa809301243af428b85161a4a288c2910ee10a2e145820f16c113ce28089a7192113c6134870a89830d6c26f40d3847a303c11f40cb81a6032c43f44bf89f21bd223bc08508ed12ae04284be8407134c101442b8b8210aa23cc45f0e3902e603d80b888ef009441e444d811e32da213c395084d0fde280847687c7293c1728ada86db15941b643a58b2a166411c427b845e09ea1b6c51709590a8e27b877c851b302c3c740c78a4623b42dc817d051901261f6878e80830104063878d096e0a8c1fe88850b42140c5ea8b4b009222d41b686b88093031c3c682a307fa012444285a10a021d041d242a38f1a12dc2d5845d18e612dc3c680c70b56117438e8041038601242b38375169613c45e584750b420a8c1f241f983f20aaa1efc2d308990f1e4708718874b159c2ca85bb0b72145446a842e833f1b5414a40c7833e031a199c44316410a8e1f3876a816f02dc152419f8f1a067c22e8049096e11d427985a10e820a8a196c035006e0572151caf50082070c3b542538cee0572115c2cf0665067e3c6845d0082070c0248567096e11d42ca85030b7616e422c8b4b0a2a13c4028822b085602040cf8443074908ae3c68af5127d010646085ab0f1a012425b856708f211f42a5859503c218842dc804104c222e20f0c5670c4216e413082aa837713dc3c341a78a06242a024c78d096e08ac02481bb0b561ea41fb88f50e0e069c2a683cd0d7201440748101054d06ee3c6804904560fe422e8417096e06ec2ca85010a0607845ea88f501a21e04196854d079e2f2c1b1851104a61c2430080fd15f6214a0f0c50308ba105c25b8c4f0ea22f2c1f241bb882e12dc3458bd307c61ebc0f083cf07bd012602480c789821eea024c78d116e140c28085a30b421634279822b1182070c43a8b4b078e012439f87a70e0606ec392828505450126265876308021e341968a2b038611742a9877d0e961c2c1348049018e191c373803718bd031e0da88610e521b9c2c381991152031c1e843c78b461654156889885470f443ca42538ad207a4151422b84560f1c44485ab0f1a094c1fe8101110a16845ea4253878e094c11588890b561e341b6c0510062154c25b83fd0e0225140d38b490b4231fc5ea80e90955094e444878d096e16ac4a5822b8ae2070c444879109820db43ea87a3050a22045db86eb059a08ac3474041896e010407182528ae31e3425b847d09e622243c88570878f22242d5878d078e0f9c3c884b70e0e1ccc35c470788f211f42a48706878f22242d5878d078e253c4ad84b707fa22142d0850317aa2d2c45a495b929e1e3444485ab078e12dc1fe894516961ae24a7c78d096e22242d583c7129711e423e85490b420ff41ee4701896e1c021e3c3c7038622243c684b709821e8c5db836d0dd603845c881d50e6631724a2c4b70a060754380c70108e90f1e3c684b7111216ac1e388b988f2152c29e845f12c61ae2399c013001e2d2c28188b88e3307b412c82388ae313045c187d4878f222447083c7052e15c444481c30e322d841b6471991121c622b8c8890f1a12dc4a243c7911223843c684b7128a06bc0f6807700f601fc1e383c286db1304399836d0fa90f1e25b878d0a02222438e845714d61c0400581d50b9209142b888790d3e1d9425983cb078e14c439647198b9215c43508683098213e438c4945992211e423081ed0eeb) (q (ReplayFast.packedGroup 6 0x15ac5408a7b095611e451c44ab81f62654247c34b0ec511e653d843b113229f439a899506961a3a237cb89145906060748994819f012c0c08a7b019e1b04237810308eb241c3b1446f94fa2a0422fc33d0ec5033e53d845f14fe0c140c083d300960cec067826d13d200941bd83190c9a194c32a85e10cba26541aa8c2f14f9117e0c0844d80960e6c1e1418183021b1c3184437868a093a1d9c7d91459093e431865c83030de407f8a3907a6012c081899514f6022c0c0824f057f1b0c483424f8116060400f803f0bb6193c264831914fa0c043f04181803e0cec1a8803f14fa176c32784c8823703ec51c40a9815203a4508408381ee2842025c083012e026c4f489950032012c01f890703022a1c0508a710136265404b89e900961a2400c8083007e0cec1dd404b813e28e410c804a80eb0dec53d404b8bbe186404f8a39012e27a40508a710106012c4fe813b030e0b9453c404b8bb62eb40c08a870136265404b89e90032027c51c80a114e2020c03a82bf0096046c12742bf826604dc1548a2c84c72dd4516423d8be6008c10d821f047a2952127c4ab14aa086c11ec4bb14dd08660b28a7883e70bac0768a108303060454081f3150601d41bb41f3813e28e40b3809713d2026c4ca8399014229c41248181150229ec4928bbb04022a141ad81f3120e1b1441a86f714fe219c10d8b4a83e719744ca418194f6028453882490136265404b89e90032027c51c808306960bd42ec818115060e640b3864a8303026c04b89e9013e28e453d899500320d2c17a85d9014229c404f8a390302113453c418180ea01dc1cb839314fa29fc1b78125166905de42f885d0b4d05b65a5887507a101ee13f857311f2259413186aa80cf158c337405f82fe2c3a01dcb59086d00162a1850308ea163c2c3805b06f2086c0028bf900be074c114822d1912211401d83650d9a1c9c31385ed0c1617c433d8397004a05b40c0405f8a8e150c29d85450b1900162a18c0d0b22016c281800500ce08f2002c5910b1e150c29d805b0a06017c002823b108a174459b839b0d9a19ec321815f0bda182430184b50bca122415c864080bf017c002cb5b0009017e03d85910b1e016c1bc8503047621142e883650d9a19ec2f887270c4e17b43048397004a093c34b85f51626087202dc55305a6017c02d81770cfa07cc247877f0e2a28dc03d82190ba907ce0bb889d05a619f4056805b03e62424600889f026107ce0f9858b02ee2274169867d015a154c1d9880d0cea247c15f8bd7115d0ece0bb889d05a619f4056875710fe06da0f9c53d036e07cc0bb889d05a619f4056867507662f5c09843b382ee2274169867d015a203423c857503e614f460685410a7e016c2a9820d0246216c1d785cb0b7e13720f9c54102ee2274169867d015a016c4848c0116c204c20bbc777032a06340cc805b00be10841698553002611e422f8675036e2dfc1cd86cd03e6143c0bb83b3041a1f721d9c1990b96004c37c80e701fa2c8c2b385b3054107ce2c386f901fa08720bbc4d31769016e0cb82d302ee19d41cd805b0566134c2e383b305ed016e02d81d503a605dc33a839b0aa6140c0f9840f18de1494448827083e719d4169867d17da2274056839b09ba0ecc484875103e611bc5ca47518b0e2f5c5a343b38766205202dc2d30a06065c44e867d015a016c3a84177832e05da131c1c30c92098a2c6c55308f616342a748ab8932098446f48a989be037244cc33d1862196c33583f49113076446d8717839e072c38b488585a2154c2c285c30a1d220662681bc90c306f43ab85010ea1216e1068124909f162460f8bf2907b0f9c64146d98ac6171c15786d9168915f62b0857c87ef0fdc0de4827867210ac4658080901b07540e980168fab0e3c5cc474d8e9e1ba40c287c488df161c2374703935e26cc20589788c8f01045c644978faa0cfc1a6897e846f00d446c8a2b046e111a1ddc497118901f603e807500f6206c1ad864685d717f432a839505d506ce1dd81b28b630e042d842698e0609a439f46778e9a19da278c4f10e951f56521834712f91c863008721067a26823d9c07f104d1e7659a83be8ebf1d7c09582c28efb01dc40647218e42297a2e2c5630b891d861cc8397158d16de3fa88c50b6d1c262cb88e48e03146421687010e111d7653e8395150518ee020863a8afb13342be45d5903624220e0c20f038115c63ae841f019e15c20bbc47902ee2e4400b81d519210176281800d03aa01742ea475d8a0611840e9847a89db152427683ce8e4717042158244816f02dc2a743f9882e0fe41e783dc8d271a4c230871c8d2711e434983e0895312a423a44a5806203dc252471588421404568450f8842143a10ac2150ad21c8a387c1cf17dd06b62b18551035a0a82217c73d085e23fa36cc2850cc22f1a02dc2d1032e016a36ac0350d591ae637b838a8a2b1ab435c446f850a11ba27dc5150ec10cce2b38332819b1254637405b819a016a00ac0151745119623281bd0f6911963be84fb0db1070623281c086530f34318420384060ca2294c58d0b1e0e2a12fc1cb0e2906f612f879d04be1ecc3c085290b0a11742a987d507ce1c3c0de81c108f61b542d0875c8e1f097c3d983e70b0a1174142879508f616542d085a317ee0f9460280cf16cd14a602083750ba62fcc5c68b3d0a52) (ReplayFast.packedGroup 6 0x175a036c01f05e9019653d8019150200940118439067a01941e9841707ba02c40368a1107e219a42fe82eb0fb2098c541406d8046019400c83d314f62a0419e80250872012c0738bbf147228b40748995003e022c01f85db0bbe193c30c84c90a3a0de4108406580ca00645408a7b067a008c1da876280cb012c012826d13d20c84011843900da2844032875d089228e415f872b0a3901b600c8a8114f60cf401280e9132a19742ec865518622a0c61180ce80cb009400c8a8114f60cf401184390ffa196c596866b0fb20fd45168465015a2c7a027ca85073a2caa00cca7b0166008c0818995015227a4036843908a2110c1ce8a391506059c0328a7f081628b400c868b05c600941548a7905ca2a745384019810a00641bd81670096239c47486170c2a184c5dd8bad11a6312c027824104ca2a14040807d14e1019603680650ded02ce10d804b004600940818995015227a400c806d0872239c228844b0886113c1ce835114722a0c0df81670ff2066c09b8a2d015a04ba054c04b00460094081899511ce23a45a8826d0a0a02a452a8afd046207ec53840a98046012c012826d16a2141447388e9046a2bf2036ca7b0046114451c84431506040c4ca808b14fa0d0400f803f03e61762032c401004500ce59b8a7c804b29ec01289e9029228e40a18a2d02c2053c01181330872012c47388e90066265400f808b0312185c5dd803f06760d2c4838a81073a0f041c48afc806700944f48143145a053c011804b00660e741aa83c111ce23a40324033804a27a40a18a2d029e008c47388e914fa00cc032c385071229fc223840b150500ce53d830302062a0401289e9029228e40a18a2d02c2053c01981330046012c47388e900ca01b4119822f118e111c52a8a6f150600ac0d48c310cae02a42e6406d8872012c47388e914e2023c0c48617172e30c45418237073e0f041af8c84804b29ec0128085010e046c4ca4025804601b454080b31422040c01281330872012c4ca845114720d6430b861517762eb432e8c4b009a241c5428379073a2fa2059c12100db01b450880b30302033e516802308720d2c32e85df0c3214740738a38816701b45088133016629f419e80cf06f20dec1b98a7e819f009406d8180816704fc51c80250266008c21c80cf06f202ca067c13f1472009409980230872033c059c04d0bd2186410c818880db008c0ce8025026602cc32d85e900da013453e8379019f0dec1b78a7e816704cc0118439165a18643ec8359145a04fc51c406d86060cf4012843918620c9c1918c2f150611fc037839714fe11245438a390ff2086c3368a71043e2c94537402391ce23a407f833b14f602cc0118133019e0de41c289e9004a036c4ca835f06aa03a45428a7d14220c0c036804d0bce178c5cb862f05d622943ec8a83150e28b40a284330b6a16c2036c0ff0676008c09980cf06f202cc1c289e914f6009406d899506aa29f40818a8101d228440368087125e28e432d813f165a0eca06dc65d010a20da067c44d0165008e059804b00460e1413640238046265402580cf01f628e407f810315020d7c54280b307360f0c57a87bf088a1d142c0853d0e3a036c0a887ab030a1b920a8c4bd0e99036e3a484bd0e8d008e07f89e901660e6c01180ff067602cc1cd80cf00960f0c1bc85f304360e9a011c33b13d219742ed8bad009629541e183790be6008c10d822114e230d441640b38166036c090c0ed1501036e53d80b301d2265400f80ff0676036c09089e902a20bd42558149147105460598a7f02a205fc0bd8a8302c7102c51641518bb204844f480cf0166058c06d804b016603a41f380ff06c60e740408241024227a44598151132a29fc53d88e711d204cc0a4814f028628e42d38a2d01160b6c0b088771506223c54341638156254a090c0db150a02cc07483e701fe0d8c4ca8a7b14fe0c1419d8477010a0dec2f9831b0436119c2348a55006e039c0ed8a3914de04dc10f84e7145a29c4543817b04b6144a06dc0b301d2265453f80ff06760d4c53e80db049e27a206dca7f01fe0d4c53e838f14f6012c05980e9132a007c19d80db026605240a18a39145a022c17a82db02c21764541864b073e05fc120808081b700cc0678bdd016729fc53d80ff0676284406d835306be29f44ca801f049e30bc4f4865b0cbe2cb42f087d905ea28b451c81750165036e5088a7f01b62a04237802f006e1bea06dc0ff0676040c1a8899514fa093c61789e90cb618dc37d8b2d01b62e9a039c39f003e012c0458163182e312c2ec80730c96090453c808105aa05f40908a2c88df284453f846f01fe0cec1aa8a7d185e196c59680fb154628e2237ca1114fe03fc19d80cf132a11e425585d90bfa1f6423744ab932a197431b86fb174e27a223cca7b003e03fc19d813308ee27a40a48143147228b435282f481b7050c1d940078caa17f4191800701b511d607d8994857f29dc516421184da27a207fc211057e03fc51c42bf857e084408180cf0e861f8423a42bf8422012c0818995011611e451682bf162e18a4541840b14fd0afe53d82110206265400f8133057d11e653d82110206265400f813302860afe4f48479009a179c5dd82bf0cb911e6025837906f62ad43be8b7f14fd0afe02582be84232a0406782110d3a10b423c8a8283bb07744ca44798d3a))) (q (ReplayFast.packedGroup 6 0x8c0b5817b02c5018e1238a78804b002453f8a7b003227f40118691004a265403a89e9123200644fe80a5001229fc1c8833b06aa013c53e4025965a177c317861700d6090400c89fd14f600a40118167009600e401f890706760e741e2843903160b8c133881b14e1008e53d8023001229fc012838f14fa0e4c5438063150200644fe80a9132a006c17a85db0c9e0f541828367063102a65418023001229fc012838f14fa0e4c5438063150200644fe835514f60f543fa87e107761d544968a8500821d6a03ec0190306044a031ca81067629ec1a48062804b29ec0548a8700462a04012833b067a0d2453e806387762a12012c0a9150e29e40b2802315022a0c00c89fd009600944ca801b011602bc1288b5902fa28b409a807c804b02a45438a7900462a0c0c18019009602ac012825100c62d62055ca830046060c00c808f14e205ac031c17f0225009654180a9150e0eb453c816500462a0400c89fd00962e64612864b0ca22eb430980b513d200b40128133026a018c516837902fa020412d8a7105ca062c21c873514fa1b8453d402582ca30945d6864b0c2602d44f48b990ca200945388855150a02ac53d40b582ca00644fe813b10d600940c3821b14e20b8c33640a9815229ea057cb5505e902a60048a7f00462a0453c816504aa02144ca801913fa02a405789e9010e0dec058c7c7184902be19d89188153008c5408a7902ca09540428995003227f41ea8a830152021c04789e914e200b442a8233150a02ac3268655097229f41aa86f10882295423e83e50eb102ae0048a7f060a00644fe83d5005223cc18c846906f209ec52a40a9801229fc0b28255010a2654182801913fa0f540148b9910ee1944309831906f20dec4f4802d012204cc0128a71118e139c53740858696022c5aa806c8107029c5164073923227a2011c02315050196043808b0a4627a2011c04b073e1af419d800914fe008c53e838f003227f40258a7b073e0d741ad8995150a022c62585d90432192c120808102fa05fc5168a11026a01ca011c04b0752110c61e40098012332403289e9004628e400c89fd027629ec0148009015e0de40418995120e036a032c385004628e4057800880470024025802313d20e6c1c280b080470024084802306761bdc4834023803200244fe8023145a04e4084899514f600a406d83790169008e004801913fa03cc50880a501be2a0c0b88c69048201943ae8b7b010a008a032ccc90011013e57586070cbe1ff2019c449078500260048b5b13d10026540801913fa012c0238021001228e4043813b009e2a0c0198a2d02fa2dfc53d83d500ca284406284390425019661180a90c4a0b3443287748067002451c804f150600644fe813b150201940bf80330bf602aa019c617006500260048365019e04561038a8280132cdc53d8a7d150200240778a11003227f407480ff8e5e2a0a004ca8106760d7c53d8a85001201be0778a10801329f4181801913fa0f540c18021009602940748a8302f203fc4978b2700de120432c800916b217fc303828114de193c32281a911e60cdc1f940ff87aa008432b865b0c9e19ac18c83f106fa10fa074cc43165e30c2027c365019e00644fe8a81010e059c09d843b0312185c53d8b971862013a067c995010a29fc540899500960e6c06783c3073600644fe801b0096239c4748379070a0e041c189e914f60d2c01f80db0bb2176c099813b027218fc2fe8bad147228b46218b8f170e284412082e305da21245388a79056a08f40b982dd0b5a2a1a067ca81132a033c1da848f14f5033e4ca8a81003227f400d8a7b069600fc2ec865518620dbc53e40b5803227f45168139132a02140258a7b056e2a041cd80b188a20f0a054cbbf17b2189203ac01913fa1a442ff8bad00ea2aa2041c385015227a42f38bad010e18bc0418a2d195a02c2041c7d9010502c6058817d06ed02ce3488a10816300644fe804b15061d740b38c250cb20904508817b16fd02be1cd804b015e26541ae83c0815f00644fe808b015e177c30c80b1026604ec1b889e881630e6c02583c30872110c0c48167150502be045801913fa006c1cd804b007e0cec1e040ab803227f409a80a715021aec53d40a9803227f41bc8385155227a2019c04b073600644fe860d09d200cc538882d074500ce0b0804b16fe02a4543803302c20e5c04a40a984b629c40128a7880fb0adc53d4065830600641f38112809f32b453e4025811e2062011c109132900660328a7d0032009401188e711d20e7403e804f082e0f7429f854d079a32cc1878835067612aa027c04f142202ac53d8019150203a44ca834b015101f60328a7d073a01f4198806514fa00640128023061a22543a1407d8096009401183b504da27a42ef8619009e284421c80e7147214745df8a2c809f019453e802511ce23a403e8013015e02c40568a2d009e02cc05a86a5095502d61ce80b4816701f40098065161629f2027c0b1015e004c0328a7d14f6006454088e711d20cec1a4804e80fb29ec00c8a81009601f419d834b03b901f606b806514fa0064012802311ce23a403e80b3132a00bc06a841707ba14fc2a68cb28167006401c811480fb01f451680191502008c21c87d90c0e2cb432285df07e20f4c23a80a9804a19744a989e880fb0a7c00c80d700ca29f40258115005e) (q (ReplayFast.packedGroup 6 0x3a41858a1f01de2902012c045001e00943f78ac8804b2464022800b005e01940128abf126e117c56781091836110c0388153094e05f40984065940a27bc09980d9027205e40958a32804b0114007839f004a0cc45644025808a002c0128b751465009648c89ef008a003455f802f140a0094520839f081a029c0328acf01ee306c50f83790d5d01961f383d5067a160c3f880650db500960848025159e1dc436b414b972e18bc6188acf01ee310c50f4149989a135a0a2c5630df9050610784ec827f0a1444f87dd058e16645b382f08277161422e85530ace01fc28b81eb06da2f24267830e826f01040118572826b161c2a782c3123e02ec1e8412f88062d12090c56b0035047e10b8238823730b411f41159662220a089c84b109a169a06fc1af0fad036e03b8c32816b073c12f40b3859e0bdc114882280931a64241834b068a2a22011c0b301b602d402080df01fe1c3c0248bf3109e1d9c0e180230e81037e06d804101be2e3407fc4f50f69037e3dc879709ea11ac1ea89f881b702d43b480db00821e4c37380c301be27e206dc0db0ed202d406fc3b50545036e3b480db00822fcc42785c903861e0206dc769016a17041da81bd0386161420d83df019f0dd4062c041109d02d60598af4807f107419482910a02034401f40b3816602fc02080b509ea27e205ac7b507ce010404481c3109e13e415185110e1502ce020883d08ca070c151884e815f2f8c39640ab83f6299a054cc0102d502760f7898a81272f7c3964091855e0872044c7c9037901ae24b806a810b10145a240838aaa1212036c34b00d9009604f802480fb0a5c23140338cc619c401940758aa6257a039c80f00df255c1a0894c80d7292c5228341130501961bc846480c70ea41d54053850a19e2027c71711990136065871c8097154c0d3403f8d2a01845f0851480670f2c0ad402d936e07d45504029982a26da013c4e300430b6431d401b8f6a008400d81cf18ca0742011c41908c90086020801b8e361ad438b801b09fa228c2c48225036a19243158639040a1cdc6098227052a0a1409d82c1059a1bb200dc7d10e2e13f414740198b46165417c400980ee096c295400794f6009c19d8021132a001c0118a3911ce23a41ce8353150a07fc52a80090bb6197425589e90c6e052c0a6827b02aa22ca004c01913fa00a454083d5004226540048a7f060a001c013801b06760d4c54281ff14aa008c51c804b0c9e2d7418c837906f627a45fe81330282020c35d4029804e0d4400340278ec6009c53d8021132a008c51c804b0696047c5404027873a001a010c023147204240118a3900de2a0453d800706aa012c2068a5500e600644fe80a5001229fc1828029004628e401385cd0bfe0082013c00914fe0c141bd801913fa0f54014802703920c7a013c01913fa008c51c864d0bfa008662180fe800f008c51c800701de008c51c800714fa2654010834501e62a02010c01913fa006c010800914fe29f418380231472239c474824f185e0b844f4865f0282178451687cb014e02342e68a71038a053452a8035046500860118a39000e002453f8a7d060e00644fe804b01de2654079801b150210dc1a289e9185e0b8432d864f14f619ac37083d506f20fcc5fe8464800f00b45088a7d000e2a0c0118a39003227f40848a8101d229ea003ca7d001229fc183838f1422001c019832b007e17fc30281df175a2dc40118a39009605e40138b5914de00840298a79009a28b409589850016004c16486fe809b0934171847f02d20ae416e85a90a3100860998021009e28b2010c133004628e400c89fd028202744f48a7100420224026404f804628e40bc804b16b229bc00c89fd014a200453c402794fa002453f8307071e28440038033065600fc2ff845b0c0a077c617833b005a00644fe80a500962a1c286848709c214242068a55004e17340d5804f034a28b2029c023100e28e2027c00914fe00644fe80a5060e009c2e68023147205e453c816f009e201c00c89fd004e2eb40118a39026605044f481c700a5013e17182dd056a065c096403f9422006423889fc806700644fe865b165a11c2016c01913fa2844052800914fe29f41c78023147229ec483804f0229001e00c89fd142202940048a7f14fa0e3c0118a3900960de453d837b13d2001c483804f15060e7c0194007803227f4052800914fe0e3c0118a39005a02440498109026628b45408169067a1aec00385f6804b11241df40238046059c0048a7f003227f453d8029004a018c032833b06ba0d444ca8a7d011600fc5dd87d480cb009453d8023001229fc00c89fd00ca27a4043837b155207942f1406580c600940118167001229fc00c89fd00ea29f403287d5010a18bc035407580ea01f40314085804a008c0b3800914fe01943ea8b97185d01f602588e711d21f840078013073a01f445e8387160a16640a3812f0336018203ec389037e222a03ac00914fe058c011406b920e03dc0594063804a002453f8a7b00460e440b38a81010a26540318763067a29f439a8a8114f6002453f80190046102c51680630722059c0128085132a01f45df86250ec60d2454282cd030621544324063801229fc53d80230722059c0128085132a00644fe83d5060a0cec1aa830b14f900960128a1100c629c40358a8704aa29e2035c00914fe) (ReplayFast.packedGroup 6 0x14a02cc017026e1a845fa803b008200cc146814c806700cc02c805b037a070c09b86a10c660154019805900b606f40e982d30076159c3ee828509d6012c1fd8c6d045a09140f68597014d00ce03b81370d422fd401a803b00b201e43ee8c6d050a13ac1d781370d4215ac38c868300662e1203cc0770c3a01043cf874f0e621f141f5807a80ef04dc03c86a080b304dc35086830e1604dc3508633007603843de805680ab01d4341403b8ace00ec05c82d30046015403b80590a7210ac20d85c103261004122892904c2078449a81f918c1016601d80b905a6015403b81370d4219c43318023085601042c2841b0b82159c3bf8199032609140ac88531252098402c842303f2055c22985570b7a1c9203bc41b0e81015601d80b905a6008c21580410b0a106c2e083df0ad6159c3b181990242137c09d85dd00ee116419c8827031e01541428105020219da03bc5c10856091403b81bf00fe10a42b7413b883606642e087630ace25a4082810d00aa203c4a68827068216dc4ab4121867617040908acf08862fda090c585083617041ef84de817300ec2e081370d4219c405c8bf7059a3014211811908220f2c3c940b9824204ec09b86a10c6601040de81c3017104ee09b86a102761bcc27c8682827704842808557026e1a843198bdf03861a0c34f8765079615942984121806a048201dc0e9007613e4385413580820496011856c817304ec427403b804600ea03acbdf0edd00ee03a8567026e1a8c350842b008215ac01d8503009602e41da84dd17221a0c2e084150ad613741d88bc50b760ddc54b84e515dd02e61ec85d2807704dc350803b00f31e14341403b80f201d42e085670eda10ac020821b0ad616a419983b507620ee459084d5125200ec224870515b60b7c5278165155a023c1f1862c80f3170422c842b024901d602085c10ace01e416580b9004616e4645805309320ccc4b440618c6a1b4201ac13502b600d403a8061082e0b3c2e1856716d2012c0a58620826b068403040c78ad606f40a4899080c3056c01a821b0b8601843c740878e220fac3b2403582b6058401a8087026a0fda043c15b08ba1cf45b4813f0f8500d60ad8161110a159c2a980350522021c1ed803e806b2d2c0e1815b02c214042b385530b0a06cc0eb80350d2a1064063815b02c222142e181550f1d031e0ad8161110a159c2a985c30592031a0b0c37501d105660ac891102b9056e1158c6501d10536374856d0f3d052e12d82fa827f0b7c3d7413b97be13fa09ac56b002e0522091c10d0949036602084c30fa5033e0b282470bd503361a28762810f00dc2c28312802f15a42a9845d002e161c142854f00c2086c04380d90a02117423d801700c2086c0a68087802e117444080cd03621f7409b86a10c66117444081c3052a02fc1488086819b11740438501083a220400b85870aa615a4142854f079a0f3c01a8694810f117444081c300c20104427821b06e9018600b85870aa611742b482850a9e021c03080bb817613b2030c06108ba033c4404061802e161c2a9845d0ad20a142a78881019a052c00b85870aa611742b482850a9e021c4408501083a0f342c385690d2a00d40eb81e90af6092c03040d982da06f2066c13b10f604fa043c70b009715a422e80170aa6140c0a5804b010e10640db82cb050a04d406c8b608177074c0e0408780b60b2c2c38553050a153c602882f15ed012e0ad8017037a021c0de8c270ad2117400b8553050a070c2c3814b0a06153c443804b026e1a843198041019a12640b083bd0d92161c165856b127602ec0918c8d16a61e620b0c7e9093e1e72066c569002e154c0a582cb0a06033402985dd077903360de8c270ad2117406680170aa60a140e9858702960b2c02580410d922d3c2778c5d053203c407584b510ca1f3a0adc8a1002d012e1f3845d029604dc3508633009622040e182950ec602fc1f784a30f59012e0a58768802f012c280845d026e1a84319801717722f7a00bc04b002e016c37981cb002e012c02d8041109e015e27c86f2809704dc3508633037a070c5ef8728802f005c09b86a10c66056c0de81c300ad001620c80050095056e280845d1772055600b81370d4218cc02bcbdf033d005e22e81370d4218cc44081c3002e015c14a80bf052204dc350863303862f7c02084ff109d015e09b86a10c66117444081c30aa615a40e984ed00ae163c62b854e80af117444081d3038604dc350863309da015c0028151826e1a84319814f97be1dbc06240178ae2005a02bc45d0aa615a40a7854e802f052c20f81370d4218cc22e8881038605445a58875029e1d5c00b8b53083e14045a5869500ae117438e8553134a15141798c390742188c1e24151804604dc350863308ba22040e18bdf09fe1daa0a7c54d04fa0a4a0a6c587050a05b43ca414b899e1174639845d1102103c067c1c3019d03a65f8813681b3309c1c540cd83aa30340de406580ca24d2053c2ab01d603c40ae40798b8216142b3842b050a24f4494805315ee1284391407780ee01e40c74087855a2434066821480e306f43ab8bdb110101961bf884a804b026c48c89ef008a10340178a69157e28140128ad319022b241ca814b0bce185c0328acf01ee042450f881f14820364052808715ce21ac0c38b7b153e086c171824104e5019618183d5067a)))) (q (q (ReplayFast.packedGroup 6 0xd74037804100d101be2ce85530b3e164c2a885550b36215c0bb84c700f901b6080801280c7018c032c04f002616742c9810d08a9018e009809b0811013e00985530a6e14cc2a8801f06be0d5449b80790026007c1af89370012244c02881fd1199007e2a98551115100762a8855301b9004e0048013003a007c3f981fd0fd5007e00e80130012007c0ff88c8803f080400ec01d003e203c015c35b1929007e00e8009003e00ac1ad804e8057007c64a8062803f007400985530aa2130446d401d805611fc009800900ca01b419d801d11921fac46d88d1003e233c181806f0bb21954192839711ba12640fa88c280df002417e88c8803b01b419d8065005611fc00485330b2601bc00e87f3101e1fec40187ff060607bc3f684990b7220441cb8325172e01cc40581730b5a029c21c842680e700243f98073012a1f9c22480a680e7059458887e6803b0194004801d03f6246a00ec02b00ca01b4037800906c600740fd8916803b007419d847f00120c0c0fd81f11226238c24c892b072e0c9432f85e105ea22b407e837f108d01be004880903f62482036c0650aa6154403684df12d101b63b189fb0ec60d2c1a2894680cb004c03285530aa20d4c26f406580120192015c013001200ac032c80f124e07ec46d40638012013e0fd89268057154c2a884d6803f007c3ff802b0fd5004e037806d00c612dc02780130aa614dc299855118fa12c41a885510aa631f423f85330a72155402082ab0f4a01943ff83d5101101be03680bf00c612dc0278013001216742a9859f0aa215542cd81af1042076406f852104ba01043d280c301820cb4129810b073a0d8a036c01300c601bc03680eb00ed01b600487db00da211a037c0090aa6324c3ed8201108d018e027859d0b3e164c2cd806306a6203c03781770012249c2a98c9303ea23ea037c04f00c60d4c1a8806986fe25a2031c04f0676004c2ce859f0b26166c031806906c604140bb806f01f2220a037cb31021622fa034c04f0676154c2a8835b09ae01a406b847f0aa60764004859f0b3601bc088807b035e148412e887110a2028c039407b81ae01de2998539055501ce4b3837f10b101be2a985330a72324c15540698aa6004c0048069192603ac43481f510dd01a6009806910720024423829b00db07d442140698aa2154c00984d708fe013c1ad806506fe21f2032c0090536019447781f5122d0196004829b00ca23dc0fa892080cb0a6c078855303b2086c00483d500ca22b4471806d0bb2176c30d8bad123a21ac4808c27104901960788555055a0a6c0fa873f11d60b944534063809e0cec00980090aa615442aa87f310061ffc407830306b6135c404847f00c61f7c07587db07aa03c415687e7160e1cfa031c553169a0764004859f0aaa166c1bf83270fb6196c4398b1f165a046c3ec81430fc5013e3b18c9500e6154c1ce80150661004e49880090aa6154448987f7002624dc26f84d706a611fc499804f03ea001a027c0091226023445588171271004e00482011225002603280630aa6154426f800900f602a2004c00900c61d8c2a985510026136c034880f013201144a6800f066a255c19e8969021a24da009c0b30012018c2a985511832004c05e880e80270264640400980de018c050839d0782018c0378c95073a321c05085370a66004c13b8c350011004e2a9806f00c61f8400a8c950aa21bdc2aa8763022a03ec20380bd11b616742cd86b90022243c0d48451117e022c221896d02ce25841c8801f0602003c009839d0142167c2c9867501aa05dc05c804f00ed02e64878555006624dc07c8883014a173c5b588130482147c4b8406f80c61d8c64a8039017201ba08ac34f0696253207dc949069a25a200fc01f003a233a039c073017302e4572880281730cfc1a387fe8167018c64a406580c6154c2a880bc80c701942cf80630b260be4156806380c6096440d40639036096c299853700c6154c2a8861e80cb01945ff82590a6614e4418406585de018c03280b30fed01961b080fb00c902ce0cb82ef067616742a985390b3e164c2aa859b0172233429681d9169a02cc58f88290436314c0898b770272224a05cc1a105de14cc29c80a70cc224d2053c5530aa215540e7807d851a1eda031c0a100c501e62588c7c80c701f403d80630aa6154463e8c19074201f403c804e80fb01e40534077980214dc29985930aa209e43d9825b001216e403b4079867616742cf85930b36010449b807d021a042c03c404f8b3e164c156804f04e2064417c407b855a24da031c33b0b3a167c2c9859b00c6008c020893712d2042c1ab8079820a03e445f880f022a05da031c0b900f6154c2998551065e018c03c407b8172028403d40c18aa21bb203dc07b04de02040c8859f0b2620ea03dc5530a6e14cc2a88c3506d209dc03d800918f902e605080a78f6630042a985370a66164c2a8808104b600242dc807998fa01e203ec023008225a2027c5530aa20764027407b8aa6154444440798aa2146403bc43112e101661ff8144809b109421e403b89ba0132019c04100f2049409b86ab0c9200ec01a856700661cfc03c879b030a0b9c17482470d4e1a3435086330d3e010402c80c10f46116c13582690ab601dc3928bdf039a0b5c29881c503de122c246850b06122daa03cc0330dcd01de16583fb00fa) (q (ReplayFast.packedGroup 6 0xaf400f87a68067002402280050042009c03d401b801201140028021004e15ac1e9804900361acc5fd872c804f15ac2e581370d3e2be430e803500a60f4c013803300931f343774033826e1a7c57c804100662ea42a5860e8067300c62386ea804f13dc03181bb0f16311c3c14021800a00cc02484bf004e021c3b28bb70042015c07084f90d950086020802109c62d02013c049004e0dd2024c041171a00ce09b86a1001200662598682800b00240028019096603a200cc033000a0114004805b0032008c3d38bb70ddd00ce02281bd03860014004878b09ee0312002c0410ab200141e3804908320114280800500662d2c36a8694809301142b584f3076a1192002c03300822fac3508633008a140c0248005037a070c0258587010601e40398b8c80f301043bc8b8c8097011402480050095012601980490c8e01e4394801b80822fac350863d0c660b1413f801b0da501e6022803300822fac35586490d4218f4319807700f2011403dc76f00321c9203cc01f057a1cfa03bc6cf003e1b7a024c045009200cc09a86e680e719fc14a404b837a070c0208beb0d4218cc2ac807517e500d6039804a806700cc15186468067011401984f901d100ce02d870a804f0064022401b804e0aea004c1370d4218cc019801b008a005c00c81bd0386053c14282cb08c6002200dc0350ad6006c09b86a30cce0064019401f97be070c00f406782920fda00cc0190ad6005c26e8692803f007c0de40599232169403680d301322232029c7b500931e4c28182cb0b0e01cc024805300b2243436c8c070106081426e811917a620340568127085e0f84033405983aa01cc03b83f9050a01cc165846300120a1403980770596118c2768079185211cc02c40798a9610b428c87630a060b2c2c384dd01b2172c2548af3100a255421884fb037614bc43c405380e601dc02481c309da00643d483fd125a02fc1518a728013159c00480cb00a5019e2a580670f1210c41eb40678a960a1409b869f0d462be43e080670b5e0dac3c340678a961f043398310809301cc03b84ed0a06298402487a900e6140c2c380830db2137464883bc8093140c530807300ee13b4165828508c601e411f804900ce1ea448c40678ef61ea426e4049850a161c2b182030ec6019c48c86c50ef615e402440799142083440d40778a060b2c14281d3041e2d7c48681e680e70a142c380bb0f2901be55e8ab9081628ba024c04909220f243908601067a0272036c5a10a6900ee00c803a8007000c08f4069800602da033c00304ad019600185ee80c7000c2534061800631e2027c0030bf1011e0018686807f000c2d34019883a0ff41ee87b101a20ca4615803f008e1ab45f2869502520a7400d82ad0032039c0fb404780c6013c1fe8329083a141434a804718561ec41ee828b007e02fc1da806500c20ab4115870080cb021414e859900ca037c0f340658a9a019a031c04f07fa0ca420e85050d2a011c3b887b107ba15341458c2b007e152405f81e9163a0ed4031846d00c31dcc03085d30d6e1d4c59e8611027a02ba031c2ad0e0d013e1fe8c2b007e011609b86a301fe174a01fc511007d010e35c839d18b100be3b2868280570c5c3b1401f8082022453186e2803b06c443a875e80270324232400980060b2c14285870ace227c0a0854e8007004c0278101003e002400180130b3a154c2cf85930aa2166c1af8355183231f400e401f8aa6154464a80bd003e004c08080090b3a167c2c9859b003b0dfc0bb40098aa6154400484df00120074009836101ea24d2004c01d001200ac490896900d2007401589690006004c2a985370a66154402887a0805703dc009401d8aa6154400e802b005e02f44b4402f992a00ae009835f003a15444b4855318fa000c004892112d2004c29b8533095a0144034401d805600740018c190026154c2a8810d18fa24da00ec01d002614cc29c83570fea0434081802f04860a9a017c01d0006004c29984af00a22464036401d803a000c0048013021a041c031896b124221f44b388bb014a09241cc8b02803b000c01780130aa6154400e835d06aa010c4b4401d803a00be009809b06be1b3400980090b3a154c2cf859b1232011411f802f00da0434083806311ae20cc03288ba80db166c004859f047e004c2ce85530b2624d4466811310520424458806582ba146a021cc1918f9000e009804f000603d402880768007013c009810d00860dfc032800300260d7c4b4406580120194490806983fa235a032c37f0085018e009810d00c9010e001801306be013c00980090b3a167c2c9859b0202210442381fd02ed000e00980090b3e166c02185ab0005010e61080128007004c48c8013009e0404086804300c6000c034837f11ad01a602185530aa21c5a001c0091082211c111800280c715443864043809e004c083806300d202fc036804f055a004c02180f5021a141c21180410c1e0eb42aa80330a6614e41558261010205f464783b706fe00244a0892105ca22ea036c763099601a41bf804f002600242a98551021a24844b484db1842126446b81ef11ed01a602780130b3a154c2cf85930aa2166c0348763021a040442b83ed00da137c0bb406d8aa61554262879e80d30104027806d002616742cf85930b360d7c0bb40658202215a031c065009e004c031806d06be) (ReplayFast.packedGroup 6 0x3e001800f0036007a007c00300fa002c04d80a30006040c02687b500b203dc3c98919081a00ac00781cb14c9004e0098056804f27ac01a89ec8003000401c803513d62dbc1c38389004600fc0a3812a801f287450089eb10da28f2005c00b001e009c001807d01b6005c1de80a5012a1b140f6846108f5009e007800300fa009a016c035005307ec54d4013935607ec54c400f800603dc03e8079054a151c06d80908017000c00580f700a20a82005c00300fa321c009800300fa005c10e8473105e036c04880ed11be003c03c804f077a002c4b182870e26075c18a805b0c5204ac47e86e6801f000c07982a08017004c001807d001e0cd4018801708e6002c014808b001900a6001805907a2021a009c00300fa005403c8013004f136400b401f81b60ef408489190206007a010ca9b006a2a6200fc7331631006e03e8002802301ec001400d808226a2004c03515322af41ca8008800b267c172801a80070034053806f0006076403880b500a62972001c07900d2001404e807f00d6003403785990b1616540088b4f0d8e01940014005801a007c03c806b0022001c014802706a600144a887ba800b01e401080990022020c035800d06a600a40138093015e2b8412080a1105a007c02a8045000e086c0568c31000a006c3dd8657087612240f18ba50506082c54a40218022003400f807900d600b41a9802700421eea016c00d00f20d7c0354027801a007c044808d004d00a6049801101121ac2013c07900d60034037801f00d216642c585950022022441586c70005003604980950019009602380d48023009c0088099013a2072008c027002201e403485990b2a01ac04980250085004603c806b0126238400880730019009e03c809300d201ac2ca8599005223840398027001900a611d8027813202740af402580de0032010c007005a00a42448942803f01cc040400d877a01dc0228735001a246422f8027157e2a6404d86cd078a014c1cd806d1089003603b8045156e007c01287e5001a1dc4010407780ee011464380a8804300843c94077808a01dc03485950b2e00bc05440ab81562a6a022c0b300ee020403480730b2a165c638802f008902ce04480b3085a2b32059c0b301121462059c423041202be04487c0815b2b2c2d68ab2815302a44d6848f156d02a622f80cd1355029e03c806a814b140426c402187d21eb200bc021002d014e02984f08147014c0d1409f80a61d3204ec0530f6502660298c00812b014c44d40938b8a005a048c1ad002d023e5298016811b014c342408b80a62e82044c69d002d021e6148016810b157c00b408380a6206a040c755002d01f6202801680f7100c00b40798ac6005a03bc561002d01d6266801680e7134400b407180a609d2037c4d3002d01ae2c0801680d315fc00b40678aee005a02ec2b1002d006e029874a8033005c1f38019096e15e400d831d006a28f202cc3ff002d014e00b82b3002e021436c8017168a01640848017168a0164228809f00a61cbc1e2882f073a0e6c02e4059802e04bc00b83bd00a6171c033809b078a01fc03482ff00b22412034c2cf0f21016600b86f101360f141cd83bd10aa14a437a85270a0a0162033c017077a047437a849b059e14140338091112d019e41783bd00a60e04384812d0372008a02ec12d0045015e5338a65006a262202ac55d0f75014e0cb80170b8e0b4417c4023804601ba026c017107e15f2011c703006a008a025c903002d01264178c6a808b26c455d80351589010e29081af0749008e5638a3108162b0a010c2b1004226d40118ac9006a2afa011ca5b0b2e1654481802e8043296c2cb859512060ac4011802f135a008455b402f80860ef2011c2b1004600bc4d5403b80762802020cab1006a2aca01ecac1006a2b2a01dc977140600d61a08762806700f43b1402f868e1d8a013c3430ec5008e19f876280430d343b1401f86921d8a00ec28900d1006e51f8579149100660358762800b001444c4017800a1efa009c0510245002604780ce800b011400b80450012004c03881c3000a15ac01d8150800b002400983d3000a187402980e08027006409b86a10c66002402280410026008c5c081c30035006600483d30c3a014c00c401b806a1e3414a401980360114142890d0592301c61d8bbf055614f400e88808013011400b8009003624344708045055a045c15080230032125408e80f301de26fa00cc56b00ce1192004c0190046002200cc01b026e1a8401780450d061de402e86330e4a2f7c0e180170036007c0224009808a006c09b86a1001201042b6863300321b3c5ef87bd03861b2c02e8017003f031c43f82ad01c62eca00cc6dd0d0500260118027003e04dc3508633008a00840048005026e1aa434086a1008a00bc00c8875079615644408457009a1a6c13f872c803f04cc004800500360b8c0228041004e007c0e18860804f006c002804501c2243402d8c6f045206f200fc1370d4218cc0498bdf0e72007c392402180b606f40e18054803f0fac09b869f15f21a84338866311e21afc4b984130cc9006e0748021026e1a843198009000a0114019802709ee1c7c39d801f00b6006c39f4033804204dc3508633000a011400480270066016c01ac1bd038601d2019c009008a00140108027026e1aac32486a10c7a18cc00d80770066))) (q (ReplayFast.packedGroup 3 0xcc004838d013a002c001807d001e005c24e849901c60394019807500ce0ef402f8379007a00340b28255184a2eb455480270002037c05540098016000c03e800f002e127424c80e5086a0ef41e28379012e00f400680270ec2059412a80b0800b000c00e801b01da002c03e800f002e01d4099821d00f2023c0fb849d00c200640068057105e02545878005001200a200ec00b000601f40078017043a01e4079818d032a023c0fb8bb3003a12740f580870e5e2dfc09880228037003c087801b02a6000c03e800f077a18a402f8421071200bc011401b800601f41de800300fa003c00b8067021e038c07280630261) (q (ReplayFast.packedGroup 2 0x25ec003849d00310006000800b000601f4007801700ea016400289ab0f2600ac04f40018016000c03e800f002e01d402c8005043a01e40038493093a00040128037012a015c01680128003000c03e800f002e002c03a8007093a043c000803a800f000c03e800703ea025436280150fc20082000c00300fa) (ReplayFast.packedGroup 1 0x174001807d00020214025804880030044001807d000a028c005800300fa003c00b80750002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22188 : (runProg 6 (evenMask 217) (s22188,get4 s22188 0) p22188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s22188 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6000 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z989 20),(R (R Z7129 u28 28) u98 98),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u76 Z2286 76),Z3425⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6224,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7593 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2619,Z3762⟩,⟨⟨(R u76 Z586 76),Z6450,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1659,(R u126 Z2815 126),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R Z754 u95 95),Z6789,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u104 Z1952 104),Z3121,(R (R Z5724 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6052,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z7257 u95 95) u98 98),Z1082,Z1082⟩,(R u126 Z2394 126),Z3512⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6288,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z7696 u28 28),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2652,Z3859⟩,⟨⟨(R Z620 u5 5),Z6518,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1765,(R Z2876 u120 120),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u76 Z803 76),(R Z6831 u98 98),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u104 (R u71 Z2013 71) 104),(R u126 Z3207 126),Z5777⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6114,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1129,(R Z7451 u28 28),Z1129,Z1129⟩,(R u104 Z2482 104),Z3610⟩,⟨⟨(R u26 Z446 26),Z6348,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1495 u95 95),(R (R Z7747 u28 28) u98 98),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u20 Z2675 20),Z3881⟩,⟨⟨Z680,(R Z6586 u95 95),Z680,Z680⟩,Z1822,(R u121 Z2957 121),Z5615⟩,⟨⟨Z859,Z6867,Z859,Z859⟩,(R (R u104 Z2079 104) u120 120),(R u126 Z3293 126),(R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6168,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z7518,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2542 121),Z3677⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z6404,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R Z1579 u27 27),(R Z7801 u98 98),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u53 Z2722 53),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6666,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1864,(R u121 Z3046 121),(R (R Z5675 u43 43) u107 107)⟩,⟨⟨Z917,Z6899,Z917,Z917⟩,(R Z2186 u98 98),Z3359,Z5964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6014,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u53 Z1032 53),Z7162,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u45 Z2306 45),Z3441⟩,⟨⟨(R u7 Z337 7),Z6236,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7605 u98 98),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2632,Z3780⟩,⟨⟨(R u76 Z590 76),Z6468,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u1 Z1674 1),(R u53 Z2836 53),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z6796 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u104 Z1966 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6062 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z7288,Z1103,Z1103⟩,Z2435,Z3531⟩,⟨⟨(R u1 Z398 1),Z6300,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1392 91) u95 95),Z7714,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2658,Z3863⟩,⟨⟨(R Z646 u69 69),Z6528,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1790 u3 3) u43 43),(R u57 Z2941 57),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z6839 u28 28) u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2021 71),Z3211,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z6128,Z267,Z267⟩,⟨(R u7 Z1139 7),Z7470,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u104 Z2489 104),Z3619⟩,⟨⟨(R u76 Z470 76),Z6358,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1530 126),(R Z7752 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u20 Z2682 20),Z4931⟩,⟨⟨Z689,(R Z6614 u98 98),Z689,Z689⟩,Z1832,(R u121 Z2961 121),(R (R Z5620 u43 43) u107 107)⟩,⟨⟨(R u26 Z873 26),Z6886,(R u26 Z873 26),(R u26 Z873 26)⟩,Z2083,(R u126 Z3306 126),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6182,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),(R Z7529 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2576,Z3725⟩,⟨⟨(R u76 Z574 76),(R Z6412 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7829,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u53 Z2738 53),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6694,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u45 Z1876 45),(R u121 (R u91 Z3059 91) 121),Z5687⟩,⟨⟨(R u91 Z958 91),(R Z6961 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2253,Z3376,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6026,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R Z7217 u28 28),Z1060,Z1060⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3456⟩,⟨⟨(R u71 Z361 71),Z6252,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7630,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2642,Z3806⟩,⟨⟨(R u76 Z594 76),Z6492,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u65 Z1703 65),Z2842,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u76 Z790 76),Z6804,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u7 Z1992 7),(R u126 Z3199 126),(R (R Z5756 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R Z7355 u28 28),Z1116,Z1116⟩,(R (R Z2450 u107 107) u109 109),Z3563⟩,⟨⟨(R u65 Z422 65),(R Z6310 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R Z7733 u28 28) u95 95) u98 98),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,Z2663,Z3873⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z6538 u28 28) u98 98),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R (R Z1813 u67 67) u107 107),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6844 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 Z2058 104),(R (R Z3233 u61 61) u64 64),(R (R Z5801 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6142,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u7 Z1146 7),Z7485,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u104 Z2498 104),Z3635⟩,⟨⟨(R u76 Z481 76),Z6374,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1542 126),(R Z7765 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2700,Z4977⟩,⟨⟨Z696,Z6632,Z696,Z696⟩,(R u104 Z1849 104),(R u126 (R u121 Z2992 121) 126),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z6890,(R u26 Z882 26),(R u26 Z882 26)⟩,(R (R Z2131 u107 107) u109 109),Z3322,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6192,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z7578 u28 28),Z1222,Z1222⟩,(R Z2586 u58 58),Z3735⟩,⟨⟨(R u76 Z578 76),(R Z6420 u98 98),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1650,Z7850,Z1650,Z1650⟩,(R (R u53 Z2744 53) u61 61),Z5222⟩,⟨⟨(R u7 Z723 7),Z6710,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1920 u69 69) u117 117),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7038,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2264 u12 12) u43 43),Z3386,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z7246,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u126 Z2388 126),Z3472⟩,⟨⟨(R u71 Z366 71),(R Z6264 u98 98),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1370 91),(R (R Z7689 u28 28) u98 98),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2646,Z3833⟩,⟨⟨Z599,(R Z6504 u98 98),Z599,Z599⟩,Z1734,(R (R Z2872 u117 117) u120 120),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),Z6811,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u7 Z1997 7),(R u126 Z3203 126),Z5768⟩⟩,⟨⟨⟨Z141,Z6102,Z141,Z141⟩,⟨Z1124,(R Z7413 u28 28),Z1124,Z1124⟩,Z2454,Z3570⟩,⟨⟨(R u65 Z430 65),Z6328,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z7742 u28 28) u98 98),Z1461,Z1461⟩,Z2668,Z3877⟩,⟨⟨Z657,(R Z6566 u28 28),Z657,Z657⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2953 121),(R (R Z5585 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z6856 u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 Z2071 104),(R Z3259 u95 95),(R (R Z5806 u43 43) u107 107)⟩⟩,⟨⟨⟨Z290,Z6158,Z290,Z290⟩,⟨(R u71 Z1161 71),Z7497,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 (R u53 Z2512 53) 57),Z3645⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z6392,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1557,(R Z7781 u95 95),Z1557,Z1557⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨Z702,Z6648,Z702,Z702⟩,Z1854,(R u57 Z3019 57),Z5666⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6894,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2159 u46 46) u58 58),Z3351,Z5956⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6208,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z7588 u28 28) u95 95),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2610 u98 98),Z3754⟩,⟨⟨(R u76 Z582 76),Z6440,(R u76 Z582 76),(R u76 Z582 76)⟩,(R Z1655 u95 95),(R u62 (R u53 Z2781 53) 62),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z6769 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1924,Z3117,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R Z7058 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u76 Z2281 76),Z3413,(R Z5992 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z7130 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R u76 Z2287 76),Z3427⟩,⟨⟨Z334,Z6226,Z334,Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7594 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2620,Z3763⟩,⟨⟨(R u76 Z587 76),Z6452,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u1 Z1663 1),(R u126 Z2816 126),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z758,Z6791,Z758,Z758⟩,(R u104 Z1953 104),Z3123,(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z7261 u95 95),Z1088,Z1088⟩,Z2401,Z3517⟩,⟨⟨Z387,Z6292,Z387,Z387⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z7705 u98 98),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,Z2655,Z3860⟩,⟨⟨Z628,Z6520,Z628,Z628⟩,(R (R Z1787 u3 3) u43 43),(R Z2877 u117 117),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨Z808,Z6832,Z808,Z808⟩,(R u71 Z2016 71),(R u126 Z3208 126),(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6118,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1132 7),(R Z7461 u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2485 104),Z3611⟩,⟨⟨(R u26 Z459 26),Z6350,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1496 u95 95),(R Z7748 u28 28),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u20 Z2676 20),Z3882⟩,⟨⟨Z683,(R Z6592 u95 95),Z683,Z683⟩,Z1826,(R u121 Z2958 121),Z5616⟩,⟨⟨Z864,Z6879,Z864,Z864⟩,(R (R u104 Z2080 104) u120 120),(R u126 Z3294 126),(R (R Z5816 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6172,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,Z7520,Z1182,Z1182⟩,(R u121 Z2547 121),Z3708⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z6406,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1606,(R Z7802 u98 98),Z1606,Z1606⟩,(R u53 Z2723 53),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u7 Z710 7),Z6668,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1868 u98 98),(R u121 (R u91 Z3048 91) 121),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z921 20),Z6900,(R u20 Z921 20),(R u20 Z921 20)⟩,(R Z2187 u98 98),Z3372,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u5 5),(R Z7194 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u45 Z2310 45),Z3443⟩,⟨⟨(R u7 Z339 7),Z6240,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z7608 u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2635,Z3782⟩,⟨⟨(R u76 Z591 76),Z6472,(R u76 Z591 76),(R u76 Z591 76)⟩,(R u65 Z1698 65),(R u53 Z2837 53),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z783 u12 12),(R Z6798 u98 98),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1975 u98 98),(R u126 Z3195 126),(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6068 u95 95),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z7297 u28 28),Z1105,Z1105⟩,Z2437,Z3534⟩,⟨⟨(R u65 Z415 65),Z6304,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1393 91) u95 95),Z7717,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2660,Z3864⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6530,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R (R Z1791 u3 3) u43 43),(R u57 Z2945 57),(R (R Z5558 u43 43) u107 107)⟩,⟨⟨(R u1 Z819 1),(R (R Z6840 u28 28) u98 98),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u71 Z2022 71),Z3230,(R (R Z5797 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6130 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1141 7),Z7472,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 Z2491 104),Z3620⟩,⟨⟨Z473,Z6360,Z473,Z473⟩,⟨(R u126 Z1535 126),(R Z7753 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u20 Z2686 20),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z692,(R Z6620 u98 98),Z692,Z692⟩,Z1833,(R u121 Z2962 121),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6887,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u57 (R u45 Z2089 45) 57),(R Z3315 u120 120),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6184,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1199 20),(R Z7535 u95 95),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2581 u58 58),Z3729⟩,⟨⟨(R u76 Z575 76),(R Z6414 u95 95),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,Z7830,Z1643,Z1643⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z6698,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u53 (R u45 Z1879 45) 53),Z3071,(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),(R (R Z6993 u28 28) u98 98),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2254,Z3382,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z7240 u98 98),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3469⟩,⟨⟨(R u71 Z362 71),(R Z6254 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7631,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2643,Z3823⟩,⟨⟨(R u76 Z595 76),(R Z6494 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u65 Z1704 65),(R Z2850 u56 56),Z5297⟩,⟨⟨(R u76 Z791 76),Z6807,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u7 Z1993 7),(R u126 Z3200 126),(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6086,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z7360 u28 28),Z1118,Z1118⟩,(R Z2451 u109 109),Z3564⟩,⟨⟨(R u65 Z424 65),(R Z6316 u95 95),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R (R Z7734 u28 28) u95 95),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2664,Z3874⟩,⟨⟨Z652,(R Z6542 u28 28),Z652,Z652⟩,(R Z1814 u67 67),(R u121 Z2949 121),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z6845 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 Z2061 104),(R (R Z3234 u61 61) u64 64),(R (R Z5802 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6144,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u7 Z1148 7),Z7490,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u104 Z2500 104),Z3641⟩,⟨⟨Z484,Z6376,Z484,Z484⟩,⟨(R u126 Z1546 126),(R Z7766 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2706,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z699,Z6638,Z699,Z699⟩,(R u104 Z1850 104),(R u126 (R u121 Z2996 121) 126),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨Z897,(R Z6891 u28 28),Z897,Z897⟩,Z2136,Z3323,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6196 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1229 u84 84),Z7581,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2590,Z3737⟩,⟨⟨(R u76 Z579 76),Z6424,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1652,Z7852,Z1652,Z1652⟩,Z2772,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u7 Z725 7),Z6712,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5696⟩,⟨⟨(R u20 Z974 20),Z7042,(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2266 u12 12) u43 43),Z3388,Z5986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z7247,Z1076,Z1076⟩,(R u126 Z2390 126),Z3498⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6268,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1375 91),(R Z7690 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2647,Z3835⟩,⟨⟨(R u45 Z606 45),Z6506,(R u45 Z606 45),(R u45 Z606 45)⟩,Z1735,(R (R Z2873 u117 117) u120 120),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z799,Z6814,Z799,Z799⟩,(R u104 (R u71 Z2007 71) 104),(R u126 Z3204 126),(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6104,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1126,Z7443,Z1126,Z1126⟩,Z2461,Z3589⟩,⟨⟨(R u65 Z431 65),Z6334,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7744 u28 28) u98 98),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2669,Z3878⟩,⟨⟨Z663,(R (R Z6572 u95 95) u98 98),Z663,Z663⟩,Z1818,(R u121 Z2954 121),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z6859 u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z2074 104),(R Z3260 u95 95),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z291,Z6160,Z291,Z291⟩,⟨(R u71 Z1165 71),Z7499,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 (R u53 Z2518 53) 57),Z3647⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z6394,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R Z1574 u27 27),(R Z7792 u95 95),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2716 u84 84),Z5000⟩,⟨⟨Z703,Z6652,Z703,Z703⟩,(R u104 Z1861 104),(R u57 Z3020 57),Z5670⟩,⟨⟨(R Z913 u84 84),Z6895,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2166,Z3352,Z5958⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6212,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7589 u28 28) u98 98),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2611 u98 98),Z3756⟩,⟨⟨(R u76 Z583 76),Z6442,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1656 u95 95),(R u62 Z2789 62),Z5258⟩,⟨⟨(R u71 Z742 71),(R Z6783 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1931,Z3118,(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R u20 Z982 20),(R Z7072 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2282,Z3415,(R Z5994 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z7135 u28 28),Z1023,Z1023⟩,(R u76 Z2288 76),Z3428⟩,⟨⟨(R u7 Z335 7),Z6228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7595 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2623,Z3776⟩,⟨⟨(R u76 Z588 76),(R Z6460 u95 95),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u1 Z1666 1),(R u126 Z2818 126),Z5276⟩,⟨⟨Z774,Z6793,Z774,Z774⟩,(R u104 Z1954 104),(R u126 (R u121 Z3151 121) 126),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6058,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R Z7263 u95 95),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u45 Z2404 45),Z3519⟩,⟨⟨(R u1 Z389 1),Z6296,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z7708 u98 98),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,Z2656,Z3861⟩,⟨⟨Z631,Z6524,Z631,Z631⟩,(R Z1788 u3 3),(R u57 Z2939 57),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨Z811,Z6835,Z811,Z811⟩,(R u71 Z2018 71),(R u126 Z3209 126),(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6120,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),(R Z7466 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2487,Z3613⟩,⟨⟨(R Z462 u12 12),Z6352,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1497 u95 95),(R Z7750 u28 28),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2680,Z3883⟩,⟨⟨Z684,(R Z6600 u95 95),Z684,Z684⟩,Z1827,(R u121 Z2959 121),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6884,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R (R u104 Z2081 104) u120 120),(R u126 Z3302 126),(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6176,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u20 Z1183 20),(R (R Z7523 u28 28) u98 98),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z6408,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1614,(R Z7813 u98 98),Z1614,Z1614⟩,(R u53 Z2729 53),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R u7 Z713 7),Z6672,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,(R u121 Z3055 121),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z6922 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R Z2188 u98 98),Z3373,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z7198,Z1051,Z1051⟩,(R u45 Z2313 45),Z3445⟩,⟨⟨(R u7 Z340 7),Z6244,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z7614,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2637,Z3789⟩,⟨⟨(R u76 Z592 76),Z6484,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u65 Z1700 65),(R u53 Z2838 53),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u76 Z785 76),Z6799,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1977,(R u126 Z3197 126),(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6072 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z7322 u28 28),Z1108,Z1108⟩,(R (R Z2448 u107 107) u109 109),Z3545⟩,⟨⟨(R u65 Z418 65),Z6306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z7728,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,Z2661,Z3866⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6532,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1794,(R u57 Z2946 57),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6841 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2023 71),Z3231,(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6132 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1143 7),Z7473,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u104 Z2495 104),Z3632⟩,⟨⟨(R u76 Z477 76),(R Z6362 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1536 126),(R Z7763 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2694,Z4968⟩,⟨⟨Z693,(R Z6622 u98 98),Z693,Z693⟩,Z1834,(R u121 Z2963 121),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z6888,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,(R u121 Z2117 121),Z3319,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6188,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z7539 u98 98),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2582 u58 58),Z3732⟩,⟨⟨(R u76 Z576 76),(R Z6416 u95 95),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1646,Z7831,Z1646,Z1646⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),Z6702,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u53 (R u45 Z1885 45) 53),(R (R Z3092 u58 58) u64 64),Z5692⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6994 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2256,Z3384,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6030,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z7241,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3470⟩,⟨⟨(R u71 Z363 71),(R Z6256 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7651 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2644,Z3824⟩,⟨⟨(R u76 Z597 76),(R Z6500 u95 95),(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1706 u98 98),Z2868,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u76 Z795 76),(R Z6808 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1995 7),(R u126 Z3201 126),(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z7393,Z1119,Z1119⟩,(R Z2452 u107 107),Z3566⟩,⟨⟨(R u65 Z427 65),(R Z6320 u98 98),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z7737 u28 28) u95 95),Z1447,Z1447⟩,Z2665,Z3875⟩,⟨⟨Z653,(R Z6554 u28 28),Z653,Z653⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2950 121),Z5580⟩,⟨⟨(R u65 Z847 65),(R Z6846 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 Z2067 104),Z3245,(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z287,Z6148,Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z7491 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2503,Z3642⟩,⟨⟨(R Z491 u90 90),Z6380,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1555,(R Z7767 u28 28),Z1555,Z1555⟩,(R Z2713 u120 120),Z4990⟩,⟨⟨Z700,Z6644,Z700,Z700⟩,(R u104 Z1851 104),(R u126 (R u121 Z2997 121) 126),(R (R Z5651 u56 56) u120 120)⟩,⟨⟨Z909,(R Z6892 u95 95),Z909,Z909⟩,Z2151,Z3324,(R (R Z5867 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6200 u95 95),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7584,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2607 u98 98),Z3738⟩,⟨⟨(R u76 Z580 76),Z6428,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1653 u95 95),(R u62 (R u53 Z2777 53) 62),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u71 Z733 71),Z6713,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3102,(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R Z7044 u95 95),(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2267 u12 12) u43 43),Z3390,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z7249 u28 28) u98 98),Z1077,Z1077⟩,(R u126 Z2391 126),Z3503⟩,⟨⟨(R u71 Z368 71),Z6272,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1376 91),(R Z7693 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2649,Z3854⟩,⟨⟨(R u45 Z609 45),Z6508,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1736,(R (R Z2874 u117 117) u120 120),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z800,Z6816,Z800,Z800⟩,(R u104 (R u71 Z2010 71) 104),(R u126 Z3205 126),Z5773⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6108,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1127,(R (R Z7445 u28 28) u98 98),Z1127,Z1127⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3591⟩,⟨⟨Z436,Z6340,Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7745 u28 28) u98 98),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u20 Z2670 20),Z3879⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6576 u95 95),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1820,(R u121 Z2955 121),(R (R Z5608 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z6861 u98 98),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u104 Z2077 104) u120 120),(R Z3263 u95 95),(R (R Z5810 u43 43) u107 107)⟩⟩,⟨⟨⟨Z292,Z6162,Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z7512 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),Z3649⟩,⟨⟨(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),Z6398,(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43)⟩,⟨Z1577,(R Z7793 u95 95),Z1577,Z1577⟩,(R (R Z2717 u84 84) u120 120),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z704,Z6660,Z704,Z704⟩,(R u104 Z1862 104),(R u57 Z3029 57),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6897,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2183 u98 98),Z3353,Z5960⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6218,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z7590 u28 28),Z1235,Z1235⟩,(R Z2612 u98 98),Z3759⟩,⟨⟨(R u76 Z584 76),Z6444,(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1657 u95 95),(R u62 Z2790 62),Z5261⟩,⟨⟨(R u71 Z746 71),(R Z6785 u98 98),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1943,Z3119,(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z983 20),(R Z7097 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u76 Z2283 76),Z3422,(R Z5996 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6008,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),Z7157,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2289 u107 107),Z3430⟩,⟨⟨(R u7 Z336 7),Z6232,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7596 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2630,Z3778⟩,⟨⟨(R u76 Z589 76),(R Z6464 u98 98),(R u76 Z589 76),(R u76 Z589 76)⟩,(R u1 Z1672 1),Z2825,(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R Z779 u12 12),Z6795,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u104 Z1965 104),(R u126 (R u121 Z3157 121) 126),(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),(R Z7270 u98 98),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2426 u43 43),Z3521⟩,⟨⟨(R u1 Z392 1),Z6298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R Z7711 u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2657,Z3862⟩,⟨⟨Z637,Z6526,Z637,Z637⟩,(R (R Z1789 u3 3) u43 43),(R u57 Z2940 57),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),Z6837,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),(R u126 Z3210 126),(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6126,Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z7467 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2488 104),Z3615⟩,⟨⟨(R u76 Z467 76),Z6356,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1499 u95 95),(R Z7751 u28 28),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u20 Z2681 20),Z3886⟩,⟨⟨Z686,(R Z6602 u98 98),Z686,Z686⟩,Z1828,(R u121 Z2960 121),(R (R Z5619 u43 43) u107 107)⟩,⟨⟨(R u26 Z869 26),Z6885,(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R u104 Z2082 104) u120 120),(R u126 Z3303 126),Z5841⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6180,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u20 Z1187 20),(R Z7524 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2560,Z3715⟩,⟨⟨(R u76 Z573 76),(R Z6410 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7828,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u53 Z2735 53),(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z714 7),Z6690,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u53 Z1874 53),(R u121 (R u91 Z3057 91) 121),(R (R Z5679 u43 43) u107 107)⟩,⟨⟨(R u91 Z954 91),(R Z6936 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2242,Z3375,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,Z7200,Z1054,Z1054⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3447⟩,⟨⟨(R u7 Z342 7),Z6248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7615,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2640,Z3801⟩,⟨⟨(R u76 Z593 76),Z6486,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u65 Z1701 65),(R u53 Z2839 53),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨Z788,Z6802,Z788,Z788⟩,(R u7 Z1990 7),(R u126 Z3198 126),(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6076,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z7354 u28 28) u98 98),Z1114,Z1114⟩,(R (R Z2449 u107 107) u109 109),Z3550⟩,⟨⟨(R u65 Z421 65),Z6308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),Z7729,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2662,Z3868⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z6536 u28 28) u95 95),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1797,(R u57 Z2947 57),Z5571⟩,⟨⟨(R u65 Z840 65),(R Z6842 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z2057 104),(R (R Z3232 u61 61) u64 64),(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6136 u95 95),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1145 7),Z7484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u104 Z2497 104),Z3633⟩,⟨⟨(R u76 Z479 76),(R Z6370 u98 98),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1541 126),(R Z7764 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2695,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z695,(R Z6628 u98 98),Z695,Z695⟩,Z1838,(R u121 Z2964 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6889,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u121 Z2119 121),Z3321,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6190,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z7568 u28 28),Z1210,Z1210⟩,(R Z2585 u58 58),Z3733⟩,⟨⟨(R u76 Z577 76),(R Z6418 u98 98),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1649,Z7838,Z1649,Z1649⟩,(R (R u53 Z2743 53) u61 61),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6708,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1919 u69 69) u109 109),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5693⟩,⟨⟨(R u20 Z971 20),(R Z6999 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2259,Z3385,Z5980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6032,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),Z7244,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u126 Z2386 126),Z3471⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6260 u95 95),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u91 Z1369 91),Z7683,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2645,Z3830⟩,⟨⟨(R u76 Z598 76),(R Z6502 u98 98),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1726,Z2869,Z5301⟩,⟨⟨(R u76 Z796 76),(R Z6810 u98 98),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1996 7),(R u126 Z3202 126),(R (R Z5760 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,Z7407,Z1121,Z1121⟩,(R (R Z2453 u107 107) u109 109),Z3568⟩,⟨⟨(R u65 Z428 65),Z6324,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R (R Z7741 u28 28) u98 98),Z1458,Z1458⟩,Z2666,Z3876⟩,⟨⟨Z654,(R Z6562 u28 28),Z654,Z654⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2951 121),(R (R Z5584 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z6847 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 Z2069 104),Z3258,(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨Z288,Z6154,Z288,Z288⟩,⟨(R u71 Z1158 71),Z7494,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2507,Z3644⟩,⟨⟨Z493,Z6386,Z493,Z493⟩,⟨Z1556,(R (R Z7775 u95 95) u98 98),Z1556,Z1556⟩,(R (R Z2714 u84 84) u120 120),Z4992⟩,⟨⟨Z701,Z6646,Z701,Z701⟩,Z1853,Z3018,(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6893 u98 98),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2157 u46 46) u58 58),Z3326,(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6204 u98 98),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7586,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2608,Z3739⟩,⟨⟨(R u76 Z581 76),Z6434,(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1654 u95 95),(R u62 (R u53 Z2780 53) 62),Z5246⟩,⟨⟨(R u71 Z736 71),(R Z6738 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3114,(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7051,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2279,Z3412,(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6048,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z7255 u28 28),Z1079,Z1079⟩,(R u126 Z2393 126),Z3505⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6284,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1377 91),(R Z7695 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2651,Z3858⟩,⟨⟨(R u45 Z618 45),Z6512,(R u45 Z618 45),(R u45 Z618 45)⟩,Z1737,(R (R Z2875 u117 117) u120 120),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u76 Z802 76),(R Z6829 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u104 (R u71 Z2012 71) 104),(R u126 Z3206 126),(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6112,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1128,(R Z7446 u28 28),Z1128,Z1128⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3606⟩,⟨⟨Z440,Z6342,Z440,Z440⟩,⟨Z1490,(R (R Z7746 u28 28) u98 98),Z1490,Z1490⟩,Z2674,Z3880⟩,⟨⟨Z679,(R Z6580 u95 95),Z679,Z679⟩,Z1821,(R u121 Z2956 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6865,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z2078 104),(R u126 Z3291 126),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z293,Z6164,Z293,Z293⟩,⟨(R u71 Z1171 71),Z7515,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2541 121),Z3651⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),Z6400,(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43)⟩,⟨(R Z1578 u27 27),(R Z7799 u98 98),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z705,Z6664,Z705,Z705⟩,(R u104 Z1863 104),(R u121 Z3045 121),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6898,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2185,Z3355,Z5962⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6220,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7591 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2613,Z3760⟩,⟨⟨(R u76 Z585 76),Z6448,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1658,(R u62 Z2792 62),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u71 Z749 71),Z6786,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1950 u40 40) u46 46),Z3120,(R (R Z5723 u43 43) u107 107)⟩,⟨⟨(R u20 Z986 20),Z7127,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u76 Z2284 76),Z3424,(R Z5998 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22188 ok22188)
