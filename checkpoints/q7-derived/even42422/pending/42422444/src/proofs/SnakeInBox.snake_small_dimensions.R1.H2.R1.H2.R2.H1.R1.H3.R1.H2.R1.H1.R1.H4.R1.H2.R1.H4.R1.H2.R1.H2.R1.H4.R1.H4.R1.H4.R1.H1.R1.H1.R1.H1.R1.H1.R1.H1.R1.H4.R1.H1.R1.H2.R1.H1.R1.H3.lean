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
private def s20934 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117004865827848268) (lf 286725) (lf 286725)) (node (lf 1450156) (lf 828752500516749320) (lf 1450156) (lf 1450156)) (lf 7315693613) (lf 116553870114827)) (node (node (lf 1204243) (lf 1130480481410842632) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 101165807730720) (lf 55530505183301) (lf 55530505183301)) (lf 9445854497302812360888) (lf 1116987273641295912)) (node (node (lf 15944730714125) (lf 137998776188950) (lf 15944730714125) (lf 15944730714125)) (node (lf 7986733127) (lf 12348801094) (lf 7986733127) (lf 7986733127)) (lf 3260687) (lf 9371954890327439704108)) (node (node (lf 10846892702916925472774) (lf 138000118399018) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 107598678076773038304280644) (lf 3359067) (lf 1144016568389943354))) (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (node (lf 135252279705766) (lf 101164197068808) (lf 135252279705766) (lf 135252279705766)) (lf 811091) (lf 1026932871938015243)) (node (node (lf 46732801122309) (lf 137997836599304) (lf 46732801122309) (lf 46732801122309)) (node (lf 48933166948361) (lf 8560081973902582349860) (lf 48933166948361) (lf 48933166948361)) (lf 2056381) (lf 1117004865827602472)) (node (node (lf 2214846491) (lf 137999044608026) (lf 2214846491) (lf 2214846491)) (node (lf 15101272277) (lf 127550731649094) (lf 15101272277) (lf 15101272277)) (lf 3277089) (lf 1008916274136809524)) (node (node (lf 10920940892388331929636) (lf 16845832254) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 61029808136231) (lf 3506533) (lf 112163071557696))) (node (node (node (lf 40134926016521) (lf 139646433312858) (lf 40134926016521) (lf 40134926016521)) (node (lf 11585104749883086422042) (lf 6124985642184786214924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1859795) (lf 10469310492)) (node (node (lf 10805764233) (lf 792710508485935116) (lf 10805764233) (lf 10805764233)) (node (lf 42336231399437) (lf 101166210596902) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902529118) (lf 1144040757645852712)) (node (node (lf 15100813469) (lf 137999447605280) (lf 15100813469) (lf 15100813469)) (lf 15101305045) (lf 3473717) (lf 123152416636980)) (node (node (lf 26941055082509) (lf 134704670638148) (lf 26941055082509) (lf 26941055082509)) (lf 57731273269289) (lf 3252619) (lf 9372062987713613070400))) (node (node (node (lf 112710479093893) (lf 1117018059967381604) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356162593) (lf 76972122783756) (lf 35738356162593) (lf 35738356162593)) (lf 1040503) (lf 112160655638556)) (node (node (lf 972865490509791368) (lf 137998641905684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14295916691) (lf 101166881816624) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 864785693569187884)) (node (node (lf 12013887651) (lf 1103478676869480486) (lf 12013887651) (lf 12013887651)) (lf 1153045214430691488) (lf 3178821) (lf 864793389076840506)) (node (node (lf 3288719403) (lf 138004279394398) (lf 3288719403) (lf 3288719403)) (lf 61030211084387) (lf 3539325) (lf 126457259802696)))) (node (node (node (node (lf 548899) (lf 9372062994310682837068) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 8560027915313891016712) (lf 3959857203) (lf 3959857203)) (lf 15906480301) (lf 900822184887795723)) (node (node (lf 3422773267) (lf 1130485978969063432) (lf 3422773267) (lf 3422773267)) (node (lf 97926681079912863791333380) (lf 87965628399648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056315) (lf 426024)) (node (node (lf 1279038238836817932) (lf 134700241502230) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1777753) (lf 118759604600920) (lf 1777753) (lf 1777753)) (lf 3277079) (lf 126455380754476)) (node (node (lf 15503515811) (lf 134702523875376) (lf 15503515811) (lf 15503515811)) (lf 107598678076773038304034852) (lf 3490139) (lf 125356808634426))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (node (lf 135251876954262) (lf 972878683709308936) (lf 135251876954262) (lf 135251876954262)) (lf 2023669) (lf 1144030862041055243)) (node (node (lf 10537312389) (lf 137997836697608) (lf 10537312389) (lf 10537312389)) (node (lf 15638143177) (lf 101166076379172) (lf 15638143177) (lf 15638143177)) (lf 2105533) (lf 1117009263874179112)) (node (node (lf 2080595991) (lf 137999044821018) (lf 2080595991) (lf 2080595991)) (node (lf 136904298930377) (lf 127550731649118) (lf 136904298930377) (lf 136904298930377)) (lf 3457321) (lf 112157300195380)) (node (node (lf 90068884478223274941366282) (lf 134704671424600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 128108608643239) (lf 3211625) (lf 12885639232))) (node (node (node (lf 13490004101) (lf 1026943867457142880) (lf 13490004101) (lf 13490004101)) (node (lf 9224218816401005428890) (lf 666609715362562060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 991349) (lf 10469408796)) (node (node (lf 14563860617) (lf 137998105296908) (lf 14563860617) (lf 14563860617)) (node (lf 15906480269) (lf 972868784883269670) (lf 15906480269) (lf 15906480269)) (lf 140754603163894) (lf 1144050653250650152)) (node (node (lf 1335331) (lf 1130500274499485732) (lf 1335331) (lf 1335331)) (lf 14832803997) (lf 3391803) (lf 125351439925300)) (node (node (lf 11068532859376786292748) (lf 134704670638150) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 66527500509225) (lf 3449251) (lf 9150539933640156676168))) (node (node (node (lf 112161729912964) (lf 15435907174) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115288670369) (lf 828753600833699860) (lf 106115288670369) (lf 106115288670369)) (lf 2040055) (lf 85769021243420)) (node (node (lf 50031738724379) (lf 1130488178931875862) (lf 50031738724379) (lf 50031738724379)) (node (lf 12544308436063486623812) (lf 1044931877956026416) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3449251) (lf 8265060173910305767468)) (node (node (lf 29140078370853) (lf 134701315031078) (lf 29140078370853) (lf 29140078370853)) (lf 7181492323) (lf 3457353) (lf 900822186095870010)) (node (node (lf 3154468903) (lf 138004279443560) (lf 3154468903) (lf 3154468903)) (lf 61030076801099) (lf 3441023) (lf 139651399532616)))) (node (node (node (node (lf 1597573) (lf 14227816532) (lf 1597573) (lf 1597573)) (node (lf 12550824099) (lf 747672309632122888) (lf 12550824099) (lf 12550824099)) (lf 958547) (lf 102261695397899)) (node (node (lf 14161191059) (lf 1103472077786349576) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 6494001601647080685604) (lf 1646665) (lf 1646665)) (lf 1007675) (lf 102261695397928)) (node (node (lf 86322065875085) (lf 1130491477735243802) (lf 86322065875085) (lf 86322065875085)) (node (lf 6510288969) (lf 12348932190) (lf 6510288969) (lf 6510288969)) (lf 3375389) (lf 136350985551916)) (node (node (lf 57727112241189) (lf 138000521019440) (lf 57727112241189) (lf 57727112241189)) (lf 9003074085041039229092) (lf 3408225) (lf 1116994970223198266))) (node (node (node (lf 11074117765) (lf 15033172058) (lf 11074117765) (lf 11074117765)) (node (lf 16711688377) (lf 74771488866312) (lf 16711688377) (lf 16711688377)) (lf 2007219) (lf 1026943867054456843)) (node (node (lf 954848892909928580) (lf 1103509461182251016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127557845983368) (lf 828759099599880230) (lf 127557845983368) (lf 127557845983368)) (lf 1941725) (lf 139646433181736)) (node (node (lf 6375596055) (lf 1130496975696117792) (lf 6375596055) (lf 6375596055)) (lf 1117015867454554312) (lf 3440941) (lf 1008922871206674484)) (node (node (lf 11544125602) (lf 16442245182) (lf 11544125602) (lf 11544125602)) (lf 1108013067185963174) (lf 3457387) (lf 1026926275271098432))) (node (node (node (lf 352267) (lf 9371981940512506298464) (lf 352267) (lf 352267)) (node (lf 12953559213) (lf 738667312084975628) (lf 12953559213) (lf 12953559213)) (lf 2040053) (lf 837755299711893532)) (node (node (lf 12416360585) (lf 1103469879568367636) (lf 12416360585) (lf 12416360585)) (node (lf 1843401) (lf 91266847850534) (lf 1843401) (lf 1843401)) (lf 17249067233) (lf 94565113954348)) (node (node (lf 6644129827) (lf 134701180813348) (lf 6644129827) (lf 6644129827)) (lf 8523620447) (lf 3277119) (lf 15435874356)) (node (node (lf 97318390292621) (lf 16845226054) (lf 97318390292621) (lf 97318390292621)) (lf 136904835915977) (lf 3187075) (lf 1144024264971337800))) (node (node (node (lf 385035) (lf 16643981418) (lf 385035) (lf 385035)) (node (lf 1153027620096835744) (lf 828753600967917590) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 2039929) (lf 10469851164)) (node (node (lf 102265051635858) (lf 1103473178237517846) (lf 102265051635858) (lf 102265051635858)) (node (lf 9003002018649834406036) (lf 12348604484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529) (lf 116559775957036)) (node (node (lf 125905692565667) (lf 1130522264866586662) (lf 125905692565667) (lf 125905692565667)) (lf 15369789603) (lf 3490125) (lf 9150503897146556252218)) (node (node (lf 7449468967) (lf 828747002958528520) (lf 7449468967) (lf 7449468967)) (lf 109412288176133265261609002) (lf 85767946993675) (lf 112157300310092)))) (node (node (node (node (lf 106663500726404) (lf 9150593983432754987092) (lf 106663500726404) (lf 106663500726404)) (node (lf 11363716796102272647188) (lf 792708305771692040) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 974899) (lf 109957203165195)) (node (node (lf 7748434236364146507923) (lf 1130500272620437512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57730333745223) (lf 8560036937906308562980) (lf 57730333745223) (lf 57730333745223)) (lf 208915397509228) (lf 954873077803057192)) (node (node (lf 8117414157133615939732) (lf 1130500273828397082) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66526963769429) (lf 127550731649092) (lf 66526963769429) (lf 66526963769429)) (lf 3522845) (lf 12482723892)) (node (node (lf 26940786647049) (lf 134701986332720) (lf 26940786647049) (lf 26940786647049)) (lf 1892455) (lf 3539297) (lf 9372062984415078187066))) (node (node (node (lf 188423) (lf 15435874394) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 1044909887320539144) (lf 34638576050203) (lf 34638576050203)) (lf 2023603) (lf 15435874315)) (node (node (lf 10805764245) (lf 1130491476795719692) (lf 10805764245) (lf 10805764245)) (node (lf 12175256454401242972170) (lf 101166210383910) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2089087) (lf 15301640232)) (node (node (lf 10625612834976808796176) (lf 137999447310368) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12765696389844703002650) (lf 3244337) (lf 7114276916)) (node (node (lf 1417261) (lf 16845094974) (lf 1417261) (lf 1417261)) (lf 57731273498697) (lf 3359091) (lf 1116998268758081600))) (node (node (node (lf 80999653353768227677749252) (lf 139653010145376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11732417495893935505438) (lf 101164465569804) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8523817079) (lf 105563585773596)) (node (node (lf 14563942537) (lf 1103478675661520916) (lf 14563942537) (lf 14563942537)) (node (lf 696403) (lf 1044928579421143082) (lf 696403) (lf 696403)) (lf 17248821441) (lf 837764095804915756)) (node (node (lf 15235063971) (lf 1103500666968145956) (lf 15235063971) (lf 15235063971)) (lf 193520556818520) (lf 3440961) (lf 139646433312820)) (node (node (lf 8707709976289488486564) (lf 134704670687320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128108541542600) (lf 3416479) (lf 9371954905720602493000))) (node (node (node (lf 3288473613) (lf 137999716098084) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 101165405093914) (lf 5033746499) (lf 5033746499)) (lf 1693419988130267224) (lf 864785690750451752)) (node (node (lf 12483518610) (lf 134702523662358) (lf 12483518610) (lf 12483518610)) (node (lf 6376071239) (lf 127555697705028) (lf 6376071239) (lf 6376071239)) (lf 3244301) (lf 1116987273641672748)) (node (node (lf 125355399856260) (lf 1103478677137915946) (lf 125355399856260) (lf 125355399856260)) (lf 59930162520101) (lf 3539285) (lf 1026922976333479994)) (node (node (lf 91880723694654925561987088) (lf 7969714090555602108424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315742821) (lf 327691) (lf 9150593979034708475980))))) (node (node (node (node (node (lf 548869) (lf 1144026463994724428) (lf 548869) (lf 548869)) (node (lf 1573041) (lf 738665110243147784) (lf 1573041) (lf 1573041)) (lf 7315497005) (lf 6040223755)) (node (node (lf 1543675923) (lf 1103463281693196296) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 101165807747104) (lf 55531042054213) (lf 55531042054213)) (lf 9445854497302812229816) (lf 1144008871808172072)) (node (node (lf 18143888187405) (lf 137998776221718) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375923735) (lf 127555697705030) (lf 6375923735) (lf 6375923735)) (lf 3293455) (lf 125355869110316)) (node (node (lf 88859811084653856798556166) (lf 1130522265135022122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 107598678076773038304280612) (lf 3391835) (lf 1008908578226700346))) (node (node (node (lf 1409392645) (lf 14227947604) (lf 1409392645) (lf 1409392645)) (node (lf 135252279705750) (lf 101164197117960) (lf 135252279705750) (lf 135252279705750)) (lf 811059) (lf 13690830859)) (node (node (lf 10537312403) (lf 134699301765128) (lf 10537312403) (lf 10537312403)) (node (lf 57729259970569) (lf 792723701753053220) (lf 57729259970569) (lf 57729259970569)) (lf 2105589) (lf 1008922871206674472)) (node (node (lf 2214846487) (lf 137999044624410) (lf 2214846487) (lf 2214846487)) (node (lf 136903762026697) (lf 1044953867785797706) (lf 136903762026697) (lf 136903762026697)) (lf 3162407) (lf 13422362676)) (node (node (lf 1400875) (lf 16443179076) (lf 1400875) (lf 1400875)) (lf 108203214782563847118798918) (lf 3539301) (lf 9150503900445091135552))) (node (node (node (lf 9740061023700435124228) (lf 16643981402) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1126003273486450858) (lf 6493920523659648335884) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1859763) (lf 1116978477548240924)) (node (node (lf 12416458903) (lf 1130500272888872972) (lf 12416458903) (lf 12416458903)) (node (lf 1495254455082893324) (lf 1044936279760633894) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 14093884496544902529086) (lf 868392)) (node (node (lf 123708011454621) (lf 1130496975964553252) (lf 123708011454621) (lf 123708011454621)) (lf 15101305037) (lf 3506485) (lf 15033172020)) (node (node (lf 59926672416781) (lf 134705744511044) (lf 59926672416781) (lf 59926672416781)) (lf 66527500738633) (lf 3375481) (lf 112163608428616))) (node (node (node (lf 112711552835717) (lf 1144039658134257764) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028272) (lf 76973196525580) (lf 175926223028272) (lf 175926223028272)) (lf 974951) (lf 9150503880653881835548)) (node (node (lf 972878685320413320) (lf 134700107071508) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 116562394103954) (lf 96761721421872) (lf 116562394103954) (lf 116562394103954)) (lf 3285391) (lf 105564659515436)) (node (node (lf 15235113123) (lf 1130500274633703462) (lf 15235113123) (lf 15235113123)) (lf 1859683) (lf 3162439) (lf 864793390150582330)) (node (node (lf 3288719399) (lf 7852638302) (lf 3288719399) (lf 3288719399)) (lf 61030211084363) (lf 3359103) (lf 13422641224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206723668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1532083) (lf 6494001586253917896712) (lf 1532083) (lf 1532083)) (lf 130307430383788) (lf 954865381221548043)) (node (node (lf 5570256915) (lf 1130488177992351752) (lf 5570256915) (lf 5570256915)) (node (lf 6912811079) (lf 1044923081460056096) (lf 6912811079) (lf 6912811079)) (lf 1040507) (lf 136347495333928)) (node (node (lf 1279039888305586188) (lf 137998776385558) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6510288981) (lf 1044953873154637912) (lf 6510288981) (lf 6510288981)) (lf 3162395) (lf 11543593004)) (node (node (lf 15436406946) (lf 138000520953904) (lf 15436406946) (lf 15436406946)) (lf 128108474425509) (lf 3539291) (lf 1035930175990972474))) (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (node (lf 1581241) (lf 101164197330952) (lf 1581241) (lf 1581241)) (lf 2056437) (lf 125351037190155)) (node (node (lf 14295474325) (lf 1103500665089097736) (lf 14295474325) (lf 14295474325)) (node (lf 14564270217) (lf 972867685371592740) (lf 14564270217) (lf 14564270217)) (lf 2007277) (lf 1144030862041055272)) (node (node (lf 4228112411) (lf 137999044952090) (lf 4228112411) (lf 4228112411)) (lf 15101272265) (lf 3195179) (lf 13690830900)) (node (node (lf 90068884532267570048622602) (lf 16845832286) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 135805324288167) (lf 3359083) (lf 1116998268757950528))) (node (node (node (lf 13422895236) (lf 125359358771296) (lf 13422895236) (lf 13422895236)) (node (lf 12953559227) (lf 666609716973174796) (lf 12953559227) (lf 12953559227)) (lf 958565) (lf 1116978477548339228)) (node (node (lf 14564139159) (lf 137998105427980) (lf 14564139159) (lf 14564139159)) (node (lf 129757137707148) (lf 972868784883286054) (lf 129757137707148) (lf 129757137707148)) (lf 17181958394) (lf 864785690750517292)) (node (node (lf 2885984291) (lf 134702523777060) (lf 2885984291) (lf 2885984291)) (lf 14832738461) (lf 3506491) (lf 15301640244)) (node (node (lf 11068532857727317475340) (lf 16442441798) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13282196222757367775272) (lf 3473785) (lf 9371900862525073948744))) (node (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 869298094524989600) (lf 765693306822017044) (lf 869298094524989600) (lf 869298094524989600)) (lf 17114783975) (lf 10469720092)) (node (node (lf 85231410240267290920763402) (lf 1103469879702585366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12544308436063486623764) (lf 12348588094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3514795) (lf 112161729380396)) (node (node (lf 55528357437477) (lf 137999849930790) (lf 55528357437477) (lf 55528357437477)) (lf 6913024067) (lf 3162443) (lf 109963645616186)) (node (node (lf 4228243499) (lf 5460866824533992112136) (lf 4228243499) (lf 4228243499)) (lf 61030076604459) (lf 3506559) (lf 954875278302806092)))) (node (node (node (node (lf 1335443) (lf 8412724220483030745172) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 7969741112153366380552) (lf 12550824083) (lf 12550824083)) (lf 1007735) (lf 12482723851)) (node (node (lf 10403111059) (lf 1130494775062216712) (lf 10403111059) (lf 10403111059)) (node (lf 48933166964805) (lf 828753601907441700) (lf 48933166964805) (lf 48933166964805)) (lf 2089211) (lf 12482723880)) (node (node (lf 103914386186381) (lf 1130493676758532122) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120967257) (lf 118753161953348) (lf 8120967257) (lf 8120967257)) (lf 3391773) (lf 139649520484396)) (node (node (lf 26940786663433) (lf 138000521052208) (lf 26940786663433) (lf 26940786663433)) (lf 1099005867797004452) (lf 3440993) (lf 1144016568390074426))) (node (node (node (lf 11074183301) (lf 1117015860944044122) (lf 11074183301) (lf 11074183301)) (node (lf 1531963) (lf 972852292208853000) (lf 1531963) (lf 1531963)) (lf 2056439) (lf 15033171979)) (node (node (lf 1237015) (lf 137997836992520) (lf 1237015) (lf 1237015)) (node (lf 50032947060803) (lf 792724798580326438) (lf 50032947060803) (lf 50032947060803)) (lf 1941693) (lf 123152416636968)) (node (node (lf 6375858207) (lf 1103478676466827296) (lf 6375858207) (lf 6375858207)) (lf 52232909840411) (lf 3457325) (lf 14227767348)) (node (node (lf 12483657899) (lf 16844898366) (lf 12483657899) (lf 12483657899)) (lf 135255434215590) (lf 3539307) (lf 125357211287616))) (node (node (node (lf 614411) (lf 15033253984) (lf 614411) (lf 614411)) (node (lf 12953559197) (lf 828753600296828940) (lf 12953559197) (lf 12953559197)) (lf 2007269) (lf 102265050841116)) (node (node (lf 14563844233) (lf 1130491477332590612) (lf 14563844233) (lf 14563844233)) (node (lf 15101173961) (lf 792726997872017450) (lf 15101173961) (lf 15101173961)) (lf 17249067201) (lf 11543150636)) (node (node (lf 11208532131) (lf 134701180829732) (lf 11208532131) (lf 11208532131)) (lf 8523604059) (lf 3309887) (lf 1117019159478976564)) (node (node (lf 95119232770189) (lf 138003205521482) (lf 95119232770189) (lf 95119232770189)) (lf 136904835899593) (lf 3219847) (lf 8486511190180933402696))) (node (node (node (lf 9961448981879765155846) (lf 17046683754) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1153027619828400288) (lf 101165136642070) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 13872496543863466164312) (lf 1144000075715657756)) (node (node (lf 10470252690) (lf 1130496975025029142) (lf 10470252690) (lf 10470252690)) (node (lf 1098997070630109332) (lf 12348637252) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227913) (lf 9371900847131911159852)) (node (node (lf 125905692565637) (lf 137999850127398) (lf 125905692565637) (lf 125905692565637)) (lf 15504007363) (lf 3391829) (lf 954865381624414266)) (node (node (lf 7449600047) (lf 828750301493461000) (lf 7449600047) (lf 7449600047)) (lf 109412288176133265261412394) (lf 1026906483658555403) (lf 13690945612)))) (node (node (node (node (lf 872488965) (lf 9371954912317672259668) (lf 872488965) (lf 872488965)) (node (lf 1387172460461588500) (lf 792708305905909768) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1007715) (lf 13422362631)) (node (node (lf 1220629) (lf 134702523547656) (lf 1220629) (lf 1220629)) (node (lf 48933166964745) (lf 828759099465662500) (lf 48933166964745) (lf 48933166964745)) (lf 2105595) (lf 13422362664)) (node (node (lf 8117414157133615939724) (lf 134702523695130) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 66526426865737) (lf 1044953867785797702) (lf 66526426865737) (lf 66526426865737)) (lf 3178785) (lf 105560230330420)) (node (node (lf 57727649128485) (lf 138000521216048) (lf 57727649128485) (lf 57727649128485)) (lf 61029942616135) (lf 3391845) (lf 8265042170506912530496))) (node (node (node (lf 319495) (lf 1144040757645852762) (lf 319495) (lf 319495)) (node (lf 11585104751532957909034) (lf 8560262102494514708488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2056419) (lf 868363)) (node (node (lf 10134659209) (lf 1130493675819008012) (lf 10134659209) (lf 10134659209)) (node (lf 12175328511995280900106) (lf 101166210400294) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 69826975227967) (lf 1117018059967332392)) (node (node (lf 10625756950164884652048) (lf 1130522264463933472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12765696389844702937114) (lf 3375413) (lf 737332)) (node (node (lf 26941055131685) (lf 134705744511038) (lf 26941055131685) (lf 26941055131685)) (lf 57731273498665) (lf 3391859) (lf 1144019866924957760))) (node (node (node (lf 81000833945388945089052676) (lf 9372063005305799114848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96114251527134608856825886) (lf 101164465766412) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8121147495) (lf 109961632350236)) (node (node (lf 14564139169) (lf 134702523645972) (lf 14564139169) (lf 14564139169)) (node (lf 6107603027) (lf 101166881472560) (lf 6107603027) (lf 6107603027)) (lf 1157564758855778496) (lf 102266124582956)) (node (node (lf 11476983971) (lf 1103509463061299236) (lf 11476983971) (lf 11476983971)) (lf 1585320401457315872) (lf 3506497) (lf 16643981364)) (node (node (lf 8707709976289488486540) (lf 1103509466550960216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1117020816129425608) (lf 3441021) (lf 8486529204579442917448))) (node (node (node (lf 2214731785) (lf 138000118751274) (lf 2214731785) (lf 2214731785)) (node (lf 15168323779) (lf 7969732118148251156512) (lf 15168323779) (lf 15168323779)) (lf 141303956185305) (lf 1008900880973791272)) (node (node (lf 1286173) (lf 134700241240086) (lf 1286173) (lf 1286173)) (node (lf 6376071191) (lf 12348932164) (lf 6376071191) (lf 6376071191)) (lf 3162383) (lf 1144008871808548908)) (node (node (lf 125355869642884) (lf 1130500274902138922) (lf 125355869642884) (lf 125355869642884)) (lf 59930430971973) (lf 3408215) (lf 1035930175722438714)) (node (node (lf 11215841098488869093392) (lf 8560009900915381501960) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315742797) (lf 11543085067) (lf 125358016593996))))) (node (node (node (node (node (lf 155659) (lf 136353133035596) (lf 155659) (lf 155659)) (node (lf 12886352044) (lf 738665110377365512) (lf 12886352044) (lf 12886352044)) (lf 15906676941) (lf 125351036878859)) (node (node (lf 1812111379) (lf 1130484879457419272) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 972878685319921696) (lf 55531042086981) (lf 55531042086981)) (lf 9187586568371679461560) (lf 105557411659816)) (node (node (lf 1279039888305635348) (lf 1103500666028621846) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12618104422856315781190) (lf 12348932166) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3162391) (lf 9150611975841031946284)) (node (node (lf 10847144907794660253702) (lf 138000118562858) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 107598678058756990325784612) (lf 3440987) (lf 123157785346106))) (node (node (node (lf 4630683653) (lf 1117009263874359380) (lf 4630683653) (lf 4630683653)) (node (lf 1107986675349635222) (lf 101164197134344) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 679987) (lf 116554273030155)) (node (node (lf 14295408787) (lf 134699301781512) (lf 14295408787) (lf 14295408787)) (node (lf 57730333745161) (lf 101166076166180) (lf 57730333745161) (lf 57730333745161)) (lf 2105581) (lf 116555346772008)) (node (node (lf 4228128799) (lf 137999044657178) (lf 4228128799) (lf 4228128799)) (node (lf 14564368585) (lf 7382745162) (lf 14564368585) (lf 14564368585)) (lf 3227943) (lf 954875276826345524)) (node (node (lf 58827831877675) (lf 16443179078) (lf 58827831877675) (lf 58827831877675)) (lf 108203214782563847118798886) (lf 3424615) (lf 954868681233039424))) (node (node (node (lf 9740205138888510980100) (lf 17046683738) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1126003273486450842) (lf 828743704692031500) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1728691) (lf 94568469331996)) (node (node (lf 14563942551) (lf 134702523580428) (lf 14563942551) (lf 14563942551)) (node (lf 12249124496039062568972) (lf 101166210727974) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 14093884496544902398014) (lf 16643981352)) (node (node (lf 15101075617) (lf 1103478676735262756) (lf 15101075617) (lf 15101075617)) (lf 15101304989) (lf 3522869) (lf 1117015860944044084)) (node (node (lf 59926403915789) (lf 16845226052) (lf 59926403915789) (lf 59926403915789)) (lf 66527500738601) (lf 3408249) (lf 8265096218100487585864))) (node (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (node (lf 175926223028256) (lf 1044912086746726412) (lf 175926223028256) (lf 175926223028256)) (lf 17114800375) (lf 116558702215196)) (node (node (lf 1269787) (lf 1103509461987557396) (lf 1269787) (lf 1269787)) (node (lf 1744981) (lf 972874282441408560) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 109962706092076)) (node (node (lf 8338730055520019054755) (lf 134701314981926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6913040483) (lf 3227975) (lf 105565599039546)) (node (node (lf 4228259887) (lf 16845226078) (lf 4228259887) (lf 4228259887)) (lf 61030211084331) (lf 3383707) (lf 1144024264971468872)))) (node (node (node (node (lf 1204357) (lf 1026937269984641108) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 828753600028393480) (lf 1466531) (lf 1466531)) (lf 69826438324327) (lf 102260621656075)) (node (node (lf 10403094675) (lf 1103469878763061256) (lf 10403094675) (lf 10403094675)) (node (lf 6912794691) (lf 972865486348402720) (lf 6912794691) (lf 6912794691)) (lf 1007723) (lf 139646432870440)) (node (node (lf 88521223397525) (lf 1103509462121775126) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973385289) (lf 118759604731992) (lf 5973385289) (lf 5973385289)) (lf 3195163) (lf 1116987273641803820)) (node (node (lf 26940786663461) (lf 134701986119728) (lf 26940786663461) (lf 26940786663461)) (lf 130307766132901) (lf 3318163) (lf 126456320278586))) (node (node (node (lf 11074084997) (lf 1035951066443415642) (lf 11074084997) (lf 11074084997)) (node (lf 16711688377) (lf 1044936277747367944) (lf 16711688377) (lf 16711688377)) (lf 2007267) (lf 737291)) (node (node (lf 14295408773) (lf 134699301978120) (lf 14295408773) (lf 14295408773)) (node (lf 15638012041) (lf 90164651655204) (lf 15638012041) (lf 15638012041)) (lf 2007261) (lf 7114276904)) (node (node (lf 6375596059) (lf 1130493677161185312) (lf 6375596059) (lf 6375596059)) (lf 16711950553) (lf 3260715) (lf 1117004865827602484)) (node (node (lf 90068884532267569981440010) (lf 134705745166440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 135255501365474) (lf 3391851) (lf 1144019866924826688))) (node (node (node (lf 106507) (lf 9150612004428334268512) (lf 106507) (lf 106507)) (node (lf 12685107373) (lf 666609718046916620) (lf 12685107373) (lf 12685107373)) (lf 958549) (lf 7527109337371195686940)) (node (node (lf 12416458901) (lf 1103464382010146836) (lf 12416458901) (lf 12416458901)) (node (lf 1679561) (lf 91265773912102) (lf 1679561) (lf 1679561)) (lf 17114808566) (lf 918828887084269612)) (node (node (lf 2886000675) (lf 138001058660388) (lf 2886000675) (lf 2886000675)) (lf 6510338139) (lf 3522875) (lf 1117018059967332404)) (node (node (lf 11068532859376786243596) (lf 16845094982) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 136904835916005) (lf 3506553) (lf 1008916274136957000))) (node (node (node (lf 385041) (lf 139653412798566) (lf 385041) (lf 385041)) (node (lf 1153027620096901296) (lf 101165002424340) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2089207) (lf 125354795368476)) (node (node (lf 85232590957989897410068490) (lf 1130491477466808342) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12544308434414017740820) (lf 12348604478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707) (lf 9150503889449974857772)) (node (node (lf 55528894308389) (lf 137999849963558) (lf 55528894308389) (lf 55528894308389)) (lf 15504023779) (lf 3195211) (lf 918836584605384762)) (node (node (lf 7449468971) (lf 828743704423596040) (lf 7449468971) (lf 7449468971)) (lf 58830516477995) (lf 3539327) (lf 116561923440716)))) (node (node (node (node (lf 1597587) (lf 8486511196778003169364) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703204) (lf 8560036922513145774088) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 974947) (lf 12885426187)) (node (node (lf 14161207443) (lf 1130496974085505032) (lf 14161207443) (lf 14161207443)) (node (lf 57729259987013) (lf 747687702794911780) (lf 57729259987013) (lf 57729259987013)) (lf 2056379) (lf 1116994970222805032)) (node (node (lf 6936696433977169445004) (lf 1130494776270176282) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120901705) (lf 127550328717380) (lf 8120901705) (lf 8120901705)) (lf 3440925) (lf 9372062976718496792620)) (node (node (lf 57727649128487) (lf 1103500667773452336) (lf 57727649128487) (lf 57727649128487)) (lf 1099008066820260004) (lf 3490145) (lf 136351925076026))) (node (node (node (lf 738671712145571973) (lf 125351439925338) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 34638576115755) (lf 1044909887320522760) (lf 34638576115755) (lf 34638576115755)) (lf 2023651) (lf 1144037459110920203)) (node (node (lf 1252017190627065862) (lf 1130484879725854732) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 58829979623499) (lf 7969786164642314584102) (lf 58829979623499) (lf 58829979623499)) (lf 1810621) (lf 15033172008)) (node (node (lf 1318945) (lf 1130500274231050272) (lf 1318945) (lf 1318945)) (lf 50033349713947) (lf 3522861) (lf 1117009263874179124)) (node (node (lf 102266125508770) (lf 16844931134) (lf 102266125508770) (lf 102266125508770)) (lf 1908841) (lf 3285391) (lf 126456722931776))) (node (node (node (lf 1155085) (lf 1144037459111002208) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 792710507613519884) (lf 12684992669) (lf 12684992669)) (lf 2007253) (lf 9150422815860589019164)) (node (node (lf 14564139157) (lf 1130493676355878932) (lf 14564139157) (lf 14564139157)) (node (lf 15034056904) (lf 93463454924842) (lf 15034056904) (lf 15034056904)) (lf 17249018081) (lf 1116987273641361452)) (node (node (lf 11476967587) (lf 137999715713060) (lf 11476967587) (lf 11476967587)) (lf 1843297) (lf 3375425) (lf 868404)) (node (node (lf 130303739125901) (lf 16845094986) (lf 130303739125901) (lf 130303739125901)) (lf 1117020816129425608) (lf 3375485) (lf 123158724870216))) (node (node (node (lf 1140957193) (lf 1144050653250650218) (lf 1140957193) (lf 1140957193)) (node (lf 9445602263833815416992) (lf 1044936278686892054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1693419988264583272) (lf 136349911810076)) (node (node (lf 12483526811) (lf 1103478675795738646) (lf 12483526811) (lf 12483526811)) (node (lf 1098999269653364884) (lf 118759604551748) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178765) (lf 94565114265644)) (node (node (lf 94569074278532) (lf 1130531060959739942) (lf 94569074278532) (lf 94569074278532)) (lf 15504007331) (lf 3424597) (lf 116560715481146)) (node (node (lf 1450033) (lf 720650711733633032) (lf 1450033) (lf 1450033)) (lf 109412288167125515646877738) (lf 10469212167) (lf 1008918473831350348)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (node (lf 12416508055) (lf 7969786148149640167432) (lf 12416508055) (lf 12416508055)) (lf 1007699) (lf 13422362635)) (node (node (lf 46732801122323) (lf 138001058430984) (lf 46732801122323) (lf 46732801122323)) (node (lf 57729259986953) (lf 792723699068698660) (lf 57729259986953) (lf 57729259986953)) (lf 2056429) (lf 954875276826345512)) (node (node (lf 8117414155484147122316) (lf 138001058578458) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66526963769417) (lf 127550328913990) (lf 66526963769417) (lf 66526963769417)) (lf 3211553) (lf 12885426228)) (node (node (lf 57727112224777) (lf 1103509463866605616) (lf 57727112224777) (lf 57727112224777)) (lf 61029942616103) (lf 3424613) (lf 109964048269376))) (node (node (node (lf 581639) (lf 868442) (lf 581639) (lf 581639)) (node (lf 11585104751532957909018) (lf 5534689831825006821388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2056403) (lf 16643981323)) (node (node (lf 12416376981) (lf 1130496974353940492) (lf 12416376981) (lf 12416376981)) (node (lf 12175328519691862294538) (lf 101166210433062) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 69826975096895) (lf 1144039658134208552)) (node (node (lf 10625756967207516225552) (lf 137999447474208) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12765696388194831515674) (lf 3391797) (lf 136347495645236)) (node (node (lf 26941055131661) (lf 16845226046) (lf 26941055131661) (lf 26941055131661)) (lf 66527500755017) (lf 3424627) (lf 136352327729216))) (node (node (node (lf 81000834017446539126980612) (lf 126459138850916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11732696719070832476190) (lf 101164465897484) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 991351) (lf 7822338307344378200092)) (node (node (lf 14564139145) (lf 138001058529300) (lf 14564139145) (lf 14564139145)) (node (lf 745555) (lf 101166881488944) (lf 745555) (lf 745555)) (lf 3162371) (lf 9150422824656682041388)) (node (node (lf 12013854883) (lf 90167806115876) (lf 12013854883) (lf 12013854883)) (lf 193520556818464) (lf 3522881) (lf 17046683700)) (node (node (lf 8707709974640019669132) (lf 1044953869060997208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136355080093896) (lf 3473789) (lf 125357748158536))) (node (node (node (lf 3288473609) (lf 16845283422) (lf 3288473609) (lf 3288473609)) (node (lf 55531042021443) (lf 828753601639006240) (lf 55531042021443) (lf 55531042021443)) (lf 136904835801273) (lf 94565113888808)) (node (node (lf 18143888236565) (lf 137998776123414) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973270551) (lf 12348637254) (lf 5973270551) (lf 5973270551)) (lf 3211535) (lf 1008900881645305900)) (node (node (lf 1368103) (lf 138000118300714) (lf 1368103) (lf 1368103)) (lf 57731139018789) (lf 3424599) (lf 102261695660090)) (node (node (lf 11215908654132681342992) (lf 6125057697579801018376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7315742765) (lf 102258474123275) (lf 126457528238156))))) (node (node (node (node (node (lf 548883) (lf 139651667968076) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 7969732104954111623176) (lf 1466419) (lf 1466419)) (lf 15906676909) (lf 425995)) (node (node (lf 1812127763) (lf 1103464381204840456) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021381) (lf 101165807943712) (lf 55531042021381) (lf 55531042021381)) (lf 9445854496202495295672) (lf 123151745187880)) (node (node (lf 1279039888305635340) (lf 1130522263792844822) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12618104422856315781142) (lf 12348801098) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3227927) (lf 9371972904725949218860)) (node (node (lf 10847144907794593103878) (lf 138000118693930) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 107598678076771388835266596) (lf 3473755) (lf 1026922976736215098))) (node (node (node (lf 4630814725) (lf 1144030862041235540) (lf 4630814725) (lf 4630814725)) (node (lf 135252279607446) (lf 101164197167112) (lf 135252279607446) (lf 135252279607446)) (lf 111830139851395718072385586) (lf 14227767307)) (node (node (lf 117108525670547) (lf 137997836664840) (lf 117108525670547) (lf 117108525670547)) (node (lf 12101532535098123534404) (lf 101166076182564) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2105565) (lf 14227767336)) (node (node (lf 6375612447) (lf 1130522264061280282) (lf 6375612447) (lf 6375612447)) (node (lf 16711885013) (lf 127550731649098) (lf 16711885013) (lf 16711885013)) (lf 3309863) (lf 112156226453556)) (node (node (lf 90067113590792198824411146) (lf 16845832266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 108203214755541699262988326) (lf 3457383) (lf 116561118134336))) (node (node (node (lf 79791760605864921497911300) (lf 1144050653250650202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1126003273486385306) (lf 666609715228344332) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9224480056518695862450) (lf 85769020932124)) (node (node (lf 12416376969) (lf 137998105133068) (lf 12416376969) (lf 12416376969)) (node (lf 14832738445) (lf 91264163282982) (lf 14832738445) (lf 14832738445)) (lf 140754603163894) (lf 17046683688)) (node (node (lf 123158188531868) (lf 792723702625468452) (lf 123158188531868) (lf 123158188531868)) (lf 14832804045) (lf 3359035) (lf 1144037459110920244)) (node (node (lf 11068532859376786292772) (lf 16844931142) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 57731139051561) (lf 3424633) (lf 116561655005256))) (node (node (node (lf 94568470126724) (lf 139653278580836) (lf 94568470126724) (lf 94568470126724)) (node (lf 175926222913568) (lf 7969732111551181389844) (lf 175926222913568) (lf 175926222913568)) (lf 16712130791) (lf 1026906483659063324)) (node (node (lf 50029725442067) (lf 1130531059751780372) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933972254741) (lf 972874282441424944) (lf 48933972254741) (lf 48933972254741)) (lf 3416479) (lf 7822338316140471222316)) (node (node (lf 1351717) (lf 137999849865254) (lf 1351717) (lf 1351717)) (lf 7181475939) (lf 3293511) (lf 9150449853951027707962)) (node (node (lf 7449485359) (lf 127551201460328) (lf 7449485359) (lf 7449485359)) (lf 59930564976683) (lf 3408255) (lf 136352864600136)))) (node (node (node (node (lf 1335429) (lf 116555346821204) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 747672309497905160) (lf 1466515) (lf 1466515)) (lf 958563) (lf 1026922976333217803)) (node (node (lf 12013707411) (lf 1130491476527284232) (lf 12013707411) (lf 12013707411)) (node (lf 12027736542807803314182) (lf 1044923081460072480) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1007707) (lf 102260621656104)) (node (node (lf 88521223397517) (lf 137998776516630) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120901717) (lf 127555697705054) (lf 8120901717) (lf 8120901717)) (lf 3293467) (lf 1144008871808679980)) (node (node (lf 22542605918217) (lf 134701986136112) (lf 22542605918217) (lf 22542605918217)) (lf 1099008067021611234) (lf 3375457) (lf 12483117114))) (node (node (node (lf 10000375941) (lf 123152416637018) (lf 10000375941) (lf 10000375941)) (node (lf 2039993) (lf 101164197462024) (lf 2039993) (lf 2039993)) (lf 2007251) (lf 139646433181707)) (node (node (lf 117108525670533) (lf 137997836861448) (lf 117108525670533) (lf 117108525670533)) (node (lf 128107668906121) (lf 1044925280886259748) (lf 128107668906121) (lf 128107668906121)) (lf 2007229) (lf 737320)) (node (node (lf 4228112407) (lf 1103473178908606496) (lf 4228112407) (lf 4228112407)) (lf 16711885001) (lf 3391789) (lf 116554273030196)) (node (node (lf 102815948431523) (lf 12348989550) (lf 102815948431523) (lf 102815948431523)) (lf 1108013067185963174) (lf 3441003) (lf 9150593972437638709312))) (node (node (node (lf 221195) (lf 126458870415456) (lf 221195) (lf 221195)) (node (lf 12685107357) (lf 675616914885754892) (lf 12685107357) (lf 12685107357)) (lf 958517) (lf 837755298638151708)) (node (node (lf 14563942549) (lf 1130488178797658132) (lf 14563942549) (lf 14563942549)) (node (lf 1843405) (lf 1044926379995152422) (lf 1843405) (lf 1843405)) (lf 17249067257) (lf 1008900880973856812)) (node (node (lf 3422904355) (lf 137999715647524) (lf 3422904355) (lf 3422904355)) (lf 69825498701915) (lf 3244351) (lf 1144039658134208564)) (node (node (lf 97318390292645) (lf 134705744511046) (lf 97318390292645) (lf 97318390292645)) (lf 128108608659657) (lf 3539321) (lf 13422510152))) (node (node (node (lf 253963) (lf 9372063008604333998182) (lf 253963) (lf 253963)) (node (lf 1153027620096901280) (lf 101165002440724) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 2023655) (lf 126454307012636)) (node (node (lf 102814874558611) (lf 1130493676490096662) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098999269854716114) (lf 118759604551742) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3178761) (lf 954857686116761644)) (node (node (lf 55528894341157) (lf 1103500667102363686) (lf 55528894341157) (lf 55528894341157)) (lf 15369789635) (lf 3457357) (lf 112162668904506)) (node (node (lf 4228243495) (lf 828744803935240200) (lf 4228243495) (lf 4228243495)) (lf 109412288176133265261609034) (lf 900805692213133323) (lf 9150539935839179931724)))) (node (node (node (node (lf 1597603) (lf 123159530176596) (lf 1597603) (lf 1597603)) (node (lf 1387172460461703188) (lf 828759097586614280) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 974931) (lf 1144019866924613643)) (node (node (lf 14161240211) (lf 1103478674856214536) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 7969741127546529169444) (lf 40136939708425) (lf 40136939708425)) (lf 1007725) (lf 12885426216)) (node (node (lf 8117288054694580748428) (lf 1130496975293464602) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 53332287332425) (lf 1044953867785797700) (lf 53332287332425) (lf 53332287332425)) (lf 3490077) (lf 102261695397940)) (node (node (lf 57727112241161) (lf 1130522265537675312) (lf 57727112241161) (lf 57727112241161)) (lf 1099008067021611172) (lf 3514795) (lf 139650460008506))) (node (node (node (lf 73735) (lf 15301640282) (lf 73735) (lf 73735)) (node (lf 34638576115739) (lf 972852292208869384) (lf 34638576115739) (lf 34638576115739)) (lf 2023635) (lf 15301640203)) (node (node (lf 1237139) (lf 1130488178260787212) (lf 1237139) (lf 1237139)) (node (lf 58829979607107) (lf 8560081975002093977638) (lf 58829979607107) (lf 58829979607107)) (lf 9445858999802391134396) (lf 1117015860944044072)) (node (node (lf 53330676293661) (lf 137999447212064) (lf 53330676293661) (lf 53330676293661)) (lf 12765696389844703002698) (lf 3178801) (lf 1144030862041055284)) (node (node (lf 12483649698) (lf 138003205521470) (lf 12483649698) (lf 12483649698)) (lf 66527500755045) (lf 3482023) (lf 12885770304))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (node (lf 69823350956091) (lf 101164465553420) (lf 69823350956091) (lf 69823350956091)) (lf 2023543) (lf 864776897476165660)) (node (node (lf 12416458889) (lf 1103473178103300116) (lf 12416458889) (lf 12416458889)) (node (lf 1728595) (lf 972870983906574378) (lf 1728595) (lf 1728595)) (lf 17249018049) (lf 1144008871808237612)) (node (node (lf 12013838499) (lf 137999715745828) (lf 12013838499) (lf 12013838499)) (lf 53332690018337) (lf 3408193) (lf 136347495776308)) (node (node (lf 97318390243469) (lf 16845226058) (lf 97318390243469) (lf 97318390243469)) (lf 136355080093924) (lf 3391869) (lf 9150593976835685220424))) (node (node (node (lf 2214731789) (lf 139654620758136) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 101165405077530) (lf 4765294659) (lf 4765294659)) (lf 1693419988264583256) (lf 139648446742556)) (node (node (lf 102265051635858) (lf 1130500273559961622) (lf 102265051635858) (lf 102265051635858)) (node (lf 1098999269854716052) (lf 12348801092) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3195149) (lf 11543461932)) (node (node (lf 125355869642914) (lf 137999850258470) (lf 125355869642914) (lf 125355869642914)) (lf 1876069) (lf 3490133) (lf 1008908577555562554)) (node (node (lf 35737416605737) (lf 720650711867850760) (lf 35737416605737) (lf 35737416605737)) (lf 1941613) (lf 10469212171) (lf 123158993305676)))) (node (node (node (node (lf 2483101701) (lf 9150611997831264501844) (lf 2483101701) (lf 2483101701)) (node (lf 101167016493206) (lf 8560081958509419560968) (lf 101167016493206) (lf 101167016493206)) (lf 1007667) (lf 112156226453515)) (node (node (lf 46732801187861) (lf 134699301715976) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333745221) (lf 7969786163542802956324) (lf 57730333745221) (lf 57730333745221)) (lf 2056413) (lf 13690830888)) (node (node (lf 8117414157133615890572) (lf 137999044558874) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 123709622493385) (lf 7382745158) (lf 123709622493385) (lf 123709622493385)) (lf 3244321) (lf 1116998268757737524)) (node (node (lf 57727649128457) (lf 138000521347120) (lf 57727649128457) (lf 57727649128457)) (lf 57731273252903) (lf 3457381) (lf 9150485886046581620800))) (node (node (node (lf 1122313) (lf 136347495776346) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957843482) (lf 5903624713299868942348) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056371) (lf 17046683659)) (node (node (lf 14563860629) (lf 1103478675124649996) (lf 14563860629) (lf 14563860629)) (node (lf 1679437) (lf 972878685722574886) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 15435874344)) (node (node (lf 12953329821) (lf 1103509462792863776) (lf 12953329821) (lf 12953329821)) (lf 104576584825607806998102042) (lf 3424565) (lf 139646433181748)) (node (node (lf 24741897609229) (lf 16442245188) (lf 24741897609229) (lf 24741897609229)) (lf 66527500754985) (lf 3506547) (lf 139650862661696))) (node (node (node (lf 95118293049477) (lf 15301689444) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581121) (lf 76970780508172) (lf 1581121) (lf 1581121)) (lf 8523800679) (lf 918820093004709916)) (node (node (lf 828750302433935496) (lf 134700107022356) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14295916739) (lf 972878686393663536) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 8412580083304722071596)) (node (node (lf 15235080355) (lf 137999716040740) (lf 15235080355) (lf 15235080355)) (lf 193520556769312) (lf 3547567) (lf 1144050653250650164)) (node (node (lf 8707709976289488437388) (lf 134705744511070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 136355080077512) (lf 3506557) (lf 9150611991234194735176))) (node (node (node (lf 3288604689) (lf 16845283438) (lf 3288604689) (lf 3288604689)) (node (lf 46734412161093) (lf 765699902549606432) (lf 46734412161093) (lf 46734412161093)) (lf 9445854497302812360920) (lf 11543085096)) (node (node (lf 18143888236557) (lf 134700241305622) (lf 18143888236557) (lf 18143888236557)) (node (lf 6376022087) (lf 118759604551750) (lf 6376022087) (lf 6376022087)) (lf 3244303) (lf 123156845821996)) (node (node (lf 56627600613411) (lf 138000118366250) (lf 56627600613411) (lf 56627600613411)) (lf 59930162274341) (lf 3490135) (lf 12482986042)) (node (node (lf 12886352044) (lf 6493992579054663139336) (lf 12886352044) (lf 12886352044)) (lf 7315693645) (lf 109955995041803) (lf 13691076684))))))
set_option maxRecDepth 524288 in
private def p20934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12543dc87910a13095c28445378d8606742278087087a147c5f885c70b9215640b6819902ce08ac215843b093a125429b826304ae0e543c34537885610ec24e83950f61147e043803f087a08bc115817b0d86124c24a87930f761d6443a844f0412147c29b8217042a026c0cc819d01c2099c184855d08f2157c2e745378a3e12243618087007e10f424984950f2608ac3dd8759045e21d42848209089e05ec250849d0a8a14ec29f855f0bca17242e785470ab2090413381a303ea067c0fb847917d60c240ed80f701c1147e24486c3010e10f424984950f2608ac3dd8759045e21d4284817b087e10cc114817d0412113c215843b093a098428f82150a8216dc29481a1076a0f141c788628a3f12243618087007e10f424984950f2608ac3dd8759045e21d4284817b0412128424e8167033a05a45f5851f0bca151c12081a30a5b080c0ec451f889e14ec2e1821708f2026c18480e08a13082445e823d03322f9221ec17b03fb10fc21982228353179c0a5c5d90a9104a601b807b024604e405a8bc50a3d021e04388cf123a035405e88e9124e0bec49440878136247411581290186035c06d88e91116249c01c801d123e04bc04385050ba213bc0a582031231052e03e804505422482094c9110252049448f412982522464250849f0136046448e822b03fa03fc5fd8913123e10f410e88e9177607fc01c8087122e2f040dc850903d6052c2da81a8887b2474361891517d2063c063888a835314b40d441fd8912124c24a86470cae19cc328820904ae2f9a094c4a1093e026c08c8911123a08ac09485370cad04a6488849f01362474115842b087a04a417881fd0a6f098448f41fd8f4a1c6a094c09b01fe244403f891d0d86032c06e88e90252222c01c80870332064c2828913122a174401881530a6e247c0ba81e504c206e40fe47a5813e1e925fdc1d70a452fe65aa855897ef11d45fac4990b8a17642eb4bf3817209ba275c4eb0aed2dc65b8835a97e3116423a4bef8bce160e2ec858297db0d4c39c4b558b92171a4f0c91f02f623f22bfc57f0b2e17aa2b9c5d90ae51e2e2278209042d1e0e24a8b550efa1e443c187870f160d3c1db89e097d7124c24a86d90e1e095c3704be9887e10cc1144be7847a2f961318b919722151a5f1c46106a213125edc20904292f5624a81b291a7068c134810f1176230c0df894889cf139c24c40f7892a023408880f68bc717942f18b9a9173245c1f5892489d313a444548b582a605d207fc8b901fe22d407e88b681ff040c07f88ce9173234c4888101117122f6227820917a904a609488e9024223b2043c0b5010e020c46748bb97b622ec45e4be18b8214925efc0b511e52f7603e807911012f6e0e081bd12852f6628f84f38b8213ca5e6c03b03262f325ebc03901692f5610a815f04792f4e2f2854697a301fc03e888e979f113c10a8b9908e904a60918129122122ee0dd88ba979b00740214bab8a7a08525a5c5d309ed07ee5d581fa8acf109c24c8b4b0b71149e27684c48a4700c403344e58052019a26fc4a1093e00a4015811c8007148c29384df09ca13bc2b38002979713fc03940038006011a5e4c149036d2f1e00981b6926b043c49a4bc58b82141a5e1c5070b8213fa271c4e30a01000e001828e9783013c0288916977f17442824bbd82da1b4a5ddc4951773056c0db44e389c6142405a4bad975a148a087c10f17652ede2e885228ac717442b14bb58a3604ea5d4c13900e62ea428d4bb3892a03d25d8c4df09de010a5d7c505175b174427745ad8bb216b2281c52700e61394281417b892a2eb20bbc177001e05ea5d6c09301f12eae03985371753174427d4ba7967211ca5d2c011002e05d2276c5e309da17562ea84989747127421d842b071d2e8624f843d08560bba5cfc49501f1130e22c84c2970b11541a382ee82bf2e142a3415d82ba057c22344eb89d617325cec0e902092e6e22c8b8896fb2df42a34b998b8a2e5e2ec853c971b118c145830486bb12641ae8b8d0bad2e56234845109ae08b42414b9382b200625c8c4ed0aa92e3e1ac8573171b17642c84b8b826a02ac08c4b89891613125c3c5e3170b179429d4b83842e2d8624c8b610a7d2e0622484768b7b16f421345758b9215d22c0c5810bca1442263c49308ca131a5bfc5e50b012df62f285c296f714545bcc5c90a7d2dde12984b696eb11cc5b9c35916e3171c2e4859296df114c1c784b105dd2db6267848096d7113418682d905d1092624a824d04912da624a824896cf124c2698b6584a212da1c4c44b07122d8e24c859d16c317242ed415982ae05642234b5f8e2209343ca4b5d88ce12125adc34f06b92d66156804a890f11442434b5788a211942414b55892612543c94b2f84d2080a274c8a9066622ba273c5db09d214fc2eb84e70b8a2cba5a9c34b04aa12da5a8c34b096d2d3e24782b507f60cdc5a6c4990b022d2e2f285d487e7123c1fd82b507e52d26224847507062d1e2e2859b8bb2166a5a2c48f08062d0e0e38b41893214cc2db85dc885f10f42178409167f0d0c25b4b3d891e0ad419e4b3b8122025c08c44c388ea130c59cc5c3166f17942f14b35812e03ca599c313061e205a598c2df05c20062597c47708320852596c3fd0d852cae247834d05ba0cda3cdc313062a1e6a3cfc7af06221e7a239c44908e5) (ReplayFast.packedGroup 6 0x261c045804f006e022402e853f00e613f42e9856d000e12242498495029e260425f827905720c0417f878110820fec11b83e90acd04ae04581ef086610ec1d9800703f60174027803700e613ec2e884ef03e1022602e899100ba262c095804f006e267c0f9807309fa174c2b6800705662eec4bd8089029d0af61d981fa84b308e412c42b3886610ec1d984931316258c4cf899b04b712fc1d0883a84b3001c24a877e83f7124c422883d081a20e2044c98b034e267a02ec08b00ba02245dd800703db25fc0dac9d1136627340d3c493092a08e425f878080bb02245dd804f006e017412c807309fa174c2b680891776053a02ec0891776001c027803704b201cc27e85d30ada01744be812d937a04b44da405d809e00dc0398089000e124c24a805d04721e040d384bf138901760448bbb000e1224249849500ba21ec25f878110820c0417f8981046e0fa41f18566829f001c02789e5130a2754096c279057903b624984950f020d443bb408b825604b44dc40898112259c003843b086626cc1d989bd074220e2044c1ef036a001c21d843309260ecc044897312ee12fc41d82f905160e6c4b887d1055225d2044c12b009e00dc03984ff0b8214940038493092a02241d0877b107608e425f89851792061a044c12b009e00dc03984fd0ba614340038489092612544f2887f00ba053c11c877d0f0203b41f383ed097a022c0448566836b001c2498495139a25ac4e884bf0f0208e44bf847712aa063c35841b3927204a448141ad930e1414465418184720fac3c740e7806e0e840c7850280bb13ec2e884ef130e2eec4bb85370a3d001e0f689e513aa001c03e8075133623244dc8505130a0fac11c84950f1d001e0f689d5137207b44f2804f006e04ac0f9807309fa174c286852b0ada01745dd8007130901760f689e5009e04ac01b81f300e613f42e9852b12e601744c283eb047205340d6405d83da25cc4f2804f025600dc0f9807300ba266c0c981f300e613fc2e08525092a07ec0dc81b50292060202ec4fd0ba6138427d85d109ea07b40278037092a14140d981b7119206e40a4801b00ba016415980e7001507c601b897713a2267c4e2819300420a5c023405d803601720f6c33313ae07c44c081ed025a013c01b825b00e601ec03e89391326080c13489a684b70ccc0f88981136a053e28085b50aa2271c4eb81ed025a08e425f825b029e097c101899304c224e406189a683e30ccc0f8807d00ea264c28288c683e30ccc4eb812d009e00dc24a8bbb036e25b40aa81f112ae01cc0c7801f176213ea25dc07d00ea230a15dc07309fe13cc02341ff93ca0c0c48741ab83fe26e20a7c9d713aa12fc2c6400784721224249849507d60ccc19a80070f2606ac0d682bb10fa12ec0a7425982a225f40f689bc83ff0c0c47e41a7806e01cc28085b50aa213fc2e0856509fa174c295829704ee0a3c1cc818b0292069c0ff82588b1b124c24a878106660c0c481455381c2142645c892a857b0fac15e42b791e607ae181898482a307ac284414f82a2053c2018566800f07ac11c8007001203b415b81ac8a9313ec039453f83c207944be41ef83de07c40f9896683df25dc0f789bc8a07140c0c1453d8bb216ec2134537806e063c00f80428a5313cc29c451f930e11dc4af41e183d607844c5450f87d62752284c1f3130d07fe12f81b903fd11de0aa847689f304ac02784f88a0b12540e881b289f3096407585530b1a143a0e9c03103a605540ba44c589fa01ca23bc495039e06d211acbd9027107f601988b4834300dc03a8059008a13cc27c417d85ba0d3419c40e1810e038432b817d0a3e2e8c0bc417d810e07f4262823502fa14fc2248495076a03dc2e285d90a7a1d545ed878e82fb05ec250843f086612740878537044503de2248bf081c308d404380e1173e043c009854881c307f443c808702f623bc11a84c50d8600dc01f84a1087e10cc24e853f125a116403d8123045205f45dd81dd03b203dc0fa80e111aa0c2400e808308ee02d42e585050b6e174429484ef03420f240224235898a07f404386c30ce6142421e822b17aa250c43c8495129e2fac0ff8949033e07dc5f887630e36171411a85d91755142633981fd129a021c29f849501ea13143618489045e04fc3dc87910a121d5a339c0870a3e05d432bc17b087e10cc0a982288b8f07dc133451f892a003407c44c5810e147c087849303fa05ec21f8433098a1c3c11184a1087e10cc24e853784522eec59781da898b2e7c0068013021e05ec21f843303722f540ba88bb1292088c11581fe83fb021c361849302ce07f428f8b9f021e004c2a4875902d21c3a0fec4c508921b0c0ce8199010e12545f885c70b9215640fe8537087a08ac38b871b0c8f095c13141fd8d860674262844917e2171c2e485590332059c043817b026a07f45cf810f002615245ea864702d2099c38d88d304d225ea323c08702ce043c5cf80130a921254361817b03fa122436886d90a1208ac37044c58d8606640b3808702f6122424984950a7e04d45cf810f002607f426281690a921c3c36c870d0a1208b437045498942127424a8547836e0772262c489092612543ac87570e2e2fb4116871b04ce095c2ab855d0bb2157c2a485ed047a1064262453f810e14fc21e822f0ead14fe28f8087087a08bc11586c30912)) (q (ReplayFast.packedGroup 6 0x122c260423b892208ea19ec48f06790ce6247833884831244120423f892208fa11ec491047911e6224847885d31134174438188960e021c1c44b070511de2e485bc887b17242d244338b9215f2215c5c90b3909ae2ec826a884f176429743ed8bb2144a1f5c5d10a91002e2e8800a87d317442b543e78abe15721cbc55f0a990e562af85448727157c29a43918abe14621c7c5970b290d5e2cb8588866b165c2bb43018b2e15c217bc5970a2d0bd62db85b085e716dc2d342f18b6e15ba177c5b70ad10af62db859e8243179409042b78bca16aa159c5b50a4109e62f0849884e7177c24c426b8bae126212dc5dd093109662ed8498848f16fc21341218b72109a005c4dd001503fe03d803701fd03ae09080ea848b113c5ed417d891e05f2121c48b17c508e62288b6c846f11445ae423588a60e420ffc493099907ee24984ca83e3125412241ef892613220f6c45108fd07ae22a82f083c3114c1c741b588a60e5a0d9c453072506b622983948357115417b41a788aa0bca0c0c45505dd05ee22a82f4829f1144240413d88a21212097c451090504b624a8246822f1254121411589a212da087c405096d04361b7827a81ff08d402140eb809e021407e80ea81db16dc29940e7822e12d408a40b588120762045cbc50a9d01d613984a904d501ce2e8850a805700ac21e80e70056001c03980d7115222840298bb3021a03ec087817b000e22644448bdd110222140f28039025e008c03a805909ee174c2624075800e06e40de8bd5112901ce0038073114203744db802b01ca278417e89b280e700ac0038073115203744e9817b12060bec4ea407381ce01d45dd808b005602d406e807301da24ec17d893c81db00ac5d980fb01ce2eec0458073025e00e402980ed00fe09845d440ed81ce265c17d899a80e7014c0738bbb011600ac0bd8073007a240205ac17b000e22645e88889111e04bc130800702f6222401c8053176603ec5d4407382f623b447b812500fe098403984fb0ba2146c09e890706ae242a041c0830169039e015817b087e10cc11180878456080a040c007113901d60d3802a80bb05b45a4402b80ea2eec02e8081134202040a7802a810300ac21f8433010201d45dd8007115204b445940818182035c111402b805626d403a8bbb12fa26f41f580071142128424f84950f1e20f407489a1010219c2015c49b0942060413880751776125401589931272260413080ec805701d40c0849b094209c40738087047200ac5dd842b087610cc24e804b055a0aac1d6838f01fd04a60a9817881ff10cc24d842b08fe08e424f812906c21e0c0d683eb04c22502073c49b094209c45dd8987177625ec4988261130a124c19980e68057127c24e8495005600a426f80ff0596193c32882b50c99021e5dd80868303080c250849b02a308ac137414f800e035c4504149805a012a098c3350acd04b6003849503022252094c4950ec21d8c19983eb13c903b611c876481cf12fc3d640e18a0201ca044c0c70451021e0038495112a226444784e904720222040c0d1023101d604089b30356001c03a88a0810310fc219822900ea10cc21d83b3000e124c44988b3114e13a412d88ae80eb10fc21980c7044101762848086800f01744da800700ba038403a8967177625f41f589bc80eb001c02e89e100ea04c44dc407580ea01744c58007123e125407c808d11c204a45e684ef0ba213ec0f18053006e01ca02ec00701c201745dd80e702f6053c02e8bbb01ce125407c808100ea04a40bd8151006e03b4481898100a201cc01b84e281db01745dd80e7092a03e40408075025205ec0a8812d006e014c039800701c22eec01b84ff0b82141c4e883eb17bd0176003805d03de01d4096814902f604a424a80f9002602040764149800e248a096c149177604b209cc261027104b6073817b000e03840d9812d03d60fac0ff412d825a243a0d9c903060627520d6c99312f60fac4cf414980ea069c0a440ed892a06dc0764149886610ec1d98007125624541d080071232064c2498929097e1b02094c07b00fa24d425d408b83c214fc4bd4075800e038403a89bd01160fac4da408b811601d603a8bbb01ce05ec24a80f901022ecc07d843f0866088c00380e1165e080c12f814902520fac0d94129921e04a44a0414991e604a449840e7800e154a03ac00701c2125403a89d1124603e400981b712fe0fac4e34075800e01740f7843f086601d40bd822880eb001c07084951256245449288b900a611dc28281b7122622dc0a4807501cd03b600380e1006e03b4028807309fe170428381ad07d602d448141ad806e02d448740ed806e03b4029807317862f7a0d3c17b17d1053e097890f120604b61f588f28257158c277408b800e125448f808b12f903b60038495124a2604045cbc701f101760978133121605ec494400780ba001c4d9807b035626e449b80c505f226da003c0070116125411c877d01da069c28740ed800e12544f2868f00ba001c24a80410ed20b44076408b800e017403e808b12f62eec15989908117001c02e807b01162eec49881ed056e261406282f91305022e02e8075035a001c21d843305790226130876080bb001c0a781b5029e022c0278037011201740958bbb0a7e01cc27e85d30ada001c0968259029f04ac5dd800703da04ac5dd887b12fa) (q (ReplayFast.packedGroup 6 0x86a4a4c26b0b8a03da290c48d0a41250e245826b0b8a1d8a4a0c44b125924f609b8104927704dc3de49398ce20fe4336493787f2212a496c48d07f224b249ac2eb1263109410b492d86ce1482495c48b08b213ea48acbf508f11c5e248848d0e2d234e245848d0eb122ee18984fa8b131d2c1fc8754827701dc09d433f87f22452152c8bb054901661db85888047008c02c41a185ba0cfa00dc01b03410fd622483f48bbb0d042ee46578046234a147c3f9051d020e1188656807300e40414929849607c2480c3a9120100a6014804a898f133c263450588420cf2270c04f00a213fa076c63b0c0e113c270848d07ee17ec12d804d00a203b40e581690bf1138624683f7080e18dc28284e0924f07d4138492582de072a491c17b1243026c10d491f8416088248ec013001a05e20a6c445044900265d7804480070024001403b829a00ea48cc4d103dd245e01980b0922b0a1414749139226217c1ff87fe92270fec1fc87fa92230d040f5486f88c61174230886e8fbf11bc1b683ac8fb7027c29b457d8fbe15f43ed490f80522d62485c3750031241e22c8ba708fd23560ad81b0910b22140c988d4920704fc12984d304dd240621a842d087611040aec15d031523f61ff838091ef0d2c08f48f385b60ba2477c5730b220d7a476c47f16722e0209dc023027523a60ba81ac91c30a8c4df48d5831e2a72469c10300ee016a09dc1030275233e0f088cb888205ea464c36d03c1231e1ca821a918711745c048bd88ea2e6410b429985320a7c51842a5917a2c4c1528b14917b0a841518b1a91770a5c14e829b162d15de2bb80f6917328e41498a34916f229414988a28bbf177c3c548b58832085a459c36707f20e0a457c36d04691eee3dd8a1491530f7c1ee836d0359229e5cb821a91430d1c0bd489d88b211fa44cc257173522562e285e3972e08522cac5e308f104ae2b9859480130024000812a8473119411c4893826a037a447c2d9171919ce234822d0ce5222e20384b691130b6417444c384ee130a442ca9503322aca440c18d031e287243fc541042921f643e8acf159a0e6c568487d90fa2c741ce8b1e90fb0e7c1d08b2890f72c041d08b1090f30f9c2f647bb831a287a2a9c2550aa51ec60c9818f15350ec61b683b08f5b064c56e40038006060a3d2c20b0f3f09340f8479b8022005c3c9cb31034d07a61278b50807707a401d479185ea161a2c0c24b0ab9041e2c081068f0f125412584b68ed30ffc3b4478389b22d923bdc423043116e61b38380882f105c20c85b88eef11b42da476985020f0c1c0476388b211ca292c2830a4917961b685e48ec30d3c19b46b184aa102403281da8baf113c2eb468f941a2ae414b8aba8ce7135c0a7465789ae0c9c097465188ca1936196812e8bcb0f3c0f045bd87f616f22b6c56d06b507260fa81c88bc717145cb878a8bc3085c2efc3950b9e2e022eec31f0301176e1c18541857a15022eccb790489175e5b082448ba717142e8cb97048917261b383828b830ad419b45bf85b60baa2dec367034a16ee15a83f08b730bac10b85b7872a15e22dac4d303dd16c612d82bd070116ae28283ee8b3b0e542ce45a784122e0a2d2c34f0671167e09f826e89d713ac175452f8a5e0ba22cec5cf08e90c160ad818a838b1054210830482c7113c5cb826b038a086a0b0c16102c6111a2cbc5830b2b16441ad458d82a6062a2c4c3c30fc115f61de83b70fb915de2f185c28ae32d1c23a428f86ce0a3a2b7cbef067115b61c782728ad70dcc2b4c46f088d159e007804a8acb0fbc2afc1a3022d15665bc85588abb082c08b45538696019408f45518eb61a241e2874a8a9f0514137454d86ca0e0a2a4c2d906160baa29bc2d90a6d15161ad853f871e17aa29bc30b04860bac2ba85e88a6b135c25b45338a3e0602297c33504e514ae1a7835a8a4f0fe427045258ae6166c1c0842105d10cfe1a9833e8a43096c17a83f08a3f11040f04513861e144c175451d828609ba28dc2f704e514662b983510b220d6228bc34f0675144e19a85cd1701143e22c8b808a1b0dc41b780188a170c64175809b023e04d41af4509849a12da084c09f0211141e18784fa8a0b0bd412d450384f2104c5c0450197ea11ca27fc209048113f60aa81b089c3014c02884e089f72fd45c044f7809e013409b810689c705f4271858489d304d413744e396aa2e02270c36707e1137e16d833c89bb00340ba44cd806605e2095c1870256011a265c023007201dc02c8083177e13d202cc10300b113261a2811e8987008414b818702560112260c4c115ce0a8457144c1852e0a6c57244bd88120b2a07fc261024a03fa25dc349096d11de23b8585066d12861a384b6827704ec02d8b4b0a391266104823a87d70fac5da448984f20f9c1324485899e2d5a241c273044f0e3c1ac421f843e10e411344818916149a001c03d0005068602681a087eb122c26141238f361e7a041c1230105011e01b8046808700dc0214045806e01121f8c48d07e90fbe24683f0870f12341f7433f891e0cfa19dc48f06750cde2478336870b112c1c2428f88960e1a0c3c03d051d01660268058807700ec0c341838076060a0c2c03b03090ae602982b880b7013402d4219889e086210bc44f042d086e227821a85db113417642eb889a0baa10ac44f042911d6224847488ff) (ReplayFast.packedGroup 6 0x98454f4b83889e2e0a494c9290b692ece247848d107d140e2e78502822304440d8c24f08a61254105846d022e06c45d9816097e3082c2368bab04512ece22284370692093c5d94bdd856a2ffa2f0c453092a08441b88446890f0c9c1188486822304442f08b8b90e60ff438945e1822217845c5884497ab0d245f84b8b86922f54127844f091e25562ea8b7f06920d340be856d01ca2e2a375cbdd07f60ff4375456586d210342b2411192aa04446048c12983320f41fe86f698130d241fb8453049e125425b8c09015e274c0d681750422055408b4c1390e20ff4388480190020fec1fe86ec90031c342018800822304444aa8c0f977e210a088c9550bc20d3c245844f049e09e42ea8273072a2cdc5bf838f0222304c5ff8b57056a20143fe836d079a06cc0be816701ca303a609c48b089e17545bf8c12982f0f3409e4c138692093c438817d01ca07c42228327030104461a4824f080a0b2c1ac8309030206ac222811103e125562f08349049e114c24a847118260fdc25b84db12aa301460acbdd07f61fca4aac3f712a9304e2f0844f062624aa608c3490156301e19281aa97372e6c19c4c05880a301a4aac349049e25524dcc309035525561a78459180a17145cb858313720ce407281f1088a110c4aa49b985ae10944dc45e18bc22162607c1f1181b081c10a45e18bc220c24e9c34908820dc41b789d302f5302e0b482148bc3214c2f08c0b0dfe113c24587f7056a17545bf89cc9817113c20286ff0916215c464884f06a613b45ab4c09835605ec23d851e8bc3178437fc3fd0dfd301e3ac8580929b0d4c44e45e18916113c1a48279125625242f0839506120ed422081ab0366026c4a64c05970211d418483b50a65300e20285e49803114c20281e897ff12342ea8b7f04b60bd428b876101ca10841f881a30259241e1a88313120d26e64dc817a97fb05640ba49cd85ba27325f8c32717852106245848f10812fbe0728a3497db0cbc11b4b51891e2d425f5c55704cd04ae185812a97d30db45f3c3b503652efe127820b08d2045c46a8bbe97cb10140d6438982de0e225f1cacf0b012f7e0e0821a97bb1ffc201870a97b7039451c45e182f6060404d83090bc12f6642f84010e152f561848bc297a311744f2495582f6060404d830917a20fdc2f0c9550826107c2f04bd1835a07840b383b517892f3607b85e39692171421185e29793106443f4bc786ae0ffc1394bc5930211e25e1c0ab03552f06227851507222de413c841f042d2efe117891e977705bc0b6867a8ef72de43bd4bb5869e2d5a5d9c11711aa08a448f80ab1763032c0d54baf82de05b43404bab91aa045a1d9c441086e0eca4aac44912a92e9e22484fa876706241d945018892140210ccba7043125564f28259083225525d4c16b0d0d1b7e1fc86de974f026c0bd45db8bb6086a5d1c03302f52e7e2c28517173703940f84b9988a212541058469088d1d663ac81b096fb08ac48f4763889e09aa2dccb730ec515c61fc85710b712b360fa8acc92e71004135467982de05b433c475986e225ca273c44d10821d64387887510aa123c200816f0632139a58fc395163d2db61ff82850a5d2da618b828305d107a624a81e896cb0ff41394b5d81ca068c5b44b57881a117c23f4b5185b614ba59cc16b16912cbe5bc8b1f8832085258ec16f13ad1b7e1fe86de963710a421683ac962f29241818a4a8b47027c2d1828e8d0705b43414b1586a211fa589c28b077a0c545c085cb05e60e8a4bac369081a25d2573c54104352b96245845913c91aae1e286aa95c70e3c568c35106b125c61a889708a5f11342974acf91aa247a566c13504cd1d4e3af840d0ea52ace018806a953705141b0430185ce0a3a162c28507f611341398259125a0c0421582c5037e0cfa463c8c704f12a560b7821a8d9b0ff41fd86cc9473092c51ac20b03e128c618c8a1f813e268250ac1370911168e2d085a3072a0cd450a8218943b0c644d0c4171341285621282ec925310e449449f380aa077a498c93105d9279622784fa82570d44095854893c30d442b649d7891a0d9c1fc89d596c60e0a284c4950a11274e053801893a32e6423c49cd86a60cda240c46106a612024e3c53f06b114d61288534938b1124225874c937b22a40da48bb88ba22ea27fc0e509fd142e18c850b08f126e604d8216936f114426a84b68a170d2c2e285cd0ae60e3c285499f891a0da422d853d133d07fe23681fe82bf057c24c495f8922169e22785a68a0b095c07b8b7d093110463c58b9901ed103e282840f08220fc4290c791067914162ea852116fe14122f4c95f0bd126d618d87d49367088c049c09301e5269e0b381ac93432e0449ac5c5172e15cc49a4895912a11e24a4c48b1291267e2e284749337171423c48b584d609642e28b79116a11d24cbc137021523261e688c8932711f44f94991881a1f824c5c23104dd261e206884e930b10344104983881a1d424c0c8a70b8919a604f866892ff0d3c2bb497d8ab2099a02ec3c500b9259e16c896692f72dfc2c74977802205e2289c2d90a2514d6228853492eb0a2c1d1497382aa06b24b8c545048525b61418b6a91df0c2c04f813711de15224b5c0b3060d259e04f851388ba144a4b1c1730359257e5aa80f692af19d404f882892ab2de410b494f8892113439a494d82ce)))) (q (q (ReplayFast.packedGroup 6 0x1ce098807308b2122c39d8313051e1bd41fc89e4851f0c4c2008b5c80e701cc42282878692093c5f8846d01562ec4618427d96f2248a098cc0f0ac203945df848f0e36112c5b940eb8626138a03cc3c5167101ce02d8449058a2efc420807309ce0fe413c825b072a0af403c86850eb901e637d83010e7d01ce22486f3104e1cdc3558b1c80b72efc0888865177e215c5df871102621b845df871b08960b1428183cb00b620fc2ea8b7f17b6169202dcbbf0e360f2c281824f01f608cc1b3858103462354039833f00b501ce51c80e50b02068c39e85a50b0e0bd41f7875308de2df202dc16f0896096c15e828f050e09f42ea8b7f04f20e541c9892d124a071c03c805b09ea01cc1f482b9069e16941ae80eb04350f2e22585030ebe05bc13c8393027e160411581a300ea07d40e34131977e1c6c22582c50a06093c1e587150e1a1be41b3813117fd0f2e1058bbf0e36112c16285030dc217545bf824f079621d441f8bef0b490f2e1278bbf0dc21c6c1628877067e112c28185d5056e159412d82bd16fe09e41c980fb0e5203942d2873d0f5605bc58e828f05060a1c2af816f184624940e383cb00f2016c5a585a8867f112c5ee833f02de1cf238dc40107f21c32370cbbf10511b7e088884a858b1b7c08882c5103a112441a8bd918511b7e16281110d972efc4324301889610040b78a9506021fd2342c31908961fd41358b5106fa266a2e4c3f90d0e2ea41e285c8858b23a416281110cf21a144178bd91776112c61b8b2f04b11a1616288170cf2112c3a0848d07f230a233ccbbf10ad0b160888bd90eb2112c16283190cf21fd40b78b8f185119e63ac82c50632112c5df81110362154448a42c58cf21d6418582c488730a3c173821a858b112c5df8bb3049e0b141398357177e0444127820b08da28d45f88acf186203940658c1d02ee08140b78c0915550b165d9844b0daa1cf41858757129e0d34162833506ae15b4613872d0a9204d4072834b087119e6088867908021b7c37046798eb21ee45df81110632093c07d820b08da2fc45678c310196087405e80c702ee08143428679152e281c53d8a6715562a7c00e819301fd1a16365871b0d0a154422e816b0b911ee62258bbf049e1ee424683f904e60d5c51a80e502fa1eaa3acc111049e2f643e48a3501ca112c3ac45c988e62d1c2e44c3796662d7622584fa967b2d7459e4c35904a14ea619c1a307e10b1624682c4975305bc5d44c3184162eac48f456f88c20b741a9856f171130be15a89cc930f261c42c468382de1a0a60ac349182930ae07281188a8b15145c44c15810610dc60a46838d061b5a611c16f03ee071a098c5d516fe11840be813101ca081c0f842c5856a0b125eccbd907fa0fe43814c1f82fa211260ac0ab064e07aa5f3c22f025d2e3e247848d0de921fe43f85c896d7123c246883c906b123c24688348eb309cc1ab875896cb1e441c349d78896275a19fc48d089a2d8c19f494f891a2d92271c45d09c524ae224892a904b2dfc19c4519862e14645b5481984fe0c5c5c788f28fe3123c24687f082232efc088472f880a0782377c22f0279178600b85e08da32d5c427447f84d6179c23f45038916123443a443981360462144c27f16d5044621c81110512253c36686d10e7a0444281872e8da3044414486d10e6a10e43968745129e0b6c3ab834d169d1b460ff8439051204444a786d1049e308a368c1110e621b34281c1b118510a2621c8289108607fc281844f17662004139835710ae307c072856184161ca2281c1111766113c400827306ae206441287ef056a2caa144c439051230542b086d10632305422786ef0a060e5441e848d04b213ec5aa841908f208541da8167101707ec25281b48ddf305418c844f108209645aa8b7910162f9c20c845b10760db43774be790822792405c44f182a24aa368c1111021158641781111016113c614428988722f9c368400b801615841444be797ce30aa377c4790dde0852616c36d03652f9e3758be69857214c37482db091e113c127827306ae1fdc5f78b3c985311742834729849e07c2368c72902221b445f3c48f089e093c51a80e516e709cc1ab817c8e53044440b46ef82ce2f9a373cb7317011b46368840307f61bba368c7eb07fa1b9a366c6cd0e521b42613c2db0671307e2d284df10120ad443a49b585b62cf2474c58111aa11b45be482f891e1234417456988a60db42b44841891a21023fac503072a085420f841909f5169616d85a48dd31fd41fd83fd0dd11fd63fa84030df9203e60c826a8faf208c1fe86f08f93123c246880e80c30d2c202806105951f160fb82628e731ce418583130f911d660be88108bc3004c17185e08e731ce44da87588e73206418a87c488731014088873908711d6618687d68873101412788e908721d6408b48e98696101416588e900c2178410947c986221f22474c24f088a307c1714739802e00441b788e88363123c2468738822306c45ea811098471bac395873b0eaa2f743ae411181560442602cc230d1104461a48c05182206ac18481110eb6234c375844904d6171423c8c258d120f243914c23877e1d42610c449122930166008c0509b51ca620187288427093c1098019183f03bc0f84acf88da2fc408b80c3159d30760be86f884270844109801898370dc40b24c0994f6) (ReplayFast.packedGroup 6 0x5b435b419d88a6114422a830b06261aa20cbc2fd05f224220cac8ff05f627220c8c30f0e89063e0c78191032e06540c78191032e27fa0c8c18f033606740c88a0a832b06544fe43e988ba0fa25b9c51f0bb92d961a2811496c70d0418f81aa96bb0ebc3454b53869a120a5a8c2b507f62d9419b4a9188122d4a0cbc197033e0674548412d849604b25a3c3230355232e1a388cb17c92ce624683fb04d51eee1e287ba822b124c08a4b2f8156154a4b1c40712c52c761b8817117c92ade20380650595075e22981d68aff15fc3a5481f818a088a354c81f02da1aa2550c16d0c85075e0eb81769413108c10a481388a611441ef473188a6115440986a302da1cc2290c40114110bee17e82fb13950fce2378228851f0a3c15a83f308421482147c3fb056a0a3a54cc45504aa12ea4e8c09b0f160c244e84a0982de0a1a035c02f00d51eee0b682868a53101c11a418f831e1eec504418f8a52064c0c78aa08a532a640cc8ab6899b054c266404380860664294456188b210042b0489d869e2272577c45d069a2dd2098c46102622e2256fc2d908c2090c1a8830b02612b3e1a280f2956300c403445c185ba1702555c405036917a621b85e895370d1c0d54a93889a09aa345c3b715261b12340c6bb0d1605bc340474d82d205ac3a643b795361ae41db86be95370efc1e2885c952b00b45fe4a9390ca0eec4354a7b878e2192021c01f0085299e0ac84cc9477094c08d45298a5207e2021c199008528de016817902ea28ce20381e0942f0ab401482cb05a927965fd81d102c924061b683cd0469178e480858d03590a1e2f18415050d178e2f18474938b0d341ad499f894a23224cdc22b027e01d24a4c44912910ca626a832903d9215618788550a1d25f6361897387f61a7a15dc037057524464888556929f0cbc24249438f1616de2db8548925b01f4023492588ba177a01cc4070bc9002603d8039003a0022491c8790de52456219859306b124460a5823c921703a40be423d841208f2476cb6311f923a655d8303158122ee2488209024121d6248826a90c328341d08a2489d713ac23948558b8a15cc444483f880e232c0d644bd80ca12f2243c4d7090d008e03b80228eb3101c3ac474789161d1a419c44f13891c3624a870c8c9b11a426a822f0c99060e26c854e8003010c000818282c7058c41941c392fa1e2a0b1c4970386058c5f5483384d609642ab8b7917be099a413c44b12e514fe1ac853f1711209604f878a8ca31344328481b973a2dec3c547e5864224423dcc32115351ec6125826e8f5704dc1ad479190e20fec40246cf854a28cc3678a3a8f030dbc0f04769888610d411144c984a6050c264475986e205c411a475786a2120a3a9c1a5038d1d261048736847f068c072823e8dbf05a436f4747891e12443c0474185be05ea20cc41917111cfe12b87c48e6f095c11e44dd88860782009c01309b91c8622489428e370dbc0d6470d802603e2380c32103551bee1a9835110651be65148adf03262afa37ac221019608a2379c25704c91b865c382448dbf1f142ac82448d9f0a5451b46cb95de2c2425f8b0c82bf06940af45db8bb628043d88a928d6705a412246ab841a1aaa342c449133d176e34285da8d57083c00c468788b223b20d4c257171206a411f46858332063450645e9888a088211dc2570475176e55887b1142d02461a289b6811f023c0488446897b0d2c25e4507845e08820afc24504ae057a27dc5d301ed0fa62248506860317a444e42c5862a1c8a03cc05b06020c2427d8078822305bc2ed407997b20c04162820b0896093c03c868502220c3c411411190820fa203cc301022201e418786f080f30c3c22e80790d4d04465ec8685058a1234105824f1086044443b468586020c2402d84d508d22f9a33cc4d103f5172618a87e48223112c08845a986ce1da22bfc3b70ea115860b78bcc89f70d145e143b9877221aa27cc3c3078a1a6a0a8c05b09b2050c127815086032f64180844b08ba2dac27d44f588de0eba273c48b091a209a21cc3c50d2d0c06105830088571c440b7875a86030b145df830087d321d4088883e870f20942ea430190ee140c38d844b049e044442142c588da246402d411186a60b1202dc05b0dbe016c5df8111060221841898111177e016c180886108ba1d2441a8bd913c90c060888bd90602123419dc44911750c06088805b0d9502160f9808509f10a3e1c38791067501ce1a4817a80b701cc02d8852850f2f241c1405b86020a3c03983f906ce0a1c22c805d0cf60c041438459051e05bc1fc8bcd078601cc02d8c110fa90a1e0398859050e016a1b9c37312150c060398678858b0b7413983571735016e147807306021bf40b7840100b60b1442a8459179a0f14359430187d20d9c1fc805b058a0a3c039830108b20174273867b07f21234225816f04b22de4215843887d3016c1f4845907f212345ae44e780ba1a8a1f4c05b058a0a3c039830187f21234225881b0e0209645bc842b06010a3e039874100e61b3c14783e908b201e434344e386a60cfa1f4c3e9051e01cc271831518221c821f4c07307d21d02271c073058a1d1a1f4c28f00e61b3c22e85c8851f01cc5df8744826315fc183407380e604c4127828e87970b6c19fc5c50b062e6a15ccc2b02f901e61b383f900f10a3e51a80e501d5)) (q (ReplayFast.packedGroup 6 0x11c427c837b067a0f1435a88470d4e03ec2378449120630c411587770d8e122c1a8837312121a4c5a0c20b18c90dce23780ad014a0dcc1da83ac92132fbc34f86af07fe2422481c137188a1aba423c471146215421bdc33d078a1ad4320833d08e20dec2a8437d8456240a1bdc31308ba2e042e28573078a0dec60886a686f70c4c444837b06fa1fd239bc2dd0e6d191e2018b408bbf11c440e830f108d156612285590c8d0cf619e847105a213e219fc35305ba0c3c19f88c28a3b2f9c2e943b78456147219ec84b0e961ae419e845d06260edc52587890b8a08242ef8b97042a026c60581670e0631843d983b70f12124409f855316e1318652585cf07ce1e242488acd16e3244c19d43b784161ca407280eb106d0cf6425866d067a08ac3d9813706262dc41a68836867b0edc237833d04163184632c9b31471318633687b3026e318423884f9064a0c4c542c1471509318e245848d10c51a1e1a883130d0d0cf619e884a98c319b440e8a310e950cf63368789067a20da62fc4b1030101763f1836700ba1a6a62ec3530f99316e12a8c5980ca0d2c08d4c5787ce2b320acc1db02b2302262ac093045131161898c44867b03a40754107820e0cf24dcc09b1371303e2368c0e98a703e451d4b4d889e2d32628cc4700b5313e04d8acc989b133c5cd4c4b86122dba624c6ab04492b362a98acd11d9077612a81dc8fa70c4c3e94c4781560c845b7451b81ca146a504ca090d3531161a68b7098870fe43f14b67813e250a358c40916cd16d613181a303ea1ac2235c46b0b6914d620485349883131c61fc4f9187e1f9a0eec40900ca077261fc7dd18761f8c1fc8c3d88ba2c5a61dc48f0f9d30e60c484f489d7104c20e84ea961b2bfc55f83a116192e3e1a78b8e986f11541a08114975b123c12c48ed84aa019420481de812309542038090919f0ffc1b288ec8a6706645094323880a0d1c46741ed87a60c8c0f684a5094e14ca5cdc46917592dbe1a481aa94f710d421b832316dd13e653d84f90fba0f2435c4a7b8fce29ec362490985ba2e6a025c02d1212012a3dfc0e90add1c4e38981f70f7d30d60fb8710986311c421c4c2b966205ea484c58d055a2422614cb53034d309e0a083450a8124260a989088cbb19741f48662984719c41fd866088731ecc21c87bc983b09342ae4c0f894a07ba604c03102f11e6624584910f312ffe5998857061620a25fdc84b06a2219a5fcc85910ee1d74518882a97ef113c04f88c6930f261c42944a188aa128236bc24b022d1a0e341868d02d605b436b4b7596ea21da28dc51b12792fc65c2844117c92446072891097df0c9454d48b5889222d25f6c3190b7d22be1e788ae97d7208c1fd87ec97cf066c3234bdf86da1cd2488c91104c92f761328bf901ed2f361fd872a97931e3c1fd876e9787117445e473781d230d43c5441984ae106439b487f841205b443f45a7813e169a5dfc7751777194c04f87189277215c49d86748de703f437948478cda1d2c40e8a1f10c91bee37d884696a70294056801888bf117c5a94bb3861a2b8a58ac46116291d4e1fe875280f30ddc03c47b989b21ee251ec22f14792d1e1a38b4690df11c44374bb186821c02207c48f081d2c4e128854690ff0fe443f47f5889e1fd23e8c45d16251f363e883510f991cf6224844f0e792e4e0198b92829b10dc0a6453f86a214fa5d4cba900b52eb61938be6975310240f44b7196e2230a4b5c2d712d61d125bdc22f16f529161298a4497130c1408b41658312059243cc46104ae191c43c8b88973b0d0c08a4b9b81d20e1a5c7c2db0b7e0ce45c3c09b18552df61b68be48a131024284488b88a6222a3dcc3410f712dee1e88bec96eb21ac206887096a70da420683a49683015c5a081cc95cf05a40b5874a8a9b2b9c2a64b49868226da232c46501052c5e2248bf6941305b41c14971861625c21c1c44f04b609e415e839514120e0a2e9c5d30a1d293605b822894970c4c4614a4984ae090a523c2a905a90e9e1888b52838b118c0e283a68f0f13643c34a458456167a521c46b03dd03fe0cc80fe92f7046c01781188b2f096420d8380866f0d6c4bd833687870d3c2cb833887731bec42d405980b20ee41e183bd10b90ee61dc8864870b05b41c2821a948312445d34a3f8a1a06ca51ec32f08d204f247ec28511f9282e20d8b488a83095408c43858a820e124ffc4a5096609b24f5c7f307fe20da416c3511059213e418835110892136427834f10d91d1621b84450445147626c82530a391cd620381ac8e6310d421b8b6e89c70b7427142e985b20a1417445f9894e12942bec067059512ee127849508aa12ea06bc443086a088202cc57d00b21f9a001c00303a20802001ca490e6229043a285f913d61cd40c981e301ae000a3a2c3a114991cc6524873114951cd64268a428e63291418187448bf31cc458b8a3c80071cd400142bb8bf20aea496c193125927f603e8044836f01ec022416182c206da06bc07f00fa28fc06b89ea921300b40bc836d146d227e0e78200909b021c5224185975a06123a2c21d1479035e06b8a448e6b0a5c5234731818e291217dc48d05f51ade12681168d53098444f42fb891e12443be412988a604a20cec02f016106462288455033a064418583130e6906460ce845103221cc20cec45308a20674398830f109a) (q (ReplayFast.packedGroup 6 0xffc40241eb864e07ac253812e89ab135409749098896275245ccb7516212146484807490770a1441444f589ea0d3441d46fb89ea2142367c52f161d0ee62008864854b0ee41a686fa85331b3c1528299117122061fc86b88fb326443f147cd868e0b2a1cfc3410f050e765088293141d0e6e1cd839d073e2c121cdcabb07362b1229cc7cd161114ce2998881140e064c54f4533956a14cc54b41f994262b2414b8aca800301f40f181f90a7213cc5f080008f9b31743e6834d0fb122e615288b889830c24150829b09820664556484f880a1282297c52f109d09ee221827a92eb11844ba499193221fa2427c85906a6213a297c34d109d0af6226825b057a0a0c1c084210a5d264e4fd899313f12ade4658347080a0b2c0188c2b163a019a3a4c45d06261402379c7490de61e2a052c8cb17ca0294056850c947f28fc41f459788ea17145aa859b0b2d2a5621082ec94f7232c58e8a3f82e630aa51dc363035928de0148a0c806b012401a4a0b862a1f0a4eec3150f8d0fae03f83ea91e70ff436942ff8b8a112459c872a842308445a942ef963a1a62153c5cd071e172c177835905fe0a9a108c211117706bc35b48a9880a22a4555489382ce026c465488b8c6613dc2fb4875840623b2057c2a907bd029e05780a70a191b8e1fe86e290d30a5c51647cb98821f2a342c2d90d09218e1a48ab6909b113c59c482d889e22ea398c4130e61202e1898aee8fbf0f4c53d47b586de1cba3c6c2df11411d66227887482c7113c0b145ab891a16aa2cbc44b0b2d0e9e24783a681ff007c07f4731892e282a021c07d0085175e24885d6846b101411a44eb801a308427587c88db3277461046c1861e139a264c143068a13240468a3a8d47129425481d88d1b18ec29386368ba7026c5f7454f86261ad228ec74306321cca124cb350491143e248848d0d2113d61a9882c89db0ff443144dd88e21ce221dc453080a2e721dfc1690d350ef63f183fd0dc90ec6479873a819f033c06a826e86f7124424686d8867b09544454213977e086a044c5c51185003610987df180a0dec006846d067a0ed4044840709ba319c05b858d045102263ef8213180a0dec1de800d08da0ed45d281750d56054c37a808905610dee1de8167067a0ed40b9802d05620dec18487f486f71c241df87e0812b02541114373979a1d52112c0310066047a109c33d001a0ed440541fd90d20fec3fe415f814e02bc51f414d89da2c5205dc34509b22dda00ac20b0ac900462038782801b0cf41da8011002a00341de8b63063e17741e48731088a0ac402580bb01a20892006c33d002a0044190800d080e0db41a083b517d213d40fe81aa801b0d041da8781001a30e45988372802b004400a83bf029a208443683bf0ea20c3c4618a1f0b9e19bc1f383b70f6a14743c6820b049e0cfc41c414d91260fdc0a6873311a60fa20a6c33d1126101c24e83f7002231a40b38013174a0ec40a687a71056208c378815f0eea082c109414d82ce0c3c3fa401586f605341de8011076a0cac2878015086a0ac40258088802b10ec1fb8014887710ec19e450f867a0ed455586c312e600560f08014876312cc252822b0a9d0dee0a683bd00220cf41da8443041a06cc51b832b0561053619e814d00220ed419583b10561084e1718568829b053444941e1861e1a9a00ac0150d1105361fb8c25002a0dec18d86a6802b2b94363401183c200443ef83bd067a005419280d1172612c460340158022084c0f087df077a0cf4025802d08a60ed419280150d1a1cc45d084b1152a301c05d814c84271f7c19e83b5077a084c0f0c6c102ce1f7c35181e1077e174c43687511042082c2878a1f0cde093c41c884d079507863ef86890d82059c35187f507ee21bc5c085c5172e085410380110d82012c19e83b503c210d404446c1867a0ed40da83f70fbe1a8c596833d076a06d41fb87df0d461b0c24686c080231f7c1de801106120ed415843c9836606d42208c5e80231f7c1de8011076a0c941584213836606d422084b1064a060200ac3b50791004663581670fbe0cf41da8015077e1d444108a1f0ba619bc02d875902e60044109468d876a101c0b983c99862078200ac33d076a1f7c1de83c9002a0784635816707ee1a32635c33d076a1f7c1de83c90366005622184350dea0ac2008c01500222e942038c66965b0efc495886c8d8324ac5d3845b0d810f263ef833d076a16341e445d3877e1e343a885d310d91f86596867e8e1321a41fe8708879306cc1b8818a877b0ef434d83bf0fc10ef61e483bd0d7d240e187890287630ed41b681b308de012c1d8468d8fea24ac3464c6997d20cf261cc36d1871224e449833c8fbf0ed43ef833c91270db421dc3b503c10dce5a987e4801b003444983b50f02114c0f08441087610d41b94c67876a14340f04c65864a2e4a351c30f06261a8a630c3710316035a40ac4a917111a8e40a83bf0d4530c63b480b70a192f9e09b835e97270ed43c081e108820dc46144893876a06d22a2c3510f55120612b848082630b641a881310a6e151404d80b311252dc61ff826a92f70034034415d8e8a0572484c0b9043d08864bd806914750226044822092070c4c351484780c60b2a34cc34703020d1c16f8b5303550f160ec8c0903b50dee187869886e72e4c0bd433d88e213e416884710d16) (ReplayFast.packedGroup 6 0x1c5e3da8b5306451b8e05280348db30f4c51e46c18dc61eda356c02d01923122087c34b021d1a96226844f0e651a7607287a48cfb112c5b8467b984a11bc5a044c988021322330c16d13ad05ae0b58bbd0cfd05ae0b5816f0d11197e200867e82bb11a4228815d043d197624589e08b93112c46745a18416207c3d8452b8e461fa43ed865a883b122c3ab43818702107429585a08b630c9c5ca44c98916132207ec0fd02f913260b7844b09910e2620083888b2f260c3aa4541862a1f4a295c33516d113ae44f899a899309643bd8908888713640fd4017802e25da11ec78b170e08f2110c221099203e21bdc6490e761ccc3a1831917da0d3c2d280fd06b5026601a809906f6003422e8835162d0f262e285cf172e052c1f386f286770d4c1e44281850a0bb204cc09905021fc4390428181320a04330809905fe00d43d08a07158a27aa140c281068202640068035122613ac3f88c2113720dd2140c099001a11c4140833b0cbe12341fc865c86770cec3dd8375013e1a7219dc3f912ce1faa140c7250eaa12341fc83e88153027c10d837f1261026605480990a82082c1ff800d006a14ac1408c410b2e1eec1ba809b16c616c4221879f01ca0cec07586ac88870ffc00685210f76110a2d8c3ff001a20bc61e459787fe13ae006815f8eaa123461e40a9815200341ff87bb0a8212e4295828502be0b44352848d09d502a61ff800d015214aa2a0c00d07fe210461e409987fe003404c44eb801a13aa29fc2850a5711242cb8415082616c2274c4e90e950dd645a8413083e22f20afc37702bd05961ba81648a1f0b7c5c241ed8fbe07b224ec49d093e0b2a098c461026111de24784768a03118429f44eb92063082274c3ff0e55110e33d867d091a1d2217fc77705fd0f2616e8b5085ff003422183c905fe13a43dd86c689d30ffc4034443879200d443343c988b2122c58b837b806a244a1b7c3ff0ec50bfe3ae803508e215443aa82ff01ed0cc639889f9162d057e14282810f9502a61428732814713a42954035806a2f7c01a8bbf01460db460781ac8147003437580a309d630f2051c00d0b91017e127855c806b0dbc02f8255080e00d4054405f81520dbc608815f00be0dbc006847916aa016c05186eb06f630843fa81690a1d057e02f8b32815321cc23883dd0152057c1b740a980be1bac238800d07ba1ce423883310db1028e36687171841017e33c805e81330bec61e405f86de311c1b7805f04aa101c41f8035879200d202fc05f001a21bc23a85c50dd61b0202fc83f06de0f2404c840704aa00d62968735086a110c01a8a4d0a1900d602f80a90069026600680990e8e140204cc36f001a17241a2814101321cd428680a90a810266127820b01de028c05b8b3b013120fe41f8873880e11c44de483f801a27742e44541849e150408f80ef00be14322e4c8410a031bac61044eb891612342e4436f8a0213ac1b787ff862620ba275c67909d50dbe1b78721801a30f22a2c45d08e91406006847906de105e5aa844917262eb441e436f8dd60fdc275846d082e06b41b8836f03de2d4c41f44eb882e0034275886f0e420fdc2a285008e43210458b450194160fec18a87e289d7105c00684790b8a13ac280872107ee15160d6844106e20dbc5d045018a020f2400684790b9a0e3c437854510822e9a2a2c3fb17c21edc611854510a51406006841709d61774220886f10821cd428044eb89d6201c49584eb03fa1ffc1b4840d0fa21f0a275c00d08f2171422484eb167221ca275c47112560fdc4de4417801a105c5f587c91879105e006830f082e13aa442c2d9105919a65b58c3c89d713ac610848f091a06c433487c88d831124360826a8bc722145088a04879325ec5df897b0bc630441e440a78882029c03945e38bc6101c1158aee8bc70f241be83b700b621bc3a386eb155914063758500879325ec4578c1f06120f245df822b0bc612942588c0703021d142598bf28bc7178c0d6483f894e20fa457c8af1666307e3bb897b177e08ac0068c29183e318439a4c29845630962c08c0594720c1461448af915e25ea20bcbeb06e6105c4ffc09f184522be26c822b028a09bc25988af184925ee2388c05040211c411589ff137913264bd84c8882f2fac20b83728443050c1a28253044130a6049821e983f1d1c3758c1e984b09bc2598aef835a06d42f1c5e301ad0596106816482bf2bbc220815f00e5307e4378500980b101c4de44c982860d142648c528d5b12343564be986921cd4053883e86f7016c1bd86eb089209625f0c3fb10e50ec61d88732926b027c20bc417126a11ca5dfc3cf18592e861928c2897271714246826a8e4311241358721100712344014b7790420a2c3e3452d860a14b2596cc550f3d2c4625b811f0282136a577c3dd03652b2e56586da95cb2b943624a1b91021b0a272c4e5132128464428a11031a286a572cc350f792b2e201876e956b2ad435c4ac981362ada3f6c3ff0fd9233e14288ce958b04dc6224ab587fe1a7a3a0c3410e812ab65998ba6952f19fc201869e94271eac34b4a0f90e20fe443249f383ea27ca41dc83b1009281e42583ff0fed277618789dc93f3105448443b987721c424eac50d0359264625a84b30595216660f8858930b20ac4c2882284f7111413d46fb9322219223fc48b08fd13d627a86fa9323))))) (q (q (q (ReplayFast.packedGroup 6 0x141e22884cf17510b8e5d2801305c5043e229810e8a031d4c2ec853089ff04740d184fe8843082423c8595112a10842e741c38f1614ec5e9820904aa077447681a303ea09040e180e5026a3162276c4690a0d1376186888e8933255c3ad443b826e0f9c1c8826713e6265a210c16707ce313a1f5c3eb01361e2c29d8b9717a6155c2da849887d70d2c03282550aa6047409a8910847b04d411e43bf866a2a521bec2b514c50ae6201844f04b1079e1a682730ada0d5c09a82b882eb0d444e38b14825b04b4340415b844a05d2096c12d0e9a2ebc36a4131845619ea096c6bb0e9a1c12077c4ed0e0d017628081310fce1c8c077876b00ba059c1be405d81de1dac098805d0fd204b43ce87231882056c32d87e7006a0df40f3825517d210ec3e387d509ba287423c809b18ae173a1bec24504c70e542e7854483cf1b941df872281df01743f48c4102b6196c09887e703ce00d41278a3501de0faa0f3c15b0cb6093c02e87e91882114c2ae81e716ca101c27e41e782b6196c09887e70f9e093c51a80e501d61f52096c05d0fd2056c1be865a80bb04c43f3805d03ce1e7439181310fce03dc2e28b9716aa056c32d844908a6098c0b382450ed6125409680bb07ee2eb43e7412d8faa142c3e181e70f3a1c8c09887e701ee17145cb826302ce09143b587e30f9e0fec07b85c50b5a160c15a87610a2e10840728c330259142e0f3879d0e4604c43f380f70b8a2e5c1318167048a1dac229815b0cb6094c1a584050f0e1f5402d886300ca1f1c28582db0f9d098e0f3879d0e46056c32d81310fce03dc2e28b97006a098c3b58411013604fc2a986e50d661a6a131c1310fce00d4202815b0cb60d2c22981e70f3a12e43c387d504c60db43ec868684c704c43f3824397ca00d20f3c1310fce03dc2e28b9702b6196c29c824303ce095c3b5820b0e5203bc13183f5806a0fae030840513a9098e12b876b02b6196c105872901de1f3c12781310fce059c13188b90e46086c04d833f0e821f1a131c15b0cb6095c3b5824f041613f408b41e782b614e41aa81310fce03dc2e783e70c3a186c1fa857717ba098c0f3812707d514e609887e701ee173c1f387d50b8a090c391869b08a604c412f84b909b6170c59b8b9702b6196c3f385390dca101c12a87cf069e22643b5820b09760f2c3e345398262097c25c84db0fce056c32d844902d207dc39f8c0b0ed6081c1278ba9022e1f0c3e781a31689090e0988c3e82b71c8c28081310fce03ec0ad809902ce112461d82430a5709e458f8b168487056c3e183fb0fc5056e09887e702b6090a280c131001a1f9a0adc1310fce003407d815b0fba140409887e7077a2adc58e809b0eae2e141848bc502ce0292280c1310fce30ec1ba8c21013611de1848a9a8487003409887e704861f1a132c1671151090e4ee893482b730ec098837718821f9c3f48c4310dd04c6391864d0faa056c09887dd098e1fa434d816d04ca14dc3b586e10485099609887dd08ee196c391869b02da131c3f4864d0faa056c61d879d04ca04d412185e70bda2e5c33e83e704361f0c3e2809b0b41099626387e90c9a1f540ad855504c911de07d84c70c9a1f540ad852b0c9a1f540ad81310fba112c61d8327172a1e746218a14860f0b741a9847682b714043b584c7041611a409887dd187608bc326891f04461f54183812f027a12a41da811702b614e43e386990e461f0c1ff8a088a731f541858538860f131c3f4835108c202cc09887dd18760c2419380c5017e1f1c16c8723060e2db42bd87c31256209c32d85a18aa61b9229bc46909ae08b42d08b948a03131c3f482570f3a1c8c26b864d0faa29142d88962826308bc234864d0faa04c43ce84d7148a2e542d887230cb616843e3809f12861daa098c64d0faa131c3f4835108c204c4234822f04ae1dac105891f044602cc2808309064e1f1c16c8915060d14060978c17102904c626387e90c9a1f54098879d172a0c242804131898e1fa432687d5048617b41f3835108d208bc4bb812f17361a6c18487c70f8a25c43d885370262132c0148a5a92ef131c3f4864d0faa090c2f5838f0bce160c2b98351094e12a44bb87c7061625c43d581350cb62e3c3e74977898e1fa432687d5048617b41f3869b04ca1f1409b86e50f6a196a295c52b0f8d053e233814e8aab155459b824292c71f1c5b3865a9247248c524405d98821fa422c87dd0e46310c02e492b8ae62e5c0548a9285ff059c17f45d182ce17422b0c00d0ac124262af8b42846b08d401a47cb8f961eca467c6f703ee1aba463c3e7072a0e5c37948b982e605c400c487986a221e201ec03d00a62f2a45ac7b30cda04dc42548af944e28ac19989f090e70034198486f801a116458b482f905e0a5415189f6907f13643f5c4530fd520d622788c6905f2a2414e89f48fbf13043ef829314311fc607981f08fd7101459f47df94222a7226ac46909a91f6e01b803d144916762ce821a854b0a9445c47d3801a0fd20a7c3cd029d1f2e35c81f70e0517763b187570bb905960d781648f6b1d8c1a480ab147d1ec63ea8adf0fd11dee203800f02e6018c5894763880e0dc40b881ac8eaf11044b18b308e73114439c4095812a111a39cc493099e2a4239ac34106422cc40c0470181561c0238bc71706e21cba398c3690b551c9618884030839) (ReplayFast.packedGroup 6 0xcac00686890d26082434b889502ce0cfc4658102867f012423c85cd071e1a4c34486b508422f9c320432b8092153a18ec2270d121a4c10480490d6a0c740b382150a762cdc2d8869714920caa18ec2270b62089c46586b90d26012435a8697063a21d4320813712460cae62686c6863b1a24349865f02d6175a113c049044e1b1435a8903001a11e42e6838f0d5e0d341ac4247865e2e52095c09f0255089e113824716f61afa123c227048e1b6435c4247848e1b1c24582270d4e0b3434f85c9076a28f2123c077044f1a9c34480490d6a089c34b82470c82027c2a48579072a14dc4128692848f089c34b84d70d4e0b6402e845100921a2422786b5063a1b1c245846104fe2ecc34f85eb17522c54361869304e608241f08246863b089c3bb8696844f1abc34480490d6a1a9c11388ef0c81089e344844f091e0174113827307ee012435a86a700ba0d3440c869f05b20c5c48a8b8d0d7e232435c84bd0cbd089e02486b50d4e0d3418b8226851b118c1464139824a04e213fc27f0a310a9e22a839e836f0a840db41e181121d6a0a6c31d1425045618882a681c7122c0a6400183260002024c0490cf21b1a024c0490c821abc221869701c61a4c07482570add038e357820b0c9a1b14006857b1292138c12687e080930d843638c470c9a1b1422c80490d12026c00688bd08221a4c1278207067e1a9a024c11502821934362800d07d20cac62380e303c201245ac8b0a87d31934362805d188e1a9c1b086c70af617142b982890d3e193436283610d8e12f42c4436187d20504268834506560d821f4c4d100ba0fa4362845d0d1212ec353831b170217145cb857312da0a2435c869f115230040b382450d2512ee22183e90d8a1174224805d0d5e134424982dd062a2e042e285c316aa2e5c25d83f7175912ee362868909762a64349857f02050fa632881158a7e045462386a716d61f841f4433f867e1aba2c4c00d0fc2252229fc22f0d8904561a28255045e1b14006853f08a612f420381150d8e25f44a4453f845e1b140068c470d4e1ae425e869f156a14fa221c4430c9a1b12221c589001a110c2ca459784fe01722cac9490d8d162650d8589005600443f04589868625f221dc43b0af115b6118856c8a571124295457f848a20b40b38363048515ee00680f68ae30fec2dd456d89ae167a131c2630435155e38986c68aab0d1c53d453990ee095c3de4531916214764e78297138513fe5478a8b052e27ea279c3430a110056126801489d3082c59643b1880609621bdc6830d7a1c1c0b4874e8363029c397415f8616113420e4089801a1d540d8815f01122f320d8c73b091e1d740d8875511e621ba0d8c1b10eba003407b85c3166e253439d41b18eba003407b85c50ae61d54274840708b20dec38c81b10e66165c2f2872306360ec413f872b097a13cc1f18a4089e71d7422c837b0e321cec0d887330c9203a426f858516aa0e8e006847486f71d540d884f30a3a003439d848f089211e42e2826b0362147400684790b9a0e3c2e285830ae62f341d1837b09fd13ce006873b09d2082c2798407049a14c43ae84e301ed14c6006873b091e13a422981b10e6611745ce8475179a2a4c2e244f3801a1cec24788f318790046229801089d306c4399830f1186171439d848f0b122a4a198c2d300b906c639d81b1001a202c3a141b189e60d040d8874b09d21c0404c816710e50b163aa800d0ae106c6198853108ba0b142f283f7001a06c458b43318ea2116c39d848f066214c427982c50bba00343668b16866313cc24784710ea2116c2748331162d14c639d84f3091e11741b98ba689e713cc2c4839b09ff02243ae44f389e6311c2798ab7080a0d1c19080ad05de15f2279c7430e7610e6006880a86d72c743ab836a873700344a4436b86422e12044c1fb09a2134c3a1871d0626003423c85cd071e022432487ab069a1cea044c4d10e860dac268851d01121cec247839b089209ac1d1c755097a23ca1cdc4d10a3a134c38e87430c92292c2e6838f17cd0dae25484a706d604d4055811901ca03ac39d436b988a1cea0eec34b04aa019427f81dc851b0a341b583a2866315fc3ad42c1868626da155ca2f03262b82143c861145d07360b38900825b0f94093c2570fa5040e093810302ee081409687cb0e061ae43a58169128e2f6461e412d824e040c0b5812d0da62f64143412d8206049c0b584010661049e00681038e2208145728177025a049c2a88947077220cc21c86c504f22d0c2eb83e707260e540d187950b8e073410d820b0206045c1278674824f2194102817715ca04b44a383b907061d6a03dc6ff10a501de117894e80db12cc252826e808b2c6453282c1164d00f641e834d10a5009655d856d004a29f40628556804b2b040938abd0a6229a455c802500da155403b82910556283455d807b008a13cc01e407795822aec29c806d0a6229a455c80251582049c55e8077007a13cc022839b141914e629c868e80db01b45068abb073714e4560406d80da2ae4560857b1576130c17c8abf05520e6c561457b807e1a3c02e407780ee01ec51b8a528aef0a8402e413980fe04e229cc2f9060614e455f41b7804206da2b6cabf05f22b022abc8e914e114c655d8ac10a6215565608abb05f22afa29cc0c914e114c618180bf14e1142e47388e5096d)) (q (ReplayFast.packedGroup 6 0x13c02986070c76072c2fd84070886059c08485f7017609b2084c04f00a601340288109042a086c313842301360fc42aa81a88887092c24a8003009e014c01a883f04db1ddc319826d0c7d072e0018471009a01441fe81cb072305a40a643798c2617140a584e10112000a0f4c75509c21842083c00301db00342a240cf82d2058a001c003098e18f2001c1e9019e000c0278053009a03b43178617026e0b7408340ed809e014c07684f70a222dfc136c5170c59033e06785f683d318f4326863283530fec31140ed80061852067c63d00061934067805b098e013c02880ed0c7e18543098461035103b6263863306a218fa067c4c7019e01340298a5f00a601340678a6314c212fc31a834d0c5d033e0328623009e014c028863b0c5a0fec2074003800618f4051c32d1729000e319863d01da028c30184c7172a0c9c312832f0c3208c426b8451009a0144317827f06a22ecc30f854b09c2183412581e904da033c2f8809f000629aa051cb95064e03b4197823109ae110c11884d7172a0cbc19383790b160e5c2708465098e092c2c1859106120e44051862887230d3416e823109ae2e54197832706f2162c1cb84e108ca092c1c88585086615d4184804f009a04242398639171a15b42f7447388a2232402e8b69051217cc5d4862088870de42c284330aea17fc30082dd069a2da426e84430c0911961bc8585086615d4305860905b60d345b484dd0c1e110e0a7863886f3014c595433f801a0de20ecc33f0e8505660ac81d882af055c00c443982d61c0a185c30b0e85107613c8b83072a082410d869502d21b72208c791097a304a1f4c8db11ba12da1f0c1531811055e0ab81550d6d0a6614c805c877705b41dd854c87870c3402e439d84a209b40e786d683f307e41ce82a105362b1a18ac2ef188e0e12055c0ab0cf20c541cfc8410e410c5618a80ab073e017416989130bba1baa1dfc3f90e410e7e05589dd16d60c3c1698beb0e4102ae0558b32870b0d1c55b8405015a15f2055c309001a0e1404d80ab077e1d541ba831308ba0e7c45e81670412079c04c87851092143c10884010df90efe1df848d001a30f41898936877f0e1404d8309001a079c0b3839f862611742ce8742870b0e7c0b3838506c10e7e1cf83130e860c243ff800d0a562a6c503439f86261d0c18487ff001a079c0b384770a561ba40b981710f250e165f7830916de02621bfc21b03c10de6290808886c30c5402e433f8f161e1219ecc4b09050cae0cc8aa6863b0634501430b848a1e12140c311083903f607e89c484b7026c0f888a6844f08b40404217813e05b410d8385077e150a0f8c16d02c507ae1fc886e83cf2fc401a41cd84a200ac42741ab868a0cf208ac45d08e62b8c2e64083905e13fa024c14d0216047433f868900921ad408a809b089e11941938083090e1b1c21b83b509921ae40f68b8500ba1c9434f41638216053429b8693022a026c34480490d6a16c40f3414d823a19fc34480490d6a045404d86c5143a1a9c00683750a422a5c35c80a502ce098a08ec10b023a1ddc363411d80921ad41a88461023a1b1418986e6823b047409a810b04a2135c4c5411d82161a2402486b5022a026c08e878b0436085c3498167083e14dc3bb86c50d861b1c4378a1d11021b8c353411d8a86042c08a809b023a190402486b505ee0414072838f0d5e03a45ad869312521b1a085c11d0c82012435a811501361a5c085814d0fc2058c0cec69d1279058e0a6810b0fc20934361897314360fdc08e86890d2e012435a8641026e045404d851505ee2de42ad821b04ce059c0fa80a503be1e94046819c829b0474344869700921ad43208137022a026c349881b0d5d042e34481150136042c4af869282171a5c02486b5023a190408a809b0d122f0449e80e5026e042c361848d02c61e9433f411d823a131c0d586c4823b047436381cd156a1ae4245869f022a026c344844f170609cc2128335050205320e6c04903d61a4c02d811d03d61a4c3618973080e1b1c245824f022a026c344844f170621bc12d8259040e1b1417a8b790aca086c0e686be83d7047408a809b0d121244104897d1705047602486b50d12045404d811d01561a9c4a1869283cf250c353411d822a012408e86a703561b1428386c70416079c23486b5045e0d4411180bf1611079e024830b0d6906ae34481150136012435a8a1d029b02ac353411d81560456113814d00921ad408a869f0d5e0d3436185c10b0a2d545258bd50d89045608a814d049e089c1a484550d12113c02486b517521abc24781eb0d8a2d1c283805d0d8e0b7418881e7023a197c35c832308f606aa08ec55300ca04d408e80e5078507ae02486af08721ad20a6c11503d61b1400680490c82089c35a86af03e22fbc195805d08f21734075834d071e2f6c0a641f18d5e123c344809912fa059c29541eb822a089c234820b173608bc25481eb166a07c208ac049044e0c743628115064e0b5411386af067e2dbc320433f822a0c74362822703da2ad4024869309221a2422786b50baa2dfc485431d822a1a4c1958689001a12446108479156a17142e88034822b1a4c248822708aa1a2402486b5068e0c74362800d065611e42e285c3172e0cfc122816711961ae40b586b10d8e1164610837906fe2fbc416811500b90cfe113831d0d8a) (q (ReplayFast.packedGroup 6 0xd3e1a7835883630f740d8435d826e113c200835c8153027c054837486f3244c1b9c41701d908ce1b4823286db1acc0b1436185f6203a18bc373048a2f22187c48f070d0b8e325895f0ca90b7e238803500a614a203dc07b06321f5a166c31b12690af65fa80ec85670ff4338426d80160f72119c463110905be06e86ac82b71f245f586a504d505561e6851e827305bc119410d801a0f0443540e1824a079409c82b301c101be14d805c80bf0b7c086401989262ff2005c46f08a60db400c84950416111c03781b9001609b4202836d035a006403781b9061e002e00c836d0486056c0aa805f01da17145cb808906da090c0b3821b01362adc005415b86da002c20283470486006424a845308de082c2238b3100620b2a005c36d0486059c0378089001a002c0dc86ea80df006424a845306da11bc105844700de056c0b2c1650ead084e04d8bb082b7056c044836d057a090a0adc01906da01bc1218405068e0b2c0188c5100cd01be03782cd0686025c237801906da1784109824f0282056c5f242138112025c109800d05c6025c37842e3926a1912166c09708de006424a845306da082c223826d85c600d2037c09701120034037803502ce09b2037c019012e0b34044836d01da17340068405062e01bc27e81ac862f11c4454816700162e2c3eb807b17660ef20d0c22b17c5025e237836d0032068404b416582e205920d0c4bd049a1254229820b088e2cd451a4097862e006401a81a1011200d40e9846f06da0064229820b02ce12541668407088e084c07685c5172e00340ff82d506c2125412684710f3e025c567892116210d864208c2117d624d46114317983a0062109c2cd06c1006600c840506da022407685c5172e084c4d382448427006410984bd0db60c5c044847107210c5e0448213003212f4006800b05131b6c1fe878e8033022407685c5172e006401a8167048a1dba00cc08901da17145cb803502ce091400c82cd0ae61dd4144805c8427006404480ed0b8a2e5c109803502ce0182008c34300560042109c40506da269c00c808901da17145cb8061848a084a00cc08906da03b42e28b970486059c00c80610436026c55b80ed0b8a2e5c0b38245001a2b2c0054061811203b42e28b9706da090c0b3845308de05c43ab8061093e3034223406186da090c0b88167011203b42e28b970eae00ac0304219801a14aa00cc7b5003101861b6845308de08642234019811203b42e28b9706da090c0b38317174a004c030801912420ecc45043178156022407685c5172e0db41218167048a2b2c3fa4219888a081c10c430f892a082c1718568859b0f3c1b68a3301120db41218c03057b059c006826d8dd6002a0f4c31703d20af2005c52b0826107c5e740038006002a070c00301c1098e00184c484832be44348b02846710041c1410b8972042a10bc4c71089042e085864d1061042e03b810b078e058a085c8450e76042c4088077062e0a0c1bb81e907120af437b89eb0e7219ac10b816283d30a0c20d8497070106a646787a8821731344224077908a042c421807700b9042e3bb849303d208cc39d877f00ba090422e84d10352098c41b810b0e75098e01a8167048a0e542e783a2835311743f989eb080600d437b81670bba06ac00681a884831dfc39d8831048227ac01a8167048a0e542e78a4a8483175c0b38035106e042e3dd810a846707a4119824118810976406825d0ccd090639d877f0f5207ec104800d0482204412e866b061e108212ec09f1785090639d877f05a620c418985d3124908ce0f4873b0efe01741048c031072003422d88bd08ea026c2e28b97048a059c465883d0d0a20420f4c23303d2090425e824d00ba300c236820b171213a2120c1e9059a3102119c23303f700340fd423383d20174601883908b6003423a85c5089230645b5826a83f71cec37b8521106d07a60f4800d13d619a20f4c03502ce02ac39d87f3107a0fec3fa41dd88ea17145cb81a904362b240ea41a988ea17145cb82450c9e06a43b941d5801a11d42e28b97048a1df4426876c839707745c88acc8353027c13141a184561604275867a821300d403089d30485022e587808b1605041e149805c81170be458580c9060629d2029cbe507ad01462db821a809f11a4377404d81360772002c72d0c96015c36a4003800a000c006863b0a4e16bc5aa8544800b000c002804f00a618fc2bd85c50b0606843164005800a18e408385c50b5a052c1f6810900a6014402681e906d20fc41fe83fb03f617ec31184d1011501360028639020e17142d68583084e0fb4084805300a218ec30381cb009a0da42fd83f1181e09341fd8c370c46022e25e888a80e306bc3ab406f8aba12a45214005820e171400281a900dd001608385c5000a01be2c1804d809e014c31384df0c59001600181070b8a109c2498005016e18dc2b486e305be22e431d8607039617ea002c3f308da088c00180ab0212097c0298051000a2b5c56a80db040629fc1308ad2800b12e4002806f00e2014c0268bb911aa08cc12681d514be293c12e808b17ad0756001804f03aa074c61b86e30c6203ac31541a9800602ac08385c5029600340278051040e082c0d486e302ce225412085fc8213041c30a85c50b5a042434641a98c0a1384307410986f217142d68583172e109c1f6849508a6) (ReplayFast.packedGroup 6 0xc9c23d8811027207a437b8a9113d502be013864d1062042c42283b5009e20441418518814b1b7c0b14087804e193441b8027010e1b6402e40878036021c37b84bd0fe602941fd883c814b009c4188217089e0a02043c0a5010e21140dc825f003606a40b181690ab2016c3bf40a58c9a009a043c4b900ed01f60b481f7089e2422013c83d00ee009c421801b00fa12f401a816704aa03b42e285ad172e1cec3f9824507f608543bf82070aca002c41c407783fe2112013c027108601f400d84b900ee03b42e2859b107a20dc2d484bd0fe5009e42188451082009c41e407d96d6210c2248c19057901c62f282d48047072c0e1401b8046210c326801a80b30a0c02e40238cd6008c40889670e75008e00d805901da1714011809902ce01c439383ff10e501c610988a68047006c01183210d31008e0388059041a0ddc00d8321004607ea038c77f00b203b42e2873b172e07c412240598e76006c41b805906d6016400d809902e605c439a405980b202640b380ed0b8a2d545cb8215083e112437b83b10fe5016600d84710e2e0b4c136402391761a6200fc3d308d20ca200dc01b003e20c43d4873b0cd61dfc09b8023108603b42e683c9071e01dc188835e808700340f389d11195008e3bf801b0f5219ac09b8923042d007e02186f700361ea4418866b026e007c42180230a5e016402e831106b616641f388cf04cd0166297866b0e7620c400d87a9108a122c1ae86d9106d010e00f884308d2082c3cf8093045e088a011c01f0972085c421401f81da17341c780ab00361ea44188be70cd5006e01188310086007c00d884301da171439e83608087016426c873b003e006c4218777108a125412587eb0085016639d801f0036210c07685c5172e1ddc42284590132059c10a81d5040e092c023c0130fe1010e37b8561106d00ee00084f2803f04c402c8047008600ec3dc801e80b3011c00d884301da17143bf883d07f21d62023c01b0112210a021c01b108600ec008809902ce1ddc4228459001a077201dc0231061009e0f5883680470d543bb852f0036210c0068777108a0c4c2dc4021814a026200fc01b108600343bc820904b9006e39d85370c9a20c400d877f1286027c335401d885e1f9200dc5b110210026000824d04161254236855d00e2111a000c009003a006c000845308a20ab458d868b139e0bf44864009803a0004156800108a610b42148451018e00244d6401d88a6114440984f900ba006c4e18293139d006e2298451003a006c00f84f913b5007e409801b80020ab400e845113b6114c345801b132a276c000842d08520ebc02589590336058a00ec01d16360004229845101ba1a2c4d6400180020ed41c84009875a1a2a000c009000222c400ec2a910250006004802100020aa458d40018002002440989ad003626744dd81e508a612bc251845101b609c449f810304c206e40214001801200042298451015e256a004c021073200040118291003a22444a9800912a209dc013801b13fa251200ec023004200ec00e88a505f222b200ec0230522006c00f8047131e26c40cc807d03ca00744e540478042008c01d801b008e0be44cc40478332058a01dc2910732006c45589951392007c0cc807d1382011c13b802789de158c0c3402388a6114401183df13b5008e02e88b700ba0a8414d89be8043114c228802100ba0f5429840218002114c228829107ae006c458899d12b626ec4ef807d0332007c0f2801d82660aea004c1451146009c4484001801200041da8453085a10a42288b5c8013002400083b501e201642568453095e114422a81290aa20034414809f070e089406d82b0801301640788001076a006c22882b101aa036c006822b11b2234446f82610f790006078829100b212b425784a30956040400082b101aa142c00480cb1219002600480db127d000607882a9000202cc0ca830305fa2762000c45108a601641eb839902ee06e400d801d099a02f406688f111ea23ac000826111f50076228845300b20f5c1cc80f10522007447188cd0042006c46c821d010e235a00ec45108a601641eb839901e20aa4148801d120a065c47f401d803a006c10e802312d2021c4c64023803a006c10e802312de021c4ca4023843a030c00e845302ee06e400d82e7030a24cc4b081b709de13c45db8b4b0076008c4bc81d3117d061606184550456087404387a712ca0984497410181e2016400d8455112e229445188b1055222ac17e8887017a220c17380c30456223435487a681e30174409810080b3268c2298451113601644d683d70732269400d898900fa130a043c19303c606144964059803626240cf8162803703c400d805d08a6114404383db00b222c44e189cf0526276c06e89ac810f021c58d40f180360174409803f01e214720a2c021003e2542080c53101e303c447088a481e30a5414e88a2810f204c00dc01b095e080c251808704dd006e1018269071203c400d889a81e3030415788f9134a0bf44d4401b827e09a414884ad08a610c425784a308aa12ac0a2894b03ae05dc48e839d122e23140dc80f107d2006c080891a828b051413484290862064440f89a88713080c1c4839188a6114458d868a871308ac4d6438788a219d21c1c16d02390e0642f840d10cd0dd612b8488809f0c9c02741cb8136072a08ac3130229)))) (q (q (ReplayFast.packedGroup 6 0x36e096823a81ab012442540b5862e09aa000cba3000102a61a6801a808709140b3804280a7014c11a409180ce11c4005806387ba1c5a021c0430069012603183ff012202243dd804880c702a433c813300c61dbc07685c50b06018c07e87a501ca04a43fb40a980c602d2048c1ff0122018c05480b5816a122c40140b580c60ddc4898720815303b42e2859b001a23f420a841b01da1714142836f0589024603187ed06e5018e03181ff0202017404480ed0b8a15cc5cb800d06ee112406d80b501220fe40548938816b07fc0768b5508920c6c273825907f2208a048c52509ce09aa031c0fd023a045c1a380fd023a022407685c5081202440b388a701361e3445082cb05c2018c0ab409181fa102408e8495049a082c080800d06ee11c40ef80b500c606bc598810d170a034c5a9805d0122035409c41178812082c12687cd03a2045a09cc3d50481047608e8133811203b42e28b9701fa0e0c122411d811204740b682fb077e1a4208ec00d01da17142cd88b30f1d045601484b50ace151a086c3471855040606d8067011203b42e28573172e166c00680fd023a05b44598671015302a441140db83fe03f420484710696095403281010aa604fc01580da82030224076825b0b8903f619f80ed0b8a166c006816b11661c2a078caa10c9503ae18683308047175c0b3802281c7102c066408d889e1752039c0e50346103a00fc0730012207424a824d011a1024250801f00ba00e442583110e96113c0718537099e219c5fd80f10036212c16e865d01d60cda078c135165e22d2075c84b07c605d2071c84b10ca006c34e80ea811b007c02e80390e96244c425844f074e006a01cc24d0416125401c84090582032c4328867021e03b201cc01b0ff6007c15a864d0642219400680ab07be2c8a00fc067122600e45bd8865001a0b4400f404f985e006a01cc0671226217401c84c70e96219c1c0844f01c61934425403990ba244c432800d01da17142d6801f0cf20054433401f891a1d24425400980e60024027801f102e00e436c8829001a07fc4158985120d007e004801f1052025c0048821049a082c41480ed03fe171441585ad0aca0b4c5f5404f80e6002402e804f011a20841b4864d105207fc4c287d0811b025c0788828809f01cc004840704161254027808d02aa15a2046c4c7130a08bc5bb8b04809f205c41480ed012e07fc2e1882b130a2cdc44e801a8013101c246824d092a04c408081150012160429b8a39054e068c1ee80e50f0222e40468777064604ca004c173026203f439a820b026209345c48009041604c407e824d17121d5c0868b990716013a086c52f00ba058c203824d092a07841ee810d09b62ca4250887d16ea15040fe8bd0822b082c09880fd049a04045c481670eae101c246806703da17740f0800917420c94632879b013620d41fd8791022a201a004c46d0012029c2744133803614bc099880516ea0a3a099c52f0036082c07685c50b862d542c18b3710b204cc5ab82b50ff904ce00d852f10b22e7c3684115822a1fda080c13101fa1d5c203871b02022e840988407092a0a9c29b83dd15560b52080c4070e3604c407e8757049a082c0b18b890406077c0808133174200a2099c18f17420f72080c1ed00ba00a42ed818f08fa040207ec407049a082c07e4073849a082c42f8823080e04c403980fd82e206bc60d85810a5901ce3ab80730aaa019c099809b10e20784132813880e7101c126849500e607b45a482d480e721c40f0803501da02ac0b381730b8a17342c1838f0272026c03986710e6a214c07e801a80e71d5c0394139930203b2099c327170904c6105849502ca15a2094c17d0035046e0b3843a821f138c00d40ad88120d0c056406d87520eac036410b95ee2bcc1998a76820307e429985e30fbe1304149831c81e3101c464404d848a1e2c0b3804c8033019c0d840018002006206ec00102b10256000809481b7000458840cd80022d9205dc0010175032e0008b9c818f00040b040c380022ea205ec0010a1102e6000878681670004533408f8002023a056c0010f050246000856a810f000425b406d8002111a033c347064a06045f780ad1822021c0488067059617e45cd8103045601b405c8744812302cc04883250a1e0d1c20482cb00aa30445f781810422021c04d82d3018602f411587770549030e1238b9b0952030c1f0852c8187111427640b381220c94287834708120b2c02a869917de060422282111822021c220809b0312279416980b316f602f600d848f1066283c171825904e61ef45bc82f7132e0762059c22b10a10246192850f17de084404d801b001a03b42e28b9705a6202c0ec408785de0e1203bc7d704d5009e000834502861364128840900762a440328c5b108e1c340bc85468037009c00d8087182a006c0138087017a094c26b80c3021e14dc04880770fe5024612984d7021e02441104077906202cc02e807704fe2042061c0c30732009c059808707b219ca061c027010e19cc1da8537018620f441b873b0efe21fc0b140c3804e0f3441c40bd845a135c5ca8253044e03641374087810e1ea2059c087004e091c3d440af823608fc0ed40878e76009c04380af147a0ed40b18661107902be013864d045e021c02e80af0002009c08586cf106221142458377003614bc4d583111612) (q (ReplayFast.packedGroup 6 0xc4eb40db950611f4546408381060172065c2b1053102be20480ca80cb0a0402e404780ce017412a808907f2123402387850622255400d404780ca0d2412a80db008e1d0c12b8879124629240fa81350bce052c05740db87f2008a026cb9702960132048c3f9091a01e404880d701b60d444af809b0679000e00180f082b3000c4324005800600120abc003083905560018538828b000c24c4139800621aa099c003085504b600189568253000c41d41278006200208ec0030df5045e00183b8821f000c3cc410d80062b92084c003127504060018b7481fb000c28140f78006304a076c003141d03860018b5e81b7000c3b340d780061eba06ac0030f79030600187ee8173000c37640b580061cb2055c0030f4502860018804813b000c3fc40998006190a04bc0030cc5024e00186748123000c38f4089800621c2042c0030d9101fe001871480f7000c42b407980061f0203bc00310ed01d6001880880a7000c42d404b80061dc2024c0030f29011e001875e8087000c350403d800620a201cc003006a0044507403580061e42010c00300f23004432401d8006104200cc0030e21004e025816e801b01fc070400b80ce0f743974009868602e2001c01d0016006c00e8013001204240b3800308e2006407685c5172e2d5422483171759000e009800905ca000c024801f00b5002600481ff108203b42e28b97002600740068471004202ac61081670069002600982e50092007c004403581222b241bf400980120074105824b14722eac0498229086a011c1214013803a002c01a801300121604182801d02c608ac06b821f015600e444f8075018a030437c403988e2014c04c4035807202ac01a4039801203b42e281ff0e8e112403b801d04d62fac3bd8089172e1dd412281670016002401c801c806b058c0ff801d001203b42e280130112003449a8747172e00d432982450d66059c322877b001600e616f850d045602dc3b440358892308c1354013815600d40ff8747007203b42e28b97003a112401e801b03fe1d1c00180ed0b9a0e3c2e2801d089201dc021801305b611641218363069e14f43a182090f0900e607d81ff0006002412f801d001a006c01a803902ce0fd201ac0090006007402d8581097a266c0e780348073022407685c5172e0c2c122879700721dd2021cb8b04d500f625e803502ce02d201cc31901da170c59b85c50b0615cc2df897f113a02142d2400983fe0e7c01c80ed0b8a2e5c23881ff000600740f080090f6e00f41fd87650f42010c25e807b0f4d002601c80ed0b8a2e5c001801d03fe00f400484bd012300d40b38316801307fc00e8003007200f423881e101da173c1f385c502962e5c03d800901221bcc021882a812307fc00e8003007200f4050407b83fe00740018039007a11c40f082e5013a036c5dd8a1d0f0900f623881e109b603b42e18b370092025c00f820b05ca00f4048807b013b2fe433b407b81da170c59b800d00f6261c297830080f728c403d866e81230fec06181fd100e1fdc03dcbb5003500f6126801b007a0f2a01cc4710006058c048809d03c21b0401c807b0fae287c06a828900b60acc32240d581da173c1f3800d0e7e049c28283e50e1500e604e80390dd502760068949012303b42e28b9703fe058c2248b8b0139000e0ff800301222e2c0b1844901da17145cb809d84d6107c246870f1816234a048c09d000600740ff84bd012202ac238882b0cee287c0f0409d803a00d40b3800303fe11c440381e117c2210410c4003801a122c22c8003013a1bac58b409d813a0d0c00e840500060354077c5230595027600e847111520354169809880130024044400381aa003407b85c5172e00742038003002200d40b3809d092a0a9c0778101129103be0068beb1291027600e8003002203ba001c0d5000602241cd809d01b62eec28940db801a03dc2e2814b172e2094104867101b6196204ec01d0112035400680f70b9e0f9c2e2814b172e002404e801d01432f240488774813b010c37987a68013194c02186648007007402480090112058c06a800d01ee025c07e82bf0b960bcc4b386710bea19bc206845f02fe02ac4d0897510aa0a3404e80a1000503f600680f70b8a2e5c22c848b006a059c07e805d0bba056c58b810188e20dfc4ff81e081fb0034024808900120b34611894881df00d40b3800d01ee17145cb845909160c5c58b40978262025a06ac00d003a03bc01a80d502ce022427d839b04aa003407b8bc90416043a06ac0d501df0b4c25e8089001a03dc07e80ef0416093c08740fd801a0074238826509f503be144837281ab1bac1cd40398122007600e81ff01da2d540248c63089200e40778258807300345ec8948803b0434024885f0202035400e8049007201242ef401d80921e2408080d501fa012400680f70b8a2e5c23884490cda078408b8b39104a1e2c26c87fb103a026c00e40fd801a03dc12880fd022f0124238866d03c20f243d940d581aa01240ff800d01ee17341c780ab17f60d62080c00d0092040408680f70b8a160c1db8117023a28e4072801b1096169400f411d822e0404086800d009202243c480f70b8a052c5cb84fb009a0bfa08bc163020204341db800d01ee17145cb804900b603f43a586b30e0504360ff804910cd04062388103097a0de207ec0490f11) (ReplayFast.packedGroup 6 0x29940de80b880430004080813902e20f740b08b2080171c5c0044001803a002402b84d3080a002c1a38067039a110421a80011379007634581e102b2058c33080888013008c004877700ed0026010807d001201ec01e844d003a122c1398335028a1522010c1e1009200f40108093092200742d34021803a00f4226805b009212f424881e104f20e5404b400980b6008401181e1007a1014004804902fe1e2c2a1833505b203aa010c05b03c20d0c01184d9007a05640108093004e012405e81330112168c1698058804f05640f082d902fe1e2c2a1833505a60164176402182b2078426c802704a600840a180190266012404489270a01016e0b1805b004600f4226801d00ae01dc2458279072a01cc1db815f00f501ce0f0803d0046024c412804f0091016e0f0803d089a007402b8077091609e41ca8023003205a4359821b009205140bf805a8047078403981b90046024c06a801d025a257c5e0804901c2005402b80af033a01ea039c01d004600f404981e10112123400c80cf17ed015612b848b04f20dd41ca83970479008e00e80d500aa01dc02b81e100fa012401181e1003a175c0f080cf003101560f080d50972122c01e844d003a01f40248155013a02842ea827312be175c19a816700aa01ca04ec04907d6029400c401d803a00d2028c049009e005201cc04900f6035408b81091245007601c808907fa0fdc01e8019003a01ec049809d0092038406680d503c205142a4811b00a1033604483fd009e006204ec01d007201ec01e809d03c100e604483fd0032007401c80930076012400d80d5007a0b64074867900ee0d4c078403b802a134401d409d825a250a04bc36d003101ce01e8bff05d222240ac8597177e0224119813880af006c039835503c2015c01a8491089e17545bf80a102fa0ad4044407383c2113c02b8491006a2d84039801903c20db402b407380f6006c16e84d100ae0784104844f0922124c03981ab011205641b380970f1614ec090845703dd025e03d807300aa0282039c07b00ae078401a895f013605143f284371231015e039804901421ddc04b803500ae064412780890036058c0f0848d089e0ae40b4827316f208545a18357084a081c59e4057812e081400c81e102c6024c22781690c8e015c5598946812f1ddc08640738092013c06681e1006a01cc33c87a501ca2f040498109020901ce039808903c2113c246803504e60d5c050809700360ad40be409781360334126801b186e0ad420381591282068c3f28445049101ce00d81e1089e0334044848d006a19e403982b5012e0272039c035049a1e94039855c82230f140a986a281832c0453c833315f9027e117809f145a2c0c02e8af8813f08bc04f8a2502d62bc204fc22f02de05d45114099830229b2027c04f08de28e40dc85370322082c11589b2809f08ac29b8581037206446024015802a03b407e81590896033404980d500ee1754135825916fe16445bc857503c2013c096803d013224c403d805905a604a2027c0d5019a024c225804f02f201ec04f82d700360d4c34e830e813f0d040f8827c809f0224033804f014100560f08015013e01da00ac44f011203f401e80c10baa0adc066809300ee2fdc00a816717be04e2060c03d019a024c03b80c1021204ac03d40eb81d60baa060c2cf0069027e066844f0916093424a8089013e17541058131056e159409c409f811200d402584db109d025e060809f012d039e575805d15d9015600d82bf188e026c050803d02820d14044801d056a039c1278111023e161c02a82f10585039e044801d007a026c2268b6b009217540508141068a2dfc15b89b501ca309c0738119003212cc2de81a502b215c45588a3a8223093c04481110231015e02b8205021a2304323404b86ee0b9400f809301aa01dc227848d0092231c09a803504f1010e02180b5009605460b685d680fb03340a880d5032201f40f0414b889e0782071c185032a065c0a58077019a093c0ca819701c5065624a80bb0329052e00d80a101120ad40ac83670896093c0a589cd040e161c17a855f0ae1065e25280cd004101f6105824f0036123c00e807d02c5065606681028323033400c418580b603360ff801b019a05640c8818500ee122c2258bc6830b064403b8c2f0111033600d81e1089e022424684bd003a028415a827306ae273403b801b0112064420381e1003a093c0668184832312f40504185856a12345a6817c822f12e4024815501aa0fac0f0411181ca0612056c5d700910016093800480230b4409c83dd02e21ddc05680110202006c0448b27056a0282056c19107ae1a2c0888251015a02bc08089e882231a2c09c815902fe045c088419182b204740b1813902fe0eec0f0411186ca006408881e0831f05fc1fb80090313024c39b8048830f2bec02e8b04830b26d400d418193da0174537417f84260edc0518144800b20d4002417d965601ea0b6c15902da07820b8c17102c5014e1a9834d00a505e61a8815b0f55017614b805c8083010402e4175853a01720b8c3c100b905be14a805c82d70a8c02e4165853e01720b0c28b00b9056e188805c82971184183413586420c5204ac20f012903c619c858b06ae0e5c2f584188157113c0ab409d8156027404b80998a361e92031c06700c5000e00181370131000e09b805d078e))) (q (ReplayFast.packedGroup 6 0xd4443d87088027002c02380170086004c026c3d9000101262268985135d00e616a80d90052034c01c404595ba017456d4039932223da017c047001500ae022800a804f039c510400d80ba003456d400f93de28ac1818a248017014400780270016016c017817702c600ac55382f9155100ae5738438804f010c01380530056003c01784a90936129401c891f0bd2031c06e400f80a2003a01ec08f016100e602980390086009c25484a50056014401e81108073010c0158051060a00e4007403d805e003a00fc02505560a1c1d087ac801f0b54005800f020e0be457b400f803e002c578816501162d64007869900bd007e030800a80330cac56e400b803200f40248027007212942538a1700150066584804d09ea2bfc58686cb00c62c2c00f8019094a019a00cc04d0032019e0218026803f00bc0b04019895200642c6801e80c70ed402d406180c228942bb8af080c3041c0378a2280bf0f0c0ad881680b7010c0154057880a0f62000c09f00010026004814680ab002445a40538012080a028c4d50001013e0ae8000809b1214000404b97320002024c2370001011e1978000808b0cb4000404388d2000201ec467000100ee1e6800080730f44000403580120812017c3d3000100ae09e8000804f04bc000402388f60002010c22f0001005600a8664803f0024296401d80020c2404183b508fa036c4c9805d1501006e1938000803300240bb837b0aae081454f401582c6000400a864d102d005600a8009000208bc0ad87a7026e006400d882b047202a4004815b0f4e04dc3d585910b2616645cb8433087a0f9c2e382670de200041da87331046198440e801f079a01845bb8821031a071200dc009000208bc0ad87a7026e11a425c846102f2248c1a885930b1e1dd42198b37092a082c48f896b162a088c064809f00da261200cc00906aa2a1200ac0010db228f4399881d076a0052004c001046200041238537001100563308822801300045ca800901b20052004c0010146000416a800909ae005400d8275003219ca00dc25109c90066000814905aa243c24e82010a6a102408a4015801203d4001c003003500465538aa500ba2802004c13f0002135c129826e8007000c08540058002267c0a74003915e01740604001800a004425c81e10002000c00a80090112006425e804a8033078422780210035005600a800300121ed400240158006001400480190ec61d5c0008011097200540f08325034e006c04d801c80330b540008005002212e400a80388023001400884bd0045004600180050032009c58e8010804f015c03a4019857e008a002c0050031008e02b8076800b006c07b80048043015c03b80a105ba0082002c1e1000a015c011835300ed008e247808d16fe02242e080a080430d4c0104005800a01f40118009000610141a380ef16f9008e004806300050016002807700ae0784024848f0412000c0048b831126175a002c04902961202001c0030002002401181e1000a009c015802f00ce01342c8803500f2035c0918ad0806b000c01180e3000a00ac0178409001205642258046805f009c0f0811d02a200ac0ac800300120784011844b01c60004002825506920224048811d004e0154042402b8012311c01140278046038c0244023800a009c015802301261efc00d402b804e000c0008154804f000c028402380ee000e07680028033000406a400382b2000c0f081f10159000e02b80050012000401d806700fa0224076815908961234135859100f6056c000800900ae019c0ac80d500060d7a002c103000300142358000800b006c002817f03c20edc00c8077003b0d4c0c44019809e0064011801d091e00140bf800108de06840138127015602d2013c001000a11bc0d0848f02fe07842278157000a01dc1a9818e804700246238004803b100c2478005000211bc0d0817f01560782008c009156e017c5a94005800211bc002804f034100160b180050022101c08783f703c2113c13c839500921acc00c4011800a0fdc0f0801d0159001600d822b000a004408e80530086022415a8b0680432d3c044401d82da058a008c00500e20002002c0010012019c0028b7d029208ac00480670036014c5808af700ba28aa005ca2915ea017457f40058012019c27c83df0456006c0298b0e8003007400080050022002c00480670272040400d8463006a00f2005c3dd00160b52002c01d0012008400283b500460c7c5b18b730966032c068818280470004080805a800b00040808021001204e40008463000a008c0338b63005e01a2011c00900ce049c02240058046009c004802100ce000400e8167071a022407e805b02fe00ac05d801b014200141be405b82720004004802100ce049c2318045803600f60448053164a278c23f82b500e9009e004802100ce000409c808906d2009c03f80b90676006a013c139001202241b4802100ce049c231802707de16bc2d9843d07260e9401e804503c2033c0e340458012022409c802100ce049c0e0895d0e6100f6044800900ce049c1f785b3072629440e48a55031a0532013c02714a206ec1008a54804f06fc0de82011545008e004802100ce049c00e800102720224080836913ce008c0d981b5155e110405384b102f601ac2d58019037e2992011c02304022ba2011c00900ce13f456c8ab1008a) (q (ReplayFast.packedGroup 4 0x14000803b0036000c511801500b20152003c0130016011c00280010036000c0408043001a0ea4003803d0066014c008802d003d001e0058047000a003406f8007013100360058047004a064c0298044800f014c009800b008e001400080b7008200dc01d802305aa0afc0c38027024a07cc1318b4b0cae00c400383e10031000e0058003002e02fc0098047000a000401d80fb0102010c3a280b30fb60074013801100a6003c00680ff15b9000e0058047000a020402180c50e8a1da404a804b01f2000a00bc0170016011c0028002802f002c02382d50016011c00280010046037c05b80c301f100160058005005e00e2002c00b008e004c004800b01a6001401a801b0192005401481630292016400b8ae7154900d65fd8055150d007e00f80108063295c02e8a58800f001c01f805d14ae0b1c1648003010e044c079401794e629b452b84cb1501004e00980170062058c005804700020b5402b80530bb6062c1b881ac8063005c0058047009900b602e819915b9007e511819915b5005e00580c90086088c21f804e8027002c2c6804300261bd413d86aa8027002c2c68013018a087a009c0130016011c016858d004a000452382bf006602640b980350062006c00e8049004e0494028801702c6007c43640518276261c52e401780ca) (ReplayFast.packedGroup 0 0x2103fe00ac0b180030012002c0238005003a001c009800b008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20934 : (runProg 6 (evenMask 217) (s20934,get4 s20934 0) p20934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h103 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s20934 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5748 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z6796 u28 28),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,(R u62 Z2790 62),(R Z4275 u90 90)⟩,⟨⟨Z387,Z5956,Z387,Z387⟩,⟨Z1724,(R (R Z7445 u28 28) u98 98),Z1724,Z1724⟩,Z3119,(R Z5071 u84 84)⟩,⟨⟨Z657,(R Z6208 u99 99),Z657,Z657⟩,⟨(R u43 Z2206 43),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3386,Z5297⟩,⟨⟨(R Z938 u27 27),(R Z6472 u101 101),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2581,Z3733,(R Z5565 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5780 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z6839 u28 28) u95 95),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R u57 Z2945 57),Z4531⟩,⟨⟨Z460,(R Z5996 u95 95),Z460,Z460⟩,⟨Z1833,Z7520,Z1833,Z1833⟩,(R u126 Z3199 126),(R Z5146 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6264 u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z2281 76),(R (R Z7832 u99 99) u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472,(R Z5356 u90 90)⟩,⟨⟨(R Z992 u28 28),(R (R Z6536 u28 28) u95 95),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2632,Z3782,(R (R Z5605 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z5834 u109 109) u117 117),Z160,Z160⟩,⟨(R Z1472 u30 30),Z6888,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2961 121),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R u76 Z577 76),Z6059,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1931,(R (R Z7594 u28 28) u111 111),Z1931,Z1931⟩,(R Z3232 u64 64),(R Z5186 u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z6348 u119 119),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u126 Z2386 126),Z3568,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨Z1088,(R Z6614 u98 98),Z1088,Z1088⟩,Z2676,Z3854,Z5652⟩⟩,⟨⟨⟨Z291,(R Z5858 u117 117),Z291,Z291⟩,⟨Z1614,(R (R Z7024 u101 101) u111 111),Z1614,Z1614⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u76 Z594 76),(R Z6136 u95 95),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z2119 121),(R (R Z7696 u28 28) u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,(R Z5243 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6406,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2503 u111 111),Z3632,(R Z5513 u109 109)⟩,⟨⟨(R u7 Z1132 7),(R Z6704 u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2720,Z3879,(R (R Z5699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5752,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),Z6804,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2818 126),Z4375⟩,⟨⟨(R u1 Z404 1),Z5964,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1735,(R (R Z7461 u98 98) u99 99),Z1735,Z1735⟩,Z3124,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6222 u111 111),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2242,(R (R Z7763 u28 28) u111 111),Z2242,Z2242⟩,Z3427,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z6494 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2586,Z3739,(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5786 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z6844 u28 28),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R u121 Z2949 121),Z4587⟩,⟨⟨(R u76 Z477 76),(R Z6008 u101 101),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u104 Z1861 104),(R (R Z7528 u28 28) u111 111),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u126 Z3203 126),(R Z5155 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z6284 u111 111),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2285,(R (R Z7852 u111 111) u119 119),Z2285,Z2285⟩,Z3512,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨Z1046,(R Z6554 u28 28),Z1046,Z1046⟩,Z2643,Z3794,(R (R (R Z5629 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5839 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1498,(R Z6894 u99 99),Z1498,Z1498⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R u76 Z581 76),(R Z6092 u111 111),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u104 Z1966 104),(R Z7608 u98 98),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3260 u95 95) u111 111),(R Z5192 u84 84)⟩,⟨⟨Z811,Z6360,Z811,Z811⟩,(R u126 Z2393 126),Z3591,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨(R Z1100 u30 30),(R Z6638 u99 99),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2686,Z3861,Z5670⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1649,(R Z7097 u28 28),Z1649,Z1649⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z609,Z6172,Z609,Z609⟩,⟨(R Z2157 u46 46),(R Z7732 u119 119),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3333,Z5261⟩,⟨⟨Z875,(R Z6418 u98 98),Z875,Z875⟩,(R u57 Z2518 57),Z3656,(R Z5524 u109 109)⟩,⟨⟨(R u7 Z1141 7),(R Z6712 u119 119),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2731,Z3883,(R (R Z5706 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1279 121),(R Z6811 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2936 57),(R Z4407 u117 117)⟩,⟨⟨(R u65 Z422 65),Z5974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1818,Z7490,Z1818,Z1818⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z683,Z6236,Z683,Z683⟩,⟨(R u43 Z2247 43),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z974,(R Z6508 u99 99),Z974,Z974⟩,Z2608,Z3759,(R Z5582 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1439 76),(R (R Z6856 u98 98) u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2953 121),Z4651⟩,⟨⟨(R Z491 u90 90),Z6022,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z7578 u28 28),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,(R u126 Z3207 126),(R (R Z5171 u84 84) u109 109)⟩,⟨⟨(R u7 Z723 7),Z6304,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2289 u107 107),Z3530,(R Z5375 u90 90)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z6574 u95 95) u99 99),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R Z2663 u99 99),Z3806,(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5846,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1541 126),(R Z6958 u119 119),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4975 u117 117)⟩,⟨⟨(R u76 Z586 76),Z6110,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z7631 u111 111) u119 119),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u126 Z3293 126),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u1 Z830 1),(R Z6370 u98 98),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u43 Z2407 43),Z3610,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨⟨Z1105,(R (R Z6652 u99 99) u119 119),Z1105,Z1105⟩,Z2700,Z3866,(R Z5686 u109 109)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1656 u95 95),(R Z7217 u28 28),(R Z1656 u95 95),(R Z1656 u95 95)⟩,Z3071,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6182,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z2185,(R (R (R Z7741 u28 28) u98 98) u99 99),Z2185,Z2185⟩,Z3352,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z897,Z6436,Z897,Z897⟩,(R u121 Z2542 121),Z3677,Z5540⟩,⟨⟨(R u7 Z1148 7),(R Z6769 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2741,(R Z4091 u109 109),(R (R Z5728 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5772,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1312 u28 28),(R Z6831 u98 98),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u57 Z2941 57),(R Z4483 u109 109)⟩,⟨⟨Z436,Z5988,Z436,Z436⟩,⟨Z1826,Z7499,Z1826,Z1826⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5128 u84 84)⟩,⟨⟨Z701,Z6252,Z701,Z701⟩,⟨Z2254,(R (R Z7817 u98 98) u119 119),Z2254,Z2254⟩,Z3458,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨⟨Z982,(R Z6522 u111 111),Z982,Z982⟩,Z2613,Z3764,Z5586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,(R Z6867 u99 99),Z1461,Z1461⟩,(R u121 Z2957 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u76 Z573 76),Z6044,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1893 u39 39),(R (R Z7589 u28 28) u98 98),(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3211,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z6328 u101 101),(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z2318 u46 46),Z3547,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩,⟨⟨Z1076,(R (R Z6592 u95 95) u111 111),Z1076,Z1076⟩,Z2669,Z3833,(R Z5648 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5851 u56 56) u120 120),Z268,Z268⟩,⟨(R Z1574 u27 27),(R (R Z6994 u28 28) u99 99),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u57 Z3019 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u76 Z590 76),Z6126,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7687 u119 119),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3306 126),(R Z5231 u117 117)⟩,⟨⟨(R u65 Z847 65),Z6386,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3616,(R (R Z5414 u90 90) u117 117)⟩,⟨⟨Z1124,(R Z6690 u111 111),Z1124,Z1124⟩,(R (R Z2715 u84 84) u120 120),Z3875,Z5692⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5898,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R (R Z7355 u28 28) u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z3097 u28 28) u64 64),(R Z5060 u84 84)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z6194 u28 28),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u43 Z2194 43),(R (R Z7746 u28 28) u98 98),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3375,(R Z5290 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6450,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2567,Z3715,(R Z5560 u109 109)⟩,⟨⟨Z1203,Z6789,Z1203,Z1203⟩,(R u62 Z2777 62),(R (R (R Z4179 u56 56) u84 84) u120 120),Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5749 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z6798 u98 98),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,(R u62 Z2792 62),(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u1 Z389 1),Z5958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,(R (R Z7446 u28 28) u99 99),Z1726,Z1726⟩,Z3120,(R Z5072 u84 84)⟩,⟨⟨Z663,(R Z6212 u101 101),Z663,Z663⟩,⟨(R u43 Z2207 43),(R (R Z7752 u28 28) u99 99),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3388,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z940,Z6480,Z940,Z940⟩,Z2582,Z3735,(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z6840 u28 28) u98 98),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R u57 Z2946 57),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R u76 Z467 76),(R Z5998 u98 98),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1834,(R Z7521 u119 119),Z1834,Z1834⟩,(R u126 Z3200 126),(R Z5150 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z6268 u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2282,(R Z7838 u101 101),Z2282,Z2282⟩,Z3498,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨⟨Z1023,(R (R Z6538 u28 28) u98 98),Z1023,Z1023⟩,Z2634,Z3783,Z5606⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1495 u95 95),Z6890,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u121 Z2962 121),(R Z4919 u84 84)⟩,⟨⟨(R u76 Z578 76),Z6060,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7595 u28 28),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R Z3233 u64 64),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩,⟨⟨Z800,Z6356,Z800,Z800⟩,(R u126 Z2388 126),Z3569,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨⟨Z1092,(R Z6622 u98 98),Z1092,Z1092⟩,Z2680,Z3858,(R (R Z5660 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,(R Z5859 u117 117),Z292,Z292⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7026 u101 101) u119 119),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 (R u43 Z3032 43) 57),Z5010⟩,⟨⟨(R u76 Z598 76),(R Z6138 u98 98),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7705 u98 98) u99 99),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3324,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6408,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2507,Z3642,(R Z5517 u117 117)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6705 u111 111) u119 119),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2722,Z3880,(R (R (R Z5702 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5761 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6807,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2821 u117 117) u120 120),Z4383⟩,⟨⟨(R u1 Z405 1),Z5968,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u43 Z1773 43),(R Z7466 u98 98),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6224 u111 111),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u43 Z2243 43),(R Z7764 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3441,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6500 u95 95),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2590,Z3741,(R Z5577 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5787 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z6845 u28 28) u111 111),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R u121 Z2950 121),(R Z4627 u109 109)⟩,⟨⟨(R u76 Z479 76),Z6014,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u104 Z1862 104),(R Z7535 u95 95),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 Z3204 126),(R Z5156 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z6292 u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u76 Z2286 76),Z3519,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨⟨Z1047,(R (R Z6560 u28 28) u111 111),Z1047,Z1047⟩,Z2648,Z3801,(R Z5630 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5840 u56 56) u120 120),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u126 Z1530 126),(R Z6898 u111 111),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4950 u90 90)⟩,⟨⟨(R u76 Z582 76),(R Z6100 u119 119),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1975 u98 98) u101 101),(R Z7614 u99 99),(R (R Z1975 u98 98) u101 101),(R (R Z1975 u98 98) u101 101)⟩,(R (R (R Z3261 u95 95) u111 111) u119 119),(R Z5195 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6362 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u126 Z2394 126),Z3595,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R (R Z6642 u99 99) u111 111),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2691 u56 56),Z3862,Z5671⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5866 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1653 u95 95),(R Z7115 u111 111),(R Z1653 u95 95),(R Z1653 u95 95)⟩,(R u121 Z3055 121),(R (R (R Z5033 u56 56) u109 109) u120 120)⟩,⟨⟨Z620,Z6174,Z620,Z620⟩,⟨(R Z2159 u46 46),(R (R (R Z7733 u28 28) u95 95) u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3337,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z877,(R Z6424 u99 99),Z877,Z877⟩,(R u57 Z2521 57),Z3661,(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u7 Z1143 7),Z6713,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2735,Z3885,(R Z5713 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),Z6814,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2938 57),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u65 Z424 65),Z5980,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1820,(R Z7491 u28 28),Z1820,Z1820⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨Z686,Z6240,Z686,Z686⟩,⟨(R u43 Z2248 43),(R (R Z7799 u98 98) u99 99),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3452,(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z976,(R Z6512 u101 101),Z976,Z976⟩,(R Z2610 u98 98),Z3760,(R Z5583 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5821 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1447,(R Z6859 u98 98),Z1447,Z1447⟩,(R u121 Z2954 121),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z493,(R Z6028 u119 119),Z493,Z493⟩,⟨Z1876,(R Z7581 u99 99),Z1876,Z1876⟩,(R u126 Z3208 126),(R (R Z5174 u84 84) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6306,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2310,Z3531,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z6576 u95 95) u99 99),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R (R Z2665 u99 99) u119 119),Z3809,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1542 126),(R Z6961 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u76 Z587 76),Z6112,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u104 Z2067 104),(R Z7637 u101 101),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u126 Z3294 126),(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z6374 u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u43 Z2413 43),Z3611,(R Z5410 u90 90)⟩,⟨⟨Z1108,(R Z6660 u101 101),Z1108,Z1108⟩,Z2706,Z3868,Z5688⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1657 u95 95),(R (R Z7249 u28 28) u98 98),(R Z1657 u95 95),(R Z1657 u95 95)⟩,(R Z3092 u64 64),(R Z5053 u117 117)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z6188,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z2186 u98 98),(R (R (R Z7742 u28 28) u98 98) u101 101),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3353,Z5276⟩,⟨⟨Z909,(R Z6440 u111 111),Z909,Z909⟩,(R u121 Z2547 121),Z3708,(R Z5543 u109 109)⟩,⟨⟨(R u7 Z1149 7),(R Z6783 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2743,Z4099,(R (R (R Z5729 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6832 u99 99),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2942 57),(R (R Z4501 u56 56) u120 120)⟩,⟨⟨Z440,(R Z5990 u28 28),Z440,Z440⟩,⟨Z1827,(R Z7512 u28 28),Z1827,Z1827⟩,(R u126 Z3195 126),(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨Z702,(R Z6254 u28 28),Z702,Z702⟩,⟨Z2256,(R Z7828 u99 99),Z2256,Z2256⟩,Z3469,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨Z983,(R Z6524 u111 111),Z983,Z983⟩,Z2619,Z3776,Z5591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5831 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1469 u30 30),Z6879,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2958 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R u76 Z574 76),Z6048,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1894 u39 39),(R (R Z7590 u28 28) u99 99),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3229,(R Z5181 u84 84)⟩,⟨⟨(R Z780 u12 12),Z6336,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2319 u46 46),Z3563,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120)⟩,⟨⟨Z1077,(R Z6594 u95 95),Z1077,Z1077⟩,Z2670,Z3835,(R Z5649 u117 117)⟩⟩,⟨⟨⟨Z269,Z5852,Z269,Z269⟩,⟨Z1577,(R (R Z6998 u28 28) u111 111),Z1577,Z1577⟩,(R u57 Z3020 57),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R u76 Z591 76),(R Z6130 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z2089 57),(R (R Z7689 u28 28) u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3315 u120 120),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6394,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2477 u46 46) u64 64),Z3618,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨⟨Z1126,Z6694,Z1126,Z1126⟩,(R Z2716 u84 84),Z3876,Z5693⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5906,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1706 u98 98) u99 99) u101 101),Z7407,(R (R (R Z1706 u98 98) u99 99) u101 101),(R (R (R Z1706 u98 98) u99 99) u101 101)⟩,Z3114,(R Z5066 u84 84)⟩,⟨⟨Z652,(R Z6198 u95 95),Z652,Z652⟩,⟨(R u43 Z2196 43),(R (R (R Z7747 u28 28) u98 98) u119 119),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3382,(R Z5291 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6452,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2572,Z3718,(R Z5561 u109 109)⟩,⟨⟨(R Z1205 u56 56),Z6791,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u62 Z2780 62),(R (R Z4243 u56 56) u120 120),(R (R Z5740 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5750 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z6799 u99 99),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,(R u126 Z2815 126),(R Z4291 u90 90)⟩,⟨⟨(R u1 Z392 1),Z5960,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,(R Z7449 u28 28),Z1729,Z1729⟩,Z3121,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6218,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u43 Z2210 43),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3422,Z5301⟩,⟨⟨(R Z942 u27 27),(R Z6484 u111 111),(R Z942 u27 27),(R Z942 u27 27)⟩,Z2584,Z3737,(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5784 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1391 91),(R (R Z6841 u28 28) u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2947 57),(R Z4559 u109 109)⟩,⟨⟨(R u76 Z470 76),(R Z6002 u99 99),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1838,(R (R Z7523 u28 28) u98 98),Z1838,Z1838⟩,(R u126 Z3201 126),(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z6272 u101 101),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z2283 76),(R (R (R Z7841 u101 101) u111 111) u119 119),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3501,(R Z5363 u90 90)⟩,⟨⟨Z1032,(R (R Z6542 u28 28) u99 99),Z1032,Z1032⟩,Z2635,Z3787,(R Z5613 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5836 u56 56) u109 109) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1496 u95 95),(R Z6891 u28 28),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u121 Z2963 121),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u76 Z579 76),(R Z6062 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1949 u46 46),(R (R Z7596 u28 28) u119 119),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z3234 u64 64),(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R u76 Z803 76),Z6358,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u126 Z2390 126),Z3570,(R Z5401 u90 90)⟩,⟨⟨Z1095,(R (R Z6628 u98 98) u119 119),Z1095,Z1095⟩,Z2681,Z3859,Z5665⟩⟩,⟨⟨⟨Z293,(R (R Z5860 u56 56) u120 120),Z293,Z293⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7036 u119 119),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z3045 121),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z599,Z6162,Z599,Z599⟩,⟨Z2136,(R Z7708 u98 98),Z2136,Z2136⟩,Z3326,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z859,(R Z6414 u95 95),Z859,Z859⟩,(R u57 Z2509 57),Z3645,(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6708 u111 111) u119 119),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2723,Z3881,(R Z5704 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5762 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6808 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2836,(R Z4391 u109 109)⟩,⟨⟨(R u65 Z418 65),Z5970,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u43 Z1779 43),(R Z7470 u99 99),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z679,Z6226,Z679,Z679⟩,⟨(R u43 Z2244 43),(R (R Z7765 u28 28) u119 119),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3443,(R Z5308 u117 117)⟩,⟨⟨Z971,(R Z6502 u98 98),Z971,Z971⟩,Z2599,Z3756,(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5818 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1427 91),(R Z6846 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2951 121),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨(R u76 Z481 76),(R Z6018 u111 111),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u104 Z1863 104),(R (R Z7539 u98 98) u99 99),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u126 Z3205 126),(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨(R u7 Z720 7),Z6296,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u76 Z2287 76),Z3522,(R Z5371 u90 90)⟩,⟨⟨Z1049,(R Z6562 u28 28),Z1049,Z1049⟩,(R (R Z2660 u99 99) u119 119),Z3803,(R Z5631 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5841,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1535 126),(R Z6900 u119 119),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 (R u57 Z2971 57) 62),Z4968⟩,⟨⟨(R u76 Z584 76),Z6102,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7615 u99 99) u111 111),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R (R Z3263 u95 95) u111 111) u119 119),(R Z5197 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6364 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u43 Z2402 43),Z3596,(R Z5406 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R (R Z6644 u99 99) u111 111),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2694,Z3863,(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5867 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1654 u95 95),(R (R Z7129 u28 28) u98 98),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u121 (R u91 Z3057 91) 121),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z625,Z6176,Z625,Z625⟩,⟨(R Z2161 u46 46),(R (R (R Z7734 u28 28) u95 95) u99 99),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341,Z5266⟩,⟨⟨Z879,(R Z6428 u101 101),Z879,Z879⟩,(R u121 Z2535 121),Z3663,(R Z5534 u109 109)⟩,⟨⟨(R u7 Z1145 7),(R Z6738 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2738,Z3886,(R (R Z5714 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6816,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2939 57),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u65 Z428 65),Z5984,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1821,(R Z7494 u99 99),Z1821,Z1821⟩,(R u126 (R u121 Z3157 121) 126),(R Z5113 u84 84)⟩,⟨⟨Z699,Z6244,Z699,Z699⟩,⟨(R u43 Z2250 43),(R (R Z7801 u98 98) u99 99),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3454,Z5312⟩,⟨⟨Z977,Z6518,Z977,Z977⟩,(R Z2611 u98 98),Z3762,(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5824 u109 109) u117 117),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1458,(R Z6861 u98 98),Z1458,Z1458⟩,(R u121 Z2955 121),Z4671⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6032,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1879,Z7584,Z1879,Z1879⟩,(R u126 Z3209 126),(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨Z758,Z6308,Z758,Z758⟩,Z2313,Z3534,(R Z5380 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z6580 u95 95) u101 101),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2666,Z3823,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5849 u117 117),Z247,Z247⟩,⟨(R u126 Z1546 126),(R Z6991 u119 119),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u121 Z2997 121) 126),Z4977⟩,⟨⟨(R u76 Z588 76),Z6116,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z7654 u95 95) u101 101),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,(R u126 Z3302 126),(R Z5206 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z6376 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2454,Z3614,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120)⟩,⟨⟨Z1112,(R (R Z6664 u101 101) u111 111),Z1112,Z1112⟩,(R Z2713 u120 120),Z3873,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5871 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1658,(R Z7255 u28 28),Z1658,Z1658⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z6190,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R Z2187 u98 98),(R (R Z7744 u28 28) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3372,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6444,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2548 121),Z3710,(R (R Z5548 u56 56) u120 120)⟩,⟨⟨Z1182,(R Z6785 u98 98),Z1182,Z1182⟩,Z2744,(R (R Z4109 u56 56) u120 120),(R Z5734 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5776 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1375 91),Z6835,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u57 Z2943 57),(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z450,(R Z5992 u28 28),Z450,Z450⟩,⟨Z1828,(R Z7515 u99 99),Z1828,Z1828⟩,(R u126 Z3197 126),(R Z5138 u84 84)⟩,⟨⟨Z703,(R Z6256 u28 28),Z703,Z703⟩,⟨Z2259,(R (R Z7830 u99 99) u111 111),Z2259,Z2259⟩,Z3470,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨⟨Z986,Z6526,Z986,Z986⟩,Z2620,Z3778,(R (R Z5595 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1470 u30 30),Z6884,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2959 121),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u76 Z575 76),Z6056,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1897 u39 39),(R (R Z7591 u28 28) u101 101),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3230,(R Z5182 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z6340 u111 111),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2320 u46 46),Z3564,(R (R Z5395 u90 90) u109 109)⟩,⟨⟨Z1079,(R (R Z6600 u95 95) u119 119),Z1079,Z1079⟩,Z2674,Z3837,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z5854 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1579 u27 27),(R (R Z7000 u28 28) u119 119),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u57 (R u43 Z3021 43) 57),Z5002⟩,⟨⟨(R u76 Z592 76),(R Z6132 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z7690 u28 28) u99 99),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3317,Z5233⟩,⟨⟨(R u65 Z851 65),(R Z6397 u119 119),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3619,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨⟨Z1127,Z6695,Z1127,Z1127⟩,(R (R Z2717 u84 84) u120 120),Z3877,(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5942 u111 111),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1720,(R Z7413 u28 28),Z1720,Z1720⟩,Z3117,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z653,(R Z6200 u95 95),Z653,Z653⟩,⟨(R u43 Z2198 43),(R (R (R Z7748 u28 28) u99 99) u101 101),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3384,(R Z5294 u117 117)⟩,⟨⟨Z917,(R Z6460 u95 95),Z917,Z917⟩,Z2576,Z3719,(R (R Z5562 u109 109) u117 117)⟩,⟨⟨(R Z1206 u56 56),Z6793,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2781 62),(R Z4259 u90 90),(R (R Z5744 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5751 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,Z6802,Z1235,Z1235⟩,(R u126 Z2816 126),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z398 1),Z5962,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1732,(R (R Z7450 u28 28) u111 111),Z1732,Z1732⟩,Z3123,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6220,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u43 Z2212 43),(R (R (R Z7756 u28 28) u101 101) u111 111),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3425,Z5302⟩,⟨⟨(R Z943 u27 27),(R Z6492 u119 119),(R Z943 u27 27),(R Z943 u27 27)⟩,Z2585,Z3738,(R Z5573 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5785 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z6842 u28 28) u101 101),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R u57 Z2948 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z473,(R Z6004 u99 99),Z473,Z473⟩,⟨(R Z1839 u40 40),(R (R Z7524 u28 28) u99 99),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z3202 126),(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z714 7),Z6280,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z2284 76),(R (R Z7842 u101 101) u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3505,(R (R Z5365 u90 90) u109 109)⟩,⟨⟨Z1044,(R (R Z6548 u28 28) u101 101),Z1044,Z1044⟩,Z2637,Z3789,(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5837 u109 109),Z164,Z164⟩,⟨(R Z1497 u95 95),(R Z6893 u98 98),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u121 Z2964 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u76 Z580 76),(R Z6080 u101 101),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u104 Z1965 104),(R (R Z7605 u98 98) u99 99),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R Z3259 u95 95) u119 119),(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6359,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u126 Z2391 126),Z3589,(R Z5402 u90 90)⟩,⟨⟨(R Z1098 u30 30),(R (R Z6632 u99 99) u101 101),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2682,Z3860,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5861 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7091,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z3046 121),(R Z5030 u109 109)⟩,⟨⟨Z606,Z6164,Z606,Z606⟩,⟨Z2151,(R Z7714 u99 99),Z2151,Z2151⟩,Z3331,Z5258⟩,⟨⟨Z864,(R Z6416 u95 95),Z864,Z864⟩,(R u57 Z2512 57),Z3649,Z5519⟩,⟨⟨(R u7 Z1139 7),(R Z6709 u119 119),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2729,Z3882,(R (R Z5705 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5764 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6810 u98 98),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u57 Z2935 57),Z4399⟩,⟨⟨(R u65 Z421 65),Z5972,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1788 u39 39),(R Z7472 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨Z680,(R Z6232 u119 119),Z680,Z680⟩,⟨(R u43 Z2245 43),(R (R Z7766 u28 28) u111 111),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3447,(R Z5309 u117 117)⟩,⟨⟨Z973,(R Z6506 u99 99),Z973,Z973⟩,(R Z2607 u98 98),Z3758,(R (R (R Z5581 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5819 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z6847 u28 28) u119 119),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R u121 Z2952 121),(R Z4647 u109 109)⟩,⟨⟨Z484,(R Z6020 u111 111),Z484,Z484⟩,⟨Z1864,(R Z7566 u119 119),Z1864,Z1864⟩,(R u126 Z3206 126),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6298,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u76 Z2288 76),Z3528,(R (R Z5374 u90 90) u109 109)⟩,⟨⟨Z1054,(R (R Z6565 u28 28) u119 119),Z1054,Z1054⟩,(R Z2661 u119 119),Z3805,Z5636⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5844 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1536 126),(R Z6911 u101 101),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4971 u109 109)⟩,⟨⟨(R u76 Z585 76),Z6108,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7630 u111 111),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u126 Z3291 126),(R Z5201 u90 90)⟩,⟨⟨(R u1 Z828 1),(R Z6368 u95 95),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2404,Z3609,(R Z5407 u90 90)⟩,⟨⟨Z1103,(R Z6646 u99 99),Z1103,Z1103⟩,Z2695,Z3864,(R (R (R Z5684 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1655 u95 95),(R (R Z7130 u28 28) u99 99),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z631,Z6180,Z631,Z631⟩,⟨(R Z2183 u98 98),(R (R Z7737 u28 28) u95 95),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3351,(R Z5273 u117 117)⟩,⟨⟨Z882,Z6434,Z882,Z882⟩,(R u121 Z2541 121),Z3675,(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u7 Z1146 7),(R Z6754 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2740,Z4075,Z5715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5771 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6829 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2940 57),Z4467⟩,⟨⟨(R u65 Z431 65),Z5986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1822,Z7497,Z1822,Z1822⟩,(R u62 Z3181 62),(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨Z700,Z6248,Z700,Z700⟩,⟨Z2253,(R Z7813 u98 98),Z2253,Z2253⟩,Z3456,(R (R Z5336 u90 90) u117 117)⟩,⟨⟨Z980,Z6520,Z980,Z980⟩,(R Z2612 u98 98),Z3763,(R (R Z5585 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1459,(R Z6865 u99 99),Z1459,Z1459⟩,(R u121 Z2956 121),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z6040,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1888,Z7586,Z1888,Z1888⟩,(R u126 Z3210 126),(R Z5176 u84 84)⟩,⟨⟨Z774,(R Z6316 u95 95),Z774,Z774⟩,(R Z2316 u46 46),Z3545,(R Z5381 u90 90)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6588 u95 95),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2668,Z3830,(R (R (R Z5647 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5850 u56 56) u120 120),Z267,Z267⟩,⟨Z1557,(R (R Z6993 u28 28) u98 98),Z1557,Z1557⟩,Z3018,(R Z4987 u117 117)⟩,⟨⟨(R u76 Z589 76),Z6118,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z2083,(R Z7674 u101 101),Z2083,Z2083⟩,(R u126 Z3303 126),(R Z5207 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6380 u101 101),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2461,Z3615,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨Z1114,(R (R Z6672 u101 101) u119 119),Z1114,Z1114⟩,(R (R Z2714 u84 84) u120 120),Z3874,Z5691⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5872 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R (R Z7354 u28 28) u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6192,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z2188 u98 98),(R (R (R Z7745 u28 28) u98 98) u111 111),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3373,(R (R (R Z5289 u56 56) u109 109) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6448 u119 119),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2560,Z3713,(R Z5559 u109 109)⟩,⟨⟨Z1193,(R Z6786 u99 99),Z1193,Z1193⟩,Z2772,(R (R Z4111 u56 56) u120 120),(R (R Z5735 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5777,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6837,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,(R u57 Z2944 57),(R Z4523 u109 109)⟩,⟨⟨Z459,(R Z5994 u95 95),Z459,Z459⟩,⟨Z1832,Z7518,Z1832,Z1832⟩,(R u126 Z3198 126),(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨Z704,(R Z6260 u95 95),Z704,Z704⟩,⟨Z2279,(R (R (R Z7831 u99 99) u111 111) u119 119),Z2279,Z2279⟩,Z3471,(R Z5350 u90 90)⟩,⟨⟨Z989,(R Z6532 u119 119),Z989,Z989⟩,Z2623,Z3780,Z5596⟩⟩,⟨⟨⟨Z141,(R (R Z5833 u109 109) u117 117),Z141,Z141⟩,⟨(R Z1471 u30 30),Z6886,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2960 121),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R u76 Z576 76),Z6058,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1924,(R Z7593 u28 28),Z1924,Z1924⟩,Z3231,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R u76 Z796 76),Z6342,(R u76 Z796 76),(R u76 Z796 76)⟩,Z2321,Z3566,(R (R Z5396 u90 90) u109 109)⟩,⟨⟨Z1082,(R (R Z6602 u98 98) u99 99),Z1082,Z1082⟩,Z2675,Z3840,(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5857 u56 56) u117 117) u120 120),Z290,Z290⟩,⟨Z1606,(R (R Z7003 u95 95) u101 101),Z1606,Z1606⟩,(R u57 Z3029 57),(R Z5008 u117 117)⟩,⟨⟨(R u76 Z593 76),(R Z6134 u95 95),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z2117 121),(R Z7693 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,Z5241⟩,⟨⟨(R u65 Z853 65),(R Z6400 u119 119),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3620,(R Z5417 u90 90)⟩,⟨⟨Z1128,(R Z6702 u111 111),Z1128,Z1128⟩,(R (R Z2718 u84 84) u120 120),Z3878,Z5696⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5950 u119 119),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1723,(R Z7428 u101 101),Z1723,Z1723⟩,Z3118,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z654,(R Z6206 u99 99),Z654,Z654⟩,⟨(R u43 Z2200 43),(R (R Z7750 u28 28) u99 99),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3385,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z921,(R Z6468 u99 99),Z921,Z921⟩,Z2579,Z3722,(R (R (R Z5563 u56 56) u109 109) u120 120)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6795,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u62 Z2789 62),(R Z4267 u90 90),(R (R (R Z5747 u56 56) u117 117) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20934 ok20934)
