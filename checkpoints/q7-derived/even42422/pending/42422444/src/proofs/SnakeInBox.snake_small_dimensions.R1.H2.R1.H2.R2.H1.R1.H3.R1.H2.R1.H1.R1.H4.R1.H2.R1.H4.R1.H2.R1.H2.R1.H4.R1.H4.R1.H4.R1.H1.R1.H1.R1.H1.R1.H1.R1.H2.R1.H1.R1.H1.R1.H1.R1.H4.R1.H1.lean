import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771235459100) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1035911484024717336) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206733) (lf 1117018059967332404) (lf 15101206733) (lf 15101206733)) (node (lf 141303956185305) (lf 828747003226963980) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155211) (lf 9328558124) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 9150566931048665137180) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 1026926274868314176) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 14496727060) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 126452897726518) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028272) (lf 139651667968076) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 1103473177297993736) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 972891879056736282) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14564335753) (lf 119852807913516) (lf 14564335753) (lf 14564335753)) (node (lf 1144045712428351662) (lf 936845487368699952) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3252619) (lf 882806693846089776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 1008892084880637963) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 10469687324) (lf 12550791339) (lf 12550791339)) (node (lf 1531287650685304852) (lf 1144019866924613686) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105565) (lf 6272640659568023879692) (lf 2105565) (lf 2105565))) (node (node (lf 918820095354028164) (lf 125351036813323) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136352328261784) (lf 15435874348) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 8412697194487219961932) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 7453340371076686266388) (lf 3408153) (lf 3408153))) (node (node (lf 85771907383428) (lf 1144016568389681163) (lf 85771907383428) (lf 85771907383428)) (node (lf 6644342851) (lf 126458467762266) (lf 6644342851) (lf 6644342851)) (node (lf 9076843046387410583718) (lf 738671711003901972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 127555160834096) (lf 3244363) (lf 3244363))) (node (node (lf 103914386137229) (lf 1144037459715145824) (lf 103914386137229) (lf 103914386137229)) (node (lf 8043708269824413548682) (lf 5637586996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1103512763743715396) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 118760007991358) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 85767544537116) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 139646433148982) (lf 52232909905995) (lf 52232909905995)) (node (lf 141304358887615) (lf 7453340366678639755276) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695903) (lf 5637570571) (lf 1695903) (lf 1695903)) (node (lf 846779546229620890) (lf 12885426230) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214430691536) (lf 1035953265466703956) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227943) (lf 127553416003606) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 112159514853452) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758931139) (lf 5771788332) (lf 13758931139) (lf 13758931139)) (node (lf 15906463915) (lf 2007224) (lf 15906463915) (lf 15906463915)) (node (lf 3424599) (lf 127557308317776) (lf 3424599) (lf 3424599))) (node (node (lf 14966579355) (lf 9371648634557661675544) (lf 14966579355) (lf 14966579355)) (node (lf 8707854109071898132676) (lf 105558753935412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795)) (node (lf 702645106632753163) (lf 999917877686157380) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 1122439) (lf 14630871130) (lf 1122439) (lf 1122439)) (node (lf 4362477615) (lf 8264979100320919928860) (lf 4362477615) (lf 4362477615)) (node (lf 999919527894007962) (lf 8412634134196832010298) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248821441) (lf 6124994653782087483412) (lf 17248821441) (lf 17248821441))) (node (node (lf 936845489248239752) (lf 102263909990454) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96114251527134608856825886) (lf 136351925076026) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 59930162520101) (lf 1144050653250650198) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375413) (lf 972886381230080022) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 126452897726548) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 102260219002924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 1103496268921569316) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 855785095410728998) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 1035911484024455192) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 136347495596084) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 972881982243979272) (lf 8523800663) (lf 8523800663)) (lf 83568521052171)))) (node (node (node (node (lf 548883) (lf 85770967105564) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 1035911484024733720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1008921229322190992) (lf 1144050653250650164) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 972862191302819852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1155085) (lf 102258474057739) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 9371972895929856196636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202833862875) (lf 8486484164185122619456) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 7674584206371291693076) (lf 3326221) (lf 3326221))) (node (node (lf 46732801155093) (lf 864793392096739386) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389105) (lf 15301640276) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 134704671031304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 1044953871141371930) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 139647305891926) (lf 1286173) (lf 1286173)) (node (lf 972891882010476680) (lf 125351037157420) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449944145) (lf 118759067967536) (lf 7449944145) (lf 7449944145)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 126454307012636) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 1008918473160097846) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 8191102043237306908684) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 139646432804875) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957909034) (lf 12482723892) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818512) (lf 9372062994310682837068) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244315) (lf 7674755343157132083220) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 105562176667712) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 134704671129620) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 13960151120) (lf 3490125) (lf 3490125))) (node (node (lf 990895282651873428) (lf 1117018061242564708) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 42336231399437) (lf 126450682740788) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 1103512763877933126) (lf 1007667) (lf 1007667)) (node (lf 3441023) (lf 936856486981271620) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 1144000075715215388) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844702937114) (lf 1117012562409111606) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204310257855) (lf 8191246158425383026700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1140957193) (lf 9328836660) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 14630469686) (lf 12953559197) (lf 12953559197)) (node (lf 6913024067) (lf 1144040757645852756) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 7674593214670058078230) (lf 3195179) (lf 3195179))) (node (node (lf 119307280507029) (lf 1026932871938015239) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758931077) (lf 126450682724396) (lf 13758931077) (lf 13758931077)) (node (lf 15235375275) (lf 13556998218) (lf 15235375275) (lf 15235375275)) (node (lf 3391835) (lf 130857453863016) (lf 3391835) (lf 3391835))) (node (node (lf 999903581552459926) (lf 102264782405656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854107422429315212) (lf 1035933474257109044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 91268592222216) (lf 991349) (lf 991349)) (node (lf 83565836697611) (lf 8781650087062056714310) (lf 83565836697611) (lf 83565836697611)))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 8412634117704157593628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305037) (lf 1035930175722389562) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 7453160227091591118868) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 112159514787894) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117051) (lf 12885606464) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076773038304280644) (lf 8486529214475047567450) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 1071975468637208598) (lf 3506485) (lf 3506485))) (node (node (lf 85232590831888008332066826) (lf 139647037456468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14564335815) (lf 1035930175722176556) (lf 14564335815) (lf 14564335815)) (node (lf 1957999) (lf 1103478676869480486) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 1044936279760633894) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 83568521297944) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 125351037157428) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575)) (lf 981868290710913048)))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 8486511163792654336024) (lf 126455045701766) (lf 126455045701766)) (node (lf 5704933443) (lf 981886979388424246) (lf 5704933443) (lf 5704933443)) (node (lf 9445854496202495295672) (lf 93467883945996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 81000834017446539126980612) (lf 5637505035) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 12482723884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612367) (lf 981896874993287244) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260687) (lf 882806691967041556) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 102263910203450) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 869299194305118384) (lf 14630469718) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777095) (lf 1103475376589717516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 14496858148) (lf 3506497) (lf 3506497))) (node (node (lf 156132597514252) (lf 1117012563684425818) (lf 156132597514252) (lf 156132597514252)) (node (lf 1044953874766004360) (lf 1117012562409111596) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315529777) (lf 16443441336) (lf 7315529777) (lf 7315529777)) (node (lf 3187075) (lf 8560145030894435418160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 1105964) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 918820090991181852) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856248672278) (lf 1144026463994478646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153055660864929980) (lf 7453250294686092181516) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1695889) (lf 102263641554996) (lf 1695889) (lf 1695889)) (node (lf 105016045559979) (lf 704564) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179345) (lf 126450683002964) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 999917874464931860) (lf 3440925) (lf 3440925))) (node (node (lf 84023517438318590189256710) (lf 981890281211904064) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 136354743648356) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 855766400827375638) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375445) (lf 111063425695806) (lf 3375445) (lf 3375445))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 12249124496039062568972) (lf 918836583665713204) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395718072385586) (lf 1103509466014089296) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 83571943604235) (lf 999913478834339920) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 85767678771228) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 1035953265466703926) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 8560199054298754662412) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 5435957257) (lf 123154631229492) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 16643981366) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1035947767908483158) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 891813891356016662) (lf 3375405) (lf 3375405))) (node (node (lf 119309428007061) (lf 1144026463994478603) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 112155286749228) (lf 1630279) (lf 1630279)) (node (lf 129757540335786) (lf 16443572328) (lf 129757540335786) (lf 129757540335786)) (node (lf 3539291) (lf 909828290805055524) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 10201251864) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 981896874993221684) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 14496628744) (lf 2040053) (lf 2040053)) (lf 83571943850008))) (node (node (node (lf 1188963496839159814) (lf 15436177510) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 105564995960976) (lf 981870486714220572) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 8412697184591615311930) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7453178241490100633620) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 9060401206) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866527) (lf 126456722931776) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 111061009776666) (lf 3424567) (lf 3424567))) (node (node (lf 120407194837147) (lf 119856096297046) (lf 120407194837147) (lf 120407194837147)) (node (lf 15637995657) (lf 1026926274868150316) (lf 15637995657) (lf 15637995657)) (node (lf 8523735087) (lf 1103478677137915946) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 1044953871946678310) (lf 3285391) (lf 3285391))) (node (node (lf 10773348923200854310916) (lf 1035911484024471576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 1008926169741606964) (lf 1712209) (lf 1712209)) (node (lf 139654621749478) (lf 7674512144379207122956) (lf 139654621749478) (lf 139654621749478)) (lf 1026904286984699928)))) (node (node (node (node (lf 1138823) (lf 85770967367708) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 10469425180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 981890277923356726) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 14496661516) (lf 1007725) (lf 1007725))) (node (node (lf 702640716170477700) (lf 119852807585803) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16644571321) (lf 704556) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479582) (lf 981896874993303628) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211543) (lf 118759605043220) (lf 3211543) (lf 3211543))) (node (node (lf 702645114753925252) (lf 1008908580172857402) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620231119024) (lf 16643981398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 936825696562053132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 111062083518506) (lf 3227973) (lf 3227973))) (node (node (lf 103914386186389) (lf 1026943867054456843) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758980291) (lf 1117018059967332396) (lf 13758980291) (lf 13758980291)) (node (lf 1657385143260282928) (lf 134704671473726) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3416479) (lf 1071975470382039088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 1138740) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1116978477548273692) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930329) (lf 136347495596086) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 909828289194442764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302663) (lf 112159246352436) (lf 1302663) (lf 1302663)) (node (lf 102816351084699) (lf 15435874356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764496) (lf 1035947767908483156) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 12349259798) (lf 3227941) (lf 3227941))) (node (node (lf 83573018345606) (lf 1026926277485690944) (lf 83573018345606) (lf 83573018345606)) (node (lf 8338874188302428700867) (lf 139654620758136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 909811795379175450) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490133) (lf 122059347443786) (lf 3490133) (lf 3490133))) (node (node (lf 6375596055) (lf 85772107743256) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 1026922976333217844) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 134706148081774) (lf 2007219) (lf 2007219)) (node (lf 102263641554955) (lf 972886383914434622) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 73735) (lf 704523) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1035913683047727132) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 864793388674187322) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067233) (lf 8781650055176219508748) (lf 17249067233) (lf 17249067233))) (node (node (lf 14026940557) (lf 139646432870411) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672815) (lf 12482936890) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 1117015860944044118) (lf 15504007331) (lf 15504007331)) (node (lf 3506477) (lf 999900282413105174) (lf 3506477) (lf 3506477))) (node (node (lf 972878684850667668) (lf 119855827861588) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12027736550504854511622) (lf 125351036895276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 893005) (lf 134702523777060) (lf 893005) (lf 893005)) (node (lf 3440993) (lf 972885282657959972) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 119852807913524) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495)) (lf 864774695634010123))) (node (node (node (lf 106507) (lf 17046757502) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 1026906483659030556) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 8486421113790339317824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 104463537258516) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 119852807667723) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588751483038) (lf 13690912844) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003056068993060733092) (lf 134705744666728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 7674638252865355120666) (lf 3440955) (lf 3440955))) (node (node (lf 120407194820755) (lf 125351037157387) (lf 120407194820755) (lf 120407194820755)) (node (lf 15638143173) (lf 1008918473160097836) (lf 15638143173) (lf 15638143173)) (node (lf 17114718415) (lf 134702523875376) (lf 17114718415) (lf 17114718415)) (node (lf 3482023) (lf 8191210146121038413866) (lf 3482023) (lf 3482023))) (node (node (lf 125355399856260) (lf 8412580072309605793816) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502292496) (lf 1144034160575987764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161204) (lf 6051225687487578062860) (lf 206716307161204) (lf 206716307161204)) (lf 10470088732))))) (node (node (node (node (node (lf 286725) (lf 85770967089180) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 1143997876692221976) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432081) (lf 1144039658134208564) (lf 14027432081) (lf 14027432081)) (node (lf 141303956185273) (lf 7305604284502109274124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269899) (lf 3624239115) (lf 1269899) (lf 1269899)) (node (lf 102266595197074) (lf 8412724189696705167388) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825364451415) (lf 981890277923536960) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 136348502523958) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475369022) (lf 704596) (lf 21475369022) (lf 21475369022)) (node (lf 61029942616103) (lf 1103478674856214536) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 8191291202118238208026) (lf 3277119) (lf 3277119))) (node (node (lf 8043618172539944263818) (lf 136347495612427) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15638077577) (lf 125351037141036) (lf 15638077577) (lf 15638077577)) (node (lf 7449976937) (lf 1103496269726875696) (lf 7449976937) (lf 7449976937)) (node (lf 3375481) (lf 891813893100847152) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597579) (lf 1026906483658555403) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 119857237147676) (lf 12550758563) (lf 12550758563)) (node (lf 12544308434414017740820) (lf 112155823800374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 828753600296828940) (lf 2105533) (lf 2105533))) (node (node (lf 385041) (lf 125353654517804) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 16643981356) (lf 1531963) (lf 1531963)) (node (lf 193520556818512) (lf 9150593979034708475980) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522841) (lf 972881983049285652) (lf 3522841) (lf 3522841))) (node (node (lf 85772108734596) (lf 918839882200645643) (lf 85772108734596) (lf 85772108734596)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 1103478675661520916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391821) (lf 130853695766576) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 1144037459110920203) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 5771804724) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1103496271203270726) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 999903583229689918) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9463472261) (lf 12482723851) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 981870486713958428) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 1008926169741606966) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358756543) (lf 7674701295563557027852) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1695919) (lf 9328820276) (lf 1695919) (lf 1695919)) (node (lf 855786745484361882) (lf 13690830902) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 1117018059967332436) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 828752501456273430) (lf 3260711) (lf 3260711))) (node (node (lf 153933305790484) (lf 112159246434380) (lf 153933305790484) (lf 153933305790484)) (node (lf 15369543875) (lf 119852807651372) (lf 15369543875) (lf 15369543875)) (node (lf 16040878283) (lf 1507451) (lf 16040878283) (lf 16040878283)) (node (lf 3490135) (lf 130855843250256) (lf 3490135) (lf 3490135))) (node (node (lf 12819095703) (lf 10200907800) (lf 12819095703) (lf 12819095703)) (node (lf 8117504253868195217548) (lf 105558888153140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763)) (node (lf 702645114081869848) (lf 999917877820375110) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (node (lf 35737416605713) (lf 9150422815860589019164) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305051) (lf 9150503897146556252218) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 6272568606372032331796) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 105562176487478) (lf 1204243) (lf 1204243)) (node (lf 96114251522628260181950494) (lf 139650460008506) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 55531981545509) (lf 8412724223781565628506) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 7674755344256643710998) (lf 3391797) (lf 3391797))) (node (node (lf 32437673631771) (lf 136348502523988) (lf 32437673631771) (lf 32437673631771)) (node (lf 14027382981) (lf 981886979388424236) (lf 14027382981) (lf 14027382981)) (node (lf 1941733) (lf 134704671260708) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 891813892429758502) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 1143997876691959832) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 139646433132596) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 999917873659625480) (lf 8523800631) (lf 8523800631)) (lf 83572212531224)))) (node (node (node (node (lf 548899) (lf 85765531074571) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8265123213309972791320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 864793387331960886) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 8191048000041778364428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42334217805837) (lf 105557411594251) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461588500) (lf 9371981903129110954012) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195679) (lf 9150566950839874437184) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 864793387331960843) (lf 29139004465157) (lf 29139004465157)) (node (lf 141300197744825) (lf 15435874388) (lf 141300197744825) (lf 141300197744825)) (node (lf 108203214782563847118798918) (lf 1103509461182251016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 8781650062872800903194) (lf 3408193) (lf 3408193))) (node (node (lf 15944730714125) (lf 1008926169741606923) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044949476048404616) (lf 136347495612460) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449944113) (lf 1103509463866605616) (lf 7449944113) (lf 7449944113)) (node (lf 3473785) (lf 1071957878195994672) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7158066364012550996100) (lf 1144000076319801372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 1026932871938015286) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 8560036924712169029644) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 9060139060) (lf 1187975) (lf 1187975)) (node (lf 11585104751532957909018) (lf 12885426228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 23623114832) (lf 119852807929940) (lf 23623114832) (lf 23623114832)) (node (lf 3277083) (lf 972888580119150612) (lf 3277083) (lf 3277083))) (node (node (lf 47832446984211) (lf 105558888153099) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161584323) (lf 136354475212896) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1103509461987557396) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539277) (lf 1769656) (lf 3539277) (lf 3539277))) (node (node (lf 990895282651873420) (lf 1144039658738401380) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535388872717) (lf 136347495350324) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 1103496271471706186) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 936859785516154954) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 837755296490635292) (lf 11879702695) (lf 11879702695)) (node (lf 12765696388194831515674) (lf 1026943867054456886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140203773386943) (lf 8560181039900245147660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473613) (lf 119855827861556) (lf 3288473613) (lf 3288473613)) (node (lf 105565801365660) (lf 15033172022) (lf 105565801365660) (lf 105565801365660)) (node (lf 6913024035) (lf 1144050653250650196) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 972868789043773462) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462601) (lf 1026932871938015243) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369543813) (lf 136347495333932) (lf 15369543813) (lf 15369543813)) (node (lf 130857723248842) (lf 13959602256) (lf 130857723248842) (lf 130857723248842)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 105563317338136) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 1116998268757737524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958565) (lf 12349145096) (lf 958565) (lf 958565)) (node (lf 83572212203544) (lf 999917878491463760) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 9739988966106397196292) (lf 15301959780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105564995960976) (lf 8486421093999130017820) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101304989) (lf 1116994970223018042) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 972859992816402452) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 9060384822) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117039) (lf 119859653066816) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678076773038304280612) (lf 9150612001129799385178) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 93468823470106) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897477251082) (lf 139646433132555) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15638077639) (lf 1144016568389681196) (lf 15638077639) (lf 15638077639)) (node (lf 8523735143) (lf 1103496269055787046) (lf 8523735143) (lf 8523735143)) (node (lf 3539301) (lf 972881984257245222) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 83568655515672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 126450683002932) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375)) (lf 981868287690473483)))) (node (node (node (node (lf 1204357) (lf 85770967351324) (lf 1204357) (lf 1204357)) (node (lf 126455515504774) (lf 9371981900930087698456) (lf 126455515504774) (lf 126455515504774)) (node (lf 6107619411) (lf 1026922976333217846) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507))) (node (node (lf 112709673787525) (lf 9328820268) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512780695877238806) (lf 12885426220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699612319) (lf 1026932871938080844) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 83418980732527781374738436) (lf 102263641784378) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9445602264933595545776) (lf 15033172054) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777063) (lf 1103478675124649996) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 12349390886) (lf 3522881) (lf 3522881))) (node (node (lf 1279038238836817932) (lf 1144034161180262490) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 1144034160575987756) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 14497022075) (lf 7047094321) (lf 7047094321)) (node (lf 3219847) (lf 972886382974910512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 360459) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 981870486713892892) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419007622332438) (lf 119852807913526) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 8560054939110678544396) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 102263909990452) (lf 1302667) (lf 1302667)) (node (lf 105015911276715) (lf 14630469684) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490649) (lf 136347495612500) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473693) (lf 1044953870738718740) (lf 3473693) (lf 3473693))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 139653278580836) (lf 15235342531) (lf 15235342531)) (node (lf 15638257893) (lf 118757323137046) (lf 15638257893) (lf 15638257893)) (node (lf 3391829) (lf 111063828348996) (lf 3391829) (lf 3391829))) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 4228112411) (lf 4228112411)) (node (lf 12249124497688531337228) (lf 102260219002932) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023669) (lf 1103512764549021776) (lf 2023669) (lf 2023669)) (node (lf 85770966892555) (lf 1071971072872398928) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 13221666949) (lf 1106004) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 981870486713974812) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 1117018059967332406) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708313116862) (lf 8191291194421656813580) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 5436219409) (lf 136348502523956) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211759) (lf 17046683702) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 1117012562409111638) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 909828289865531414) (lf 3391789) (lf 3391789))) (node (node (lf 119309428007049) (lf 9060401236) (lf 119309428007049) (lf 119309428007049)) (node (lf 56630687883331) (lf 5637586988) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857051963562) (lf 1103473179177041956) (lf 130857051963562) (lf 130857051963562)) (node (lf 3318163) (lf 118759605174308) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 119856968712216) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 1026932871938015284) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269)) (lf 837753102634795032))) (node (node (node (lf 10268844169) (lf 16644104312) (lf 10268844169) (lf 10268844169)) (node (lf 105564995960976) (lf 1035913683047972892) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034775) (lf 9371927876426256826426) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 93468420816916) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 5771804683) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299262110) (lf 136352327729216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307497435301) (lf 9371972933313251541088) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 14496776218) (lf 3522871) (lf 3522871))) (node (node (lf 102814874558611) (lf 123151745466379) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564335813) (lf 1116998268757737516) (lf 14564335813) (lf 14564335813)) (node (lf 17114718439) (lf 909820591472197674) (lf 17114718439) (lf 17114718439)) (node (lf 3375473) (lf 8560289140584953397286) (lf 3375473) (lf 3375473))) (node (node (lf 11074289796) (lf 1143997876691976216) (lf 11074289796) (lf 11074289796)) (node (lf 6510223439) (lf 1026940568519524404) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 828744804203675660) (lf 2039929) (lf 2039929)) (lf 1026904284635267083)))) (node (node (node (node (lf 1204359) (lf 85767678558219) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 105563585773596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119860928987282) (lf 1026926274868150326) (lf 119860928987282) (lf 119860928987282)) (node (lf 208915397509228) (lf 130851279847436) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7526974222789667537028) (lf 119856096297004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261784) (lf 14630469676) (lf 136352328261784) (lf 136352328261784)) (node (lf 9371954918371161129118) (lf 1026932871938097228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227927) (lf 999900282278887444) (lf 3227927) (lf 3227927))) (node (node (lf 702645114753925252) (lf 1026922976333217803) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620096901296) (lf 17046683734) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266394310) (lf 118756652048396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 111062486171696) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 1117015860944044039) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698520779) (lf 102258474139700) (lf 14698520779) (lf 14698520779)) (node (lf 1657384043480219696) (lf 1103496271069052996) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3441021) (lf 891817192172601406) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630618117) (lf 1105974) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1144000075715149852) (lf 3288719399) (lf 3288719399)) (node (lf 16711884953) (lf 139646433132598) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 118759604977676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433735) (lf 112155286732811) (lf 1433735) (lf 1433735)) (node (lf 855787295844221098) (lf 16643981364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214564942040) (lf 1117012562409111636) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 111060741341206) (lf 3309861) (lf 3309861))) (node (node (lf 86871620378758) (lf 1116998269764829248) (lf 86871620378758) (lf 86871620378758)) (node (lf 1613893) (lf 3624304684) (lf 1613893) (lf 1613893)) (node (lf 16040960227) (lf 16443015204) (lf 16040960227) (lf 16040960227)) (node (lf 3539285) (lf 127556905664586) (lf 3539285) (lf 3539285))) (node (node (lf 6375858207) (lf 702645108377616408) (lf 6375858207) (lf 6375858207)) (node (lf 121509793849485) (lf 1035930175722176564) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1103512766159634536) (lf 2023651) (lf 2023651)) (node (lf 9060401163) (lf 972888582937722942) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 1138774) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1116978477548355612) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867162) (lf 8043645209526441345082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067201) (lf 8781695091172493295628) (lf 17249067201) (lf 17249067201))) (node (node (lf 11879456905) (lf 139647305891892) (lf 11879456905) (lf 11879456905)) (node (lf 69823216672799) (lf 119859250413626) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 1035953265466703958) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 1044936278686892054) (lf 3522861) (lf 3522861))) (node (node (lf 7969822186296669536392) (lf 119852807913483) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13893165251) (lf 136347495350316) (lf 13893165251) (lf 13893165251)) (node (lf 892973) (lf 101166076616740) (lf 892973) (lf 892973)) (node (lf 3490145) (lf 972886382169604132) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 136349643374616) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 123151745450036) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 936849886690279432) (lf 8121147479) (lf 8121147479)) (lf 918817891967762443))) (node (node (node (lf 221195) (lf 17046683659) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1035913683047989276) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001951) (lf 9150503900445091135552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 119856096297014) (lf 1220629) (lf 1220629)) (node (lf 1144019871287591070) (lf 119860458373196) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9003074083391570215076) (lf 675614719150833672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 8191147086930162090010) (lf 3473723) (lf 3473723))) (node (node (lf 120409073901723) (lf 125353654517846) (lf 120409073901723) (lf 120409073901723)) (node (lf 14564237449) (lf 1026932871938015276) (lf 14564237449) (lf 14564237449)) (node (lf 17114718383) (lf 101166881923120) (lf 17114718383) (lf 17114718383)) (node (lf 3539313) (lf 7674755355251759988778) (lf 3539313) (lf 3539313))) (node (node (lf 125355399856260) (lf 9371810764144247308312) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448525) (lf 1026943867054456884) (lf 14027448525) (lf 14027448525)) (node (lf 206716307144808) (lf 6125012663782550487052) (lf 206716307144808) (lf 206716307144808)) (lf 10469212171))))) (node (node (node (node (node (lf 548869) (lf 85765396856843) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 981868287690981400) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085556881) (lf 1117019159478976564) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956054201) (lf 7453178237092054122508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1400971) (lf 9328574508) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 8486511165991677591580) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451407) (lf 1026926274868330560) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 828752501322055700) (lf 3260685) (lf 3260685))) (node (node (lf 46731190542357) (lf 139647037456438) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369008) (lf 14630469716) (lf 21475369008) (lf 21475369008)) (node (lf 57731273252903) (lf 1103489669972656136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 8560226083593100328986) (lf 3309887) (lf 3309887))) (node (node (lf 8043618171440365453450) (lf 139647037456470) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638143113) (lf 136347495596076) (lf 15638143113) (lf 15638143113)) (node (lf 7449976913) (lf 936845487771353136) (lf 7449976913) (lf 7449976913)) (node (lf 3408249) (lf 936849889374634032) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335443) (lf 1026906486276390940) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 123155772080156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287650685190164) (lf 112155958018102) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2007277) (lf 7305658327697637818380) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 136347495268363) (lf 647215) (lf 647215)) (node (lf 34638576050203) (lf 17046683692) (lf 34638576050203) (lf 34638576050203)) (node (lf 23623114846) (lf 8486529206778466173004) (lf 23623114846) (lf 23623114846)) (node (lf 3162395) (lf 7453367392674450538516) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 105562176651328) (lf 1237015) (lf 1237015)) (node (lf 6644359235) (lf 139652607492186) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 101165002874900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 12752191550) (lf 3440973) (lf 3440973))) (node (node (lf 846763051944411276) (lf 1144037459983581280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921925) (lf 119852807667764) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 134704671539270) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 1044939579503476798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 12483387450) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 1035913683047710748) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002698) (lf 1026940568519524406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310388959) (lf 8191210129628363997196) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7600842271574581133446) (lf 9060401204) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559227) (lf 688182) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 1144039658134208596) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7453223278585886048278) (lf 3309863) (lf 3309863))) (node (node (lf 84122774184073) (lf 112159514869836) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311491) (lf 123151745187884) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040878251) (lf 13556949066) (lf 16040878251) (lf 16040878251)) (node (lf 3539287) (lf 14899937374) (lf 3539287) (lf 3539287))) (node (node (lf 14966579351) (lf 10200973336) (lf 14966579351) (lf 14966579351)) (node (lf 8707800064226900869260) (lf 981890277923356724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691)) (node (lf 10201653272) (lf 1044953874094161990) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1368199) (lf 15033171979) (lf 1368199) (lf 1368199)) (node (lf 4362477613) (lf 8043645193033766928412) (lf 4362477613) (lf 4362477613)) (node (lf 14832853197) (lf 981886979388637242) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 105557411676171) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405487) (lf 112163071557696) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139018789) (lf 8486511200076538052698) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 8191264178321450680342) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 136347495596043) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564253893) (lf 1008908577555300396) (lf 14564253893) (lf 14564253893)) (node (lf 1941709) (lf 1103509463061299236) (lf 1941709) (lf 1941709)) (node (lf 3424613) (lf 118759605190694) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 837753097467379736) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 119852807929908) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679)) (lf 83571944112152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776899422322716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 8412697165899917639704) (lf 95668720124038) (lf 95668720124038)) (node (lf 5839167571) (lf 918836583665713206) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 8559982881516640485388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 80999653353768227677749252) (lf 112155286667275) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 426028) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 9150593972437638709312) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 7674611227969055965204) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 102263641767994) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557171377) (lf 16643981396) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 1103512759717183496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 12349374500) (lf 3440961) (lf 3440961))) (node (node (lf 1279038238836817932) (lf 1008926172627337306) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044953874094915720) (lf 1026940568519524396) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449747505) (lf 1044931878828441648) (lf 7449747505) (lf 7449747505)) (node (lf 3506553) (lf 7453340386469849055280) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1089541) (lf 1144000075715018763) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 139648446742556) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641372183) (lf 1035940071326974006) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941693) (lf 8781397853597086302220) (lf 1941693) (lf 1941693))) (node (node (lf 1302673) (lf 3624304651) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957843482) (lf 13690830900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212121) (lf 123151745466452) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467))) (node (node (lf 47832447049751) (lf 981890280943468608) (lf 47832447049751) (lf 47832447049751)) (node (lf 15235326147) (lf 139653010145376) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 738672810515529750) (lf 8121032807) (lf 8121032807)) (node (lf 3244369) (lf 14899675230) (lf 3244369) (lf 3244369))) (node (node (lf 8117414155484147122316) (lf 1144039658134208523) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12249124497688531386436) (lf 139646432886836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 134704671621200) (lf 811059) (lf 811059)) (node (lf 3506559) (lf 118760813297738) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 13691314252) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 918820090991263772) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350219) (lf 1117015860944044086) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708850118878) (lf 8781541968785162420236) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 5435957261) (lf 119852807651339) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 15301640246) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1008926169741606998) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 8560036930209727168534) (lf 3260715) (lf 3260715))) (node (node (lf 119309428007063) (lf 1026932874555457612) (lf 119309428007063) (lf 119309428007063)) (node (lf 125907840311429) (lf 139646432870444) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857723248810) (lf 2007256) (lf 130857723248810) (lf 130857723248810)) (node (lf 3473755) (lf 7010555471708161441828) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 112160387203096) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 1144019866924613684) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 111059801817096) (lf 958549) (lf 958549)) (node (lf 83571943833624) (lf 1071984269159415912) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1188959098322862084) (lf 15436144742) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12886352046) (lf 9150503880653881835548) (lf 12886352046) (lf 12886352046)) (node (lf 14832738461) (lf 1026922976333447226) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 84672327663636) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 5637586955) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076771388835266596) (lf 9371972930014716657754) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 12349292570) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 119855827861590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638143175) (lf 918839882200645676) (lf 15638143175) (lf 15638143175)) (node (lf 7449927759) (lf 134704671277094) (lf 7449927759) (lf 7449927759)) (node (lf 3359079) (lf 8191246172719034187814) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 981868287690719256) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 136347495612468) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791)) (lf 981868290979348504)))) (node (node (node (node (lf 1335429) (lf 85767544340491) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 10469343260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 918839882200645686) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 104463000387596) (lf 1007707) (lf 1007707))) (node (node (lf 112710479126669) (lf 5771722763) (lf 112710479126669) (lf 112710479126669)) (node (lf 136902151184537) (lf 13690830892) (lf 136902151184537) (lf 136902151184537)) (node (lf 1144037465621479630) (lf 1035940071327039564) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195157) (lf 909828289731313684) (lf 3195157) (lf 3195157))) (node (node (lf 86321931657363) (lf 102260353220619) (lf 86321931657363) (lf 86321931657363)) (node (lf 1153027620231151800) (lf 15301640278) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608413863) (lf 909804098797781004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))) (node (node (lf 156132597465100) (lf 1144034160575987723) (lf 156132597465100) (lf 156132597465100)) (node (lf 12175202411205714526218) (lf 1117015860944044076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657385143260479568) (lf 134705745166440) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3375485) (lf 999917876343980080) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630585349) (lf 1105972) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1026906483658686492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711950553) (lf 125351037141046) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 7674638245168773726220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 105562176487476) (lf 1433739) (lf 1433739)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 1008926169741606996) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 828747003898052630) (lf 3490077) (lf 3490077))) (node (node (lf 711652314142883974) (lf 1026926277217255488) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 1071939182941552662) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 114362765934666) (lf 3424597) (lf 3424597))) (node (node (lf 6375596059) (lf 1144050653854679160) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082829) (lf 981886979388424244) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 134705074339934) (lf 2007267) (lf 2007267)) (node (lf 1105931) (lf 122060287705182) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221798021) (lf 688139) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1008892084880850972) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 1144039658134208566) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 1044953870201847820) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 9731940489) (lf 136347495333899) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 105565599039546) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892579) (lf 1026943867054456918) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 936849887629803542) (lf 3440941) (lf 3440941))) (node (node (lf 828746454143238280) (lf 5772050443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 56630687948871) (lf 5771804716) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1103475378200330276) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 1044936279626416164) (lf 3375457) (lf 3375457))) (node (node (lf 6644097059) (lf 123155503644696) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 1117004865827602484) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543)) (lf 837753097467133963))) (node (node (node (lf 684626317392527492) (lf 16643981323) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12886352016) (lf 1144000075715477532) (lf 12886352016) (lf 12886352016)) (node (lf 69825498701915) (lf 9372062984415078187066) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 96766955749396) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 9328836662) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689390) (lf 139650862661696) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9003074085041039229124) (lf 9372063005305799114848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 123154631229526) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638077637) (lf 112155823800364) (lf 15638077637) (lf 15638077637)) (node (lf 16040911055) (lf 1103509463463952426) (lf 16040911055) (lf 16040911055)) (node (lf 3408241) (lf 8781650069469870669862) (lf 3408241) (lf 3408241))) (node (node (lf 15302172834) (lf 7084387477402337886232) (lf 15302172834) (lf 15302172834)) (node (lf 6510223437) (lf 1035947767908483124) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 7010438364923710062604) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116976279532273688)))) (node (node (node (node (lf 1335431) (lf 85771235803164) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 112160655638556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 46734814781461) (lf 1035933474257109046) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 7453223273088327909388) (lf 2105589) (lf 2105589))) (node (node (lf 918813498284261508) (lf 123151745122315) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16644513944) (lf 15033172012) (lf 16644513944) (lf 16644513944)) (node (lf 1144037465621381278) (lf 1117004865827684428) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277079) (lf 1044936278552674324) (lf 3277079) (lf 3277079))) (node (node (lf 85772108734610) (lf 1116994970222805003) (lf 85772108734610) (lf 85772108734610)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 675621316220600340) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 114361021104176) (lf 3293511) (lf 3293511))) (node (node (lf 103914386186381) (lf 1117015860944044043) (lf 103914386186381) (lf 103914386186381)) (node (lf 14698537163) (lf 105557411676212) (lf 14698537163) (lf 14698537163)) (node (lf 1007735) (lf 134704671522884) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 909831590682116158) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483200005) (lf 442379) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 85765531271196) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 119852807929910) (lf 136354476007576) (lf 136354476007576)) (node (lf 141304358953199) (lf 7231979437793722482700) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1695879) (lf 112159514787892) (lf 1695879) (lf 1695879)) (node (lf 855787295844221082) (lf 17046683700) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564942032) (lf 1144034160575987796) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407))) (node (node (lf 86871553228934) (lf 1144019867529101376) (lf 86871553228934) (lf 86871553228934)) (node (lf 55531042086981) (lf 105557411659820) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960203) (lf 11141079078) (lf 16040960203) (lf 16040960203)) (node (lf 3359063) (lf 130855440597066) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 6862891440528599253016) (lf 10671579287) (lf 10671579287)) (node (lf 130306155323533) (lf 1144016568389681204) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635)) (node (lf 136348502523915) (lf 999917877283504190) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1144000075715231772) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 8412580091001303466042) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018081) (lf 5682272796012252938260) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 102263641554998) (lf 14026940553) (lf 14026940553)) (node (lf 96111964126363120197550110) (lf 123157785346106) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859747) (lf 1144039658134208598) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 972881983183503382) (lf 3178801) (lf 3178801))) (node (node (lf 972878684850667656) (lf 123151745449995) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15503777987) (lf 139646432886828) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 1103489671851704356) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 972891879727824932) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 125351037141044) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 118759604944904) (lf 8121147447) (lf 8121147447)) (lf 918817896196046872))) (node (node (node (lf 352267) (lf 17046790270) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 105558888316992) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 111060607123476) (lf 3227913) (lf 3227913))) (node (node (lf 46730922074131) (lf 123151745204235) (lf 46730922074131) (lf 46730922074131)) (node (lf 1144019321196232862) (lf 125358016593996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 9127813128) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 936849887898239002) (lf 3506491) (lf 3506491))) (node (node (lf 120409073868947) (lf 126452897726550) (lf 120409073868947) (lf 120409073868947)) (node (lf 15637979273) (lf 1117004865827602476) (lf 15637979273) (lf 15637979273)) (node (lf 140203773452495) (lf 1103489672657010736) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359091) (lf 1044953872215113770) (lf 3359091) (lf 3359091))) (node (node (lf 15302172804) (lf 8043699234030272217112) (lf 15302172804) (lf 15302172804)) (node (lf 123709085573325) (lf 1144037459110920244) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 6272586616372495335436) (lf 136905775456441) (lf 136905775456441)) (lf 10470121500))))) (node (node (node (node (node (lf 286739) (lf 85771235524636) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 1008889885857857560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206673) (lf 1144040757645852724) (lf 15101206673) (lf 15101206673)) (node (lf 136904835801273) (lf 7674539165976971395084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1663115) (lf 102258474057735) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 8486529180390187106332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025195727) (lf 8412697187890150195264) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 7453223277486374420500) (lf 3293453) (lf 3293453))) (node (node (lf 46730922074117) (lf 139646432886795) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115691421881) (lf 15033172052) (lf 106115691421881) (lf 106115691421881)) (node (lf 56631493189671) (lf 1103496267042521096) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 8781587012478017601562) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 139646433148939) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1044953874766020804) (lf 139646433132588) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449976881) (lf 134704671359024) (lf 7449976881) (lf 7449976881)) (node (lf 3424633) (lf 118759605272624) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 125354795368476) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 981896874993221686) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 7453232280287582666764) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 136348770959404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 442420) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556818512) (lf 9150611993433217990732) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195163) (lf 7674728321559367811092) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 105558753935371) (lf 30238650343447) (lf 30238650343447)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1103496267847827476) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 13557497930) (lf 3457357) (lf 3457357))) (node (node (lf 990878240020267148) (lf 1117018059967332363) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921869) (lf 125351036895284) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 1103509465343000646) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 1071961177267748926) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1116978477548339228) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002650) (lf 1035947767908483126) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 5771788299) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 704566) (lf 12685107357) (lf 12685107357)) (node (lf 6778806339) (lf 1117019159478976596) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 828753600967917590) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462613) (lf 981896878281670732) (lf 101715094462613) (lf 101715094462613)) (node (lf 15369609413) (lf 125351036878892) (lf 15369609413) (lf 15369609413)) (node (lf 16040681643) (lf 16443326538) (lf 16040681643) (lf 16040681643)) (node (lf 3359067) (lf 15973679214) (lf 3359067) (lf 3359067))) (node (node (lf 14966841503) (lf 10200989720) (lf 14966841503) (lf 14966841503)) (node (lf 8707854109071898132620) (lf 1026926274868150324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019663920054450) (lf 828747002958528520) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 10200743947) (lf 8560289158177139441734) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (node (lf 4362477585) (lf 8412580074508629049372) (lf 4362477585) (lf 4362477585)) (node (lf 14832853149) (lf 1008908577555513402) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7305586274501646270484) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 112159246352438) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 12885590080) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930162274341) (lf 9150593986731289870426) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 999917874599149590) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 136348770959444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15637995717) (lf 1026922976333217836) (lf 15637995717) (lf 15637995717)) (node (lf 15906676941) (lf 1103512761596231716) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 999900283486847014) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 864774695634255896) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 123151745466420) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647)) (lf 83568655269899)))) (node (node (node (node (lf 1106053) (lf 864776894657298443) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 8486484142194890063896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 102260219002934) (lf 6107603027) (lf 6107603027)) (node (lf 9187586568371679461560) (lf 8781343810401557757964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81000833945388945089052676) (lf 112159514787884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 442412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862815) (lf 9371972915721065496640) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244303) (lf 828759098391920660) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122309) (lf 102260219002891) (lf 46732801122309) (lf 46732801122309)) (node (lf 141300197695665) (lf 17046683732) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 1103472078054785036) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473729) (lf 111061680865316) (lf 3473729) (lf 3473729))) (node (node (lf 156132597514260) (lf 1026940568519524363) (lf 156132597514260) (lf 156132597514260)) (node (lf 1044953874766020744) (lf 1035947767908483116) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315726385) (lf 134704134553680) (lf 7315726385) (lf 7315726385)) (node (lf 3539321) (lf 972881984928333872) (lf 3539321) (lf 3539321)))) (node (node (node (lf 872488965) (lf 1144000076588236828) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 85765531205660) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 1117004865827602486) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1810621) (lf 7305676342096147333132) (lf 1810621) (lf 1810621))) (node (node (lf 1433745) (lf 9328574516) (lf 1433745) (lf 1433745)) (node (lf 11585104749883086422042) (lf 688180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212113) (lf 125351037157460) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391773) (lf 8781559987581718446100) (lf 3391773) (lf 3391773))) (node (node (lf 84022336846697872777953286) (lf 981890277923356683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 747680009770287126) (lf 8121032805) (lf 8121032805)) (node (lf 3342673) (lf 15570763880) (lf 3342673) (lf 3342673))) (node (node (lf 990895282651824268) (lf 1117019160485757030) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12249124497688531386380) (lf 864793387331960884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 679987) (lf 118761215451216) (lf 679987) (lf 679987)) (node (lf 3539327) (lf 118761215950928) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 85767544553500) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350171) (lf 1144037459110920246) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118846) (lf 8191264172823892541452) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3288473609) (lf 119856096297012) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 15435874358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876195) (lf 1026940568519524438) (lf 1876195) (lf 1876195)) (node (lf 3309867) (lf 972874286601994262) (lf 3309867) (lf 3309867))) (node (node (lf 101715094446217) (lf 1117004867103031372) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026932878448541828) (lf 102258474139692) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857723052202) (lf 14899126366) (lf 130857723052202) (lf 130857723052202)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 10201235480) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 112155823800372) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 114358336749576) (lf 958517) (lf 958517)) (node (lf 83572212269080) (lf 8781695136252470034526) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1188963496369373188) (lf 15435874315) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879694480) (lf 85767679016988) (lf 11879694480) (lf 11879694480)) (node (lf 1008927827197264028) (lf 1116994970223034426) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 9328820278) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866543) (lf 125357211287616) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304034852) (lf 9372063002007264231514) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 104463939911706) (lf 3408183) (lf 3408183))) (node (node (lf 102815008792731) (lf 119852807929867) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564253833) (lf 981890277923356716) (lf 14564253833) (lf 14564253833)) (node (lf 8523735119) (lf 1103509463195516966) (lf 8523735119) (lf 8523735119)) (node (lf 3457383) (lf 999917875672891430) (lf 3457383) (lf 3457383))) (node (node (lf 55528894341157) (lf 1008889885857595416) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 139646433148980) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 7453151215494289850380) (lf 17114783975) (lf 17114783975)) (lf 1008889885857349643)))) (node (node (node (node (lf 1597573) (lf 85771235786780) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 10469408796) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 105558888153142) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 111060070252556) (lf 1007675) (lf 1007675))) (node (node (lf 112710479093893) (lf 9328836652) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417560) (lf 688172) (lf 12886417560) (lf 12886417560)) (node (lf 1008928926708908190) (lf 1117004865827668044) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 936849887495585812) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657349) (lf 102263910219834) (lf 86321931657349) (lf 86321931657349)) (node (lf 1153027620231151792) (lf 15435874390) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143526599) (lf 1103496267310956556) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 111061815083046) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 1144034161448697946) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893214411) (lf 1035953265466703916) (lf 13893214411) (lf 13893214411)) (node (lf 1657385143260479536) (lf 127555697860712) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3391869) (lf 1044953872617766960) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 425995) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 1035913683047645212) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101272217) (lf 126450682986550) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 8191147079233580695564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 105015911211163) (lf 15301640244) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746397716005191888) (lf 1026940568519524436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 96767089967126) (lf 3522845) (lf 3522845))) (node (node (lf 711652314142883974) (lf 1026926274868150283) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15235375299) (lf 139653412798566) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 765696607303057434) (lf 16712016101) (lf 16712016101)) (node (lf 3473749) (lf 14497169482) (lf 3473749) (lf 3473749))) (node (node (lf 4228112407) (lf 1144050654123114616) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849541) (lf 1008908577555300404) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 134705745428584) (lf 2007251) (lf 2007251)) (node (lf 9060122635) (lf 130856380727406) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1105927) (lf 1106006) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 1026906483658768412) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 1144040757645852726) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 8560289126291302236172) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456909) (lf 139647037456436) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 112162668904506) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 1035951066443415638) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 118759605059606) (lf 3457325) (lf 3457325))) (node (node (lf 972861642219094152) (lf 9328836692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027736546106338197510) (lf 119852807667756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893029) (lf 1103478676735262756) (lf 893029) (lf 893029)) (node (lf 3408225) (lf 7453340379872779288612) (lf 3408225) (lf 3408225))) (node (node (lf 6644129827) (lf 125354526933016) (lf 6644129827) (lf 6644129827)) (node (lf 6375989319) (lf 1144026463994478644) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079)) (lf 837753102903230488))) (node (node (node (lf 1138699) (lf 16644137080) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 981870486714236956) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 8412634137495366893632) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 12349243412) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 119855827861558) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287689374) (lf 13690896460) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9003074085041039229092) (lf 9371981942711529554020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 125353386082390) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027366537) (lf 981896874993221676) (lf 14027366537) (lf 14027366537)) (node (lf 16040911023) (lf 101166881873968) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 7453340383171314171946) (lf 3457393) (lf 3457393))) (node (node (lf 125355399856260) (lf 9371783742546483036184) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510223377) (lf 1117012562409111604) (lf 6510223377) (lf 6510223377)) (node (lf 1693419988264583272) (lf 7453160222693544607756) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1143997877296545816)))) (node (node (node (node (lf 1204363) (lf 981870490002604060) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 10469670940) (lf 11745452195) (lf 11745452195)) (node (lf 1531287650685304900) (lf 1116998268757737526) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105581) (lf 972867688861040652) (lf 2105581) (lf 2105581))) (node (node (lf 918820095555379338) (lf 123154631229484) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 136352328261784) (lf 15301640236) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144036915530023070) (lf 8265123241897275113548) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293463) (lf 1071957876316946452) (lf 3293463) (lf 3293463))) (node (node (lf 83572884127876) (lf 1144016568994218042) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 9933119508) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 14496956464) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230797) (lf 1117015862219309152) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698504387) (lf 112155286749236) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 118760410144836) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 936853188446388286) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630683653) (lf 1138742) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 918820090991247388) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 125351037157430) (lf 1794139) (lf 1794139)) (node (lf 141304358887647) (lf 7305766414088694906892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1433759) (lf 9060384820) (lf 1433759) (lf 1433759)) (node (lf 855787295844155546) (lf 12482723894) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214564909264) (lf 1026943867054456916) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 14496743446) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 1144019866924613643) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 5637570604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960171) (lf 16443113520) (lf 16040960171) (lf 16040960171)) (node (lf 3408215) (lf 14497218640) (lf 3408215) (lf 3408215))) (node (node (lf 12819095707) (lf 8486204919017992585240) (lf 12819095707) (lf 12819095707)) (node (lf 130305886822541) (lf 918839882200645684) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7453115184498247565320) (lf 2023603) (lf 2023603)) (node (lf 702645113813434392) (lf 1044953873557291070) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 8043618171436002656284) (lf 35737416622125) (lf 35737416622125)) (node (lf 990912328639266970) (lf 918836584202731578) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018049) (lf 82473304375316) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 102258474139659) (lf 14027202705) (lf 14027202705)) (node (lf 96114251527134608856891422) (lf 125356808634426) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1876069) (lf 1144040757645852758) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873))) (node (node (lf 972878684850651272) (lf 125351037141003) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15503843527) (lf 918836583665713196) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 1103490771363348516) (lf 7315693613) (lf 7315693613)) (node (lf 3539297) (lf 999917875538673700) (lf 3539297) (lf 3539297))) (node (node (lf 15235063971) (lf 83566508015640) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 126450682986548) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 999900281473581064) (lf 8523800679) (lf 8523800679)) (lf 83571944095768))) (node (node (node (lf 614411) (lf 3490021387) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 8486484144393913319452) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 981890277923520576) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 114359142055956) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 125353654517814) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581121) (lf 136353133035596) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 1103472077786349576) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522875) (lf 999900282681540634) (lf 3522875) (lf 3522875))) (node (node (lf 6862900449933387776138) (lf 126453166162006) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15638143185) (lf 5772050476) (lf 15638143185) (lf 15638143185)) (node (lf 140203773452463) (lf 1103490772168654896) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391859) (lf 855785096081817648) (lf 3391859) (lf 3391859))) (node (node (lf 1368103) (lf 8486421091800106762264) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 1035953265466703924) (lf 15101206735) (lf 15101206735)) (node (lf 136905775325369) (lf 6493947545257412608012) (lf 136905775325369) (lf 136905775325369)) (lf 85764859985931))))))
set_option maxRecDepth 524288 in
private def p26284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f2851d0a31e4d1cbe03e81b3054a1cbc0b350a38086018c851509d852e3c9a845c04301aa018484547718366017414690ca8d831b04798416d80f605b2360c6c11e2d1c1631984948d3f1dc484e8133090a1a7c38282e28ee3120c240877105c51b0687886c0a1eb012c08c46c18d823bc2879c13f052d41ce025812286c3019c1b046c1848a017403d8f19054a074410e86cb0f021b04839416d82da1cbe10e86ab8e5e1aaa878c28d1d751c163a9870486331b043c0870086230c6431183108d8b06dc362501d808e407203ac04500e91a963c886a4a1df009c1a750ed810607040a2506f80ca41ba875c1d903f143a605680b1093d1b26364821c8d230fac29240a78d22029a851c14b21451aa602e86a8a1cf10dc26050e581be0f7c062414581be0f840624075828a01d2871c24d05f943865498a9105a22a9286fc71b0cf11dee3bd87150e260c1286ec24120e54236053908d0261436e05880c304dd084e0328212805f00bc04850d9816209ca86bd09f0d951a3e053868f213e01b2847c0ad017e09ba345c68b014d07f60fe82068ee31dc4053477f8f321dfc2d8507d85a22afa038c05900e11b1602c908f0ea61b141028007000641f2847c0590cfe1a7c84747718d221c0e3b88702a14f093485346a981d206c403e82a5051a059c865869b0d511b0e00680a70d86199a86ac7530d9d1c663c087188e3f03ac09a413980c604e2383c7070e3d434e1848272a1a304fc14e50cf83b607ca346c68d014d433685c8304a19703a40974219854a0862864c41308e6111a863c47319e5431603e8218a15f172485750c385a20c02860c7a70def1e6437b472f8ee21b32344c72f0e0e1a2285fc051023d42f636787530d0d42ee06b826aa123020406b9090a1731e1c386420d849608322fbc5f7216f186c3c287990f2d42d6303829ca167018c858c0eb027119ce3398738a05740ac25250af8bae17da856c7a70e931e643a447878f121e1a349c693014d1d0e3a1875d0f591cce3cc8732a037173c13d82868d8f1b1c80d82688c77178423c863aa15709ec142506784fa0b5c15547a38f4a1e8c83350a987c60312853c1bf05f919b606a866c826b018c0e181348d93029c36186c8a14b1e4436350a381aa01d2850c7810d81427e3c0867c80d30174034509d80b6029c84681328deb1e9437a509b8b9e0a1483285f680d300c403446838f261a0a7f6c5b10c363fb43be50998cee18ea84bcfdf0ec141e62d890790ec1424602680988d7f01f402e81d12122086c35f871d8f261b2235ec05d212119b604080430131199602180450359001635e86c50cca19b433c871d0009425634780a6800b001403650938d8a1d4c38e509183a2081a847c069000204ba34dc7810d35423634d87810d1d1b7e33686de800b00141ab46978f221a5a845c13f00e941c603480a720e219e2844c257210f019410650858ee21aaa83dd07b0d79420e3c886bca103018403a46a78f261a9a83fc3e7093d1c6e3c8871a8d871e4c34641838106060a34ec69d0ee21b0a83ec12f00d21a5c83dc7910cf11a563c98694a0f31e943be50778cda1b1283ac04300e907f636280a70cda1a4a0fac1f5002a07f20c3c083030d41ce0e88204830f03cc0c346dd84d2029c36e90718f221a2a837c1d904191dde2cb86718ce21dda836c5d70c7241467f085f48f2b005c01481f28cef1e8c33b86f38f2a186a17bc083030d0bd617b80bf05e919d633a86f283cb414437a41e383c607942e3506b859240e2339c6730f1941a604a83caa0cf175c82a5043a0861bd2832c7850dc71e64371466f8f0e19bc3868300a0c717342068420a0af030c24e44a78c36129c82b8796a0b341642525061894a173420687590e6a108282fc5e30c75417638486ed8f4a1bb282dc4a320b31ccc82bc7990ead4156309863a8dcb1b94181866f0e19414e3d190518f4a1b82827c287201f186c80786e48bf317242fc504d881a40da825c1290521412635887358f121cd2823c5eb0c9d41163a7875d0df91d1e3d28746a0871e943c150418cde1bc4148503f8e621cf63d2873ca07b1ac481dc7890dc940e62368095035540de2f4812908613fd62da8ff4a06b0b24318503384a60892818c56508ca0e6c1e047738c2618dc2ca87a30f4a1dca817c5f5205b128c815c7870f121d62814c6570c15409e2f182d5051d40962e6840d083d408e0ee81db058140860ed8224a03f0ba415e501d80c2036c03a44af865e12ba308c65d0c21406e3c886dca03302b40588496a02f1dc434e5015838a04f2809c0b7017a00aa808c61b0eca403e3c4879aa01b07740ef85c6a017019c30485ed06c140261f780c4a00f11a41e350058cbe1842307c5ed0c1d400e075811aa00311a41e54fff886a18427fec5d10c213fee2e885eb0c1912d61278580895f021c1f283a0893312d42578630892b126406084949ff3186c18087970f321c2a7fbc5b71feb0b247f9c46d0c613fc62228fef8c361d1c7f6c7a50f293fae0f082248ec71e643b14fe984623f9e30d86d70ef21e727f2c4690c613f8e1ff840701893f863c18fdf8f4a1e8a7eec5c90bb617e27edc0f903013f662e485dd0bf13f5e2ad82650b353f5630b827d059e0aa210ac1e104a208527e9c61508e6104c22243ad8ab20eb27e8c2650ab608c22fac5c90be9) (q (ReplayFast.packedGroup 6 0x405c334402f805e3c62185c30b0c6100be0178ef0877b096c2c0432787023eb20efd02303e5068e0a7908082c7071c24b41498d720bca034c32706c100be78b81d1047201f40a482cd03be033c0348d451a92385c114821b0d8e4354343802f0ab2424a088d0e50d9501a6034813f1e4e044406c8f351e6e164c85a8f3a8223052478b81df00d2044473e813f21463aec0d88f3702c6071c79c804b1a8e052483981a1034602741df8f35077a104431843bf9a8e033c0e8805d047201f41e88693212a435484f821b044e3c3c2088631077e3ccc01a806c82c7428c75d804b1a8e02040679073031206840d18163044e027478784110c62159c0fa44118616181414d416381d206c40e8805d047201f435f821b0d8e1b3438e82ff210a1a340b3856d054602ec1794111827e050487b8eba80d3077c78b814900d23c9c0e8805d0222054479b4111a1463aec07481b1213a3c3c067823900fa044405680b101b23cd4839818900e219e434b86a50d1604c40b4848107a610fc79c8f3d0c96127a088d0a31d7603a40d8804d1a8e08e483981890342068c04e85650c62437415181670d560872034c1df213a3c3c0268d491a8a033c78b81d100ba08e403e81491cfa039c03480310cf219ec84190a50cc61a5410286bd043a13242f382a702220a8c0c4816301321a2c05780ad01b20bf479a83d307a23cf43258f388227427c036411182221044089509d819e08e411390d6882342ac20885b10dc11e963d286ca8d73096c32641df83be032c35c8e16a1330c741ab46b99b9a3c9c86481531e6d0f7e1ef836083bf3c5c0e8823900fa077c70b8dcd0452086c36390d505fe1a1c84c86b92139426670b90031cfa00dc04641df83be373486486b9829e3c9a0efcf170292373402180d51cfa35246a282cd0d723c3c336809d08da06a431681f303be15422b6c3cd0ada031412d8f3c8d73074411c8227007a426435c821aa203155c39150ff859206a287ec5650c6143ee80884eca1f30d1c2b38ff509e943de0e1813aa1e3009409050e5a13e01c286ec30b0536195c17a50d7839e00cc10d90d700d500e601c81cf011a42f410d509980fa089c0e786c68d731b2c35c81f10aae424e30d90758e260c0a196c32d0656171a1dfc04d077e0272836c25b0c820bea7fdc6571ff5419e35c86ca8cef19dc31b505f808a42023d0c18b0f4140563ad84a2a0171ca43cd4fff81d604da3d2d0a121b91e86073872e8f3f424c1ab469f83761a7a363c2390d8d07f602e81fc8f3b184c84c400580be0012397c2430e5d086603e82188f331744805479781b641d23c9c06721c900be03c802e8d7f090435f47918c2e419a3c4c05103e51e06309906c8ef3184c82f476f80c640523b2c5d11ffd01b602c806c80df0164037406b80b201aa224c6150891111630a844489db172c276416780f6059a102c05d0409024603c8090843701f410d416980f605a21abc05f06ad023603c808c872b01fc1ca435980be0d620b5c07b02d5082602e820884170174105420780ba081a099c05b026504c602d8130825f016c097408f80f2023a1d6c3f507590a262e78288850f173c143428b8b9e0a2a212c5cd0849108e2e684228843173421042858b9e0a1210ec07d043918de30986368553185c154444b8c2a112a223c615088d0abe30b82ae855b185c15642ab8c2e0aaa2fdc5c90bf5107e2e6841e8c73184c31c44ef8b9613ba274c5cb09d113ae2e584ea80eb018c03a47418f121d02378c7890de11d763c487648e471e643cb47158f321c8a369c7990da51abe3cc86ae8d731e0435c468b8f221a2a331c7910cc51c4e38a87128dff1c5437f46eb8e2a1baa36dc7150db51ade38a86b68d471c54351475b8eba1d6a3a7c75d0e9d1ce63ae87388e531d7439446b58eba1ad23b6c7790edd1c9e3bc87268ecf1de43b345b18f4a16c23a9c7a50ed91aee3a986ba8ccf1e4c333461b8f42186a3cdc79f0c351e5e3cb861a8efb1e7430d466b8f36186a2d8c77d0b610036335800c8cd319a400646678cce0032331c66300190b7615281b304860b7286ec05d21b9432606a804321010836032820ca157173c85550b18c2a432231dc6130c7540ce0429032a053174481446118ba21842307c5d10c1d40860429020a00b174480243a1810e0e82050c08101410276040809c89ef174c27b421180ca0842107c065041d089604282249fd702147f546098ba2182209ec0630279026e040809a8133020404c409f8102027a09bc063026d13d62e984f489f3174c27c44fb8ba613ea305c5d10c1518362e8860c9fb7020c7ed4181810606020bfc08302fd06160418184a147051c38f421580ca0852755c6590c6105260a48f308d8f1b1c10d46d78ace18c2367c14721651b0609f90b282933c6c0a48f188cfb136c01541a78ef21b5a0a4c1a70d821b3c78b8ef10cfa3aac0a481471f593aae74a814d1d551b3e78b8ef100c619f48588e7c8cfb08f403e81d1054a087436587810cfa01746e680cf006201b2034c0cf00d104ee031813a834f3c6c3608f170d9e3c620d2c1a70c5e0692367d0a31de21b3c79350cb81c603ac39790039c2e062c73e46cf83a21b3c1148e168d9f052c11e8e1701961b3c0c59003008a39f2367c07d054a087436787530d0e1cbc000808ca007062470b818b2006) (ReplayFast.packedGroup 6 0x107a78cc2d105593c5e03c807d0e5d3b962ac866a9dc715643604ec58ad218da75dc661096d3abe13c82d505213ab637c903b20353aa66e684209d43133c2a54e6988ca0e6c22c4e3988ce05dc22d4e1788ea11226e6c7390f1a17e26dfc07b00fe1a7c20787a58e961e8639a8420855f16bc157479f8bae17e23cbc7850bf11dc61fa8559075d134626984d100551d1685c83028e5f09941194705821a064a381c15103511b3630d859d0bf11b2e379827b0dea0aba364c27b055d1b0603f80790d811b1e85b85f88d830fd41d746ab8c920af2354c07b00f2064234fc40f08951a6e00981f28cfb11b483582c9018a02040d544bf8c5a18bc1e044b988ca117a242c32307b70d5c1e6d0df00d90cce067806c864f13542a5421d88d606ba0e8c03506ae437c035409b8086026a09ac083091a1224062801b030104ce2298fda822310dc07ac4bf0c4212e2064c5630d8d01be0bf818301f21162017c02f1e3100e6025811e805f01bc0178f170072031c08880d101923cd470b8f271de2074409f80f5026642cc75d413382661aac798413384820744152828d0f4903d6778813f0d9239f40998f31026a3b1400980f505820b1c04c413381ce04fc39781890132004c09c41119de200e478b806f005e0444099821d1bb200e406386a900dd08760d18dcc826707446e68327027e0184063879720063cec80b4111807201bc09f802f1b9a36fc0308796807300e477840a3815a09ba01cc0391e2e01bc01780a31cd200bc0378f170072044409f813304390cc606f826e843b087485981c885c700cc036421d827e3ffc8338f31054a09040e8805d00fa0ccc75d4133a0ce00bc0378f170072028c088821d038a04ca16ec4dd0cf9087609f8fff20ce04ce0998f3082db10fc24b416b87c21272099c1d104820a9410e86cd0e063aec074828d02da3cdc171843f09621c12051c0a3049a3c9c184826c81470444360811102d6419c0e8805d04ba3cc40e480a308e2074412082a5043a1b3438186cb0d363cd475d83cf01d20a340b6813305ba0b8c2f08413085e0c14389874482d704fc7ff90670482074402e807d1e620a94051816b06620cce074828d02da1a7c79c416b83a23cc4833805d0146074412082a5043a1b3438183cd1d7603a4146816d05c610fc319849e822301740e88241022243cc79341119e4e1b2409f82ff0612419c7988333054a028c088821d017e071436690850e060b843b88633079a037c8338ead07b612140b58e510aca062404f900286670bfc364813f20ce3cc415280a3022208740e286cd0e060b84199877181ce05b42428f3886670ccc7544111826e004c07190cb0e5e035c08846c99d76050473e43db9d423abc75681b307b6028a199c3d11d590cc677183d11dc900e66e68f1700de00bc778813f01b6417c09f901d0482074401c813f203a036c030879720060cc479d83328d5304fc82f4039a116400c71c80391ea10cce72080391ead0cc639787a101ce00e46f7424386660cc42e340a380fa090c15286c880df01bc78c40758f3e081a037cef100ea1aa40648e1700ea1aa4068802f201201bc03a8f1703a2028c79882a5043a1b2c34d87711d7603ac793814721ea068415f89c880df01d4354802f00de0344804cf351cd33c9c355c24d061209aa037c0750d523c5c0e880a31e6239f41528031043a1b2c84f806e8d533bc403a802f0d521aac7934dbf9c2e033479a46ab849a031c86946a980ea3c5c0178e691b7e3cc46e681a3018e1aa43554dbf9cd23c5c03a80c7005e42748048dbf034638e2734cf1703a201d4051802f1cd2405e73e80e70e5e3cc2734c1d120063cc4152821d0d961a6c3b88ebb1b9a428c79347a58f4a0872343c40f088904460c4809880eb3c6478b802f00ea0444734426b81be09ca088cf2703a20904088821d05460934184868704d539a67348ef09c3b01448788788861b0c3431847a19c3a1e847434e699e2e01d47348f309f7715942a84e69848207441528111043901d60178e6900e93e762bc864c8347036c0d14e699cd23a52769c4cf09e93b160e1824d06120bca0d1c04503453a56126826e80eb00bc03a8e6981b6373203acef11e2e00bc80b909d1b9a090401c80751eae40747dd8f9c80eb090401c81d10f421aa473480751d2a3a1c0a5901c9cd339a4762901d029e3b4a84ec089048207448018dcd1e620a9410e86cb0d361dc403a8ebaa0e7093c1375017a02e373478b81d120e63c5c017909d1f3a01843cb8fbb82a63eea84ec1d10e5e1aa4073909d214601d474a50a380c2052c3cb509d9cd2428c76950739c821cbc35480e71bee01d46f750179e2e427412081d120e6405c72050a380c2053c3cb509da01236fa839c1890cd9419e0d98f30a02f400c1528075043a37dc365869b0ee140260c4866d1b993eb626284ec9e7b071c1794f3b861209341394f3385ce03120a2c24d038e051278dc24d1e1f036c137421b838e1c720e7c1cf0436419c0f84e518b02352626a85509a8f03ac09e46b987de1ae26a2c3eb06c11c7612d90088d8f133c2a846bf89aa148235cc64b07791aae03a8ed28d2f009408f4039845600e234ac27b0551023e1d5808e8d2702bc343c0ad05e5181672385051ca100be0178f1a8adb0a14371870b060110460a8829c84171a7410543bf8262))) (q (q (ReplayFast.packedGroup 6 0x143c04080830882103c47d89708a1f15547f988508883173404080830f361ce40d280fb0841046e0fb881d088207dc33e811b016e02cc0418971092e454a08dc67d22ae046a220c1f70cfa11c42209157131a046a220c1f70cfa25d4220811b8236225a220c82f08da18ac33e865f03ee44d441f8087010a020c064854f0aa200bc4ba860b0a1e225c4288440905f0b2432f81f712ea11c42e8883f010e02143188555132e0324417864d0ae6110613e861712e225fc4bd84410bce13142e58fec92eb17ac4b8897508ea26224cbd135010e0214041802e931b021c041846708b9223e120868a83ef07dc164867d0cbe02dc05980a9111e17ac4c684970c9a41cc18d498d8592020404188fb88ce06aa447c2c9105f19f432f80b50166453a0fbc83f0cfa02dc05a80b3010607dc24b888f0bd60bf44c68eff1f460b5c47d8165105d26364d2898d08f2265a4d2c473090626928a9c1651dfd223e33e81f70236223a89ac0b51c230084843488f816e02cc24b8083113e200444d816508e63bfa0fbc65f0c2e19f4043808322ae182c306915308ba11c48ad811b113e224c44785cd226a0fd4253411b8cbe1834305801f0022008421d853703ee046c3e18e111d09456e043808106fe0de41e151538cfa18bc32f80b50152454a8acc2830b8d455e05b80b3010e020c2de85eb093a11828aad1090949454e137831aa2a31004260514f85fa0c528a6c087010215948a7513d8e72107a428c56110a123fe2c0855291eb125c32947e3a27a172430b87e30bba17e43c2855b0e451f8e2e488ff0e461e142fc85db11e919f63f188770cfa44f64228885227a45328a7c401078d453613e85dd229a224a89ac087010a44d28a6c801110204348a1c2870dd61e3c2fc513d910a177416488930bf21e143998081010606ac0d2846701f6205c44d51358aba0324451513189d644b63b386e69ddf09e408182869cdf09e41434e5d8102020c0d2467d8cfa21126fcc2c9226119f63f188770cfa39bc05a80a904de1f8c43b8021010e00440428eef1cba44b46fc4eef810e021415380c91c22185c2e48eef0f0a3f6441f4eef8dc61c8c1428eeea25b03240fb500fa01e42aa737c7fd226a251a731c7850dc642aa72ec081010608ac1138dfe9c2320e40f7886a929b021c041848908b9251e042913d128e062c73949478102021470849418a4e13da428c087010a157c4a6467d859202dc05a80b30032020404181a5035619f407d84671cba406c37486eb0e7221444a08817128d214630b85c910a1397630b85c9117a230c467856122591f8e14a8ef50fc523be084828711c33bdc40b48518ac2186a40bc40f08411f8e14a87c310a2238445788ef04f60a1c374873920c623d23e1c7c3102e1f3c08687e2902f041408188c28f871f0c4038109102d2146428801f052a004408c9143010a020c3f18911118609f414386e10dda255c2f481291cba0a42428c7fd108a007c14a8011023202d40109087228621448a6827d010a020c8a882870dc2453c72e8129051a25c40b28e6e9cbb398c1528e5ca2a3020c46788c902ca04a472e514f84fa1bb437a82ab02ca25c4825c5e92095453613e80830f9e1fb414381650dc2397473786f5051a0aaa428c295010e020c428845f081609f48a488389cfb1ba439c842090a3007c008811908ca09f441c82870dd21ce40438081084a379473e83a910a1452e2f48129020a10c481f8420a29310848a3c2871def1bac39d4ef58102007c0088083023e06926fcc081010a020c6fc8ef504523bda8a2c011004207ca8a1c0b3003e04f28a0c77d0ce216523bbc7770ef944fe3be876709d144f604280831dd523ee4cb82d711f512161ea84848b331df43388598929b03244a651378c2e1c8a777c55b1101385604080831c2a3bba73cc5dd226d385673c818b1c29410682087a8a27715643cd51398dd6448a89bc2910bf219d43c748ff810e02142af88fea26b007c0088120a26711d422348ff819223fa898c081010611ac0d5512f816a02a4137512d881e1e863d0866aa2573cdc20f51298c5e0c6a893c5c90bea1e14892c7630e46169427551238f1e17d270cc18b1c314486027809ca23f079c0f485c6a23b127488dc0ad0811446606f8408a12b09140dd9094a22f012c13a4fcd8bbe18e27e2c24904dd3dc62ab90d28f471e8c3c14ded9f9a3dc42848fc4874f103c22343a5874e0e946f651158b9242dc7ec511384ca3fe2888c597221f19c43c5510da15a111a885c5530aca0e82862c2970c190d661e783cd06b142f6114808d217a4312074c1b101d2059a884c75b0f35441e0428253018919ee2b2854c8ccf199c33d508d80b64232882c6590c99440e0de90f581e604f2879c2b7206543c61668217057509d606b809c84db09d4057826ca1cb10dc25d50df957614bc55b50dd8636070c8714145828a0c6a86bc4390c2105160a284c0a1a71314275509d881a4272865c479216b18ec852c4a521471d6c3d6509d8c76108439a87a8a11710e4833c46b0975048e32f8630823b048c009811ca0bf0cec20f501d8aae1bca80bc2cd0629402612982faa0070fbc2c04fff81b210227edc65f1eaf0a543064f518efa19c42cd4f3b81b2027279cc2790dd60a1279bc7390f353cd6399876309d216ac20f4f31867a0ec2793c40d0e66) (ReplayFast.packedGroup 6 0x184c30b8563123646dc17486530ca214fc8dcc5bf057546de03c807d115246cc4d6491b80f201f448d91b3111146c641b862b0c3e46c425d51b383de08d28d8d1b12366158c3f946738ce63f723f9c435086e269c3f989790bb6373438c51b58ac622828d9c94b0b9e155403f8079067a0ec439287270e6a107c2d3877ca363252c315861f0aaa01fc03c807d0ac622444af81ef046a1b643948999875e0fc425e495d9296155403f807900fa158c44e899903de08d436c872907620cf44ae51af891222628d6c5d50bde17ac43788a50a5a17d28d5c7870be946a68d48998a34f01fc03c807d1fce08cc2c6877d0e4e0eba4a5c563234e15944a551a98912263a8d3c8330aaa01f403c81ef046a1b5481d86db0b9e0a142d4861aa34b0ba432751a38496084a0fcc025002607e28d0c55709d1467e2e18520a33b133c2b184f6a217442c2a64d47819e000a002c13b1a8e057a001c0030009466e1f781c70c96126a8ccc6590ca13bce02881209c33386477941e381be03d207cc0f903c51c7603080d50e3908160e682450409026e06a809a89b3136401550518bae414431b519785fa0bec16282c0a32b03e422b82f6a32706fc87a51918a26084a8c7c56509b60e642a54a15942a289c0f78a16a31b0b248c5c65b06290b7e309861705bd46260278098a30f157427449b78bb213144db85f4a30b11b40d75183881e107a8c0c7330eae12aa8bfc6371fc217e20fec1cd03f941de83b8206a213442425542b1856240828bec8530ff2043441a517b8836171a8bcc10d12a545de1328304a2eb11941e3517382ae1fd2186c30f061945c62b5850aa2df1bac145508d8bea41941434001819e08ec345908d0cf2000403546bd84821af28b6c83122d7099442351698036003c09047a38f4642ba8b3d0a1040d454e2f58608a29b44e4737503f8036003c09f811ea053168c1434fcf8f0a1b8c7374fcb83aa074c2d84fc9899a13da291c6e30515147e29185bb0a3d3f061cd854a9f7b0b1c17c4f958f0a1b8c14244ef83de157c27743db8036003c09f811f1f8d000e005800307b515b62f5902889530b1c8a9412d8036003c21d811e825704b4095843b0f8908062ab9154825b20ec81f8856825704ac1f884a9025a080432b860910ae14dc433812d0402195c304852700ce01841c48535067621b42ab84c509d21da44298739204912a6095806700c63b9c7e183f100ce018442b842b071e0e2429b85350a4e0cec433886d0aae13142748769227a214a1aac2790ad9074618e81d0825704ac09684a90402195c30485270a6e14d441d883510da219c13c83551a933dc4361d12d05090d566a48830840302f405c849c825b02f405c8fc882573f3c25480631dce04ac14a90d4825712a40338fc300ca3dbc0318ee71f96215c6f180bb0172015c3da883b025a04ac1468fbd05f617ac32b8609229a14d41ba8f9510da3f0411d80cf04020d541a980350d85378e0308de29f9f12a47da80bd01723f3c32b849c9f9f02f405c860d1f9317ac24e4fc780c63dd40308dca9eeb39dc0a08eb89ee7006c007811e9edb3f1c7b98f6d0a023dd27e3cfcf1f8e140c7e44fcf8a0a14247e746bf80ce01942f686bea2cb0b1418a5163a02a41528b0c56b0c6d405680a87aca2bf0b543bc915d8602456e38987aea2a7119c0bb81a8a29f1b8c14350bda17a40da254c43b0f8a215c431885309521d5c39987191069453605d80ab04e544d616283168f7f204c3df490d921a22c408487d2a1df119c31847d1851a1f4286ac7c510ae04a441d50bd8e7a1d5281fc8350e42214a396c1031cbd1c862068719207e40da38cc10920c507f611d81fc800b001410346ad88ce06ba342c1cd048e081a052c357014a081a089c3f902261cb2152c7190e4108e626a855284330ca41d041e388a60bda046c1e3210d001e1528229011a059c000800704710236356908521aa1a1410c800301193fce1638ff2847308e485e500f866e171a7d4c405097938f6031806102ad1efe3df87df021a1f32409ce3d100604244094e3d820a040c45f4d4990ce07bc41a49b78f0a1d8c27449b1858a18c24d2c5ef0c99267e2ec85f487bf0e341ef8390932f16b414449918b42168c8a4498988d612f2373c52f0dce1d9c275859f0b5a17d483282888dcf1b9c3c582890b4617d24bfc62d0c3e0c5a2d5c5ab083a13b24bdc1ab0352012c04e497587360f2240ec4cd103925c680583ac92cf0d0c1a5802a92af004c877494f85aa0c0a4a6c04f014123ee04380851a91229e189825d0b2d21ae2e7900e905f021c042852f019221aa414c5ed0cbe182a3f1c5c90d8d046e08d884483ef1cc439e84308237046c0fb867d0cc21f8c21a860c8fc702dc05a8087010a16ec2f685eb11fd143e082906283ef046c6fc883f0fc619f4453882903ee1106234914c83ef021c04080850106253c04580c9088207dc4c844419352253c05a80b30102008c0088463129a259c1a782fd136e0cf416b8e3c83ef0594700411b8fc6046c453883f04fa185c4b385cd03ee11042ad850e903b14cc27a450f810e02142b28551098613547f685e71361110604380830816103c25c899083ef02dc05484090cfa1f8c08d899f129e259c0438023002202141fa80c913520d3c19e8fa88237197c0fb811b0592174430b889712ae)) (q (ReplayFast.packedGroup 6 0x3ce292fc2d51ff1497681d9228a4b707bc584466f8cde17d21aac2d506a949662098cb2a4af157c391513da27a1da292ac40d19a5494e0f78a92a0d311b483452518b9a1c8a927c1090841491e3759246a49b17347f7524b84f21dfc3cb5249867a3cd266ac48319a9491e2d18284a48b04248ec49e3820a278a921c5b30b6a146a920c2e92371486690c8768a47f11e431b523d82f60bc422d85bd0ca139f62068e7ca47709e42f385b0a47344b41455237881a39f4737523588ae171a895c5cd225548ce2e692330f353e567ca8fd8a44b0b1c0bb9224a4671ce438c5231a28e1c62351c1290e761a8c0a1522f8bd6193290ac5d9242948b602680a0a45707bc914c27905091b9e23382c70dcd403e19a900ea2df45bc30d5227858a048a912c45b244716dc3184f399e72186a910cfe70469487e08691d8a43b09e490b521b85aa424a8ecc99123b1474e16a91d2a4331ce4212521783da0a1290ac52b0be9484e37486eb0e72186c2d38422a017402c21152118b9e1b1a830c47920c1483e79b8424870f11e48aa4049870e01241c7520da0ea1eba8dcd1b90ca1482e61982d51979482614c8154a40f40442754f9584f23e52902d04920c5148e29185f8a0cb41942fd52038bc2120c3ce520181820bea8ffc479199d47f62e485cb180147ee32b9046a3f317242e788d2a3ef176c36342f984a606fc17c51cf8aae473a8fac027002e047a8f9c279051147c620180c4a3df042414351ed8ba2197431850cda19a17e28f5c6e30b5e0a128f4c5e305aa18e28f3c65b0c9907960f28694a3cb108c8f1c7390ed147862f78524866f0cdc19484f4a35f14b48b091af0f51267e296899ea3bf0d1c40e51dd867613d28edc56b0a5a1e028ecc5f9203f1e143718733203d475e0f6833b09f547567ca85faa3a71b9473750b785d242da8e8c52f0b2d473e2978f70a39b1e142fd50298e4619ac3c2903b205217d28e4c531099a47228e5c4c50a52155c89f51618bbe45828e4c5ed0a35471e23a84791955270608681091381148e291878499af120c66b51c59e6a1e127d1c4831f4542e618290b90be93aa62068ea8a38716cc3184005800a057285bc65b216d048e2e88122a16b11e416890b4a37f04348315181821a460483151bd880210d425b4ea9821a3aa28ddc5350a3946de1a384fa9d53176c75451b588060d241e54fcf9f9e3f628d8c6eb1cdd46be3c390aea35b40ec14351a98b9217345f04fcd8ad63f328d3c50520a1464630987230f0a42ba8b8c1550f99454e3c285f4a2970434212911d9dee0a2a85bc5470ca542561b585250a71411e2f58650a03f1084805c5af050d1b2e30b86ca9fd7184c2eb86c69ee342dc2fd4f178ad611e48284ea18bae17745d64d498a523522089c0d10225001e11e8006936f14ac4db4d738bbe45c269cc05d212934de1f0911c86b303441ac4135838204d238ec0810e3925d62328974811f03340474d15881a452a392c4670e4926661259190931f035c8c4496b8a523dc24afc2d50ef12576162901e8ecb19743b2494b8ac63a8207cc1c101f10ac612982b09237195c8a94133838204ca3f9c657208d1cae1288fea80071424001472582ee1172373c17708b6171416046d180f601f436446c187de1ade12a80c4889340f414343b187ea128a1d7c8371296155403f807900fa158c1d78615089222644c7895b03de0cf411a86c10761112641b8725075e34dc30b86130d6e252c1d1862d0c3e01fc03c807d08aa11246b98d150da2027c4cc80d7056e0c5a360c6db0e5511264a5855502ee34e44cc86c112b90ebe41b872508e2173c2aa807b00fe0ebc7f78448875f20dc2e785552016158c41b872508e2252c2e7862b0c3e155403f80790d820ec41d7895d07e213043f9843512be22444ad8965234e1224297905112d51b462aa861f0c5620dc4a5856300f201fc1d886c112ba0ebc1f890e709821fcc21a881512be22443f0896503de040c37346b79296173c2aa807f00f246b435b861b0efa1b6c3938f17076246ec8da46b78aaa252c8d686d10d6e25742b1807f00f2184c30a891b076246a44d6833d12d546a624491b12351246e39587270db646dc78b91ae8d6f1b0439586b70db61aa478b87fe8da346b44a585cf0aaa01fc03c86d11e2e46d448d877d0e4e0ec48ddc33d1121246e2b185550c2a185c69b889902ee246a368c56308e2252c2e7855500f601fc03c86d10db21b6c0d387470e52186c8df84490d820ec4309895d1a6e34e44c791b1867a256a69cc48902ee248269bc07b00fe01f469c85411a6d46b6238894b0b9e155403d807f0ac646ec36886d9034e1d1c39484490d8224bc4ae8489127e3dee309877c8e4b20dc8d8872493331cac39386db23791c964a5862b0c3e155403f80791ef626642b185cf0c3e155403f807d0e4a1cac39387870db646ec3be91b71e2e46b4326853d0a7e35ca8ddc07900fa222c8d989369ef7158c4a583a30c3e155403c807d12ba0fd436087250e561c9c3c386db236e3dec8dd864ca383184c30a89948fe70cf43f94f7b8a7e01fc03c807d0a7a15e47bd8fff1c6146ee8d68233046a09940f78936a36320dc4a5855523622574360872b0e4e1b6c8dd51b78b9e1df430991b6a37f173c30b877ca37b173c2aa877d0c2e158c48d51bb8b9e18b430f85550efa) (ReplayFast.packedGroup 6 0x3d9a333c66700d94d1613e82cf051d4d0e19d83f1071546f623491bca523196c948515188d24542985c46726154c3e33089888e3b071c38e49758aca25d2845c65d2115411e32b9046a3fb119c9874c738c2631ca1e2c5cf23f908062e5820087870f1431583c2a4af172c92b520f8b9a483a892c5cb22494ce632c84632671451e38c827b228d4d062aa866aa08f17ac326825b208d15fe2f7857f0c9d4cfe086901a8f2f176c3cb47458e8a17d299ec10322854c36296930ca6770bb417580c492ff1964175864f049e25fa99cc48909794a461629290a66f11d43bc53358a9a1cac2925333a63609ba998c081010e0f22997c083010e117a950c2c7016602d417d92a0a65b035404e40078196001a995c2c90439279616889e4a65300ac0b992969eeb11e42534dcb9eea372a639c6150c2e31ca993c083010a0b02992c623035d4c8e0e382bca61f05d49875321893a117298dc249049e1532969c4cf09ee4c6c047c05509e900ee01d808e83bb170c0ee92d281e706f40798136a63f06fc17b469b804a1a6a92ac5c92321339e6738e809ba303940984ce79d7e05046e84335866a0e82669ccd919a611e467346e58dca0a128d4c5cf2351083e12b820e9d5f178c7574cbba4b2495465d531d82e2116a8e3cad315c60b3c57a507da38e41f4560531b899e154486784f68d8f172466f86c6a5c707140ae51c785aa0b5c56a4fe18bae3f828bfc5d722fd32b68e38cac999b0b4482a90c10559268620f9183081a33324c9c9a1132611cc4c24cb5959211d456546cb8b9e1b2a4fbc2cf13ed32b665684831969281e9718a0b0906281a98cc28306594c5e029811ea62b119c0b8845e81e311ac8f640ef81de03c42e352b98c164ae4304531382124182988c46708b1246648c84791225414e82991e89b0336047a8530f8832116a986c5590bed3cce1728f3287d70fac1c7508188d61302024c38f00924202985c17708bd4c267c38faf0b1a3eda76ec0af015a0bea751c40d1621320e207840d190537860f78a9680033e3c76e8de11ed63a8c02d81b90282000295fd2bf0de51d0e2f087430c6d4c1e2f69306a483104c92053078cba10d4982c5350c1144362f084830826443431b51518cba10d48a84f578cba10e47ab5303858e0bc40b782bca1cf1004873530188720a5a92cc40f24b14a2e177928b05754bfe20283fd01894bf62e491f68d8743c418044d98d8613aa26bc4d709b14bee0bb82bca5f31784094895f0e871d0c21852f782523ae297ac5db0bba30f2979c6d30e151a262e5855f25e50fe634483f8a5e707bc2d1524b8bba492a8e7c5cb239d4bc62e586c6a48317a492044239dee108a920c1292482111a898d13112354bbe04b91848ebb1d744b551ef84f247ba976c1ef154949760f7925ca5d707bc96c52e9a14a4152884c3f522114b9e391870b22ed4b962f085e316a9414e8299228974717842f18ba2a5c711d423c8a04a2bf09948af477b8ef6166a970c2651fae1c3c18052df8dc61a820a3c14703511a5e00a8696a483490421852dd87ce125a8f8c3fb23e144c6142852722614b6e0848716a5b309e46a452d787ea3d42946c5eb25194b5623984a4a28f04248a34039835200e40d548ef84f223ba969c4f500aa07ca0fbc40d03ed4b4629b891a9fc317e47f086388e1f19c438752cf8ad211c491752cd8186095447a52cb87de125a47ac65b11e903de07b8138a17b42f425152c98bde193a963c569059a1fca962c26515cd4b0e9208fd29fd717247f552c184ca2baa3bbc2650eed16661328598a57f1d1c223505ba0b6460a802c43b052a401295ec47922c14aee16691faa57310ec14b52b7809e06b295ac41308e640da804d2930582402415e52b384ca165a918c2651b11134e01280290835098e084923084bf00a426940a784c6097c05352b1953a0994576527d816212724cfd27d221e267a957c78b0eda1432956c3f108e2128a955c109102d1c5e13c904e8cc7198c38b833ea05b11c432847378e4e1cda334d0850cd13fbe81685f8874f3fbc1d345a38d9a1bac14285a90b461b1a899c40f22654aa61a284faa54f156c2fb52a583fe09e42ee828ea54712547da52a18106006494b44d3804a106c269529fa5260aea74cc4790e411b1676b8f651bba3e1c74c8fa1048a0a340a080cf0d89337e2eb8cdea53b0f9c1f4922ea53717742ed8ba2a5330f9c24e4befa5322fe42398beea53311e423a8be49ee317247b85297857a0afc0429292a52b020c04282bea52709fc140802aa09f173c827529185d20c52366c78f0d994a3e1328300a51b195c862528b84aa193a944c61f0c9d4a1e15d85450b8d4a1632d82e90ca1134e2e9827f09a6171a941c53709f14a0613b8284a2bb457431c527fa22242ba93ec56b0a5a16528efc56723bd485e90b84faa4f740340f95279a28e418a93bc1ef24c7498c89352758e461c2c182527381f605840d4527188f21292920c7410e9548be32b922ea16f0b1485b865b248146b68d6859d0b52450a361c5a30d853ce60f78f38a3ff11d48ff526f85aa18ea936c1ef153949ae08191d2932f40ec4cb526983de2a8a66cc48308ea33628d6c5c92359499e0f78a9a99bf17642ed8cde8bef17242fb5265a05617e2224c279020611240c951ada42219ac2d191aca4c7168c8ea52618b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x149c2fa87850dee1ccc048840b084245e440c8467059206a40b0817711e21e4448940918bae149c2fa87850dee17248c8812f08b61194048412f82c223c43c891d922f20b4a000c85710c6000446988d708f204aa000c1b7025e000403a886300ce019403185cf041617a413c8129048a04ac23c8969081a042438c8e651a3a399c73087310c0e16c426185070a4226ca122c12f041604a405e80b9093a218c031910f21a23b62105c12f027e4d244318905025506de81f812e83231784820863a825f04bc000843b10e504be43187f50fee04aa000c191017a02e424e886300ce019403188790c2600042e485d70f3e1e0c7ef847708f218ec6f18fc31ede3b9c7588701048a10ac8d380e5036e05040978fcb041511de0c8806300c238f4333400190f2064405e80b9093a01d4431806300c211dc4c0812b08fa0004333cce70fc900063dd80bb017202ac032806300c23f6c13982fb1012000223bc86300c6018423c812b1bc63b9c758814122e50d4e767842d1f250c962ac8970832306444c288d701f601d400d800f12d2048408f90630e761ce4375878d130a02f405c849d0176406c48f82c71fba26d40958fdb12da0bec71c81770527171415e4191817a02e424e886310ae11e47a240918ab2250a03ac07501220a4c09591f911a611dc33386830256175443181910bde26bc481896306a61ef4032806100ae0c9220ac5bf0b7a05dc71c82c70d550c962068279094a1d5c3ac875f0dc61ccc3a0871324520a1c8128431082a0c141818041051a34f46e4877f019e0c92341c091052604ac469890304f201d423b85d500c601844b1934b081a10bc39f86e310560a1a333c477052604ac04889b500ea064443189030bff0b54865447781220a4c0958980852701d4048819110c602ec05c806700ca0a4c4c085eb0bda0bec482897d130a0b5423b8fa11f723dac2fe85051f7d11de2f588630036003c2ff843b023e3f1c3fb42938526024443943258996199a149c8630bd64d1a0c8c863127604ac2f5893d08f224a2048c075012222d414984710baa16ec2de81911252238c7ca81ed0bf21e1439982791f2a450c492810d204a203419d8e391212185c97e855509ce13ec49a419190c624b4239892881230a4c43185d50b7602442fc87850dc61ccc0c8861508e648444788555245207b44a991830676139c27d897683232174149819101210b4e40c8e39122506462ea88630bf21e3c3898303060a08f40dd85bd08e21e1435786f703221e343ad85c900c2015c25583d101a61a2c33c85910b4648448d6803d00da33f20c8c6a906490246149847110c617542de80570f6e22ac7ec87850f1a1e3c357875b0e26231423d847308ee232c18182cd05a60b3c4588e39100612ac86680d30d1a1a0c46e81610322063c01b88b9074645dc04848b987ea22e246ec5bf0b7a116c31782bc882b039420a8430905703ec904480992520b5447847b982ee0b1c15e47b380c64bdc45542938526218a380c06500c63dbc1468ee68d4f0e6c25c40759326218c03a82928d3309e48be914289ff059485842938baa4992101c857204a214a03ac83510c6264c03a82030526215a219c10d1cdd0a4e2ea85f90f0a10b4239865b08e20a4c4294319a16e1162149c73320c6043418c8292864b1ecc3688e390f710a4e2d985bd11ee20242338e39059218c446e855505250c6637b85bd22fa21742338e3908b6210478a8161051a0812170c06300c2055216fc2792679081613d82aa840701d40dc883510c6264c2ea896d0406261416f891904f60b843fb820522850b8613d843f0baa04fc2fc91430f0a03946e891790dee1a6435381690f2223c216fc863040625b42388835132617542de8e391032241413c91792285080e03a842910c611e44c988350b9217542dd8fdd0f0a1b8c3998203123e185c13d90ab0efe07b44b4902523ee0cec271855509f626aa101c99310c63f743c2873308f225b423888350b7a38e4415820320c625a2101c10d12d101d64318075268e080a149c61725f9080e4c9883500ea080c47842058212254a101c98512da11c42ea85bd04f217e473c878505ae1b8c48c8e39103245e4737407590ae17bc319883510c6264c2e485d508f611dc101890104f23f7473c87850f061b8c376829300ea10344b0407585fe0814122873d08663f2c2d8832500e908161228617050a0b840e691670e01080e431847308f6264c3198471106a172417f85d500c601849a785f90f061e34376873d0eb610cc1028279052639e428382032496185c67d914305c200c4380909f00da034425542058baa17e43c1873d08661e1439986e30b920bfc032806311ee23ac10282df1d9508162ea80630a12141c10285b10c8e34d216fc06500c634bc2d884ff1d9a0dfc1bc90311d920fd4473420580c6141c2d88d31050a0b7c18c820491d716f413d88dd1c7220248df88eaa69f1034429534d881a10ba8d3c509234d4d2e4c0896300c6006c00787f5023e10f409481091cd53c5603380651e29264e4c98872a693218c88780bd017212744b1801b001e1fd408f843d02123ac24c9c863269204aa4b6c863132611e423a896c8fef1fdc23c87e4a69317ac42b934788f221e2887c9b508f22602482c8f108f22412808d011230d3d9e88785f49ec7019c0328f63085a) (ReplayFast.packedGroup 6 0x2dc011801f0022008431686230f3210ec1b281210f8620740fd88850f7608ac1148e82874b0e941d44845826e02dc0118877260e0d8241fc2c5264d08e60438085047120e62ab896113511ff62ad91128767022c1d947dd858a046a09bc13710ed1eee0428e728a3f040c73a4137826e02d405987dd109620fc3dd87fd0a3e20e417d887d05aa385241cc1370a4e20462f5865725711eee72e851f81f620fc4258019016602dc05480b50f76149c41c829704f20a1c0a886e112363f7c376887d23d2409c2b485030a3e21c23eec0b3016a04dc04280830a4e15b417d87dd0c1616fc4b882c3016602dc24f80b505f6212c41f887d108a218442d82cf1f451f76293856d016e02d404380850c3e1ef6728854e826f046c00c80b3016e02a405a85270f760214041896d05d2465c2e1813711fd1cb68378fc889cb02d4059811b05e504de2df919e8233004400f8119016604dc474894510221f7445e81290e590ea60408083034a021c7438ea509ca1ef46f743a581020e941d44885810202146f48de7044e37aa3e5c88511361f2c44088ef11250ea60438081078602141d44971810e020c2de915708c6117a1d4ce891d1a37c41d48ea691ff02dc05a8087010a23fa4b6c08501060b1415f48a78bde135445349698052009c14149638ace13d2458c4cd11610b4e75f82d31d7105f6015817d252d25860428087019125662ab91d092a7096c2a6492d925a2f824a1c9df13d204344dd493d872e152a49dc10d143124d6297852d17fd24b619e8bd4925303440e849258b7218a4993811a923f03440678d828413073410449198bba44e49144913a4da2c9a2d6c5ad0509243654b85d324b5242618b8298920b157c93b4901a0f213a247bc1cd0476081a1a7c3b9069d23ae2ab84c5227d1d162ee874491cf330c2948cc691c714b42978cc091bb189c30e84070981235e31385b7016e4cbc24b48cb89aa153245fcf691db60a347d248b989aa15cc2a648b5859e185c7fc48b183c21492455cf3522a5229e2b9851a811b095c04648a38c2a19aa415c573245d20961cd87249033070499148138bde15cc28e405f80b2016c02f8dc4872b18ac31681aa803b00a4010801d002a0b1c94f433f8a5e2a1a18fc5db08e640ba152c31f072a0a9419f404380864cb2154c2d704fa0aa2406d235058120261da804b1e751dce294856b0bbe1dca001c3d900050ea611583a91529200e32d933b0ca11fde8ad894e8fe31f4c598852916691fa6598926915751f7e7b3859a8fa714bc2968b2e8f9b011c93d47bd904a228c11589468f77384406247b7859206aa3d9d11f04491cde0df82b700dd0f5688f903286470c8c1ea83568e2309f415541c5838a04ea380c029004e4c62355c65d09810946266853109ed07860f08251210d0116022811e8adf0f941978360896b093c86c84b4820f158c083447d8ade11f431b468f84b2084a346c109229d1a2e2198a3089b3167c26c46838a5e19a62ab853d8b96449c2cf859d240d141e1f383a089cf159409144e38ad6434c2708763059a1dd445344e19f9a425c4b5447b876a3ffa23bd045088d0c8639191550e1611c495d830284170eb439b902483d308ec6a341d7858e0af42dc81d58aca3fca0dbc0590d1d05a611281e90a95041e267854c81fb215c0008075107603f441a85cf04f2041c0958657123611c4328816902521f120b4c2cd025617a4033806500c63b847658d330522109c377877f0a6a141c4364107820e03f4096c29b1e55041e41d8107025203f40008065036e0ba414e8f65051a3e82083c0fd00c60a7476b40fd907617a4000807510c602ec05c8057087a04ac32b847108f611cc32882cd03aa04a409687b7117e1734206820b05e622c423b861704fa1bbc3bf86f70e66418c8128107020a03f419082ab055205a40eb8668841701d44319285116a1ecc1058302825b0754094865700ea04ac2388651059a218c23985e904f20a4437786e30dee1ccc38c812d12b239bc03a8657025611c4326865110261384254890c89c3119c16680bb01720a8c10282f302c20b2422e853d0245075632b8075025611c432882cd10c611cc23d85e900ae1f343d887e90b9e09e409687df081a138494287d30c2e139c0c482c908ce048c2aa86670202043c0ea8285225615547f6833b03da130c27192830fe1075630b840d04f2173c2f486e10dd21bb437a85b10e720a3c102902503aa05a419086688ccf39f480d44e78fbe1f343df923689c3218c23987e9017602e4033806305e612a43df8e7b085a397a23bc65b0ca24a1416688b104fa0a42215c2cd205906de3e687f5036e1f4a169c6071d8109168fd843c8417019c030870b0e1a1c4439987870eb63f744698607117e40949a184aa836f09ec30b85cf0bb63f743c286e30e6642ac3ef81ed081a47dc812877f0aaa139c19d84c309f61fc2048c1b71fb90006000809110c63f7443c81b788f240aa097c241045a13840e740918002231404880fb130a1e7c3c286e31cde23c2048c00101222614494879f0f1e1c4c4048302812301d400088c5130a218c048902b0f3d02464c280bd017212744b685d70c26254c04881b70f3e47643c291790dee2064097846721fd06de033806508161704290897d0b9223c42fc924b0f0a13143998977083e158c8ee40918bae)) (q (ReplayFast.packedGroup 6 0x15dc193447788ee1c42756c5f3053129765cd8a4b021a303a0e7ca5d021a30ea0c5c557039d001e0c580069d4f14b46344ea58c2e3dc2746c52f24c53a267448f1d0b163d0a744c5930b123c8a743cf9f1efe16347d34e838b9a173c5574e7d87020f2a73dc4fb06ce13da144cef7051110be2098483085d18ee16b863a8ef30b5c3bc4c418bba175c6204cef99a633ba73cc55b256533ee26a8cfa9ceb15749244e398bc248fa3b9c5570ee506ce05f8e38800f06cc00348dd8cc2419a088c4070221204e26a881291af02cc46b447b886e2372011c3dd08f5004601180109be311a46f84e738cba46f22bec6590af906f62b18ed2830f06f40c34e6d8c26486a733c2c72651168e2e785a28d9b172436645998ab61662730c5cd2425397e2f691ba9cbb157c8d94e3985d64b32008c0112541386623490e69c2b124c91e4e1188ce48926f8c6611f51024e04991b48d6f152c2a883ed0d6d37be2e485cf17ed25c622a89709bd711a42b38401068e0f026f4c257042522ae19e88aa9bcf47142fd4de38bb24c326edc4c511de14a48f189be9ba311e48b144538b8a16f4942845312b9132e26284cb0cc5371618b825d1a690e460948dc4871f0e44034838e905314d44144dc99e82181c7944dc585ae09f40c849c18ab227026a4c27d20950516330846b059205144b64d4788d23aaa69ec165257d34d688885f49a67103c40b9273088d26ae2e689aa9a630cec40e4d2f8b0e0c0268fc55b0cd51096086842486ef13041bb81569a3b07bc6a4485b8926216c22e8459037e16f432a485b8c56188442d4cfd892215e48f3423781163f9c11b4cfb8ae61cac2a94cd18aa2152c12a858093eb04a44fa41eb844607aa663c2e90ae61fca4b5d23912d51e862e687a0851f41741474cc38bba17da438c56310e12ffe30b827d0efd13ae2e7877d0c361d9c37584ea97c3157c0f787630dc613ae2d684ea94030b4431d425b84b6071c3258a0117c2192c0e3825b07de127c0bb82fc97c306ac3db8fbc9403119c235919a8133159c4388975009a0262347c5130d1d15f62f7848d0afa19324f0c2571e791f2e3e58a01020a04344f04a019402040c5ef4a878cc226c20a4c1490ca128c61ee83a09407030488d404b8356012c0d441ad80a201340d649fb8cd6169427449f781da06024fac10302864b7c73749e999a633d24f2c48b1001278e2b28fc0805300a41128255231d277e15b80f889f3134427c49c187ea16524dfc33d230d26d6132928f0e1e165a4d9c59d1ee126be2ed85d919a126ae08287a093532e541fa8b7c9327100480049859daa3a5c0a08dda92fb334423c8ce492ef18bc18a497183824b724b6c66105920c524a3c2c9058a05fa4a2c56101164882498c569020d23a616388e8922f1bac2ad861a9223158c11189671da523be206833d083d23a671c930b10324a62468c1c70939233e1cd8fba8133026406c90309193036404c43a78c2a17341d3482f827e04746e547bb8f7620bc16a82d713e9230e1648316917b188499248b3837e069244dc58107d21542040c081058e226a457c0d71f89227e1da809e9137025c9944897872e224e2b28326910b0ee48904881852e0a6430381568d7700d442541f1839a00cc42581f10d7619fa43ec56912950826104800b8066002a43bc3cf213121c626784fa90c3055c3e2469d81be1a7242dc64d0b76152a34ec24f2151081e26a85470a39070e06881b68263070c09e400ba0f601b2004c009001604c434e820690a3018406d80c49097034403648459d5a0812417c7bb13ee27ea3ddc7bb13e5207e6b08d5d0756343a403c7a514052006233931c8fef11b41e0434f8ba643aa027c04f0ba60d3a3f6c05302410d3e194834e8faf27144e7810d13711f3e1f683608c171824980860a8f9726fc539810914891eee4f289e68f4b27044f18a488f3307740fa449b8b8e0acc2a84445881e1e94222401f8936007c062467d9556494c577451f8ac208d228bc2c902390066417801887870fd425543a9810e021404182bf058618bc2e2845e874b043482742399fb2410c7ea41379c323a0208cc46b1d5500863fb895e8033006443b401f816e02cc04380832641006609b80b700460d8409b80b7010e0204011801f0022021401080830a4e006432f900510521f743cc867d05820da41b2811f0b860f0c0d281190f8607cc27c83a48033149c00c843b075208e2153c081003e004404181ab0241006600c851f0022007c08f8081010606943e18d1f0a2e1eec13d8807128e0a9c73647bb9166245c48892330fad147e2aa88fa8a2f02040418011003e047c0d287c3209e23244618461a0c6173479b4019826e17b42e88845010e0204011801f0022020c2938019087e185423082390a2e0ea41b4843b06ca106c08f83c30b8e069442882770a3e02040418011003e047c0d287c3209d147e46488d1100e1f3c46188af08e63452230c019087e149c11c83a908761f2a00cc239003204dc42280870102007c00880830a4e0ea41b4843b06ca047c1e181a51102227c44b8893152a20040fdc3f52301006609b85270472020404183a90022007c21d811f034a02d405980190152021c011808504e207ec16092970b8a0bec3258461119e24c440f87ed04ca147a1d4c5ed016e02d404380851236182430f8e5083f7) (ReplayFast.packedGroup 6 0x118c24485c10b7611642a1817e85bb1c9470885410dcd099e2e3823b80020b72102c58b0601080e23184ba836f09b46bd417f89124412095c46521f9049e892877481fb0bbc2bd864e817b45dc3878e78817311942b289b08157085c4984075a50a16f4231831880cf15cc4d2406588ca0e6c2b28e6908ba3fdc20c817e80c712247c9406182e63cf200dc4d50ae6153430f89a4801f18547f84003856e060a000c0010006019c14a87c500ca000c0008067052a018c030801b001e047c67340679e56019605c800080af14a4271400180ae00047b9405780021f147e3829d0003015c00180ab00c60184032852710e6019c42b85db0bea1e1439980bd02aa0c3c1848075000241cc32740bd81f6099a033c0650a4e21cc41a88f1107604ac13c80fb2119019643981b700ca019c030838b067623c42fc87850e66080a032c00307e2018c03084370002218c03a88f10bf21e1437180bd02aa4a4407d8064817b000c32d8057061219442388fee80af000c02b83f101fa049c4398835036e02f441d843700021774429886300ea215c32d85f90f0a3fbc37186f708e211cc2198651250a21743fc82cd060e2104233820502c21c0a05ec003047602f416483db063508ee00182e10d7e45a20dbc06700c220ec429838d0bba0cec2fc87850e661dea093c29d05f61f1207ec05706fe149c031806101fa055c439883501f620ec478914c81fb049c07e8003053a1afa093c8730eca1efc41a91d910a502f6429883522fa4762032c8352036210202bc835107621cc033806300c2177413c85f90f0a1b8c399805707120cec032834710a621342ac8e610fea03ec43040658bba17e4032878480af21cc2ee85f90f0a015c032c6e310ce48ac418405790e61a642ee85f90f0a1ccc371806700ca018c030801b001e1ed44298847071602f402b87c5023e0a7408489851d2639947488e8f1b823a2c8f983cf024e0104069823b036d015e42987b50e6621cc2ee85c90006015c21b800110ae3ca42069063204a210408781010c2e0f5c5ff484786761dee81288568d33177434c46bf8cc20b2418d43db8cb6000214dc4751a65056e30a85f6825710dc71e40bb887e0e82001c12b01fa056c001843510e5000e00180bb10da056c29a8872817b14cc4364003817a04ac00186bf053502f643680bb90f2219c3bd83db123602ec27e80bd0b0214a46f6477b8a4e21e443384c51062155c423806700c245ac455877b0e160fc43b183890676468243cc15b10f214dc439487982b621cc05e84fd025602ec031891b0b0221e486a856b1dd1231613c8262915745dc42347f58212402a3f2cf3b03491f462ab92f087af378c264435384f23b3a095d16d10ae1f4441d8003017602ac031806104e60a6441a843b04f204ac983908b10da45440ab83d7109a03ec43c85590912413c30a885c8257019c031835302551f460ad806300c2006c0078873087604823d8c65925911d9603180610036003c090c12102ad1b162ae88aa8ce719cc81243db8532000a1ebc0bd017618cc2b585811f31056e756800280d7157426290108007214c001806b11a6056c03588c482b701ac1ed806300c23f7420687850e66108407d917080d70f6c001884700c601843b280fb00d6055407e406b821e03ec032806302b610dc3fa87e50bb63f74206878f0e261b142388903130201ac7b18ec680d71ec4033806300d60f5c76887d10605260606790cc80d701ac84f8d390605240e033806300c2370c2168dd68d8b3f743c787130f061cf42ed8431060601943e88f1282b7056c3fa87e50bb63f743c7871300ca018c03090cd0606097416686c48ecb000c8ec898120c61cec3758e6f12050bee03180610036003c08f8dca84cf418c42942618bda1832001c0031ff602e621d843501f9000e43c883b108e1d9429a80bb01720bec05e8581015609cc16a806700ca01847bf8fa71f3637547b0826104ce000a3b2c7650ada00026f6c06700ca37b27ffc4c5255d3fb62b991e08997278c2e08e688993132426544e9898a14a42744fdb8b8a3ea47eac22305813f2e02992b69f8b172c8e547b38b8e0ae43d948f18bb617744784fc38bb21774567415b80c2018c0ad4fc18a96154412a87b297e30d1c4b1491392262ad25f7c62303512f9e0b286ca884b2fbc5f38bf085fb0bcc8f382fc8513109408682889c0b01e403f8e049f7b11441f383349883176c6204c7f882631fa7d1cfa3092d3ee62e38fa98832105c0154fa59f6e16347c34fa3893e19643274f858b163e127d0caa304ca2bca7cfc5371d953ac62678eb119a13e4e32c84ba9de73bcc3f684fa91d718544754c758c26185c63a4cf38b9e04348b746c1810a1b025f3cbfd09062f9a66accd519e53dbe81892ad1cd1398e73185f49ed70ba47b4c2c505753d9e30992609e874bb455e4f3d822a069279bd00905e9398673082869c5f01f403c8e2e9e53196c17488c29e470cf490c89be9e3b48347e64f15878e46241e04ef787e24ce2773c3e904313b862ac86f291270e6c449428f851e0c0a76dc6150c2e2ed276ac5cb0aae44da769c1c103053b3e2ee908c8b370fd42cd4ecd8b9240a2765c34703793b2623884a4864f15cc193442b8eae1c2c181842b09493b061a3887094eb0a640ac480787d20e823d2c7a5100e29d40818be29d63))) (q (q (ReplayFast.packedGroup 6 0x403c1e443eb8eba19aa1c7c3eb071d43ee2e590fa98b7185430b8c5aa21f15442a5857b204144267d383290191441e1129033017e030c2bd8fa30ca90bee29f82faa20b151c32750eda1ee071432850eb89262002873c32d22f5141e32285070a9500a611d80290055438e1f78cd093c313542b985ef0e56006c2a689e1251143662968c50a017155c2ad8b6685f70f5432742e189120b843df82fb2015351e2b28d46a1ab10540bb80010b8d434e2ad855716e143462ee815a997b19ac2d08cbc937f0cf48f289be9167027445950cd93ca0312138c0df04e1065e0cb81c89733156c2ab8b988a77137429d4271a63609c2002d2e300093d8e0b58f628a7708ec29d80852111431e1a08565073210043fb4fbf82ee119c20b839f08bd1d9e06192008b571df4907912b0ece16aa014c02919dd395605780b10b0114ee11d85450a7602d472a46778c2619da65ec6130c2a32f27cbcf970aba157c5ba435b865e0d6c6684f97970615846494f7d8a5e150a784c5651f7609542a54ca78ab2155c6534eff8b96481a638c6150c2e31c2676d0c719d93ace0dc8efe9cab136c84490130b0133be1cc8fba99a70d7c26a910a96f7156c2ac855716f527a666989e919de11cc67040079f2e3c247be8fbf1d66001c72a468f83c21a3c08342618cbe098244dc89b0a99095612a8224a11315342a78087047508361069089062d430e32385f0a16f3f0c2fb50a981d60c5284fc0eb0622423c002509987c212ea843cac502522c0a051c31b062a438c12680a29e4714a42628f22a103487c61a507fa156304283dc2d71f9941e62fa89fb8f0a1e1c3b189fa9d57118c7554deb8ace10dc8ef83471bd610044c9856f0cda0e22839c41320b91d161678744990715bc1c44c7d990631f2838c455038241fa494c38506da0de46e98f8312523e02837ca1107ea27fa62fcc5f07ea319a805c5bd23310ea61d4900a93130ba44c4442f8bc210ba833c6612101000e0df800289d3155c274470f88d61c3a702c07b1c0927ee2e589fa80b30164838460b8cba182a436c08510d90b7e2ee82de82fb0ea40be505d8b9e48ea435c61710d5412e2b192d290cf4a54433504590ae12f263fc265218531f663f8c7c9e7b11ac99580ed0f6d34f697e8ac682bb02b479e41318826120c69e40eb82ba03ac0985043a58a2a5a820c5dd158d40fe2968a28867f14b419f5035886e40be33084c09c33198470c502d8fc640ae2ed85dd187d40a62c58fe081d7057c075815c9d8f3b1c5135027837e41b266ad1ff19a9335e2ee85d918a105ee0bd8cd708ba171440c4cd782f6117a4f9c10913e525f64be847519ad14ae577852b15e14046381829ca0170b1c42692faa01341f48e3500184f20e92099c1c102653fe62eb86389fe3174c2b38d468b4312e42d04fe3858a405a7edc10d1bc921e67ca8abc8973169c20f417990f205e425c4fc78bba09e4084914289af135c28e4fb98ffa2a327d4c5db0bb22faa6a2c7cf1a8a19327d3c107019215e41d04051809a01440d74f9d8c2a1ff27cdc46b0cc240d27bfc52d157110262968f7e861702bc0618408860f0c1c1854f99a2320c6a7bfcab91452487c58541dd8b86077427b4f73821a1e827b1cf331e293d86009809c99ab33546714f3d8592119c0b88f37809602743db46ad85921ab279ad26715653cce056927c9e4f3c9c3d3445988b2189c2e34ef78e6623ba774c61724ad08de2b082369baf10dc32c8dd710621302245c463098212ec2458830822343a40884ed78ab2228a469c65908d610dc4698dd71061378e3918ff90f4e378a243c487073a1162768d17f0b123fba767c61525f93b1e90f8b089d5b11e48bf4e8b8ae61fc235fc0d70d7d39d60e28ed69ccf11a42604e618252064271ec661118538462ab8cc29bdb155c92a4de38b1618e20a2cdf9028a23722bbc5750aee03126ebc48f0975375616692a49b87130c8d049ab9d2a0c524c4c4e510c5261617b87b693033cec26046b987361ae24b3c14911661942498c0f3035108764c480c501b20872488c2e90cb64a14965864e920710344d5431988a60c62478c5bf1ed504ce099818105024a1a03ac48900e9234e23587b4813f035c04f400180023f6a360c0010d8122ae0008fb890f300047d4487380023cda35bc0010d6d0516000814490db000448844f9800213e226bc00109ad020600080808d3b000434e417d800205f2268c00109a1007e000801e90070004401486780024a7a431c001267521860008e6690bb0004799485780024bfa429c00123e121360009292908f000494b48418002259a41dc001220d086e000821a906b000487640c580020312418c0011fc500ae000802a8ff3447438c47f58ab244223e2cef71fad1efe2448e688f6b1964260477b87e23f5a253c3f50ab2129a037c06f08b91d96000930f0d3a1afa39bc33b2061168689585a10fc51c9619e85571e6a1d5c3ba83b1259e2702387c4390d551b9e26a933489cf0b2423684e68d7315941934699859a1ff22a1ce752399064e0b2808b03250cd62de83351f7a3e72271c4d50ae6154a24ec5570bed0f6e2ec85f6814302844a6804d10e10f5e98d90ba871b0e3415b86a6871b15941cd88cf0a9e135435c430f9cd220942e082fa86030fbc24e42fb88ca0e6c467873708b9018e231806285c3) (ReplayFast.packedGroup 6 0x6c57e808d04ea196c03391e70baa000427782e916f6006c17dc2fb197a068a17dcb7b18e217da0f5c2e909ca0bac17681eb05f64c3c469848d053a1afc47442fb81b23cec3478013263d09d632d88c30c9e194c84790db0b66125c2d0827503d5094e19384e30c4a0bea046c00109de006c04682e915ad068e1ed8617155102362f984ef0002006c57e808d0cb62dec461864f0ca6436c2f791190a72468c0d1829d038a365c45f8d3c8347196c32785ef0a7216ec329918d04a6068c0a8838e84a7119c16486ad035222bc4b88552811b1224129401b8cb617cc3f887d30bde15cc26a81e10c9e006c2a68625011931fe2ab84ea87b70f6c55c4afd98fe2bf44828a950a862a5a55fc27904f62afa65ec9050bee185454d4c7f80023b1c55b4c5f85d20b14627c65b062d1ec62b987b0890f37e4235848721992f6e90f8c9287871e343ad83c289df00042778bdb186314bc5994bdb8a5e184c5bd902c970714bc54f4b6da4e2326a57ecaad137b150c55744ef80022bf45878aa516662c045698abd067a26f489684ee96a317d44828ea094832e0c5a38a3508662d624f2caa51666241455e49bd954a2ccc9158abc91d31a3c42e88e89323101c03980e08973172492a84b90e4525a64b4900e930b0b2487741e3a1d2078a4bfc7871dad23c62ad855916d9130684c84c0897318545c9448b8e6612e2088d12f04de122c08848e9a63e21ce7b081ea8d1f11ac1648f368d1703bc77941eb88d63cf44c2400180021a2c641842303d63dc41d6c6150c2e30420f5c001075a07ac8ce8c830d1e23a47e1887283d721c400083ad2212088c0f5896105d20d2e1a5834310c123a62678e7d1fd90eb63458871067623c464183ad19061a2c2119254800307ac34588f1000221c419d8c8311d2108c438833b1906081c7e1912691d3108c92a83ad989e30c41d685fa8003119c267887112c2174c16381771f7e3f2c426800121aa23a2478c68b11e21a2c2b181eb0ba6320c1638119223a495456948f188462afc30b8d3c90e717cc14c826d223a3c542fb468b9906177434585f50f0e21c48ce85f30b920a6488e866b06f2364a345c8710d1617740f58c8310e6158c32d833b0ba60b2487785f50f0a1ccc7a983ad13422c1a439cc830bba1a2c2fa88710676447492a8b2d075a2c023dacaab151a2aa463f8abc8d1707ac8ce88710d1611ac1ba83790f691a2e34588710676447464185dd0bea1e1c3c287330b9232f2345c56303d6174c64185dd12c221c4345833b223a449a423c37506f212da345cf9b08d60b1c0bb8fbf1d563f2c423800113ca21ca2d0cf9b1bf211ac9488f29053a375c4bf824911e10eb63c586710f0a1c541d643b3821a264480f85f483d707ac1d98ac5243e2862211c55b0ab22d421d9c1eb154d07c60868423086507ae2ee8c830bea0ecc3c286e30d1626f464185dd0bea1e143998871067607c47b892550b421854438919d06f20dd41a1834b099e2c145878c5f058a07ac174817c876726f464185dd0bea1e14399871510e20cec7b285a1167e2f6c5e78a4107ea0eca4ded16d190617742fa87850dc64674438837906ea158c0f885d30d1617742fa87850dc617dc92a86150c2e3aec7e384331446118c81a8a8713793aee5878b0508c6122475d468b96ea156c2ac868aa2db1774641919d10e20dd419d85f50f0a1ccc7b2916d0b4249545f1516d8bea1e1439985f70b42185499c8bd8a2d715642cd51698c2a3dc25bcc5590ab62de28b3c61715c54196832843294bf185c52f5163838203120f5c27f03d53d96556856115193d4e57b918315f53c5630a8d7b1c774b0454d4ddd8b3a46aa4a6c39b13c6334472a83e31e2907c62678fbd233a21c426f85f3129a458c1ba837d05321a3c1368faf1bba3d4c71d8f651f0e08bc0f8516390e20de48ce44b989721c8a1d6c3ad138221f61c9887c9cfb1444257894a83d7467434781ea95fb175c30990af0bee1e1457e92570aba2a52641c5272339116e231845a95fb2a7c2b08afc96bf156c2ac8b5e98bf185c62f8dae972f155c5cb49b58ab626d20b4c37b1cf9058e2e0857300361cac883816323c2087c30f84af02d112fe64184be9f7b159c8db401b80363ef4271515b8ae6041a8abc9611ef939f6317862d219239f28a9c3e307c2194a8a7ca2b15fe022c551514d87ea27323e9c52710261f4a8a1c3970189081e2f78573040d442e54a89c1153941063158326895b12b40ab420b8726082a67dc22101892b5e67d8ad69efb15ec2bc80c499f72dec7524ad795b22b7c7be8ad684a7196c987840707fe262471e86530af609ba0b1c5ef0ae6019c327825302c509d624685bb0c9238f44578275002e442a5bac55b0ab22dd22bfc65b05d615fa669c21714ef0e4c0644a6f94ee29bc2098a7093c3176c8204207820e252c29981e1040d094e2b984d504a50d7e2ad8557153d094e1af83e719f647820bfc65900ce123c2f7857302fe1ec426a89e105e61494129835d19a53a8e2078ea28c7f0e6c23286a708ba170431f89e2a27317042a5512b8ab2308a53bc40f081a29da035c33d00d5449e2fa85f70f0a185c2d38733083e2b62892c6150c2e2d8a890c5270379447e2ad855916f944762ad8559152906ce0d99020a2371004518511393c2204a3bbc55b0eed444642b90068ebb)) (q (ReplayFast.packedGroup 6 0x11f6200930e87ef006c0f6868285b342bc3c18fdf0bae11f48d7856b133e476c0dd8d3507ee0b6436e453d8d9a2182255c68f10e60bda24ec1f500350c662b28f7d12790c1671585091c950b8645c81e1102502e6297853d0b420c142cf80b905c217742fa849d0aae0d4c08689050e6e330a170c5dd0bea24143c2878b0ec619c42ab82e102b628ca170c5650736132c193833b09d228da05cc3190b3e0c142d080b90a7a155c17084ab06a61d142ab810d1986185463244ab8bba02e462d85f685c3155c2ee85f50f1a1d6c3c28353021a0b842ca874509de0cec81884ab18cd165676a8c5886330c142ee85a10a7a155c2ca83190bed165617085dd0bea1e2c3388cc30b36185c1f88a610b2a15a434c8fee8b3f0c142ee80b90bea168429e859f093a155c2ee85f50f1e1c4c3c285cb0e4618545e29177168512763c586710aae1274265c39b08ca1594818897526620fc406c85950ad2132c42d854f092233ea2cfc3050b4214f42ee85570b3e3b6c2fb459f8bba17d43c6875b0f0a0b842ab84ef1daa0cec5db903109570fc42554305860a24145178557120a0e3c0868b52860b02e45ce8557167609942cf83048b4302e429e87d30b42241435687d30c2638422d0c5dd1bda2f345a685f50f1619c43c287630aca39e42d08fd70ad211941cd83f113c61f141e047d38fa624146f68b5c8fa73a845d685f50c26155c3c2925117411f1619d8dc28ecb131482e47378c2a2e020bec17d25351b3611188668d3311c426546758bae177433a8ea08b4317d43c284d9920a495c30a8bf8817314bc05c417d8bb617740be8b54893b0cec4fd43198c2a297a0bec1ef0abe136205cc0b9120a137c2ab9263142a487c54b40b98d3237b429e817d169a2cfc2ab8de70b420cec05c9169168505f66f686990abe1684162817d0a7a157c2778f710676185455980b9858a0ba494a865b08ca385418c903112ea02e424880d90b7216cc94580c482fb157c2d0853d0aca2ff475088db093a2d4427786150f1a0cec5fc875b02fa11941cd903113c625340bd84030aed168629e84ef0b420cec2ee85f50bee1e3430b8edb0eb62edc1cd903112ea3dbc46485c1002a3c2234ccded0a7a1a6416286cd0e6e1ab417492950d7d1cde48286cd8d3214f46f68441157a1afe33082c508d243f42d985b90aca0ba44ae8f6b25164a1432781c10a8e215c88883c1131e0c5a34ccded0a7a1a6448286ad05c244948e746ad96ba2e1c8328a3a8d3337b429e869905c23b6c8e746999d422ef430b849c8ceb24145ae45a196762e6c2af8ea48b371cdc4fd417d8b82136c26e8f6f043a0d240be452b8b9644021edc02703010cfe309861516490b7e16f80010a7a29a45ed8bd285bf1a6429580010a7a0b7c19f8ea9210232fc1e18fd8867f000429e855905be0f6c295869914ae1684366867515063f743c6875b0f1619c42cd8527067e0ec42f788130ae611c46ea86548b372a0c2cd826514691a66000853d05be2fec1e186ac8a57000429e8a7917d2487c65743db8036000429e8a67178e487c64042df85be156429e80010a561afc3b287d31d520f6c61887c50d32185458f46998b9219ac81d85c90a5a33043d8869914811f1632c85f30912019c3f843db85be14ac3b280010a7a1afc3e985591d521fe46618615196e0b7c000853d0ab214ac1ed80010a7a40ac2fa878b0ce21e1437187c514811fe629e800118691f4e000853d0b92337432c87d30a5a336c03387b1171212241668f9d199d1f4e000853d0ab20e3c0868cae8ecb1afc000853d05be40ac2ac85c9174e300c32c8765126a019c3d88b4709120b347ce8bf28ecb000429e8cc30bea18543c58bf30ce21f145a346bf8ab23faa295c2df0a7a000452b902b0ab217247f58a890cb214ac19f80670f6228d424482cd1f3a29f2295c53d0002330c2fa86150f1629f433887c514690b7e00d80010a7a15645338bc71fd6323c32c8c1b190a24e435f87650a4e14ac16f80670f62229c4fc848905de12bc8208dd68ecb000400d853d14ce2f1c1d98c808d7f176c62e86170bee149c889852a8d5b3f745f445a19fd62a221edd255198a0f6c601459f8b921c2c3868ddd0e4514f6297853d1586177450e85f50f0a1b8c556843315ed14f629789bd0aba2414277833d152d13be2e490790b3e167489f44e38c2619aa208d25515790e362ab838c87cf4954976853c87b704341c7cecd0b3a16a4846438d8ab22f4a187c1090ff105e6009817883d7158c0f542fb89b633ba155c5cb11d509d62e5890080af155c02b425388d606a20bcc0b302f108761c6830e83d30f3c0f441eb81863ac20c5c22d0315068e2f08dd082bb27843f1408d8b7a4c4200dc15d011a00045bd84ef003615cc0d182e904a5068e04684ef0ae600042b48b7b00362bf432d88c304ba3f0c69a415d800213bc00d8afd08ce057404685690cb617cc2bc85730af607ac16682e909ca192c10e8b7b1f86068c55f85f5211a1e143c580fb0dee19c487f910b02c22f841558ade843b0b2425d8765082208720f5c0010af6119c164801b0cb6230c13780d7035605dc56b41638592196c461864f211e436c2d9811911e902362f984ef0002006c57e808d04ea0e3c32481eb05d20bb45bd865b092e0f9c0b182539f860bea0b1c16304a50e3e2f9800109de) (ReplayFast.packedGroup 6 0x99454f46999d123d047a4858d1e411a3e4e1826513951a0e1a688708cf7158c7cd46758c2a11cc253463f8ace133c438839b221d16ae2ad8aa2892f114424b45a1899e226a2cdd0910621165619d81bc8aef36146c044ed88f2139625190a322c10f961f286b689bb11b436b44d98b9a173c5ee4195a07a065225cc10d161912ce5c2810d1471058e2af81628883177c208c5e1162d0d762e5835c880b184c8b34289939e26e414489c48733273419e89ce82ff05fc4e143398c3e18b418d40618aca01841cc833880d7172c03544038ad619da1fdc52918090fde3098f7487cf3c9c71c435b8bca15ac1ad43c9809a23221dcd09709d10d762d585a50b4e44f4276435b88f219da18ccca9067a332a180c62112ed0a7e73489e3119e1a9c79981c10d8108762b28e6907360b620b1c61302c505fe0f789c482fb0e6c81889751e120054464416383de172c0b1416b87ce10420a3c565073640c41fd8cd10b821a9c73481c102d504b60a385f300520c040964147828e100410e41478be600a4180829f043a02e423684df0a5e051c31184bd038a3cbc0b482c7053e159429c837902fe264c17a81a102f9051e2f9802906020a7c10e856501723cbc1bc8147012e264a0a3c319043a02e401490c7088217cc180829f0aca11b41bc83851326065c1ad81470a7a17ec3c78713059a137c2f98029053e07d478683030cf9051e2f9802906020a7c10e80b908da05fc17a8147035203cc0becdcb0f763c920a3c17d0bea1e3c38980290be608740bf82f501721104180829f04da051c2bb8e8721c224143da435b8966350487e431989be17cc0148301053e14e4797430180520c042f982991e550c0621b821c85ef1594803854b1f76025436042d9a1c6152a10ec52f04390a9e1cc802a853706c414d421d8aae159405c821d07360b64193867505360a9a10ec55705b226cc2b2802909aa17cc14c821d0fc617bc2b988b91b2607840ba42d989be00a42f982990a72365c7e187d0854f1f8c92a8617177a24145b5429b858e167c2e08300843b17ec3c2925509b212e20d8c56508da0b1c0d892230b3d06c60bb863e832f100c83441758a4a0db428e40298a5e00a20b1c66b132e3bfa0a3d0b3032d046e40b8be4822b05cc08a81a8814711b40df81c703560ee422e40818aca0e5c1f187f680c30d741ad405380a63acc75a4053836206d476c402981720fdc014805305da0ba427280810be60b2432d831b053a11b403086311fea028c8c2809506322622051c31b02a23532040c02900a6196c05c83f708da0b2418480610c623654040809520d6036c06f906906f2427c8c280ed262d0206175826e80c315941fb40538052196c05c83f705920c5c02980950cb615947fa933280a702e416483f70be600a432d8315053a058c18b846d230a1edc15381150cb6159487e823b238616e498d86510c9e423c41a83c70736151c7b582f6805300a426f81f507ee159405180b908da17cc03085c10b6a1354029859f060e14e41668f5513ca244c3d184751e6901861fb856500c223ec47f406181720b241fb80a300520c040ba8061059211b4173816f0102051c24a81c880c302e416483f702ea058c01484df043a046c04a918500c20a6c2b4859b04ba0b6418882cd0f02279216cc25d029e100c070429ba31e0a6c33d421d81720fdc01481750592058c10e8565015e025472a889b00c2463c14dc2230055087605185fb0f0602e416483f700520c0423e856909be27948288cad196a0cfc4be84251d461d920bac0290be60fdc2b280b908da0b2426f829d01023cbc29c811b012a41ac049918502e6047a08dc57708f9020684782e7062100a608d83f70aca02e423682c901023fd426e84d5043a058c0148115035205d42ca4163822e4bba040c08102360fdc26f80a301720b240b189e30ad215d416c829b08e241444f242d98736159404a840322e902060518cdf0bea1e1437b83f70aca02e423682c905fe137c0b1839b13c6233c66883ef042e0f8c22e903102c20cec20289050d920b62029c2c90b864c9c26e84db010221841e4805323090f2626e84db0b8615942368f69010215241e4459f87364c2a2cdc5fb0f1619c44ac447d8aca19ec2a5822122850c06236839b13c620940bd830085b32d944438b4f201622245b582d916d10a6e2b2839b13c6166c2bb8cd0843b135405c83f70b2a17041cd86a7262a05d410e80970475058e05c846d0b9617ec3c287330e920a6c4828557226e058a14dc5fb0f0a1d2439980b908da11f4774829a88fb2edc23e8bbc8b3711b41cd817108b90a6e5a28b4d167e0a6c5a145958aae31cc363447d97660a6c5da44058aae26dc5a48ee91775087623688bd0f6e03b498b897505ed058e5b18b6516d60a6c5b040a387ee028c05c8df90cc211b4164856521fa3fdc2d987bf043a12342478163012a1014834932b1e7a386498b416393123df40b1421d9bf24c3c6f883fd1005028e2ca85fb0f0a2f843a48733017219841fb846d059217cc2b290fd1fee028c23e8471043a167a2cacea10bea1e143a48733017219841fb846d059217cc2b290fd0b2a3fdc23880a30b3e0b342cd459f8b720b2440c8e3d0f72436c24f40a38cc20b240518e1905390876166821d0f462e1c6998b928b371e8c10e8be31a662fe22cac0b907ee))))) (q (q (q (ReplayFast.packedGroup 6 0x6c44e8820313b6176c2fc87850dc603b44e481ed21562712076c9d10406276c2ed80ed0b9217e43c383ab139a156476b89d300c6277430992fc8757274410189db0bb603b42e9856708d20d1c5439121139606c40f688731385080e076820313ba0d6e21a92d08407080c4e6915101d9080e07686130cba27442ac89cf0b9a1c8c98384350f4e27648b084710906080c4e942898c2a4502076c0ed0a6e03b47cf828885bb40044e24289837a0cec8ce81ed05ba271c4e2827905110b764ea914d06b603b44e882dd13ba13b438e89d90ad206f41b291c885bb273c4e8840d13aa453416e84a30eae1ccc2ca841e85bb03b432b89d506b6273c2e685d308e211cc12289d3059a158c16e89851392185c1d5435b81da27441fb91df13b2225c34789d5139e17341ad43f78d1e27544e789d10b9a03b48a6889f0a62246c1fb89dc913f27548a689d101da27642768897a5a22772347c55b13850a862ac85a281db27444ed85db13aa273c21e80ed23be0d1c4ec91210bea1e1439990631e2e27743eb8825054209b43478f8681db276c2ed80ed0676373444b40ed93b600040f689d5139e176c89085f50f0a1ccc83180fb229a0c7c4e987d7095203b244bd025139d20fe4708e6e8dcf20fc3734819852a206239bc05d0e6d1ee62af87b8822b0b1c08a4037806200da14dc0d9113d05ee0bd829a82f300940bc45758aea225a099c1331da5122e2e6848a8a0f16ec28341318c2a04c2155c52905551cbe2ad872e8a77135429d49ab929605aa4cfc65d000b435c21c86ab09760e0c002418f8206063a4cbce610b5e4be2203c295080d263e08382171fa110ae2e4842a8cdf17741aa82d503da320c33749899eae182a4bec52d10e717d43c2878b0da619c42bfcfd1015639e2244c5730bde0fe42bf44078cbe0c521fec5cf0ab61e6a182c55f0b9e4b9a17ec26515e9033613185a9246501be0868b0680c74ce4031837f2672018c1b981bd00dd01d61828e5a80df01bc244846310e605aa01dc0cd007500de01b803f1b7901be03784890cb24ce417e80750ca50bf699c8407091201bc4c491fb05fa0c4432c84630663439414e42fda672093c1984075880e2622037c48900ea196423180c30162030499c83dd07fa454c1f182fd00dd25de96192b491a714c446949758cb217ac21a90c492b343dc18b44f794ba0a2a047c08f09ed25060868e8e8f271e4c5d549398ac219aa45fc165117d24c6173913492532a9c54781ef159920ee7a18b3282ff05fc4eb46e790ba3da21d4c6310b720aea051c34d068a159c2e982c71fe60a6c0bb884d0752196481c82c10ece028c41d44aba16624c20fbc1f70e310e1e30985cd070d121e082810317410bf617e84ab0b7a121a2bfc5730afe17bc37341b19d82000204cc1b1013124162388e728dcf13342b1915b0dce408473d43fb926a0fea425c56b14b119a616a915c89970994555416b82d625644a08669127105ae33e884b04ca25642ab894112720f1454c816b1d9e3cd20b5cfdd0f1619c43c2873304ca05ac54a88ef152d05ae2ab84ef0676155c0b5913709962a42425c84b12b224e44a08ab1120a2a62425c84b127225642ab826d1b124bf2425c939128225642ab85db0fbe34d41e9826d12520a847c48539070a0de41b684fd1ba63e047c18033063a0d5c3838681109524a649c85db128224e42fa89590aae1e1c1e2826d125214e44ba49298aae1f7c69a83d30ad204fc27e82991f1224a47d249759b1a19aa4acc7bf128224e413682991af60d7c7b8494192720a645c1826d0a5e1efc4a0494d93ae3f1c58449419af614bc566893d8ab6445249cc26d1f4207d43f482991e9524062d4913087f3196c8d243398c5a187c4d583388757270c3fe89ca80770eac1fc803a91ff172c80e48fb9a5618c247ac5d10cae0752475c7950d36106a2f3c5e705aa15ac8ae44dd8ba61372474c65f0a6e43e246dc5b513c5234e2f686089193287c5578103139d1b0641d86c11f4522fe99f86e10e8e1bd434f8cd30d91065608181951ddd19ee2e9867a917b058489948b1842e29dc225489b8c26497a447ca9704c6270a443c79510e11e4e3c98a5a90e710d47c9471d88f2405471c43fb87f630022ecc5d91ffe485212dc71d04b5125621f84948cef2e6433b44b389662d2a42dc1f50fd2359242bc05103e50f1e06f83c6906b423c18b44af820e252c25788b0904b0b242e9865b09b9206621c86b7205d1fe60e3883a89a3159c26892a910c110ae30d92470bed07960f2901a850f042421586e30e660a1c2d7924e8fa707b464147d18b9e44da3e2c7fd21e23fa23dfc6a715dd1b762f08ac68c7f184c3d28d24851b37cc1468e228587213416140ed93b6272473189c4808b06bc0d580ed0089167e6ec8ddf0886371a24cc9e900521b7466a8cdc87d7155c1f541b1836218fa1dcc3b922c10bde2328565129905ee16384670aca0e6c2cf882502f616dc2e0849905ed07ae06481eb20411eee23c90a51c711ee60f78fac8f6b198436647a38ab63fa43bb81ed12811b362e986cc8f27043461c47458b9e45ba39bc07d111d134e269900c8dbb335467642438486351236bca9904ca2ba226cc5cb09b11b362b38fe4828339fc6e781411d7916862b185a08d8f164c7d946b78c4244a2356c7930a491a461f786908d4f) (q (ReplayFast.packedGroup 6 0x16c2b586130676149c30685d5098a155c27483b90ec21d8c7ef87530eea3f346b98597059a109c12e827506260b1455f41258ab23092075c4e923621daa037c05b0676001402b865f1ffa3fec29b8b1b166613a43b4873920c62c3a02dc65f1ffa14dc02d8acd00b6001402b892912d5016e32f8ffd0a6e016c002805704c23fec07585570e2e1284309833f028e01ba075cb330c260d7c38b406f96362c046ed8b0e80b7001402b865f1ffa3fec29b805b165a01bc593405b828a09e402d861300de289c584809b86be0e92037c6130aae1c5a02dcb331a3a2a92002c65f1ffa14dc32f800500ae09847fe8ffb00de07d404d8c5719ee20ec13c855f00b5026e2938163165d01be1308aa080b7356c8274005800a09845ef400584c22fac02b82611ff6197c5d48c07000a2ad484e82cd05ae45945dd40058cbe098430685bd00ae3fec6038ba900b601bc0028ffb039d022632f8ffd097603d43178383215101be5228ba9138a04740948d151cd611c423c848322062ad422d8bf480b7103402b82c9028a2ad423c9063213a1cc4166873d080e40dc4e2405780ae098455c805704c23fec04d805b01d6057a02dc1590136173c02d80570cbe18342ea8261024a01bc5838c9508f203ac5398559011231a47f1879c80df0434092861302b2026c2e7805b00ae0984075806f14d60fd42ac8f74824b026c07d8ffb133e18bc23183010d6e078c09282e504dd056604d80570cbe0984075815900de11a400241599ff6098402b809b01d6057c250815882bf2a2c0868cc880df01bc542415980b6197c30685bb0b7a09847fd8479043a4a8a04dc05704c21f2c273805704c2026c64a810913fd026e02b82610f96051402d8ffb02b2284c508906f013505660848cc9160e0fd404dc4791f5e34dc7da405b80ae0984658826100ae2fac086810914f603ac504405780b62c0c02d8ffb161e197c02b831500ae016c07d809b0312232409282e50cbe057c787831a824b3fec32f90dd02b1015e02b805b01f6026c0c48aaf04f2232431782c515b20b5c0ac899f024a0644583409b81360f9c02d8a1e87cf016c0a280eb160e11e44e7908707cd026e02d8ffb161d016e04d8109021a016c7fd89dd01d628b204dc05b1ff62af202dc05b085e051407d8a17020a03b40af8159133e440c234809b026d10be02d81091ff603b44cf81cf88c60c0435b81e31d29016e02d8ab10212043402d81cf14410f9e73a8fb480b715ac02d87bb1569016e02b865f1ffa18342ea810d0202043c084805b039f03ac076405b84f228942b5840d0c26173423c92bd07ce13b43a187a707ea016c3bf84c5099214dc4114057839e2a9c2178057158a043452884a70a862952253c1cf00ae2a9c562810d14a2103408489bb04c2212c07d8159024a267c23187430906294a02bc42f039e197c7fe82c9094e14dc61a892900ad129e0a280eb085e2a9c0e7810913d6150c4f7442f954e098461b810d0212296407589f0839f3fec5d681cf1ff62eb407589f3187503ae164865f080e03ac78d831a86c7086c18b43518a5e43621a4c8e311cd0bde1fa90bc846714dc2b64201952a0994572417d8c3643ec37585ac82f342ac56e413196b200a45ad408988f2184c04484a70c6612840988089074634dc1fa8d4a826311e46a740898a8616542c2818908f202240bc86770f4e1de40988c5082f3159431984a108ca0e6c0a382f70692170429d8e6902f23d8a044d0b50c6e14d42f685850aca13542ca81890546184c100839b1126233c395817d0ad2085c290836506c638e430491750f4e197c04486d30a56434c5b887bf0465080631b85350bda13542ca820102ca13fc886874b0ad21d0428d8351085d080623c85e10402311416b92e8840311e430982008263172c2ab8131070e32e233bc5430b2a184c3a4852b09fe33a231bc5850a86024459a859508f2178431b86770f4e1de462985cb0aae04c459146778122184c3a4852b09fe33aa31bc8930ad20f1433b45958b0a3e7c2c291df0122150c59a45858b0a11e430985950ef21e9c3d6852b0eb62db22cac4790c26080461545858b2a11e42a185850c6e42d463c4637992a14dc80289ff1a2a30b22c2c58521960b5c6114595812216542a18b35192e161623c85e10c261a3c3ab87a7094618dc2c283868d1f1ccc92890250aaa34c22cac091194e0e1c64b4543a57a1eb43ad9270895f17b425742fb82e60bec0ea823b0aca219c813854c87ef17b498243ab8b920fd496b859d0fbd0e662ee8321a0761e1c91487d30be90c1681d921c840723240828109142d03b607689d7040627342ae89cf073205fc1ae42dd81da275c10189cd13b614bc2a189ce840703b44eb820305ba2774309832113aa19742e889c501da275c2e589c302fe157c435866b139240ec0ea87d705150b7619089d500c6274c30a82dd13962714076830513ad0c8619083aa860b0c144e143ab85ba27744e580ed13ae172c2ab8e6d138d0c864e280ed13ae1a3c19086150b52274c35c89c31a3a2762190c2dd139603b44eb85cb06410b764e189c501da275c1fb89db05ba27741d589c9138e09e468e8cc713b10eae4e280ed13ae07bc2af886a85bb184c1d589b901da275c4e789c70aae0b721fbc3ab01da02e44eb43ab81da275c2738203825a276a076c20313b6) (ReplayFast.packedGroup 6 0x68407c81bf048701f403d8eea83cf22dc2ad86ca837f4a742f585d10a8e1fcc0e3849707a9068607c897123f6411c0df82f281f301ec03f8ef101f2195c2e8819d033e068207cc5eb0ba201fc03c807d1c6238140f391fb0fe603e429f85451f81079e32b85eb00f201fc03e8e311c0a174481983d503ce277c727882b0486464c7238df7085a2162157c2af11fd0ee603c8e451c7e37d42168973130e11d44b743af8c6a0e3c4d184731329078e32b81e2871f24ac4c382d11229087610e8ee28627242c36888b6855f1bd43a3807b00fe01f470b844b055e24820d0c3af0c6106667148e590a123922078c18d075e4544983843508d6197407882c7071e0ffc25d81a10332070487a83130706182448d849f0b76115466841a188d6197421a84bb058e4c1c1dc81a100863cec009876f0627055c673831313890ee6437807b00f201f46fe8e050e56151c6fd8e0f0a12140c701836b1c190e8631a88a904ca24fa1c7c46b0d550d4603c807d0e5d0d0644185e319990cfe397855b1fcd0c4e03c807d0fb21f243ea83018da20b9637d82a7834e1cba13ec72f25e645da0c6c18d10ea09d621a800484c3493434f418f9cba497436a418d831a063c43a819504c209d43f0827500fe25544bb88ec84eb09d44e2807f118e25dc456427580fe01ec34f87510dfe1d34393874b0e6a36fc32f85d100f24aac08686d10faa1f040ea87710fb509864b781950fd623344ad87190e761bac8f788f8832b10ec002418f831a26744c58973082601ec03f844b156a1d4437f86d115ba063c47e85eb25224a1414a847124821fba0c7c9a311fa25cc002807b090649040ca418d831e063443a419588761fba0c6c18d000a197c2e88195075e261421d87c0832b00140ca826108761f82130c00500f601e408687050d621cd4831843b0fcd0656002843b1389063632f85d104c20ebc4c28275031a20b4402881b1d32202a0c6c07b00f204140c686b10e6a418c463819511e509d603d8079156a23f4224882084c3197c2e88079118223b41d78195130a205203ac86f00f201f403a82751c4238942a385011c5901d6437826100f201f4719854700e909d603c85030a0a39342a38e2e84c301fc03c86051c4d0876394913a831f01ec03c818f11aa087448e86d10dfa1ad413088270e0a2592130c8d5043a247436886fb034e01e403e8261134e397445242618592196c2e981e2843b196c16282e908a6260c10e882702ee4c2c20a9105057d087646a807b00f2259408692050e09063e41b85eb00f601fc10e83af04fa09840c7811d11be4a149138061089e1134738418f843a1fec130807b00f21b4437e86b50e0a063c3f04261875e1fec03d8079027e09d4130427d8ff60ebc03d8079032a09d43e3826184fa1b44487810d0e0a4124130427d80f601e437e86b50e0a215213ac5eb00f601fc9489285244e0a54227844d023a1f840868e7084c7223447a888884c30a54948890f20c6245210ec5d10cb60b240f1c3af21dd073e2f9816a82bf14bc05c815f039e1574277833d1ee218540f18b3f071e03ec2548b8083c71574277833d0c2e2b620e7c12d152a057e344852f039d025e23685650fee0f2c04b815e839f157c7b886150b3a073c0f1812d17a1078e3628bd8839f157c7b8859d09de0cec2fd87851dd202e43c586710052073c0f18bbf0d8a2f020f1c5fb0f1e1c4c8bb41cf82f640c43bd8bae838b021404380b5016e1ef20c8c86707b60afa0b1c61b0bee1bac1a892291269057e04382a682b315344038550828f413c13d8ae0828b188431181ac81ef047400c87c31d39022642e82bc809318548394005800a0a5407680490406047474040498cbe051446984e7000a0a54076808901ee2a9c09485371d7e0b2400282950cbe04e409d84ab12b2009c05680c108d60d8488c804881ef001414a80890592051c07690871d7e03dc09d84ab038a20042358f45160a11cc58341478112001414a80ed028e1c64741826304f21cd42d48939151d051e2738005052a03b40448aad1586231457b41438252042434686a10285051627382c9000a0a5432f814521ee440c3678139027612ac0e28959034a009c8fe80bf018218ac8fd88af07421ef20a2cebf03ea0224002829501da04a44948f1081d704a44944045a1920112044c08909ce001414a811d156203b40a28b0281130014558829501da2c0c563865f0ba2022458a80eb023a05160848e8081d7158c0848985107e2c42044c00515f22c0c558829501da197c04483f7162d02260848f2280c3250c2438a4f021228f202dd08f1261015e1a08060800b016c553805b1ff62af432f8ffd0a6e016c07589c5000a18342ea8ab1028a2adc002808922c21eac338856b00b6015c32f8ffd0a4e155c3b9859707e2097440c8313156a0b3484e8aae828b0b1455b81451551022602d847108f2022455a40eb80b62ac40758005098a016c02b865f1ffa149c7fd8129157a15ac557840d137e1eec55a8743120a2ab20a2c613098a172c13e907b0f4e1dfc2068aae81d7016c32f8ffd0a6e2ada037c1f9217d016e002805700b60cec0a280eb02b211c4037805b0cbe3ff429b8b1508f2120c5938147163d0566002806f22c21e9c371814500ae39ba0a2c65f1ffa14dc0a28acc828f118c42341458cbe00140378ffd158e))) (q (q (ReplayFast.packedGroup 6 0x75e0eb8435000a2baa0ebcb11160a195c2f5914715d62b6c02dc05b122107260e4822b045e35c20e4cd550452355a0dfc30d04d906860d086c71f1506862c48f84830306044a38150832306840a885eb154617ac56885eb0bde2cd45158b230cb616cc2df82791a3a2cac5988d4701420c5c8a7908f031a2c346f288bf13ee06420d0c5eb145617ac0a88b19164606840b284ff0e961d4481d86ff21561b240f687e9042e21c47609108834317ac0a88b230b7e06fc2ad81a0837f2d6c5c284b3107d068630a85cf0f361d3c858816103230af4570417982f22ad20b1c5c90b46058c30b8bb882a3054432d85ef0b6604ac00d81ed03ea158c87784090b66196c0c8812b0baa06760ce81a08323064432941a18cb615a46e2419f9ee2067621189191ec905462f5918b0cb617bc2d98151166906462b1894b089a18c20a8c12b223e0a745688abb154609e468e8b310ac643bc515914f01422c340c683a51bca054468d418fa4521e4c145418d89722aea0c3c1ed036105ee7de800082df2c1c1fa8c9081f30f848b140f185920b9c0b78931035206ac0eb91168147060c0c08013032102061fa855910e2467419d8527064a21f48a0407d8b9a186a03dc5270eed01e65ea8a4701162d2a03bc5f11efa430c0e440259066009441e807b0f0a17742fa852f0102009403b883d00f201f439786d5073220da040cfdd12f101fe2b283970102152a03dc0a310aa03c4446887f00fe01ec3a4869f11321bdc35780790da21c14444817b0ffd03c603c818700ed028e369802500ee01e403e83a3014603c4000872f114103c637186d303da03c403c807d0a3d028e38a80a310a901de01280770bba176c4794077804a01dc2fc40a380fe01e42ae8f3080ef028c03b40f181e2220a051c07b004a00a43c287490dee1abc03f80790146228444180f9000221fc44886d10e0a1a7c44487ff02f6226207cc7850dc607b4078d22910fd028e2ad802500521e14369807900fa08d40f681b110d101de45b88e5004a01dc03d807f00f201f444580f10ab624dc1cc86b10daa1be43a58235062607b40008871124e1c1434f880f014624ba078c07900fa063a012c025031a2122012c83300f201f401282a70d65009635480250ff501d676491fa804b21d40c680f101f2217c012807511ea067430a807b00fe21fc45d88c10ac209820cec02500ea21542e788f50c2a0a8c03d807f0d3e1d3c3cd819d0ab2098a0cec561109d01d6432884901f2217c8e0807900fa01d40ce88a911b2173c19f407580f601fc483888300ea22b20cec2d500f601fc70b90ad266d066608491d281f3009416385d103c600940bd884901f22c1c4d1889d11fa17345bc8265113503e607c88a910fe223430985cf043903e603f807900fa03e42ad872f0db21ca43b889511176173c7bd40f980f201f4153407587fa1d3c70b4025804a03e403f807900fa0bd403a81991112248446f82d51eee39041328f8d049242ea0ccc0f900ea01ec03c807d033222a448382cf05ca1c420ccc0f900ea01ec03e8f190dfe1ebc0cc88fd140223ca0ccc07b00fa3c6437f87af0df6069c1a8889d24de225203ac07b121624fc49988e50f221bfc3d7863b1255009603d802508e201d40cc890b11ca1e44860877883330094238807503320674421419980f601f41a08888830f01f4369872e80eb03e403a402581f201d403e8025030e03e40cc890b05ea237c16a8f78833303e40c3807d033201ec0cf85e1199a079a0cfc92b01f2061c0cc819d85a206720ccc07b00fa222c44483411151061e07c8199030e067c44e84791129067e07c8199030e067c56e84791229067e07c81a101f206640c3847500f601f415686fb0e4e0674497839b1dc6248a0cec07b00fa0ab437d81a700f21cba0c3c07b00f201f449f88a9030e24820ccc0f9071e21ec23c81a0830f0b94156407580f201f449f88a912420c0446c4025837e151c3958549004a01d40c38e5f10de15bc7b64187833a15042e8819f0c6218043018f2a80eb151c012807500f23964729858d04da38da03ac0250a9215042a3802300f2396439582711c6e162c72b80791cbe0dac0cc886e804b15242a085470e5606fc07c824304d609f403a8271004901d607c81a102e2280c8e08f9f1cbe21bc2b58995055e26b2012c5490a8e1cac72f854905f2151c01289e3030e0ebc2b783b8804b21bc8ca854905f21cac2e88079061608943d98025027a15bc2b58075127e22a4483837f0bfa09941468f8e84fb09ac12181bf04da03e417c807904fa1634709427d80f238d41d08e4284d7090c2a485410a8e06fc2e8819d033e008c31883d704d6180434c426b9e7e163478f4243837e090c2a380791c35090e2a485410a8e17440ce819f004618c41eb86990c023d1a0dfc2430a8e090c03d80790a8215240df8e0b1e16008c78183d70b1a3bea0dfc243037e09f4124826a85e70ed479d427d84fa008c03d80791c1e38342c58dfe84fb01ec03c80231c1201ec03c86071c0106fe12185490a8201ec03c81bf1c0e3c1c1eb8ef90b163c1403d8f010c0e3bf20dfc2430a9203e40d083f504fa06fc49f892308ea278c497427d911a22a44f18475113106fe03c807d04f9068603d807900fa24cc4d18add113a0b9478c40f980f601f407c81a1037e48bc2a38eea837f) (ReplayFast.packedGroup 6 0x3b040f68ad124521bac2d5861a80ef17ac586406580ca17ac59840658bd62b4413c85eb0bde2cd468e8aa280b731843e88bd2806f487c607400780ee00dc0958961104a1afc00380650cb6016a03bc12b036204ac2678076806f001c09585d300ca196c00080370ac6133c887833512d240348838fa680ef001c2e9806500bf1a6c26988eb22b100de32d80070256000401b805f01fa0ba4942806511864064137405f8256000401b865b0ba601942b1846f136100de003865b05d2193c94292910256174c16280650be619ec247813312ba408c2e282810ac61e243e6813d150e12b414e40078256196c2df800700020b8402f82c505d2257401b88350026060202fc12b000e019403b801700be3e9a03bc12b000e00042dd80650ac61e54867815880bf04ac003800100ca196c81081db04aa0bac2b18162806f433c7b540078cb6001c09586cd0fba159c41285bb0be600dc02f84fb1c32264c14e859a80bf0d1c095403788d2196c17582ed0c924112003c32d025625842b185ef0baa16ec2e984df00ca172432d863303621e5434d81ed221e06cc1c9856f1f4e041c1d183970ad215ec1d78077027a001c318838d07760edc428805f0bea075c3c2878b0c2a1b8c39987490eda05e47e98b171606046c20791830d3e00dc07382ad0efe143428581d3063a0aba003c12b03621a6c03b813d00ca0cb40d9810722ae16ec3ca8fa7075e191c2b182e1030a17cc31780e11c3a001c0ab829d01bd001e33680db01ba0f2c278800681c304ac032832d036206cc083807722ae191c3ca8fa701c205a406d81530621038609585ef036207b419680650366041c32385bb0f2a3e9c1d785d50bea1e1437181790f161db43a487330c5e1a6c03b813d22ae15ec2b48563221e0e8c2b7839312c2174c26f863300be037c0df885301c2013401581cb03ae3f4c58b8b030236460c34f80e7007e0ab410e82ae81bf0c4406f80d7079613c479740778256019419685ef036206cc083908f071a02b42dd87951f4e0ebc322864705c21a6c0c289610be60c4403b829d029a1b3c0a583aa875f149c5f843ab8ac616ec2f781b1221e0e4c34d818503da1754319834703ae12fc1e485f5026e1e14371874902f23f4c510438d8c8e313a196c2e1025616fc32d82c505d225740d8869b106a0602170c2e10256209400081ed00ca0bf631981d70c2a067a170c12b104a00042b185bb00ca0a362939121011e433c884411ba0c6148c08d419d8ca20fbc32741638a0e194a0a8c073053904ae032863303ae18540148067a056019a046c32d0eb901960ce806502a200a4815808d0bf21e14371812b125228542198b08825742ac7ca8c12811b40ac5dc861700cf0d7c3f1406580ca067424e84670592124c24880630cb604ac1cd856521fa15ec14688d7018a230c04a83c680cb054432d8067011a02b4032819d09390236046898d0cb6218c40186530b7a43ac7be408d873a023467e40678cb60544170865105da019416f81ed033a00a4033816285c3196c033819d0b7a39a416f815103da00a40b1ccd702c60e347ca855918550546174865b058a05443278569033a17cc014902b18be09741af8e8b1a690676170865b05d20b1417e800103da158c1d585270a663f0c0a8819d0c9d0eae17082e905fa000434d886d04c50b8617e800103da0b842fd87850dc60eac7b8861705ce2aa2170c2fd0002149c89084f305c10eae7b290ab16bd0bf61a3809885c3320c0f6912100aa0cec32d85d3130a0b8417e82c505d2114c0a8927a85fb3dfc81f8fc322963a9c7ca861705fa2b0a1d0c7e30a463d921c7d22921563032087c10f1f9d0d462678fbd17e207b4293857e8683104c0d3433f85aa41d2192c2c723d90c4e163853c861b14c42f6860a861711cc85e4305a09e16bc3d043018ab62d3a17ec5590fc50be60fa82de85cf10ac2ce85a921350b9626785c721ce221c20d42d18ba61a2a012c025077d0abe0128662855b00942644059804a01620e1c0250385029e01280a683fb00940fe42a7804a34e2006c02500190a361f7864b11a105566e5815513b50a1e17e8aa484fb1234360412b91b604aa0d3c6f50e8e059445886c881030fd42ad85990efa02042b481a703da263a138c66b060a020212bc25704960c42135c1950a71098e1628799057509866548c9d192e427465142498abe13aa121c63303ad08d62f5848f01ea0a5c303898884630014946422b8c322402114d22920fd075e59281d703422c8a0f1c2650f45068659281e315362acc0eb826d02d608a42938c8322421e548258299068e28c477381a0845338ec2ad8229000207b43ca822b0b3a10aa115c00103da156c2fa87850da608c410b8fa68453061c8ef8919135e21cc60c421d863a142a0f1cb251566075c59281e31bde2c8c114821d04862094112855b030e08ac48c86eb0469090e00d81ed045624643758423046b0eb430d422ba1562464608421d964608a4162821d1fe2006c0f68919159108761748b230452196c10e88251186097458e8afb223a0eaa114c52d09122c82112cb5714660d4c0868b80843b288c90f8b0483c72c8c58f85571e6a3a320ebcab303ae078c09f82ff0cae17ac582828712ea2c720f1c65703c64b441fb8b1f15922c8413c8d1d1535075e0eb8aeb03cf00140f1c43b01d9)) (q (ReplayFast.packedGroup 6 0x5ac26781df02f5000600380150be605ac4b082c700021e5434d804d08ce05dc81181ad0055013600380150be605ac00081ed0006013429382fc809b158c4b084cf0ba60b1c0de919d011e0774825869b219e4224160880d0af20bec10c401580c2017c2678563002a0e6c8878ec0802b017c26785630006000488781ed000e174c233804d002a40340ed845108ae456c03b80fb1f8617cc14c8d43074101de0d486230292194405688b2809b1a6c3c481f3050601342e3845108ae05144b3405f8be6001c0b584cf0ba6036c001805f0a4e320c89090210e022fc47d3405f8bf61e0c376878b0ce21e143698787000e1724319805f15ce01dc0eb88a303da000404d855b16a62cfc2ee835304724d1401e82410315017e2fd863303ae1e143999183067621c400185d3099e017a06dc0030af60184083821f220d026e1a88b6080c3001c0e7405b80c6090a01fcae718fa107a001c09b000e00fc031800300c217bc2ea80db00023d940f680e70a5a17dc30a805b1789039e58b8ecf17e9036e04d803f00c6000c03085ef0baa24d45bd85f70c2a2aca04dc5eb00062aea030c00300c217ac55d4061807e000c03185ef0bd6175403091a907f60d7c09685f517e61e1c45140618baa17bc003803f0006018c760806117922f1459e852d0c2a4a9a030c1ed00b618543f1855b1519016e5fa897d1685000e02d803f0cb2018c2f785d50b66000c06d809b00c2075407381ed1d81039e07391210a5a0cec58b87970dc61ccc8c1822881cf3e541d690b71cc60c02030c03f00c6016c001809b01b617540308f951f9e17e40f6810d0f0a21c4537873320bd01868ec8deb00c1026e2d9803f01b6000c003805b0cb2018c2ea812d01ce333c5c48c3f190a185413c80fd013629e207ec1d518da48447ca822d0471039e2d9803f00c6196402d800301b604b490f80e70c2a31c40ea8a7c81cf000c1af92fc81b7036c001803f00c617ac8d485d50bf21e1c5bd80fc81b7000c00081ed00cb3e5421185a28007019406d8563007e17ac0318cbb00b619640018871233a0cec1a1837906ea141c25b846b01cd000e01f80630c66075c2f580db00ca158c02d86590b6616fc08081190006191c322810f057a46e470e90cf0322440c023829902a9043e01f85b300ca158c08c81ed0c2a17ac06d805b2352063c81d810f1dca318a087c5b30ac604642f588bf1455000e01f85b300ca158c08c81ed0cb2018c083894b042e043c32982cd000607b42f5811b024a1b840c741258dea1a54570411b8bd6016c2df895d1c3a28ac14c826d1f422502087c393007e16cc03285630232016c2f584710d0e1d2c81d818e820307b42b1865900c6040408382b10f2a058a080c62f12c217ac2bd8dd713b60c3c58c40e7945607c4568405b8bd62c3402d80e7000207b40038563007e2b9c03185d50b760a3407040e7800e016c57385d50b760ebc2fa87850f161b4c338818700ed03862fa87850f161b4c338807780ee15fc59f407792320b9c2ad8b5280b717ac586805b007e3e5c03185d50c6601dc0ad81d680ef17bc2f5834880b704b4584403f8baa01dc0af803f160e17e43c6875b00b632bc07380e125aa32da073c077007e175402d85f902be324c1e18b0680b701dc01f805b0baa17e43c286e301ce00040f692292256168a073c077000e17ac01f85d515ce2c1c8d485bb0c6603841d785f90f1619c43c380e71fde3f5c5bf84731701039e0eb88a30b2242e202dcaaf007f01dc0af80070bde175407385f90f1619c401f805b126a2ad45e38bd322d609945a3405b80ee057c01f85d50bd617e43c286e30f0e039c8d4805b0ab21f440808c4b15ba10cc76b8133082a090a080c07702be00fc2ea85eb0bf246a407383c300b7001c2ea85ef0bf21e0c37687850dc630ac6528949193631dc219810f1cde103433992290266040408d8ca1082a318402d8239025e2ffa08dc2ad009100fe2ea85eb00ee17e43c287490e66039c0af91a90b76158c00081ed029a103c8c18817067600fc8908169024a25fc08d812b185105a62ea85f90f0e3b5c556414d8baa01dc00385f90f1619c43c280e7029a2ad4556855909160cec890916b09962a320a6c0e700ee00040f685d50bf21e14399814d0842043412185d50bf21e143718f950542293420a838e824b3e5409285a2829b00040f691eb0f0904ce16f921d14ad04be097934482571b8c399841f23ae48a2073c07701c217ac8d485d50bf21e1c073835f01fb228c12140e78baa01dc2fc87850e66038431980e70676460c0eb40e781ce01dc003856501c20e8c0af85d50b76448427d85f503da1e14399874901fa418c812803f0486046e18f8fd307e60a9207ed1210bea1e2c33887850dc61b4c07e811b1f2a305a08dd2290afe2d5207ecbc30afe2d02073c07701c217bc2ea8ab50bf21e14371873313420cec0739121076603f2073c15f19e214b407340fd8aca16ec2d985bf12c213ec0f68179144a075498181970c7a11f2073c15f18960d7c8688ce281c316ec2de89e30c8a39a206fc61508e6455203bc5eb157617ac595806500ee036c2f591a90bd62b4457f80dd8ab209c203bc0770c2a185c2d485eb16322c8c57084151456043493c40db80ee01942f580db15a22c6491b810d1456209414c8fa1036d036e03285eb2352) (ReplayFast.packedGroup 6 0x54c21e40359a52002c0a7811c8063002c313861d097a0e0425d402d801601646bc80311b2a36441c0802c8063002c1c28d90805b164c6c7400b806a010402c803709fa002c0278d031ae235a448f86bd210619e402c85d305c601b40388d57005a00c409f81f9023e348a027c5d303ea0262005c08d0016013a04cc0410132341c2c9800b1a15026601a8041013235ac2c9800b1add026601b8099006613f447b90830cf20cca04cc4fd006a010467f8d531ac207a42c9858d1abe35942888d66801700dc27e85d30ba2002c2938035008201641af80991a06355c6b4891f04120b8c3f485dd0cf234d484186848133149c27e858d013233fc6a98d6703d214446af409981a6174c2e887e9000220ec3c09051047a0f440dd81fd1a0200cc0e1400b806a010402c8d071ad6002c6c1404f806e13f401a804100b216d42d9851d0a42013c04c85931a0e35ac005cd61123e002c47b40998ba2174c0b580590c4e18946ab87e9093a151c1e083651b0d013e2da85b3006a00dc28e856900b213f402085d31a16362c6d88d6f1aca026448f88f70002428441d878120a20f441534037808201642e985d10a721fc46c58cf91b6216440ae8098806b010402c85d30ba207fc01a85390fe208546c58db1006e02346b287e915422a7c2c685d8806f174c0fa80591b1635941138d74806b02b4052804101a2029406c80ad008200d42e885d302d607d427e80370ad2144c6d88da7013235941e78001003600cc41d83a306b23ab408940378ba2174c0b582ff03ea13f42da85b30a360de401b858d1b7100de6d98da31ac208fc01983330cf219fc38d86df064600dc6d5804f1a2d00d62e980d903ea02b427e80410716144c01a80cb1b4500d601a84fd0b1a36a40678da081b302b405280410a2a14646d8858d1b7503466858d070a26163468640cf90ee1c1c34083328197016448f85d11b66366c1ec81d1027e0a746c740ad80b202946c58515011a355c02c8d03006601046c18d7f01a213f405683791afa0f3443b40ad80b2361a052c0a500b234fa052c52709fa0104052858b0b2636cc28c8da3071602b402a834e815b016448f85d30ba2358401984851b56013c68b822f17061fa2052c0410b26341a020cd4d06d202940f08369014a02b412c83e30ad2010400c808d0c4e18a431280cf1ca2039c06580d90536008c17980c5002e012c0b8911a81cf189c314861d0c4a039c5528fe101fa0b341d440fd8ba617447f090e1005204c416b8b6681cf174455140cf811a174c2e880010201032e02c81c91a26343c1138d10815b0da402085270ba616d42d985d10a361fc2052c0410a4e174c2da85b30ba2043a020c04106fe3542020c08d0ba617446db8d6306d614e427e80591b6e34246c38da506ea00cc0678d9d00da0c7433c871b21060d5c1ec8db90a2635b40e680a4806b00d4682804119fd026e10d8908806b00d40198d5c80b344bc07380590c4a16d44cc81e10a99016602c826d0236039c2e9826a80b33504092811b00b211ec1374059a11e09b4184812501ce16d42d985b90c3a16dc02c8371070a2144292819d07d20fbc22c80cb1b69016613680e70a4e09742e985b50b6601642928569013602b41af927e8137016409380fc80b3049404d826d0612046c073813f0b661874288836d0c9e0162093c5d30ba21fa42da85b30a4a15a4073852704ba155c0938596824b09b408d813f01ce174c2da85b30c3a1744126824b049e09ac2928175212a193c1b880588237174414e8d4082230a746e540e781ce17442e9808d020217442e98001022220ec0bf879f0f0a1b8c6a890df121a042473789288223174414e8d58821f14843f840e781ce17442e9816a81cf16d4312931b0c4e187407384371bae0442073c0e70ba617440fa81018fd234ea07ec5d10ba62cc2073c0e70ba6057c59340e79aa2174c0008c31093a000462085b50b6e0a7c0658ed081c30cf41ae40db8ba22bfa065c5d30ba21262056c5d3000200a46188c5510762464601409b8b6a16cc34e86ac8133174c2e8885a811b174c0fa40598ba607d46d68d911ac635b46848db901a20f4c1848929107600cc123805905b63662033c10520c10196235832480c3414c2c3835480a31ff49638776807f173c7364037819608bc134400180c2001c2678067000200fc0d881ed006e01447bf808c80a3019413d83af23a900de5548f95006e292a01fc03f0446000400380030be6133c033825f119e0b7c0f68299013201440328f7e80a3365c0cf403f800e133c001856312c2174c03380510192026c8ce808f09ea0cdc0f6833b109a3f0c2e388ab08163e9c2fc87850e6600fc20f83af01c101460338fc30ac6258426785d3000618cc04d808f09ea2fc4436833b0502171c455840b00a2075a04dc4cf02f602660f680070ba6019c001852709e21a6c2fd8785011a1b8c0328285013209dc172408d9f522aac4398a8c80cf081c000806705f101de2e4835f0e45019e31986b903ae185400080b900cd017e13f8fd480a317242fc87850f0e1ccc20f8b751145013623682c700a10056236856502e6020c16382fb04460ae4046802a8003005416380070be605ac2e9896100020754026817300be0bec11182b7219e134202fc46d00a21a0a026c0070be605ac163804d028a1a0a026c0070be6)))) (q (q (q (ReplayFast.packedGroup 6 0x7b4085922d021e2a94516808b1c3a3f6c587410f8c26043c50c8cf31589043e2e4839909c5042e5568b01143a184c6798af682070344003815f0b92040a082c0d1000e057c2e480d302072ad45938a9d15962cb42ee86130642347a069c15f01a619ec07acacd093a38644a640d382be19ec55b40d1839e03445558ac1036207b47ca40d1839e17cc14c826d01a22a3c2ad82651af634f2068c0d1151a132c2ad85c90002226c55e40d184da17241cc800101a22a94143855b1af619aa068c3990e1a253a05cc2c908da02e2051c0d10049018e08286a30a1d01262548024808b0134069403b802a28b40f8840d1635005621a8ffb123600ec1188045000a0dd411a837d0e1e454400a404580760d9c48d403b9ff6011401d891b1ff600142f5865d07ee01241b582350e1e35140138017027a0482024c65d07ee001448d85370076149c031802507120fc420080a30ad21fcc166861509b2036c9708a8d151e2a7c5508a95153213140248ee081b719f45608aef15564b6457840a396f60e241f8891b0a4e009426c82888077246c1b8891b070600141368ffb000a0a5c32e8e670d5618bc23580f500c600ec24680431ff6001411a85eb029e264409b86c101b6028a01dc0431236040c2508537142a3d6470f8f5b1eba0f3c01d410386b607d2080c2030fad03fe031848f04f903f66e580ec81df43b441780ec81cf2c5c58a8af900d62c0a06dc1c700c6060c1778134802b14dc002838912ae04f43f688808017002c00a40d9801625a2069c00b05f503460058984819f002c13340cb8016403a05cc00b21f902b60058118814b002c183409b80163e6a04cc00b03a90236005849a80ef002c077407380163fca038c00b136101660058630809f088437340419bc22c22018c4650049003683b800c80531e7c3c2861300ed00960eb861300520094020803111d200140ca8435009e016461e8cab1932156496d8be480b3013c02c87bb009e184c5838c43193e156496d8ab480b300a42b480590ad612bc672405988f2016439f87410e661d64251816f0e320ec45e8405988f201642b58c47209a32e202cc569095e00a2027c029141628144fe83f509da1c745078569095d01060148041086a00140184045800a0a5a020c00b0082075c3198029004a00c432f8195008a2f9455a8425138a2f645d18ba5072204a42068bb50862075439f8ef717a1011600580290062065432f81d7004a01146218c3d13da30cc23c8719228e1ccc608875703aa128c1fa8c26808b00a4018819503ae2c4413c8045140e050c65640458bc601145838a0b025207da022cb051d3203b2018c03115d501060eb80310052321c6678005032a10d45068ce3196e2fcc74c8c44806f14dc2b184f480632acc564803104862c9401ac557007d00c656481d7163e0b5430985cf005200fc3fe855500c207b412882ff171e38ec2f3402980522c8c0188ac915d6177455983990f52068433791e9067e162c891403182d600a6591802915662a6c58f855b1646001c59285c909c60e6456440259592013c0eb8ab3007e00942ab855b171900960128037006210e432e803511a638ec2ad8b5716de2e3c2f381d6806300c42ad8b90806f00dc0764031806a2bac0208ab300022c9497a803105aa482c90f8a52806301142fa8c83006207b49148ac8808b184c2e487850f061e3c3918fdf0e2634bc7fc4037956600dc02c804525ea01c453e81870a4501c6559804f008a075c922926b1865016605c8044809f00d45754045806a0164038804f178a01cc64385371d9623c4022407380e200d40278bc502062dbc0128059260e32240f7896a809f013c0eb80710c2601ca027c071004a016498381d724d60b540274073987a2d5c2ad8903186501c602c8a3303ae00949838a7f0bbe00d4532856b04ca19a4529404583ae184c022405983ae00d45408c8b17ee49ac624404f9e3a2fd2012cb1d03ae288c564803515662bac13c85e305aa49ac8e985ff129e008478e828f0dca042c07f870d0e1211fc02e81cd0de23f7c75791e9004a15c40044045806a2b9c0868304806f040c0848a70806b00d459180351bde001c59280410bae184c02291211906158c2678347068607b40ac8217006e013c271903b2452290c5a1894517a1013e2ad855916ed011602292a7044901169538b42808302e458f4035800a10d40ca81d7144600d4076403794a62d5c4a28c26806b2c4458e8067160900c637086e31fbe1c2c1028638805b0b446f240198c3e0784465400b803200c46dc80591b0e002c01a8383005900d601880191b7201646c3858b1b6d00c600c800b0ba61744018803524860e043f8801900b236ec6c5858d1b6100d61c2800a80630dbc005402d8b1a36b200cc5d303ea0064016800b0c4e174c2e886250062054c1c0837b21920f2c3f4881f01b500c600c85d30ba21fa46b14019800215a40188471006a00648288041006e1e92020c031006a03ec0058073005a052c0a980590c5218742e88a75124a0d8a00cc031005a002c02c86290c3a174400c8151013500d6020802d006a0104018802d00160164314861d0ba2096c18b80370296053c53a4041805a002c1c08153070a010401b811c8083016430e86250c4e18a46918d270b2623ea01bc00b0c4e18a40224031805a00c400585d11a9a) (ReplayFast.packedGroup 6 0x3c0b8817b02fe01cc00586410c86041c4a5822321e601da005c825058e133c00b9303057a0aec1108223005e01fc27d80c5009a0254005401784fe005c017c345069a218200bc281104a0b1c26784fb002e0ae40224017858e133c27d846d057e06b40a6400f8c2a003c017801702d618548d4800f005e186c37583930b86154404280030b8a023413f827701a20d2c90b40178726170c2a881f1002e064400084c50fe2067a00bcc5f058e4a4415c8281002d00be0178c5f058e02b40408217001e0e4c0b7861503e246a43798093057a03242b486410a8a01cc09580a701c6030c0f181530205032630a81911296000406480ab0eca078408140c9825e032c0a240938c2a46a4163879b0e9e02041119303264e05bc001816121e6111c23886550ca23df431080c9012a024c00540c981020b1c0568003044643cc0b7861523521e6c3a78161088e11c432a85450ad2085c0f8812b0192038e09881e302b103268d486150f361d3c0b090b10209029e08d815502590206007839302de18540f88191058e46a406485510a9e3dac15d80010986190416680990e461bcc38580e3030100be1369303058e000c056865b05d206749424017853a22bc0d281170299003e00b816f0c2a07c416380ad2352000c00787230c361e6c37984710e161bac3a792850896058402f82bf05820b3410782770b8600bc2a685790c8201cc05d80a702062ad40a2815101020602053c191014e000426280e38eca038c09b40a78652485a00bc16f0c2a0b1c8d48003001e1e6c238874f250a112c0b080a7004e005c0b5814d8446021442081df10e1029e8d4816f058e003c23886150f361d3c22581610006021405382b3109a1944310804a814f46a40b782c7001e11c430a879b0e9e112c0b0807700064a14391870b0de607c40c89303057a0b34053807320da152c26180e3026e41740a240e383224a3c055905d0205032e0f781ba814f0b1c056816f0c2a46a43cd874f0896058415e9303001e11c403b81b500064a141118085042e07c40c482a30196188432685690a8a04ac0a6802b01c6059c8428173020a11cc24081630262029c3d1417382b23f4c574414d8c2a46a43be8671011e149c0b98183029905ce0b99140830746a43bb412b8c2a1bcc0c8800103021d9405540cb80b241b44d54077800607c41638223044202142a385490caa193417882b30c42032c0fc80bb0256060c03b81ad0cca3f2c4388539071507e61cb9039018901de8098077035107c60db81f102d507de189802b0c86022a0f8c8b9044214cc396881282a703740a94155826e02040aa41e18c2a09941e29274833b06740b641c1903a06420c6c1e11f5500960bb80f9004905360ac89c10299060e06080b1016e0f9209ec1910002004c068818312d50446001864e80d30d840348027002e13e2009c013022204f40abc18d029504f621c800482230404009c2750026237421b82dd012204240684043859211ac330829d03d1004e07d846b059206a4009932b04ea10dc07990c902220b72009d32b20ce11ac00282c90352070420080431e76004c09e8ce702ae0b720f4c31b00b2035c19c41e19f62110c77e417d8b9605f20eec47905aa265a0edc7b9225a48aa0b4cacf0a522b32095c3dd0175049e0b4812708e604aa0ebc031039e00920eac57d064e036606c80ba83a710fc24f402588ba00920e8c45f0049073e1cd802483970e7401241c9873e00920bbc1770049071e20b80248387106401240f988ce0092057c463004902261628088800f02bc0034037899e00da041c08301f106fe08e863e8377172c1f5405789b6015a0c0c1910002060415541b78ae617bc1fc41b3958a2b4c1c38aca80772c3c569803b157906c64478a98834304740808e90833f063c77f400180022cc203cc00100f1065e0008260831b00040c641478002051a0c8c0011669063e00087e8831700042d541878002453a0c2c0010631060e000926883030004496417f8002447a0bdc001173105e60008c7482eb00047d04173800226a20b8c001107105be000925882d3000466c41638002266a0afc001196505760008c6e82b700045f64159800232320aac001185d054e0008b7c82a300045ea414f800232720a6c00118f5052e0008a2a82930004536414580022f2a0a1c001175504de0008c1e826b0004595413380022ce2098c001172904be0008b72825b0004626412b80023382093c00119e904960008cca82430004635411f8002302208dc00116b504660008a6282270004570410f80022bfa085c001171504160008b18820700045a540f580022a8a069c001148d03460008aba8187000457940ab80022b42048c0011619022e8fe8024809f07841088de9003900a691490ab09ed006e91490ab169d001e061804e8003001c0008ad3003606c40f68878800f001c7f5855b01222a6200dc15f000200a4599400782be034400381050036034c55a8b2715962b7459682d707321be43d482a901563fe200dc0d1000e0414202810300362a9c49e8a8c803703d455f810b000e006c88e808a8217001c8ef83471c32337c8908101211903d60af80f4820b03440af81050206042c07ac0f5156d042e16280070b921ed400d911d03da042c0458abd151a285c3098945046e495410b90290a4e158c16682628117)) (q (ReplayFast.packedGroup 6 0x2f5c23c840d00562e7a011c0011562005c0018bcf081a06544e28275156a2e7c011802ba06e1d043ac84a4804700040118195138a2ac400b8003173e04a432f85eb21da09d40028471048a3ae416983090b263ada011c001002e000c2f58275156a06545cf865f15622f3c20685cd138a001485e847108e6091494282cd1762352430b86ef0de21ccc2878a3f2682028a001c00104ea2ad400283f50006004e293837f0025000e000800304ea2ad45588aaf004600140158369114e2adc6ed8ab8805700040018275156a0fd455885eb155e008c01581950cbe43b44e2800500720dbc453804302523b7c19e8ab6808700045d381690e4900e6000802b0bd6065432f90ed138a0e2c0a091f50a2e1a5c6a2820d102500ae00081950cbe17ac8768017138a00141bd837312ae4c5c0a04023800214dc0de904b0676082a001caaf0002000c13a8ab1156a197c0118537037a158c19d80a308e60fd482d402380022ac42068275002e3d940ca89c5156a0fd401188ef0e661d5c1d8847910760382011cc03174e11e485e4003955e0004558840d04ea06544e28ab50056008c0018a48805700045588195138a09d455a8ba1004628f200bc00109ce005a011c06700c62eb200bcaaf000206544e28ab1142e018c55340139b920002008c83b08ea244a007c0010bd204a413c865f0d1a1bbc80b8290801702fc82b400388f20bda000c0d10122041400881350026000c2b2802b0cb6173c0c5800100e2037c018400180160004007801680271034000818b00463dcc0a54011807200ac009800b0316004402d812102ba185423040398266184c015801303161c5c055400b8002185c0c5827b0015000601580010006196c05c4001800200e4099802b0026062c0488135070e041201cc1790316051a015c0390056052a01cc0d10122062c017c10d060a04342d385a9229100ae000802a805b073c2b281d703a2170416c402b818603442e7818b0226185c05582cf2125008e3098132802f199c0894011800611a432c8071036e159c09e40038006043a005c157209d000e00180110c2e46a43fa40038016000c09a80110026406c37086e90d6a005c09e867b00b60044015814b0046069c209810a805705241a0814e8047004c02d81930295005e009805b054617bc2b9857d0f62135416681e5042e03642a940038cb600441518ab500b6000c09e85ef0ae61ec44d282cd02b611c40a181d5082611dc315862d02c2059406981ab0096010c0f487031301000e009867b00f2000a005c01102fe002c081814504ca09b414c81431aee22d2005c135018605fc0b580f50b9e004430b886b03da043c8ce800b00f5000e00184cf0ac6028401640118226043c0bf801118be436c000809f01a2061c05580170c2a016c09a911907ea3462008c00104da008c0bf82991af635dc30d86eb01a20044055402384ba317c0ba400b801615a415181070cb20444001869301fe1932005c569020e085c1d1817f00b619ec5f3814a800300042b1800a802f46a430d86eb0023055c737400f82320434090400b81ea156c007809b004611b400b800b002202440b08127074d008e005800f013600440488001026604d408783f50045003e06180f50ab602ac0ba80910b9a226c0058132800f099438986db009900060b58007000203d400785650022026432d81270abe11b400b8161074e0242007c0f5000203440f7855f021e0384048400782d600e42b28057001e11ac16386330c3e03c409e802509aa001c2df827f041a00ac987869103a500ae23582c7096200ac15a804b005d00ae235833112d9001e01c805708d604f426a861f0c66003c0788df90056001c02f8831261d017e0e9907107de436c2a982b71c79009601284ba80af015c0b581b70279015e08f800101ea07bc01c85650abe003c30a818502f901363618fd0808b09943e24039813605aa015c00f00560002017c46b0f6e3cec987402b858e0af416680f50abe172c9018104801f11ac16381770022003c02f802f264e0b042a081d10386094c0158117007100be163817700be11ac00785c505020744043804c804b13040e9402388ea416c272833b0381007e209830a802305dc0084017858e017c008801f0162012c4bd8017057a02942ba800b038a125409385f10046045421e8fb4804708ec01580cf065601fa00bc00b038a005a00fc2c7001607140d5804b003e008c01280d50022025405d80d7072606a407d802f059a049c2228197024a2c1c0af83f5034500be16381ab00460ca4197838920220c42012c2c700be221404e80890502025a00fc00b0022125400f80a5001600440938f2c803f0b1c005802f0356012c00f87bd057a0a0401c800b0022049c16382bd0356035c18882810096017c3818857029a063c7af401f8016071404e8089002f171402b884c8023002c07c8017010e02a405980b5016e0044012809b003d005e16380f90016005c04d805f001e01140e1804d809600aa022c2c701f2003c02f81d1039e06ac025809d1dba218200bc0f90016005c0e5802503a20fbc89c402f858e088416082bf0b86254a00bc0f9001e0b1c02f804b10c2213401582c101163ccc3fc400b858e002c0bb80f900be01640078017010e012c0fb401781f205dc163802503a2190c149400f838e07240e8400b8006) (ReplayFast.packedGroup 6 0xc036803701323a640074003803e0054005808d000601c4008803700ee009c025872101d9012e034806700ca17948a3871900861cc4399804f1fbe1cf43ab8f13269a142471c804b01660ec403d4011802a000c038800b011a03b425287570e6600445538ac70e322b12008c00b011a03b4252875f0e261d547ef895f001e00448bb80828007005400180718016008e5838ab5011a008a001c47100160234038800f01da032c008809b013a149c1668569000626d4041ca99151a2a5c1af80cc80e311e4019c03701da2b1c58181991561007e00f800a806324ec553401f811a04740808e76802b022c005c00b012a016c00f84d908022dec29383f101a2184c8a08035002a007c1f880d10c2615ac0168d771ea2156c5cb402d9542099402f401f802a034400580950a4e016c01980030882184c073801f005a2a848af8ace805b0d7c26c8402803f02142388483003d002e005801580da024a005c0a3014a3ed4799800b002a01c498480a31e66002c24a8d37010600c401640a58146029458b80c1801e11e459440a5819e028c0528f8701a2031423c80c081a3028c00740cf9f6e028c2b5800e802b002c8014001802a0002001c00301b501460288000819700040018810819308ac00040c79cbe0002062c0030dad030e46980008183000c95840bb87ee000205cc003040102de4c48000816b000c26540b391ea0002058c0030f7d02be0019008815b000c3b340ab8e1e0002054c00320f9029e001867c814b000c25a40a39ff60002050c00100064ae204fd307000102769178000813747ec00040998ada000204bd08b0001025630880008127183c000409180060b2a046c43b0001022e21a8000811310e400040878c060002042c65d000102062f6800080ff000c560407b8006305203cc00315dd01de0018ae680eb000c50d407380060bd2038c00304e501be298800080db14d4000406980063072033c00313cd01960018b9c80c7000c60d406180062bb202fc00315e1016e29b800080af181c000405380062cf2026c0031525012e0018c208087000c605404180062b5201dc003052d00e60308f66806f000c5744035800609b2019c0010cba399a015caa705aa009e0018aaa803f02bc25b400f961e2c6c55e800f021a48dc569400f9636000c516800f15ea2af42e78aa5050e09b42ad80cd01da49d430a84051af6362416381770e05003e55e85cf001e2cb400f8a2d08da03e458086751635007e00f800f165a2af458d9059237d007e58d8abd001e2cb4239803101f22c040fd8a2c801f000455e8aa5260e2cdc587801f1666003c580833d03b62b4a00fc01f0002101401b85630676019401d401f8002003c5808ad30a6e15648ce81ed24c22af2007cabd15a62c3c007800100062af42e7865d01322a94143855b00062b4c57a88b515c5003e516810d08661ba439c9063163500165818005001e000c5738b070bfe2b12007cac5001e2aba009c00104f248a437286e9059a1d6c03a400f8006000458788110a6e14d45848b0b25d62a5a002c001002a2c3c5578ac5000a00040018ae716120c3458590430bcd00160018ae7006a2b12001c0010006173c32f800f00562c1c00280130592137400f85630146185406e8af6803f003c56240138026003c0018ac5143e27d45814005801e00ac583800515ee0fd400f8b02800b00040028295006604040078b090aae000c32f809915b2009c435401f800200140078ac5052a03b4094803302020b24584855700562c1c00185cf003e03e425581f5004e2a5c6968f38806700cc0078b090aae000c0fa80271a421d12019c001000a003c001829501da421c58485570d9e01bc0138d2d0e8900ae13a8000804f0104001402381da2b2c4628b12801f000c00780230212004a011c5a90b4e4524001401383ce0002007c001000a0a54001800f021203b2007c00f0ab600040028295000606c413c8a8e801f0c140014005801e00cc08080390066003c08e802b000603b40118f13000a03dc74e80130a0a140c7498e9f0f9e0fb4013879502723a1403480eb1cc9004e51489f5159d0016000803304ea008c78980ed0072003c08e802b002600141bf838506da0de474b8dc11d2606841e78043063a1aec33c871b06ae142474f8581018204ec4174043817e002c09d8e9b085a3992011c02b004500e6581800f0066040400981bf00062a642ad830480670654000402b90520002011c2570425005e54881ef15bd004e000856d0bd6003c002865f032a0e14077401184660002007c001001e0b240ca8ef5105209d400b865f062a0c6c12682cd0312000c84790db04de3e6442880c701ae1edc0d280f901f647d434b871f02da02ec3c4820f00a6167c0c68f131e5a3c341e8803300da19e4352873703ca3ae40748eec801f0004164865f062a0c6c1268829001e4a4415b82750b4205dc24a81f51e1a0044796400f80020654079816104ea005c32f82c9062a0c6c1668003000a008c2b682330056035c0fa80390c5606bc07d884501da2b74786801312522a4400783f503de326a01cc0010592065401180050ada0e140798123033603f2015c0010cbe0b2418a8e950635008e000865f05920c54853831a802f139c000400f83ea000c007812900823b0a001c0010006005c0ca89c504ea2ad45e78ab10046))) (q (q (ReplayFast.packedGroup 5 0x5400ec0390037173c02689172451005600a82c70016173c01b800703da184c03f81f5151e158c2ad87990089006600285cf0c361d1437592290061005600f8015001600dc00381ed0c26004406581f50d36451400c80250ab6006c370801d1fbe0204266808f03e6076426b856925ca18e2012c5cf0c3621ac375922900361ff402140198b9e184c2aa861f0e461e9c00c808d0185007e0548036803b1b847ef80371f9a032c039801d082218e200ec0370c26002c2e786eb0c36160c2c380351f2100667e68441162e030482a4015800e07b400c800b002a00a4375808503ea024436685cf006e184c88e861a802b032c00880190016001c05b80810f2a0054867869b03ea17542dd85bd006e025c00f801d20e207aa00ec0970ede11c4055846b002a07b400e81d101f6202414583950dc23f7c7629088803f001c008846b016e02043ca8015219e07d404480850196009405f85a0803b02ac2358089010a1f941bb896280330064003801103ea02dc0408795002a433c06580ad077a041a00cc007002202dc0408795002a433c0f9914503ea16ec044808510ce0b0c00e862d0c5e440c70e837709e9005602380550029002e01580370c2600ca003c0370c2600ec005801f0b9614a42ab8019000e2a9c2f18de2800f002c00f803b006e172c29485570032137c309852b007e1e9c00386dd0c71006603f805f0bc6027c03080190f39007e8ce804f009200dc005803b0c2613640b48b2f1f9a179c00f87a6809f012401b800b0c26013c26c87fd153d013e0408fc90c3e0282024d19d00f1002e01b804f00a600ec0158037002201dc30985290aae02a403f808d00be09e405d809f074a018403a88ff0e2e1d1c07d800b117a0122029c03b006e004406582d500a6137c0b48081016e155c0d98ac680a700dc027d19d009d00ae0158036809f01e416a8acc807700dc01d8035009e4674309805305aa00ca029c0a700a602d47a7404f809e46741af404f8b9e00ec01b84e3007e40ec914919d014d00ee01b8613233a00d44948f4f0162155c2758aa6806f032c00740339d063ee4013401988f200da006c1cd0019001e003807f0c6624a401a81f500e602bc54782651e99001e309801900c62e9c4948b59186a156c6798a57058e01f43759281000d00662b4804b010200ec29380a1003200ca025c56b159d00ee55385570c2624a427540338ad615a456784d5018d000e04380028047015c001401f8b1e1c8a00ac08907bd004601d8002801718845f74003802a002c01180110006002c046806d013203b4007803303ba2a9c9898ac4802301fc03b8011001602340764011804e) (ReplayFast.packedGroup 4 0xd400380230a4e01b402d80152462001c02d806d152a004c1fa8375002100560288a9f152a01ac5504013806a001c0118d891b3e02e419e86a6802300d400380230a4e15dc05c802d0d4e36bc035400d8006001c02d89128017000c00580068013000c00380090017016c0534009800e000c0088009001e149c0058acf0ad602f4547400b80da001a004c00f0c2604fc74182790bc60b5418180211e3a0a3c385870d0e12017437186f11fbe39bc75791e9007a06e40728571001a002421485b1098e01b402d8b2e80070054001800f002600e400a8003001e004c16a800700162adc27080188027009c001800f0c26006c00a4003802a001c00180230026009c00e8075003e21ac02082c7004a18542d280f9019201642b18078804b006c013401f803e009a00ec013004e005400e801f8c32006a00ec077005e009a009c007002a3a0c01a801d00022a740098a8c803b008c293801c802b001c0118527006a0054741807f151e00769188050802b003c30980070a4e005403b8a970ab63a0c55787230c3609243ba86db0afe2c2200ac00f000e1734309852700fe2a9c54780150eee01bc025401980da2ae200acc7f1599002e02d8007806e184c00381ed0016005400c855b151e00dc309800703da00740054015801600dc00381ed0c26)) (q (ReplayFast.packedGroup 2 0x40138e83000e156c05a80350006003c44d8aa6800702d40138e830046149c6c4805080030004003805b06bd000600580091d06000c003852700020014036805b1252003430b8017016600bc50a400d80a21bcc38b8aa1153e3f1420e876480033a0c004800b0002000c003800d0022378402d8b088023) (ReplayFast.packedGroup 0 0x1151a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26284 : (runProg 6 (evenMask 217) (s26284,get4 s26284 0) p26284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h86 h90 h91 h100 h106 h107 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4056 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z4863 u106 106),Z932,Z932⟩,⟨(R u100 Z2067 100),(R Z5406 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3114,(R Z6922 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4192 u86 86) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z5034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,(R Z5611 u106 106),Z2412,Z2412⟩,⟨Z3359,(R (R (R Z7078 u16 16) u44 44) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z450,(R Z4350 u91 91),Z450,Z450⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5147 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z5978,Z2619,Z2619⟩,⟨Z3609,(R Z7388 u44 44),Z3609,Z3609⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨(R u100 Z1862 100),(R (R Z5269 u86 86) u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2876 u120 120),Z6513,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3854,(R Z7689 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5442 u91 91),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z6959,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4231 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5068 u20 20) u84 84) u86 86),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,Z5726,Z2454,Z2454⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4419,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1669 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2663,Z6115,Z2663,Z2663⟩,⟨Z3665,(R (R Z7442 u16 16) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z695,Z4670,Z695,Z695⟩,⟨Z1919,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6626,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,(R (R Z7737 u28 28) u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4134 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R (R Z5480 u91 91) u107 107),Z2306,Z2306⟩,⟨Z3246,Z7003,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4275 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1498 u125 125),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2506 u80 80),(R Z5774 u106 106),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3501,(R (R Z7200 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z548,(R Z4516 u106 106),Z548,Z548⟩,⟨(R u100 Z1739 100),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2755 117),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3719,(R (R Z7481 u16 16) u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z746 71),Z4750,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1971,(R (R Z5342 u90 90) u106 106),Z1971,Z1971⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3975,(R Z7812 u44 44),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 Z1191 56),Z4972,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2347 u125 125),Z5536,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3306 126),Z7040,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4316 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1577,(R (R Z5113 u20 20) u84 84),Z1577,Z1577⟩,⟨Z2567,(R Z5816 u107 107),Z2567,Z2567⟩,⟨Z3563,(R Z7274 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z4570 u106 106),Z599,Z599⟩,⟨(R Z1817 u107 107),(R (R Z5225 u86 86) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),Z6382,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,(R Z7588 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z4794 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R (R Z5380 u90 90) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R Z6852 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4011 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4062 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R Z4871 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2080 u120 120),(R Z5417 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z6928 u44 44),Z3118,Z3118⟩⟩,⟨⟨Z247,(R Z4199 u86 86),Z247,Z247⟩,⟨(R Z1312 u28 28),Z5046,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2430,Z5627,Z2430,Z2430⟩,⟨Z3380,Z7090,Z3380,Z3380⟩⟩,⟨⟨Z456,Z4370,Z456,Z456⟩,⟨Z1637,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1637,Z1637⟩,⟨Z2632,(R Z6014 u44 44),Z2632,Z2632⟩,⟨Z3614,(R Z7393 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z652,(R Z4620 u107 107),Z652,Z652⟩,⟨(R u100 Z1866 100),(R (R Z5279 u86 86) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 Z2884 56),(R Z6519 u44 44),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3861,(R Z7695 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z4916 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2202,(R Z5457 u91 91),Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z6968,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4251 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5752,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3445,Z7158,Z3445,Z3445⟩⟩,⟨⟨Z503,(R Z4434 u107 107),Z503,Z503⟩,⟨(R u65 Z1692 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),(R Z6154 u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3677,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z701 u80 80),Z4688,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1931,(R (R Z5322 u90 90) u91 91),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z6650,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3883,(R Z7743 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4139 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z4951 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2319 u46 46),(R Z5486 u91 91),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3256,Z7019,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4280 u90 90) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2521 57),(R Z5782 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z7222,Z3519,Z3519⟩⟩,⟨⟨Z576,Z4529,Z576,Z576⟩,⟨(R u100 Z1751 100),(R (R Z5203 u86 86) u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u117 Z2764 117),(R (R Z6327 u16 16) u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3735,(R (R Z7488 u16 16) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4754 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1975,(R Z5347 u90 90),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6780 u16 16) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3983 u86 86),Z7831,(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4167 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),Z5006,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2388 126),(R Z5546 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1583,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1583,Z1583⟩,⟨Z2581,Z5823,Z2581,Z2581⟩,⟨Z3569,(R Z7289 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z621,(R Z4586 u106 106),Z621,Z621⟩,⟨(R u100 Z1849 100),(R Z5230 u86 86),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2825,Z6406,Z2825,Z2825⟩,⟨Z3782,(R Z7595 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4803 u91 91) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4884,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2091 57),(R Z5423 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3123,(R (R Z6934 u16 16) u80 80),Z3123,Z3123⟩⟩,⟨⟨Z270,(R (R Z4215 u86 86) u106 106),Z270,Z270⟩,⟨(R Z1364 u28 28),(R (R (R Z5059 u20 20) u84 84) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2441,(R Z5709 u106 106),Z2441,Z2441⟩,⟨Z3386,(R Z7129 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z461,(R Z4384 u106 106),Z461,Z461⟩,⟨(R Z1653 u80 80),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2645,Z6054,Z2645,Z2645⟩,⟨Z3618,(R (R (R Z7407 u16 16) u44 44) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4644,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1870 100),(R Z5290 u86 86),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2894 56),(R (R Z6554 u28 28) u44 44),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3866,Z7703,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4122 u20 20) u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R Z4926 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2212 u44 44),(R Z5463 u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6976,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4258 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1475,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1475,Z1475⟩,⟨Z2485,(R (R Z5756 u106 106) u107 107),Z2485,Z2485⟩,⟨Z3454,(R Z7167 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z515,Z4440,Z515,Z515⟩,⟨(R u65 Z1700 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z6199,Z2694,Z2694⟩,⟨Z3707,(R (R Z7455 u16 16) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1949 u46 46),(R Z5329 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2948 57),Z6682,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3895,(R Z7760 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4148 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R Z4957 u91 91) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,(R Z5494 u91 91),Z2332,Z2332⟩,⟨(R Z3260 u125 125),Z7025,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4288 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z5791 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R Z7250 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z588,Z4551,Z588,Z588⟩,⟨Z1765,(R (R Z5211 u86 86) u91 91),Z1765,Z1765⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6342 u16 16) u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3741,(R Z7525 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z5365 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6789 u16 16) u44 44) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z3990 u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4172 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5013 u106 106),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2401,Z5560,Z2401,Z2401⟩,⟨Z3335,Z7062,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4334 u91 91) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1595,(R (R Z5122 u20 20) u84 84),Z1595,Z1595⟩,⟨Z2602,Z5838,Z2602,Z2602⟩,⟨Z3575,(R (R Z7301 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z629,(R Z4592 u107 107),Z629,Z629⟩,⟨(R u100 Z1854 100),(R Z5241 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2834 56),Z6450,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3823,(R Z7628 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R Z887 u20 20),(R Z4808 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2030,(R Z5390 u90 90),Z2030,Z2030⟩,⟨(R (R Z3069 u91 91) u107 107),Z6896,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4086 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z4906 u20 20) u84 84) u91 91),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z5435 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),(R (R (R Z6942 u16 16) u44 44) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4223 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2450 u107 107),(R Z5717 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3424,(R (R Z7133 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨(R Z487 u90 90),Z4394,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1657 u80 80),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2658,Z6083,Z2658,Z2658⟩,⟨Z3635,(R (R Z7428 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z684,Z4651,Z684,Z684⟩,⟨(R u117 Z1903 117),(R Z5301 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6586 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3875,(R Z7729 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z4935 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2287,(R (R Z5471 u91 91) u106 106),Z2287,Z2287⟩,⟨(R Z3233 u64 64),(R Z6995 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4270 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1490,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1490,Z1490⟩,⟨(R Z2502 u80 80),(R Z5763 u106 106),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3491,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4448,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1706,(R (R Z5192 u20 20) u84 84),Z1706,Z1706⟩,⟨(R (R Z2714 u84 84) u120 120),Z6271,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3713,(R (R Z7476 u16 16) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4733 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,(R Z5334 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z6698 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3919,(R Z7778 u44 44),Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4961 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),(R Z5511 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3293 126),Z7035,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4311 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1571,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1571,Z1571⟩,⟨(R u121 Z2548 121),(R Z5800 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3533,(R Z7254 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z595 u80 80),(R Z4558 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1790 u36 36),(R (R Z5216 u86 86) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6362 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3760,(R Z7542 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4763 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4186 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5023 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z5603,Z2407,Z2407⟩,⟨Z3351,(R (R Z7073 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1603,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1603,Z1603⟩,⟨Z2610,Z5947,Z2610,Z2610⟩,⟨Z3593,Z7348,Z3593,Z3593⟩⟩,⟨⟨Z638,(R Z4599 u107 107),Z638,Z638⟩,⟨(R u100 Z1858 100),(R Z5261 u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2865 117),(R Z6494 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3830,Z7657,Z3830,Z3830⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4832,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2052 u36 36),(R Z5396 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6918,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4058 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z4867 u106 106),Z935,Z935⟩,⟨(R u100 Z2069 100),(R Z5407 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3115,Z6925,Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4195 u86 86) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5036,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2413,(R Z5617 u107 107),Z2413,Z2413⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z4362 u91 91),Z452,Z452⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2620,Z5986,Z2620,Z2620⟩,⟨Z3610,Z7389,Z3610,Z3610⟩⟩,⟨⟨Z649,(R Z4615 u107 107),Z649,Z649⟩,⟨(R u100 Z1863 100),(R (R Z5271 u86 86) u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2879 56),Z6514,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3858,(R Z7690 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z4913 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2161 u46 46),(R (R Z5454 u91 91) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6961 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4232 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1447,Z1447⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5736,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z7141 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4427,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,Z6126,Z2664,Z2664⟩,⟨Z3672,(R (R Z7443 u16 16) u80 80),Z3672,Z3672⟩⟩,⟨⟨Z696,Z4671,Z696,Z696⟩,⟨Z1924,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6634,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7738 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4135 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z4944 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z5481 u91 91),Z2310,Z2310⟩,⟨Z3247,Z7004,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4276 u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1499 u125 125),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,(R Z5777 u106 106),Z2507,Z2507⟩,⟨Z3503,(R Z7205 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4518 u107 107),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1741 100),(R (R Z5200 u86 86) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u117 Z2757 117),(R (R (R Z6311 u16 16) u28 28) u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3722,(R (R Z7482 u16 16) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1972,(R (R Z5343 u90 90) u107 107),Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3976,(R Z7827 u44 44),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1196,Z4977,Z1196,Z1196⟩,⟨(R u126 Z2377 126),Z5540,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩,⟨⟨Z387,(R Z4318 u91 91),Z387,Z387⟩,⟨Z1579,(R (R Z5114 u20 20) u84 84),Z1579,Z1579⟩,⟨Z2570,Z5817,Z2570,Z2570⟩,⟨Z3564,Z7278,Z3564,Z3564⟩⟩,⟨⟨Z602,(R Z4582 u106 106),Z602,Z602⟩,⟨(R u100 Z1845 100),(R Z5227 u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6386 u44 44),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3776,(R Z7590 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z4798 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R (R Z5381 u90 90) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R Z6878 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4063 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z4876,Z943,Z943⟩,⟨Z2083,(R Z5418 u91 91),Z2083,Z2083⟩,⟨Z3119,Z6929,Z3119,Z3119⟩⟩,⟨⟨Z267,(R Z4203 u86 86),Z267,Z267⟩,⟨(R (R Z1314 u28 28) u30 30),Z5050,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2431,Z5630,Z2431,Z2431⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z457,Z4371,Z457,Z457⟩,⟨Z1639,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1639,Z1639⟩,⟨Z2634,Z6022,Z2634,Z2634⟩,⟨Z3615,Z7396,Z3615,Z3615⟩⟩,⟨⟨Z657,Z4623,Z657,Z657⟩,⟨(R u100 Z1867 100),(R (R Z5283 u86 86) u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2885 56),Z6526,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3862,(R Z7696 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z4919 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2204,(R Z5458 u91 91),Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z6969,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4254 u90 90) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z5753 u106 106) u107 107),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3446,(R Z7159 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z509,(R Z4435 u107 107),Z509,Z509⟩,⟨(R u65 Z1694 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩,⟨Z3679,(R (R (R (R Z7449 u16 16) u28 28) u44 44) u80 80),Z3679,Z3679⟩⟩,⟨⟨(R Z702 u80 80),Z4690,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1937,(R (R Z5325 u90 90) u91 91),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6654,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,(R Z7754 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4140 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z4952 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2320 u46 46),(R Z5488 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3257,Z7020,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z337 7),(R Z4282 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u57 Z2522 57),(R Z5788 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R Z7223 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨(R u100 Z1754 100),(R (R Z5206 u86 86) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6329 u16 16) u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z811,(R (R Z4755 u20 20) u84 84),Z811,Z811⟩,⟨Z1976,(R Z5350 u90 90),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3984 u86 86),(R Z7843 u44 44),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4168 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5007,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u126 Z2390 126),(R Z5549 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,(R Z7049 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4330 u91 91) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1588,(R (R Z5119 u20 20) u84 84),Z1588,Z1588⟩,⟨Z2582,Z5826,Z2582,Z2582⟩,⟨Z3570,(R (R Z7295 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z623,(R Z4587 u106 106),Z623,Z623⟩,⟨(R u100 Z1850 100),(R Z5234 u86 86),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2830 56),Z6430,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3783,(R Z7601 u44 44),Z3783,Z3783⟩⟩,⟨⟨Z859,(R (R Z4804 u91 91) u107 107),Z859,Z859⟩,⟨(R u71 Z2021 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4897,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),(R Z5425 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z286,(R (R Z4216 u86 86) u106 106),Z286,Z286⟩,⟨(R Z1365 u28 28),(R (R (R Z5060 u20 20) u84 84) u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2443,(R Z5711 u106 106),Z2443,Z2443⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z462,(R Z4386 u107 107),Z462,Z462⟩,⟨Z1654,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1654,Z1654⟩,⟨Z2646,Z6058,Z2646,Z2646⟩,⟨Z3619,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4646,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1871,(R Z5291 u86 86),Z1871,Z1871⟩,⟨(R u56 Z2897 56),(R (R Z6555 u28 28) u44 44),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3868,(R Z7714 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4123 u20 20) u84 84) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R Z4929 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2213 u44 44),(R (R Z5465 u91 91) u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3211,Z6980,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1484,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1484,Z1484⟩,⟨Z2486,(R (R Z5759 u106 106) u107 107),Z2486,Z2486⟩,⟨Z3455,(R Z7168 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z519,Z4443,Z519,Z519⟩,⟨(R u65 Z1701 65),(R (R Z5182 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2695 100),(R Z6219 u44 44),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3708,(R (R Z7462 u16 16) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z719 7),Z4706,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1950 u46 46),(R (R Z5330 u90 90) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2949 121),Z6686,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3899,(R Z7762 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z4958 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R Z5497 u91 91),Z2334,Z2334⟩,⟨(R Z3261 u125 125),Z7028,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4306 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1558,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1558,Z1558⟩,⟨(R u121 Z2542 121),(R Z5794 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z7251 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z592,(R (R Z4554 u106 106) u107 107),Z592,Z592⟩,⟨Z1779,(R (R (R Z5212 u86 86) u91 91) u106 106),Z1779,Z1779⟩,⟨(R (R u117 Z2771 117) u125 125),Z6350,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3756,(R (R Z7527 u28 28) u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4760 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R Z5367 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z3994⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4182 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5016 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2402,Z5565,Z2402,Z2402⟩,⟨Z3337,(R (R Z7070 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4335 u91 91) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u91 91),(R (R Z5125 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2605,Z5842,Z2605,Z2605⟩,⟨Z3579,(R (R (R Z7303 u16 16) u44 44) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z631,(R Z4595 u107 107),Z631,Z631⟩,⟨(R u100 Z1855 100),(R Z5245 u86 86),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2862 117),Z6471,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3826,Z7630,Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4812 u91 91),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u56 Z2038 56),(R Z5391 u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3071,(R Z6907 u28 28),Z3071,Z3071⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4087 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R (R Z4908 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5437 u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6945 u16 16) u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z295,(R Z4224 u86 86),Z295,Z295⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5065 u20 20) u84 84) u86 86),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2451,(R Z5719 u107 107),Z2451,Z2451⟩,⟨Z3425,(R Z7134 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u106 106),Z4399,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1658 u80 80),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2660,(R Z6087 u44 44),Z2660,Z2660⟩,⟨Z3642,(R (R Z7438 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z685,Z4665,Z685,Z685⟩,⟨(R u117 Z1905 117),(R (R Z5313 u90 90) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6610,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3876,(R Z7734 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z4936 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2288 100),(R (R Z5472 u91 91) u106 106),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3234 u64 64),(R (R Z6997 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4271 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1495 u125 125),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2503 u80 80),(R Z5766 u106 106),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3495,(R (R Z7196 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4462,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1712,(R (R (R Z5193 u86 86) u90 90) u91 91),Z1712,Z1712⟩,⟨(R u117 Z2746 117),(R (R Z6294 u16 16) u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3715,(R (R Z7477 u16 16) u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z725 7),(R Z4736 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1959,(R Z5335 u90 90),Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z6710,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3939 u107 107),(R Z7783 u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4964 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u125 125),Z5513,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3294 126),Z7036,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4312 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1572,(R (R Z5107 u20 20) u84 84),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5802 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R Z7255 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z596,(R Z4559 u106 106),Z596,Z596⟩,⟨(R u100 Z1792 100),(R (R Z5220 u86 86) u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6363 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3762,(R Z7548 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4766 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z6843 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4187 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5024 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2408,Z5606,Z2408,Z2408⟩,⟨Z3352,(R (R Z7075 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4340 u91 91),Z440,Z440⟩,⟨(R Z1604 u91 91),(R (R Z5140 u20 20) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2611,Z5963,Z2611,Z2611⟩,⟨Z3594,Z7350,Z3594,Z3594⟩⟩,⟨⟨Z641,(R Z4600 u107 107),Z641,Z641⟩,⟨(R u100 Z1859 100),(R Z5262 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2866 117),(R Z6495 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3832,Z7673,Z3832,Z3832⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4837,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u100 Z2057 100),(R Z5397 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6919,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4059 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R Z4868 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2071,(R Z5410 u90 90),Z2071,Z2071⟩,⟨Z3116,Z6926,Z3116,Z3116⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4196 u86 86) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5037,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2415,(R Z5619 u107 107),Z2415,Z2415⟩,⟨Z3376,(R Z7085 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z453,(R Z4366 u91 91),Z453,Z453⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2623,Z5998,Z2623,Z2623⟩,⟨Z3611,Z7390,Z3611,Z3611⟩⟩,⟨⟨Z650,(R Z4618 u107 107),Z650,Z650⟩,⟨(R u100 Z1864 100),(R (R Z5275 u86 86) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2881 56),Z6515,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3859,(R Z7692 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R Z4914 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5455 u91 91) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),Z6964,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4247 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1461,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1461,Z1461⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5738,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3441,Z7146,Z3441,Z3441⟩⟩,⟨⟨Z493,(R Z4430 u106 106),Z493,Z493⟩,⟨(R u1 Z1675 1),(R (R Z5171 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,(R Z6131 u28 28),Z2665,Z2665⟩,⟨Z3674,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3674,Z3674⟩⟩,⟨⟨(R Z699 u80 80),Z4672,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1925,(R (R Z5319 u90 90) u91 91),Z1925,Z1925⟩,⟨(R u57 Z2942 57),(R Z6638 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,(R Z7739 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4136 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R Z4947 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u46 46),(R Z5482 u91 91),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3254,Z7006,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4278 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z5778 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩,⟨⟨Z574,(R Z4520 u107 107),Z574,Z574⟩,⟨Z1744,(R (R Z5201 u86 86) u90 90),Z1744,Z1744⟩,⟨(R u117 Z2758 117),(R (R Z6325 u16 16) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3724,(R (R (R Z7483 u16 16) u44 44) u80 80),Z3724,Z3724⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1973,(R Z5344 u90 90),Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7828 u44 44),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1197 56),Z4983,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2382 126),(R Z5543 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z4319 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1581,(R (R Z5116 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2576,Z5818,Z2576,Z2576⟩,⟨Z3566,Z7280,Z3566,Z3566⟩⟩,⟨⟨Z609,(R Z4583 u106 106),Z609,Z609⟩,⟨(R u100 Z1846 100),(R Z5228 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6394,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3778,(R (R Z7593 u28 28) u44 44),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z4799 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R (R Z5382 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R (R Z6886 u16 16) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4877,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2086 57),(R Z5420 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z6930,Z3120,Z3120⟩⟩,⟨⟨Z268,(R Z4211 u86 86),Z268,Z268⟩,⟨Z1358,(R (R (R (R Z5057 u20 20) u84 84) u86 86) u90 90),Z1358,Z1358⟩,⟨Z2435,Z5636,Z2435,Z2435⟩,⟨Z3384,Z7113,Z3384,Z3384⟩⟩,⟨⟨Z459,(R Z4382 u106 106),Z459,Z459⟩,⟨Z1643,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1643,Z1643⟩,⟨Z2635,Z6026,Z2635,Z2635⟩,⟨Z3616,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4624,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u100 Z1868 100),(R Z5286 u86 86),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2888 56),Z6527,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3863,Z7699,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z35,Z4119,Z35,Z35⟩,⟨Z1083,(R (R Z4920 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2207,(R Z5459 u91 91),Z2207,Z2207⟩,⟨(R u126 Z3208 126),Z6970,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4255 u90 90) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1471 u30 30),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2481,(R (R Z5754 u106 106) u107 107),Z2481,Z2481⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨(R u65 Z1695 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2671 56),Z6179,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3691,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3691,Z3691⟩⟩,⟨⟨Z703,Z4691,Z703,Z703⟩,⟨(R Z1945 u46 46),(R (R Z5326 u90 90) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2946 57),(R Z6674 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3885,(R (R Z7755 u28 28) u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4146 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z4955 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2323,(R Z5492 u91 91),Z2323,Z2323⟩,⟨(R Z3258 u125 125),Z7021,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z5789 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7225,Z3522,Z3522⟩⟩,⟨⟨Z582,Z4532,Z582,Z582⟩,⟨Z1757,(R (R Z5207 u86 86) u90 90),Z1757,Z1757⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R (R Z6334 u16 16) u44 44) u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4757 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R Z5351 u90 90),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3986 u90 90),(R Z7851 u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4170 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5010,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u126 Z2394 126),(R Z5553 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3326,(R (R Z7053 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4331 u91 91) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1589,(R (R Z5120 u20 20) u84 84),Z1589,Z1589⟩,⟨Z2585,Z5827,Z2585,Z2585⟩,⟨Z3572,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z625,(R Z4590 u107 107),Z625,Z625⟩,⟨(R u100 Z1852 100),(R Z5236 u86 86),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2831 56),(R Z6434 u44 44),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3784,Z7615,Z3784,Z3784⟩⟩,⟨⟨Z864,(R Z4805 u91 91),Z864,Z864⟩,⟨(R u71 Z2022 71),(R (R Z5388 u90 90) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4083 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4904 u20 20) u84 84) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2099 57),(R Z5432 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6937 u16 16) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z288,(R (R Z4219 u86 86) u107 107),Z288,Z288⟩,⟨Z1439,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1439,Z1439⟩,⟨(R Z2448 u107 107),(R Z5712 u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3413,(R Z7131 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z467,(R Z4387 u107 107),Z467,Z467⟩,⟨(R Z1655 u80 80),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2649,Z6079,Z2649,Z2649⟩,⟨Z3620,(R (R Z7416 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4647,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1894 u53 53),(R Z5296 u86 86),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6562 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z3873,(R Z7727 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R Z4931 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2285 100),(R (R Z5467 u91 91) u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3231,Z6987,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R Z4262 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1485,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨Z2488,(R Z5761 u106 106),Z2488,Z2488⟩,⟨Z3456,(R Z7178 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z540 u91 91),Z4446,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1703 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2700 100),Z6231,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3710,(R (R Z7474 u16 16) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z720 7),Z4730,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1954,(R Z5332 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R Z6690 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z7763 u28 28) u44 44),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z4959 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,(R Z5498 u91 91),Z2336,Z2336⟩,⟨(R Z3263 u125 125),(R Z7032 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4307 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,(R (R Z5102 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5796 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R Z7252 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4555 u106 106) u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1782,(R (R (R Z5213 u86 86) u91 91) u107 107),Z1782,Z1782⟩,⟨Z2772,Z6354,Z2772,Z2772⟩,⟨Z3758,(R Z7529 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4761 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R Z5371 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩,Z3995⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4183 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5020 u106 106),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2404,Z5586,Z2404,Z2404⟩,⟨Z3339,(R (R Z7071 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4336 u91 91) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1601 u91 91),(R (R Z5126 u20 20) u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2607,Z5852,Z2607,Z2607⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩,⟨⟨Z632,(R Z4596 u107 107),Z632,Z632⟩,⟨(R u100 Z1856 100),(R (R Z5258 u86 86) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2863 117),Z6486,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3827,Z7631,Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4813,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u56 Z2044 56),(R Z5392 u90 90),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6908,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4088 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u53 53),(R (R Z4910 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2145,(R Z5438 u91 91),Z2145,Z2145⟩,⟨(R u126 Z3200 126),Z6953,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4227 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5066 u20 20) u84 84) u86 86),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2452 u107 107),(R Z5723 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3427,(R Z7135 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4415,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z5165 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6103,Z2661,Z2661⟩,⟨Z3649,(R (R Z7439 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z686,Z4667,Z686,Z686⟩,⟨(R u117 Z1911 117),(R (R Z5314 u90 90) u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2938 57),(R Z6614 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,(R Z7735 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R Z4937 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5473 u91 91) u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3242,Z7001,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z329 71),(R Z4272 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1496 u125 125),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2504 u80 80),(R Z5767 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3498,(R (R Z7197 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4466,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1729,(R (R Z5195 u86 86) u90 90),Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R (R Z6299 u16 16) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3716,(R (R Z7478 u16 16) u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),Z4737,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1966,(R Z5339 u90 90),Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3967,(R Z7791 u44 44),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4158 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z4965 u91 91),Z1182,Z1182⟩,⟨(R Z2345 u125 125),Z5515,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3302 126),Z7037,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4314 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1574,(R (R Z5108 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5806 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,(R Z7261 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R Z597 u80 80),(R Z4563 u106 106),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u100 Z1794 100),(R (R Z5221 u86 86) u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2789 62),Z6370,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3763,(R Z7557 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4767 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R (R Z5376 u90 90) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4188 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,(R (R Z5608 u106 106) u107 107),Z2409,Z2409⟩,⟨Z3353,(R (R Z7076 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z444,(R Z4343 u91 91),Z444,Z444⟩,⟨(R Z1605 u91 91),(R (R Z5142 u20 20) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2613,(R (R Z5971 u16 16) u80 80),Z2613,Z2613⟩,⟨Z3595,(R Z7357 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z644,(R Z4602 u107 107),Z644,Z644⟩,⟨(R u100 Z1860 100),(R Z5266 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2868,Z6502,Z2868,Z2868⟩,⟨Z3833,(R Z7683 u44 44),Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z4851,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2058,(R Z5402 u90 90),Z2058,Z2058⟩,⟨Z3106,Z6920,Z3106,Z3106⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z4869 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2074 100),(R Z5411 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3117,Z6927,Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4197 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5042,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2429,Z5626,Z2429,Z2429⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩,⟨⟨Z455,(R Z4367 u91 91),Z455,Z455⟩,⟨Z1633,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1633,Z1633⟩,⟨Z2629,Z6010,Z2629,Z2629⟩,⟨Z3613,Z7391,Z3613,Z3613⟩⟩,⟨⟨Z651,(R Z4619 u107 107),Z651,Z651⟩,⟨(R u100 Z1865 100),(R (R Z5276 u86 86) u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 Z2882 56),(R Z6518 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3860,(R (R Z7693 u28 28) u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4915 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2200,(R Z5456 u91 91),Z2200,Z2200⟩,⟨(R u126 Z3205 126),Z6965,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4248 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1464,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1464,Z1464⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5741,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3443,Z7147,Z3443,Z3443⟩⟩,⟨⟨Z499,(R Z4431 u106 106),Z499,Z499⟩,⟨(R u65 Z1689 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6150,Z2666,Z2666⟩,⟨Z3675,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z700 u80 80),Z4687,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1928,(R (R Z5321 u90 90) u91 91),Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z6646,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,(R Z7740 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4138 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z4950 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u46 46),(R Z5483 u91 91),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩,⟨⟨Z334,(R (R Z4279 u90 90) u107 107),Z334,Z334⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2515 57),(R Z5781 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7217 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z575,Z4524,Z575,Z575⟩,⟨(R u100 Z1750 100),(R (R Z5202 u86 86) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2761 117),(R (R Z6326 u16 16) u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3733,(R (R (R Z7485 u16 16) u44 44) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1974,(R Z5346 u90 90),Z1974,Z1974⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6769 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z3979 u20 20) u84 84),Z7830,(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4166 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 Z1202 56),Z4985,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2384 126),(R Z5544 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,Z7046,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4326 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1582,Z1582⟩,⟨Z2579,Z5821,Z2579,Z2579⟩,⟨Z3568,(R Z7287 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z620,(R Z4584 u106 106),Z620,Z620⟩,⟨(R u100 Z1847 100),(R Z5229 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 Z2815 126),Z6398,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z7594 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R Z4800 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R (R Z5383 u90 90) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6887,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4878,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R (R Z5421 u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,Z6931,Z3121,Z3121⟩⟩,⟨⟨Z269,(R Z4212 u86 86),Z269,Z269⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5058 u20 20) u84 84) u86 86) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2437,Z5642,Z2437,Z2437⟩,⟨Z3385,(R Z7118 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z460,(R Z4383 u106 106),Z460,Z460⟩,⟨Z1650,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1650,Z1650⟩,⟨Z2640,Z6046,Z2640,Z2640⟩,⟨Z3617,(R (R Z7405 u16 16) u80 80),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4627,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1869 100),(R Z5287 u86 86),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2891 56),(R Z6550 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3864,(R Z7701 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z4922 u86 86) u91 91),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z5462 u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3209 126),Z6975,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4256 u90 90) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2482,(R (R Z5755 u106 106) u107 107),Z2482,Z2482⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩,⟨⟨Z514,Z4439,Z514,Z514⟩,⟨(R u65 Z1698 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2677 56),Z6183,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3696,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z704 u80 80),Z4702,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1948 u46 46),(R Z5327 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2947 57),(R Z6675 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,(R (R Z7759 u28 28) u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4147 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z4956 u91 91) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2325,(R Z5493 u91 91),Z2325,Z2325⟩,⟨(R Z3259 u125 125),Z7024,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4284 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3524,(R Z7244 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R Z1763 u106 106),(R (R Z5208 u86 86) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6337 u16 16) u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z3988 u90 90),Z7852,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4171 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5012 u106 106) u107 107),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2396 u106 106),(R Z5557 u107 107),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3333,Z7055,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4332 u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1594,(R (R Z5121 u20 20) u84 84),Z1594,Z1594⟩,⟨Z2586,Z5837,Z2586,Z2586⟩,⟨Z3574,(R (R Z7298 u16 16) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z628,(R Z4591 u107 107),Z628,Z628⟩,⟨(R u100 Z1853 100),(R Z5239 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2833 56),Z6442,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3789,(R Z7627 u44 44),Z3789,Z3789⟩⟩,⟨⟨Z882,(R Z4806 u91 91),Z882,Z882⟩,⟨(R u71 Z2023 71),(R (R Z5389 u90 90) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6895,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R (R Z5434 u91 91) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6940 u16 16) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z291,(R (R Z4220 u86 86) u107 107),Z291,Z291⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R (R Z5063 u20 20) u84 84) u86 86) u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2449 u107 107),(R Z5715 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,(R Z7132 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z477,(R Z4388 u107 107),Z477,Z477⟩,⟨(R Z1656 u80 80),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2651,Z6082,Z2651,Z2651⟩,⟨Z3632,(R (R Z7417 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z683,Z4648,Z683,Z683⟩,⟨(R u117 Z1900 117),(R Z5298 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6563 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3874,(R Z7728 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R Z4932 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u100 Z2286 100),(R (R Z5468 u91 91) u106 106),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3232 u64 64),Z6989,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1487,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1487,Z1487⟩,⟨Z2501,(R Z5762 u106 106),Z2501,Z2501⟩,⟨Z3458,(R (R Z7191 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z541 u107 107),Z4447,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5186 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2706 100),Z6247,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3712,(R (R (R Z7475 u16 16) u44 44) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z722 7),Z4732,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1955,(R Z5333 u90 90),Z1955,Z1955⟩,⟨(R u121 Z2952 121),(R Z6694 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3911 u90 90),(R (R Z7765 u28 28) u44 44),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4154 u20 20) u84 84) u107 107),Z88,Z88⟩,⟨(R u71 Z1172 71),(R Z4960 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z5502 u91 91),Z2339,Z2339⟩,⟨(R u126 Z3291 126),Z7034,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4310 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,(R (R Z5104 u20 20) u84 84),Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z5797 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R (R Z7253 u28 28) u44 44),Z3531,Z3531⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4556 u106 106) u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1788 u36 36),(R (R Z5214 u86 86) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6358,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3759,Z7533,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4762 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1995 7),(R Z5372 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z3996⟩⟩,⟨⟨⟨Z194,(R (R Z4184 u20 20) u84 84),Z194,Z194⟩,⟨Z1235,(R Z5021 u107 107),Z1235,Z1235⟩,⟨Z2406,Z5602,Z2406,Z2406⟩,⟨Z3341,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4338 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1602 u91 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2608,Z5856,Z2608,Z2608⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z4598 u107 107),Z635,Z635⟩,⟨(R u100 Z1857 100),(R Z5260 u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2864 117),(R Z6493 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3829,Z7654,Z3829,Z3829⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4825,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u56 Z2050 56),(R Z5395 u90 90),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6911,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5441 u91 91),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),(R Z6955 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4228 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5067 u20 20) u84 84) u86 86),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2453 u107 107),Z5725,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3428,(R Z7136 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4418,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R (R Z5166 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,(R (R Z6111 u16 16) u80 80),Z2662,Z2662⟩,⟨Z3651,(R (R (R Z7440 u16 16) u44 44) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z687,Z4668,Z687,Z687⟩,⟨(R u117 Z1914 117),(R (R Z5316 u90 90) u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),(R Z6615 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z7736 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z4941 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R (R Z5475 u91 91) u107 107),Z2295,Z2295⟩,⟨Z3245,Z7002,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4274 u90 90) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2505 u80 80),(R Z5768 u106 106),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3500,(R (R (R Z7198 u16 16) u44 44) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z546,Z4467,Z546,Z546⟩,⟨(R Z1735 u36 36),(R (R (R Z5198 u86 86) u90 90) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u117 Z2749 117),(R (R Z6306 u16 16) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3718,(R (R (R Z7479 u16 16) u44 44) u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z745 71),Z4746,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1969,(R Z5341 u90 90),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6725,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3974,(R Z7792 u44 44),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4159 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,Z4971,Z1184,Z1184⟩,⟨(R Z2346 u125 125),(R Z5532 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3303 126),(R (R Z7038 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1576,(R (R Z5109 u20 20) u84 84),Z1576,Z1576⟩,⟨Z2560,(R Z5810 u107 107),Z2560,Z2560⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩,⟨⟨(R Z598 u80 80),(R Z4567 u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u100 Z1797 100),(R Z5224 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2790 62),Z6374,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3764,(R Z7561 u44 44),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4784 u90 90) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R (R Z5377 u90 90) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R Z6845 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4191 u86 86) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z5031,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,(R Z5609 u106 106),Z2411,Z2411⟩,⟨Z3357,(R (R Z7077 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z446,(R Z4348 u91 91),Z446,Z446⟩,⟨Z1606,(R (R Z5146 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2616,Z5974,Z2616,Z2616⟩,⟨Z3596,(R Z7359 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z646,(R Z4604 u107 107),Z646,Z646⟩,⟨(R u100 Z1861 100),(R (R (R Z5268 u86 86) u106 106) u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2869,Z6506,Z2869,Z2869⟩,⟨Z3835,(R Z7688 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z917,Z4854,Z917,Z917⟩,⟨(R u100 Z2061 100),(R Z5403 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3107,Z6921,Z3107,Z3107⟩,(R Z4055 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26284 ok26284)
