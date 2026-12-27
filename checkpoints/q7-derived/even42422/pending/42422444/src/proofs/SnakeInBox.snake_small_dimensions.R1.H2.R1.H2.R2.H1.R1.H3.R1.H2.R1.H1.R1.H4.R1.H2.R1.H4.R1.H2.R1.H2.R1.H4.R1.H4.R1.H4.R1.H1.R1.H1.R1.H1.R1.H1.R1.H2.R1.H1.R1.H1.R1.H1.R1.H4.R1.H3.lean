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
private def s18759 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 101165404782618) (lf 286725) (lf 286725)) (lf 7449600047) (lf 140202833862863) (lf 3391821)) (node (node (lf 1695919) (lf 130856380727406) (lf 1695919) (lf 1695919)) (lf 140200686117039) (lf 9076870068535266394278) (lf 3408255)) (node (lf 119307280507017) (lf 14564335813) (lf 17114800375) (lf 119860458373196)) (node (lf 14966841503) (lf 16040730831) (lf 3195149) (lf 6124985642184786214924))) (node (node (node (lf 4630585349) (lf 1044949469739221024) (lf 4630585349) (lf 4630585349)) (lf 105564995960976) (lf 123710025212113) (lf 3359067)) (node (lf 11879456905) (lf 106115691421873) (lf 15973761226) (lf 8412697165899917639704)) (node (lf 102815008792731) (lf 1663051) (lf 9445854496202495295672) (lf 8412634137495366893632)) (node (lf 12013838499) (lf 123709085556881) (lf 3195163) (lf 101164465258508))) (node (node (node (lf 1122313) (lf 8560145025396877279270) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 15369789635) (lf 3424613)) (node (lf 14161240211) (lf 13624713411) (lf 16040911023) (lf 1572928)) (node (lf 18143888236557) (lf 44535388921869) (lf 140204310388959) (lf 675614719150833672)) (node (lf 1400875) (lf 136354476007576) (lf 3195179) (lf 855785094202769428))) (node (node (node (lf 10537246853) (lf 118760007991358) (lf 10537246853) (lf 10537246853)) (lf 12685107357) (lf 57731273482311) (lf 3408249)) (node (lf 86871620378770) (lf 125907840311429) (lf 1657384043480219696) (lf 123159932829786)) (node (lf 1302559) (lf 990904631520952460) (lf 3187075) (lf 8559964864919107715080)) (node (lf 12684927117) (lf 15101305051) (lf 3408193) (lf 828753600967917590)))) (node (node (node (node (lf 1161964990027153412) (lf 936849887898239002) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 16040468655) (lf 1144037465621479630) (lf 3244369)) (node (node (lf 2214731789) (lf 8781541996272953114686) (lf 2214731789) (lf 2214731789)) (lf 864796144299262110) (lf 7047274597) (lf 3539327)) (node (lf 119309428007061) (lf 14564237449) (lf 2039929) (lf 139651667968076)) (node (lf 53330676293661) (lf 14966972615) (lf 3326221) (lf 7010429357724455305228))) (node (node (node (lf 4630683653) (lf 828755801064947750) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 123709890961617) (lf 3490139)) (node (lf 1204243) (lf 141300197695665) (lf 130857051963562) (lf 105563585773596)) (node (lf 120409073885339) (lf 1486237360290619458) (lf 25502367852) (lf 8486529200181396406336)) (node (lf 1351717) (lf 14698569875) (lf 3178785) (lf 118759604977676))) (node (node (node (lf 145137145552900) (lf 118759605223466) (lf 145137145552900) (lf 145137145552900)) (lf 11585104751532957843482) (lf 1859747) (lf 3211631)) (node (lf 10182728842672787832836) (lf 14161600707) (lf 1144045712428351662) (lf 1867876)) (node (lf 103914386186389) (lf 12249124497688531386380) (lf 1153061708850118878) (lf 134704671064076)) (node (lf 12550791339) (lf 1558312547588464666) (lf 3211569) (lf 118759605043220))) (node (node (node (lf 918820095555379332) (lf 1044942878038360132) (lf 918820095555379332) (lf 918820095555379332)) (lf 1564735) (lf 61029808136231) (lf 3506553)) (node (lf 10604437650) (lf 15503843527) (lf 2007267) (lf 136354743648356)) (node (lf 6375612447) (lf 5436465223) (lf 3350935) (lf 828753600028393480)) (node (lf 103365502861452) (lf 15101304989) (lf 3195205) (lf 936849887629803542)))) (node (node (node (node (lf 1335443) (lf 104465953177632) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 1144037465621381278) (lf 3424597)) (node (node (lf 3288473609) (lf 1071975472529522768) (lf 3288473609) (lf 3288473609)) (lf 1144019871287591070) (lf 15638257893) (lf 119856968712216)) (node (lf 972878684850667656) (lf 15638077577) (lf 25233924200) (lf 136354475212896)) (node (lf 87046201075363972919820304) (lf 6510223439) (lf 3260687) (lf 7674512144379207122956))) (node (node (node (lf 11074084997) (lf 891813892429758502) (lf 11074084997) (lf 11074084997)) (lf 170428463464486) (lf 1153045214564942040) (lf 3318163)) (node (lf 10134659219) (lf 1153027620231151792) (lf 1957999) (lf 105563585773596)) (node (lf 120409073868947) (lf 13758980291) (lf 140753864720572) (lf 8486529206778466173004)) (node (lf 125355399856260) (lf 22817570836) (lf 3326241) (lf 972859992816402452))) (node (node (node (lf 1155085) (lf 118759605272624) (lf 1155085) (lf 1155085)) (lf 105015911211163) (lf 13134568226422340206628) (lf 3457393)) (node (lf 702645114753925252) (lf 1613893) (lf 7449944113) (lf 112162668904506)) (node (lf 103914386137229) (lf 121509793849541) (lf 1148553160883421374) (lf 101166210834470)) (node (lf 1532075) (lf 121510733373595) (lf 3424567) (lf 6125012669280108625942))) (node (node (node (lf 647199) (lf 936859785516154954) (lf 647199) (lf 647199)) (lf 4362592303) (lf 131407277777063) (lf 3391869)) (node (lf 18143619768329) (lf 15637995717) (lf 2023635) (lf 112162668904506)) (node (lf 4228112407) (lf 6375989323) (lf 3383707) (lf 1044936277747367944)) (node (lf 3288719399) (lf 6510338139) (lf 3227975) (lf 972885281718435862)))) (node (node (node (node (lf 1089541) (lf 122058139484192) (lf 1089541) (lf 1089541)) (lf 4362477615) (lf 193520556818512) (lf 3408215)) (node (lf 5436219409) (lf 175926223028272) (lf 16040878283) (lf 126454038577176)) (node (lf 10404224882845128286226) (lf 1044949476048404616) (lf 9445854497302812360920) (lf 8043699252721969889338)) (node (lf 2885984291) (lf 123709085573325) (lf 3195157) (lf 8781316788803793485836))) (node (node (node (lf 13221601413) (lf 999900283486847014) (lf 13221601413) (lf 13221601413)) (lf 16644571321) (lf 6913040483) (lf 3490145)) (node (lf 10403111059) (lf 5033730115) (lf 8523735087) (lf 136349911810076)) (node (lf 981886983818403986) (lf 14698504387) (lf 1720444884832075838) (lf 8486529214475047567450)) (node (lf 126455515504802) (lf 16711950553) (lf 3227943) (lf 101165002129428))) (node (node (node (lf 1207006483456327693) (lf 1044953872617766960) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 855787295844155546) (lf 1099005867797004452) (lf 3473779)) (node (lf 85772108734596) (lf 125907840311491) (lf 7047094321) (lf 125357211287616)) (node (lf 990895282651873428) (lf 121510062301325) (lf 17249018081) (lf 972858892499451912)) (node (lf 12684976293) (lf 999920078253867210) (lf 3440955) (lf 101165136347158))) (node (node (node (lf 1433745) (lf 1044949475108126800) (lf 1433745) (lf 1433745)) (lf 8523341855) (lf 135805726941383) (lf 3506557)) (node (lf 84122774184073) (lf 14027382921) (lf 1728691) (lf 126456320278586)) (node (lf 12819095707) (lf 7449862223) (lf 3260681) (lf 5534689831825006821388)) (node (lf 4228243499) (lf 105785658228184424664121374) (lf 3162443) (lf 8560226081394077073430))))) (node (node (node (node (node (lf 548869) (lf 118757590827034) (lf 548869) (lf 548869)) (lf 11879702699) (lf 140202833862815) (lf 3457357)) (node (node (lf 113261375897744) (lf 1044957171689521246) (lf 113261375897744) (lf 113261375897744)) (lf 140200686117023) (lf 9076843046387410583718) (lf 3441023)) (node (lf 119309428007063) (lf 15638077637) (lf 16712130791) (lf 125358016593996)) (node (lf 999903581552459926) (lf 13893198023) (lf 3244301) (lf 6272559594774731063308))) (node (node (node (lf 1409392645) (lf 127557845188640) (lf 1409392645) (lf 1409392645)) (lf 483379) (lf 123710025179345) (lf 3391835)) (node (lf 14026940553) (lf 106115691389105) (lf 15973761194) (lf 8486529178191163850776)) (node (lf 120407194837147) (lf 12175256455500821782594) (lf 1040507) (lf 8486421113790339317824)) (node (lf 15235063971) (lf 15101206673) (lf 3244315) (lf 118756651302924))) (node (node (node (lf 1188963496839159812) (lf 8781505954281794551846) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 34638576050203) (lf 15369789603) (lf 3457381)) (node (lf 7748434236364146507923) (lf 14161584323) (lf 17114718415) (lf 1671244)) (node (lf 15944730714125) (lf 42336231399437) (lf 140204310388927) (lf 134704671031304)) (node (lf 1342104577880973346) (lf 1794139) (lf 3244331) (lf 882806691967041556))) (node (node (node (lf 112710479093893) (lf 999903583229689918) (lf 112710479093893) (lf 112710479093893)) (lf 1581245) (lf 61029942616135) (lf 3424633)) (node (lf 86871620378770) (lf 1026932878448541828) (lf 1007715) (lf 136354072559706)) (node (lf 2214846491) (lf 990906280989720716) (lf 3195139) (lf 101164196823048)) (node (lf 103365905563812) (lf 14832853197) (lf 3440961) (lf 7674593214670058078230)))) (node (node (node (node (lf 1204357) (lf 1044953871141371930) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 1008928926708908190) (lf 3342673)) (node (node (lf 3288473613) (lf 1044953873557291070) (lf 3288473613) (lf 3288473613)) (lf 1144019871287689390) (lf 8121032807) (lf 85772107743256)) (node (lf 119309428007049) (lf 15637979273) (lf 25233924200) (lf 125358956118106)) (node (lf 53330676293657) (lf 16040714439) (lf 3162383) (lf 7231790286609372577804))) (node (node (node (lf 4630814725) (lf 828759099599880230) (lf 4630814725) (lf 4630814725)) (lf 102266595197074) (lf 141302345441489) (lf 3162463)) (node (lf 1543675923) (lf 869299194305118384) (lf 893029) (lf 123155772080156)) (node (lf 102815008776339) (lf 120410416455883) (lf 2105565) (lf 8265123241897275113548)) (node (lf 1315106069256880132) (lf 119860928987282) (lf 3211553) (lf 1044936278015803404))) (node (node (node (lf 145137145610249) (lf 1044936280029069354) (lf 145137145610249) (lf 145137145610249)) (lf 103916399648923) (lf 1876069) (lf 3285391)) (node (lf 86321931657363) (lf 15235342531) (lf 7449976937) (lf 1884262)) (node (lf 121506572230805) (lf 114912724082885) (lf 1153061708850118846) (lf 134702523662358)) (node (lf 1433771) (lf 1558312547386998810) (lf 3244337) (lf 999900282278887444))) (node (node (node (lf 385041) (lf 118760544862278) (lf 385041) (lf 385041)) (lf 4362592315) (lf 13208364209916567371814) (lf 3187075)) (node (lf 1253401) (lf 126457663250626) (lf 2007251) (lf 136354877866086)) (node (lf 2080595991) (lf 6376005711) (lf 3449251) (lf 855785093397463048)) (node (lf 103365905514636) (lf 14832738461) (lf 3227973) (lf 118759605059606)))) (node (node (node (node (lf 1597587) (lf 108863999754272) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 1144036915530023070) (lf 3490133)) (node (node (lf 5435957257) (lf 1044957173837004894) (lf 5435957257) (lf 5435957257)) (lf 1144019321196232862) (lf 16712016103) (lf 123155503644696)) (node (lf 972878684850651272) (lf 15638143113) (lf 141303956185273) (lf 139653278580836)) (node (lf 87046201075363972919787536) (lf 6510223437) (lf 3293455) (lf 972858892767887372))) (node (node (node (lf 13221568645) (lf 909828290939273254) (lf 13221568645) (lf 13221568645)) (lf 170428463464470) (lf 1153045214564942032) (lf 3375457)) (node (lf 10403094675) (lf 1153027620231119024) (lf 8523735143) (lf 112160655638556)) (node (lf 837756402579759250) (lf 14698520779) (lf 2089087) (lf 9150611993433217990732)) (node (lf 6912598055) (lf 6375923735) (lf 3309861) (lf 8559964871516177481748))) (node (node (node (lf 1206980094371930116) (lf 1044936280431722544) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 102816351084699) (lf 125909316706469) (lf 3482023)) (node (lf 85772108734610) (lf 6778626117) (lf 7449747505) (lf 125356808634426)) (node (lf 121506572181645) (lf 112713566560397) (lf 17249067257) (lf 134705745166440)) (node (lf 12550758563) (lf 122610245066955) (lf 3522871) (lf 8559982887014198624278))) (node (node (node (lf 647215) (lf 1044946176573243466) (lf 647215) (lf 647215)) (lf 8523358271) (lf 128108608413863) (lf 3416479)) (node (lf 18143619751945) (lf 13356277897) (lf 2023603) (lf 119859250413626)) (node (lf 6375596055) (lf 7449731147) (lf 3178761) (lf 1071957875511640072)) (node (lf 4228259887) (lf 69825498701915) (lf 3260743) (lf 7674737329858134196246)))) (node (node (node (node (lf 872488965) (lf 127555697704992) (lf 872488965) (lf 872488965)) (lf 1369129474381430800) (lf 193520556818464) (lf 3424599)) (node (lf 9731940489) (lf 175926223028256) (lf 16040878251) (lf 136349643374616)) (node (lf 10404368998033204142098) (lf 1044953874094915720) (lf 9445854497302812360888) (lf 8412697184591615311930)) (node (lf 2886000675) (lf 15101206735) (lf 3227925) (lf 972859992279531532))) (node (node (node (lf 11074183301) (lf 1044936279760633894) (lf 11074183301) (lf 11074183301)) (lf 136352328261784) (lf 6913024035) (lf 3514795)) (node (lf 12013723795) (lf 6644342851) (lf 13503584176538181550126) (lf 139648446742556)) (node (lf 981886983952621714) (lf 981897982156300482) (lf 1720444884831944766) (lf 9150612001129799385178)) (node (lf 15436406946) (lf 15101272217) (lf 3260711) (lf 118757188173844))) (node (node (node (lf 10537279629) (lf 1071975470382039088) (lf 10537279629) (lf 10537279629)) (lf 846779546229620890) (lf 1099004218327990436) (lf 3506547)) (node (lf 1237015) (lf 15369609413) (lf 1657385143260479568) (lf 126456722931776)) (node (lf 990895282651873420) (lf 990906280989769924) (lf 17249018049) (lf 8559955857719852957704)) (node (lf 11476967565) (lf 999920078253867162) (lf 3506491) (lf 118757322391574))) (node (node (node (lf 1695889) (lf 1071971072872398928) (lf 1695889) (lf 1695889)) (lf 106115691405487) (lf 135805726941351) (lf 3539325)) (node (lf 101715094462613) (lf 15638143175) (lf 1108019663920054450) (lf 139650460008506)) (node (lf 14966579355) (lf 14027448523) (lf 3293449) (lf 5682263784414951669772)) (node (lf 7449468971) (lf 123710025195727) (lf 3195211) (lf 1044953870872936470))))) (node (node (node (node (node (lf 286739) (lf 828753601236353050) (lf 286739) (lf 286739)) (lf 11879702695) (lf 140202699612367) (lf 3178833)) (node (node (lf 1187857) (lf 1071984267011932264) (lf 1187857) (lf 1187857)) (lf 140200551866543) (lf 9076870067985174806694) (lf 3473791)) (node (lf 101715094446217) (lf 14027366537) (lf 17114783975) (lf 126457528238156)) (node (lf 35736342732825) (lf 14966972619) (lf 3260685) (lf 6493920523659648335884))) (node (node (node (lf 2483134469) (lf 828753601907441700) (lf 2483134469) (lf 2483134469)) (lf 417827) (lf 141302345490649) (lf 3440987)) (node (lf 14027202705) (lf 141300197744817) (lf 15973564586) (lf 9150611964845915668504)) (node (lf 102814874558611) (lf 1486230763086635074) (lf 1007707) (lf 8412697187890150195264)) (node (lf 11476983971) (lf 1008921229322190992) (lf 3277083) (lf 828753600296828940))) (node (node (node (lf 1188963496839159812) (lf 1044953871946678310) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11585104751532957909034) (lf 1892579) (lf 3506533)) (node (lf 1220629) (lf 15235326147) (lf 17114718383) (lf 1785946)) (node (lf 18143888187405) (lf 44535388872717) (lf 140204310257855) (lf 1103463281961631756)) (node (lf 163830319898658) (lf 52232909840411) (lf 3309867) (lf 891813891221798932))) (node (node (node (lf 13758472325) (lf 1044939579503476798) (lf 13758472325) (lf 13758472325)) (lf 12953559197) (lf 61029942616103) (lf 3449251)) (node (lf 10201784466) (lf 1630279) (lf 203417839222834) (lf 126458870415456)) (node (lf 2214846487) (lf 1695823) (lf 3252619) (lf 118756382867464)) (node (lf 96768433094796) (lf 14832853149) (lf 3522881) (lf 972868789043773462)))) (node (node (node (node (lf 1335429) (lf 101166210138144) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 1144037465621479582) (lf 3375445)) (node (node (lf 5435957261) (lf 8781695118660283990078) (lf 5435957261) (lf 5435957261)) (lf 1144019871287689374) (lf 8121032805) (lf 1245208)) (node (lf 972861642219094152) (lf 15638143185) (lf 25233924200) (lf 139652607492186)) (node (lf 87045020344130017658339344) (lf 16040845519) (lf 3211535) (lf 7305577262904345001996))) (node (node (node (lf 9463472261) (lf 855785095410728998) (lf 9463472261) (lf 9463472261)) (lf 4228276247) (lf 9445746397716005191888) (lf 3244383)) (node (lf 1812111379) (lf 9445602264933595545776) (lf 893005) (lf 126454307012636)) (node (lf 120407194820755) (lf 13893214411) (lf 2105533) (lf 9150566957436944203852)) (node (lf 15369281699) (lf 2785348) (lf 3244321) (lf 1044953870201847820))) (node (node (node (lf 10268844169) (lf 855785096081817648) (lf 10268844169) (lf 10268844169)) (lf 105015911276715) (lf 57731139018789) (lf 3309935)) (node (lf 86321931657349) (lf 14161633475) (lf 7449976913) (lf 2031736)) (node (lf 103914386186381) (lf 121510062301387) (lf 1153061708849987774) (lf 114357464334368)) (node (lf 12550758563) (lf 122610379350219) (lf 3260721) (lf 1044936278552674324))) (node (node (node (lf 647185) (lf 1044943977549987910) (lf 647185) (lf 647185)) (lf 35738356244527) (lf 128108608643239) (lf 3219847)) (node (lf 18143619768341) (lf 14027382981) (lf 2007219) (lf 139653412798566)) (node (lf 4228112411) (lf 7449747535) (lf 3482023) (lf 936849886690279432)) (node (lf 1433647) (lf 1008927827197264028) (lf 3162439) (lf 1044936278686892054)))) (node (node (node (node (lf 1597603) (lf 114361557975072) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 1843297) (lf 3539285)) (node (node (lf 3288604689) (lf 1071984269159415912) (lf 3288604689) (lf 3288604689)) (lf 1581121) (lf 16712016101) (lf 102264782405656)) (node (lf 1269787) (lf 1044953874766020804) (lf 141303956054201) (lf 7527136375461634375738)) (node (lf 1335331) (lf 12396644407632502292496) (lf 3326223) (lf 8191020978444014092300))) (node (node (node (lf 10000375941) (lf 936849888703545382) (lf 10000375941) (lf 10000375941)) (lf 136902151184537) (lf 1153045214564909264) (lf 3408225)) (node (lf 12013707411) (lf 1153027620096901296) (lf 7449927727) (lf 125354795368476)) (node (lf 981871590655615122) (lf 13893198019) (lf 69826438225983) (lf 9372062994310682837068)) (node (lf 1324114368627269666) (lf 22952001606) (lf 3162407) (lf 828747003763834900))) (node (node (node (lf 9887797112474236461060) (lf 1071957878195994672) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 855787295844221098) (lf 128108474179749) (lf 3539313)) (node (lf 83572884127876) (lf 11953940561512599404548) (lf 7315726417) (lf 139650460008506)) (node (lf 846763051944411276) (lf 121509793849485) (lf 17249067233) (lf 5460866824533992112136)) (node (lf 11879669925) (lf 122610245001371) (lf 3359035) (lf 747680004065984534))) (node (node (node (lf 1216014783430770704) (lf 118761215950928) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8523341883) (lf 131407143526599) (lf 3441021)) (node (lf 1261025489527685140) (lf 14564335815) (lf 1859795) (lf 123157785346106)) (node (lf 6375858207) (lf 6375989319) (lf 3211529) (lf 8560226073697495678984)) (node (lf 7449485359) (lf 8523620447) (lf 3293511) (lf 972886381230080022)))) (node (node (node (node (lf 1409359877) (lf 130854232637472) (lf 1409359877) (lf 1409359877)) (lf 12953460911) (lf 193520556703776) (lf 3490135)) (node (lf 11879456909) (lf 175926222913568) (lf 16040681643) (lf 8412634115505134338072)) (node (lf 10404369013426501156891) (lf 1044953874766020744) (lf 9445854497302812229816) (lf 9371954898024021098554)) (node (lf 11208532131) (lf 15101206733) (lf 3522841) (lf 828747003226963980))) (node (node (node (lf 13221666949) (lf 1071957877524906022) (lf 13221666949) (lf 13221666949)) (lf 16644513944) (lf 15504023779) (lf 3375461)) (node (lf 14161207443) (lf 5033746499) (lf 17114718439) (lf 8412634117704157593628)) (node (lf 1286173) (lf 1679437) (lf 141304358887647) (lf 9372063002007264231514)) (node (lf 15436464295) (lf 136904298930329) (lf 3309863) (lf 1044916484389994516))) (node (node (node (lf 112710479126669) (lf 891817192172601406) (lf 112710479126669) (lf 112710479126669)) (lf 12953559227) (lf 1099005867796758692) (lf 3252619)) (node (lf 204823) (lf 13758931077) (lf 1657385143260479536) (lf 139650862661696)) (node (lf 8117414155484147122316) (lf 936861435992506508) (lf 17248821441) (lf 828744803935240200)) (node (lf 11879620749) (lf 999920078253801626) (lf 3350935) (lf 1044917583901622294))) (node (node (node (lf 1433759) (lf 122060287705182) (lf 1433759) (lf 1433759)) (lf 106115691405471) (lf 131407143297191) (lf 3359103)) (node (lf 119307280507029) (lf 14564253833) (lf 2040053) (lf 112163071557696)) (node (lf 12819095703) (lf 14027448519) (lf 3326217) (lf 666609712812425228)) (node (lf 4228243495) (lf 140202833862875) (lf 3244363) (lf 1071975468637208598))))) (node (node (node (node (node (lf 548899) (lf 855785094605422618) (lf 548899) (lf 548899)) (lf 12819243183) (lf 140202699612319) (lf 3211601)) (node (node (lf 1140957193) (lf 8560181067388035842110) (lf 1140957193) (lf 1140957193)) (lf 140200551866527) (lf 1908841) (lf 3506559)) (node (lf 119307280490633) (lf 15638143173) (lf 139654621749478) (lf 136353133035596)) (node (lf 53328528777241) (lf 16040714443) (lf 3293453) (lf 828743704692031500))) (node (node (node (lf 4630618117) (lf 1044936279626416164) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 141302345490641) (lf 3473755)) (node (lf 936845489248239752) (lf 106115557171377) (lf 15168258218) (lf 1277980)) (node (lf 120407060603027) (lf 1486237360290627659) (lf 1007675) (lf 9371954901322555981888)) (node (lf 15235080355) (lf 14698569923) (lf 3326235) (lf 936849886958714892))) (node (node (node (lf 145136608681988) (lf 855785095679164458) (lf 145136608681988) (lf 145136608681988)) (lf 11585104751532957909018) (lf 1859779) (lf 3457383)) (node (lf 1946361877) (lf 13624729795) (lf 140203773452463) (lf 1835104)) (node (lf 86322065875085) (lf 59928820162573) (lf 140203773386943) (lf 666609718919331852)) (node (lf 163831125229611) (lf 1558312547588464714) (lf 3178801) (lf 936849887495585812))) (node (node (node (lf 13758603405) (lf 1071961177267748926) (lf 13758603405) (lf 13758603405)) (lf 1548445) (lf 57731273252903) (lf 3473785)) (node (lf 10604445847) (lf 1468229558850871362) (lf 2023669) (lf 126459138850916)) (node (lf 4228128799) (lf 5436465227) (lf 3318163) (lf 1044909887320227848)) (node (lf 103365905563788) (lf 15101305037) (lf 3547567) (lf 972874286601994262)))) (node (node (node (node (lf 1597573) (lf 936839987327189024) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 9371954918371161129118) (lf 3391829)) (node (node (lf 2214731785) (lf 1044953874765250640) (lf 2214731785) (lf 2214731785)) (lf 9371810785588751483038) (lf 136904835916005) (lf 105563317338136)) (node (lf 972878684850667668) (lf 14564335753) (lf 3080313) (lf 125359358771296)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 3244303) (lf 7453151215494289850380))) (node (node (node (lf 10000343173) (lf 882806693175001126) (lf 10000343173) (lf 10000343173)) (lf 4228177943) (lf 1013431976714764496) (lf 3277151)) (node (lf 1812127763) (lf 1153027620231151800) (lf 7315693645) (lf 102265050841116)) (node (lf 120409073901723) (lf 120410282221763) (lf 1810621) (lf 9371927886321861476428)) (node (lf 15369281669) (lf 2785300) (lf 3277089) (lf 828744804740546580))) (node (node (node (lf 83572548509828) (lf 936849889374634032) (lf 83572548509828) (lf 83572548509828)) (lf 105015911276699) (lf 13134568226422340206660) (lf 3375473)) (node (lf 702645114753925252) (lf 15235375299) (lf 7449944145) (lf 2080894)) (node (lf 121506572230797) (lf 114912724082829) (lf 1153061708313116862) (lf 134702523793446)) (node (lf 1400995) (lf 122610379350171) (lf 3408183) (lf 1044953870738718740))) (node (node (node (lf 385055) (lf 1071965575314260038) (lf 385055) (lf 385055)) (lf 69823350956091) (lf 131407277777095) (lf 3375485)) (node (lf 13745439023113) (lf 14564253893) (lf 2023651) (lf 105565599039546)) (node (lf 6375596059) (lf 5302214727) (lf 3547567) (lf 118759604944904)) (node (lf 3288719403) (lf 1826911) (lf 3211591) (lf 1071957876451164182)))) (node (node (node (node (lf 106663500726404) (lf 14497021984) (lf 106663500726404) (lf 106663500726404)) (lf 1450033) (lf 53332689952801) (lf 3359063)) (node (lf 5436088337) (lf 35738356162593) (lf 136355080093924) (lf 125354526933016)) (node (lf 50031738724379) (lf 972891882010476680) (lf 136904835801273) (lf 8265006138411358617658)) (node (lf 2617548835) (lf 14027448525) (lf 3178773) (lf 8559955859918876213260))) (node (node (node (lf 11074117765) (lf 118759605190694) (lf 11074117765) (lf 11074117765)) (lf 12886417560) (lf 1153045214430691536) (lf 3440993)) (node (lf 14161191059) (lf 4765294659) (lf 8523735119) (lf 126454307012636)) (node (lf 981886983952629915) (lf 14698537163) (lf 1720444884832075870) (lf 9150593986731289870426)) (node (lf 11678310562) (lf 22952001558) (lf 3211559) (lf 972862191839690772))) (node (node (node (lf 1207006482650996740) (lf 972891880533131312) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 855787295844221082) (lf 1099005867797004484) (lf 3391859)) (node (lf 85771907383428) (lf 15369543875) (lf 7315726385) (lf 123158187999296)) (node (lf 990878240020267148) (lf 114912724033677) (lf 17249067201) (lf 828743704423596040)) (node (lf 11879669901) (lf 120410684874907) (lf 3391803) (lf 792716001010778134))) (node (node (node (lf 1302673) (lf 999913478834339920) (lf 1302673) (lf 1302673)) (lf 8523341871) (lf 131407143526567) (lf 3473789)) (node (lf 1261025489527685128) (lf 15638077639) (lf 1859763) (lf 125356808634426)) (node (lf 10671579287) (lf 7449731143) (lf 3227913) (lf 1044953869933412360)) (node (lf 3154468903) (lf 8523604059) (lf 3342663) (lf 972888580253368342)))) (node (node (node (node (lf 2483101701) (lf 1044939574134423584) (lf 2483101701) (lf 2483101701)) (lf 12953460881) (lf 123710025212121) (lf 3539287)) (node (lf 14026940557) (lf 106115691421881) (lf 15235375275) (lf 8486421091800106762264)) (node (lf 10404369013426501148690) (lf 1044953874766004360) (lf 9187586568371679461560) (lf 8486529196882861523002)) (node (lf 11476967587) (lf 14027432081) (lf 3162395) (lf 972862191302819852))) (node (node (node (lf 13221798021) (lf 7305766428382346068006) (lf 13221798021) (lf 13221798021)) (lf 136352328261784) (lf 1876195) (lf 3391845)) (node (lf 12013756563) (lf 13356277955) (lf 16040911055) (lf 1523770)) (node (lf 18143888236565) (lf 44535388921925) (lf 141304358887615) (lf 9372063005305799114848)) (node (lf 126455515504802) (lf 16711884953) (lf 3162411) (lf 828753600833699860))) (node (node (node (lf 13758505101) (lf 936853188446388286) (lf 13758505101) (lf 13758505101)) (lf 1548475) (lf 1892455) (lf 3375481)) (node (lf 2080563219) (lf 15369543813) (lf 1657385142991847472) (lf 125358016593996)) (node (lf 990895282651824268) (lf 990906280989769868) (lf 1157564758855778496) (lf 972859992011096072)) (node (lf 12685025421) (lf 990912328639266970) (lf 3375425) (lf 972867689532129302))) (node (node (node (lf 1695903) (lf 127557845844072) (lf 1695903) (lf 1695903)) (lf 140200686117051) (lf 9076870068535266394310) (lf 3383707)) (node (lf 101715094462601) (lf 15637995657) (lf 2007269) (lf 125357211287616)) (node (lf 14966579351) (lf 14966989007) (lf 3178765) (lf 6051198665889813790732)) (node (lf 7449468967) (lf 123710025195679) (lf 3342667) (lf 747682203089240090))))))
set_option maxRecDepth 524288 in
private def p18759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26160f0853086b3027c0a9835900d1240e2fc8902930708542644981820a013a4bfc4e9094d25ee4bd8288857f0afc17545c38122066c0f781c50b0e170a4bec031009d25ee10a854892f3119c4a4c2b705cd25061c58082923312ac31d49098a8e085414848d1876a187427248c582fa039a2c3c577009514a6029858703890b1629485e505350b0e16282c309f523060b785f8917b085429f8290914b154c45e467b8cea19e631c84188ce707c433946779232038a339c08b004a1722338c0b101c519b600788c48ae3148c2b8466b83e2252232ac36f0ca919960b289088cbb024c1ca4599815a1662329c4fd11a119361b482e68ad307dc2b4463d8a4e18f2325c5231149191e27e88c0878f14941e345378a4614da122c52704890f2e29283ca879314941e442498a4e0922123c527048d14e629185388c37199430d46418cca190231dc6730ce1180633986008b3719742cd45f98cd625022f3c66b0bf117962f385e48b3b179c2ce46398c7618e2314c63b0c51187631d861c8c2718ec30946438ca6191a301c6530c05182e32986428bbb177430546318c6219322d9c6310b6518be325862e8b5f192c2d740098cda00222f4c66d0bd114a633d85288ceb19e429446718ce214a232dc6770a51196633a852889cb196c27245638cb21392004c5630011010e04780428567058c1594977813600b402749258a4a249229dc5230a75238627e88e08a4313f429048c789fa231a464c4fd1191116627f84588a3313f428c445789fe115a22ec4ff08b9116e27f845a8a3713f428d451f89fa147a28ec4fd0a3925d62aa853092e708542fa49718b5a063207dc0fb122d24be0758916808724bc02142b3815a04fc08c4157888e005a0aac1570a5e0552155c2b30a5a0aaa2ffc5dd0bfd237601888dc92bb00bc4ae459f8cd6167a4b7c011036d25b60f4809d044125ae00982e292d306740d8459180ee01ec20940758b2201d24b3c3bb086d2596052896386fa020a4b0c0a512bf0dfc04145678ace015a4aec0f9009d256e103829292b317b42b946558ac2252a14ec6550bce179414e4957814a25522fdc66d0bf5255610180828b1701d42c5866b0ae6011c00088fe92a702744a8c2050105253e00d8056929b01ec110456581220dbc2b2494b86ce0af4173494981220dd423385648b1f01d42c789478aee011a4a2c5770c11250e03e81b69283162c03a48ff91fe06d232bc6730cae139249fc5770b9519f633e804a927b023c025493b803e010a49cc021008924de058893582fe038a2f5c65d0bd524ce0cf81e681c302c407045f78bba17da498c0b101a9159e2b380748b1b090c03a858d0231166600e808f027e01142cc80c8925f16dc0c6492d810e014c495c045125315dc2c149278486070a492c3f10791248e03e89228baf19cc2eb492380ee08822c4c60b0bba16222e2c03b01a9161e2e286310b0d248610282208bc7198c2f1491f840a06da48ec50d123714a433086730ce1246603b890c922f02c4072491581f60aba489c2050ca1238e471841a8cff1a04311c6730c45198e33286628b27164c03a460f8c3a18ec34345df8ce6183a2eac2990bbe175229dc3f50a7518f61118275048d16662cc866d0ae917d61c080828b8305e414940e182fa03822dfc66b0b7d16f603f8081052516e632e85b88b6f16b42bbc65d0aed16d633f85d48b0319b42c045718ae214ea2cac8a10c7915a60cd890f038a16dc33685c08acf162c335857e8ac317dc03a85690b29000e2da85bd0ac2159c2b985f5000517c62c780748acb01d42c5858f0ac215942b985f10007000c02349118cba17c2487c19b03691726029821b0b0219b42e4490d805e013a485c37b0105000e00182e69213007c04780f1120f010c33ec0750cfa15ca2d2c64b0b49241633585b48b4319b42d045ed8cd617b22c6c5a10cda1632481c5a9031d24062b385bc91ff16f403a85670b2523f605c813a91f7086c03a85c70cfb19ac2c54651833a06da2b6c56d0ca119be451850a8ba714e42b8c67d0ae20a36337852885170a3403e828a8adf15bc2e948f9830e106a47bc05d06c517462e885d491eb020420848f391a6005a2efc5710bbd23c630786730c6923be291853a8467037411946118cca1842476c5010a95176e314863b0bb5188631085d18cfe197a2b5c56b0ba208ca306c60d0c2f19fc30b48eb81ba0eda457c4e9115d23a6132853091cf0f8c199835a8c9f148c29b84db0cfa19fc32748e58a161064471c6630cca18da470c5530a35237e0d0819f04b52376050804e884f0b1c21345218ab2148246dc25f04b5236603b807b0815235e2ab88d584c614c2469c1a1034613ea468c5190a060baa467c38d0105233605b83aa91970f9c1af48c98ab61482463c5030a3d231600980d68c5719ac31548c387ce0d8a460c3b90a4122fe27e8520917b13f4280851c91770e542f6866b0c0922e610484c8884f0e0c19d440d884e10842984409881a01fc20448b78a520a6433886730bc122d627588b387d622c61338530915f0994456c3eb0a6122ae1e385290c4219fc337463f8ce618fa454c47d037d229e1cd83a30105229628685391147197c450c67f0cf9227e0608134913b13d4278848308fe226e10981b69133149c111826b048906fe0d2820b037d225e29283f1078d) (ReplayFast.packedGroup 6 0x177c4eb46458aae15221d8c3b10c27184c32244858a0a1212572c2db1481192e259848b0c952b8e0bb80b902692b3e13f8ace8c1710e424484ab0c152b8601f81b095bf003c0d846218c42142a56ec4e70a6125664ac811095b7087c0f54acf8aae2b3a4fbc4fd13ed2b661fa826f031227ea216c39d077210b22f1c5e30a1d2b5e17081af08b52b56259853895a7148c48e4ad18cc2142a567c49d0a9d2b36280854c9597067c0d84a598a46246a337c3f50cdd251e04989468b1b0fa452c416d82da16322e4c08b0b9128be1bf8a2e88eb0e2c23a46558126195208fc16f023d29361f18a4c931702344c549c9804627224d3c08d134d2b260fc89268b3303cc2cc4ac187ca2b02553c367154d2a960bd8aa4958f05ec2154a9180462a42541c3eb150529ce05c8a7293fb12244fe4ac584e623ba484c1811211191e2ac86469513154c5444359806a0d62476c55311d92b0e2348002958304a41ee4abf82522af61ed84f904b52aee1c6820f01052ae61c98418956f13cc12a4ab58cc6142a559c20503792ac6008800b03612abe0ce81ba955b10fc22c4aab8122000a4acc0e7132e044a001c9590005103e1c681810a8e103a401c5550a991e8e01d80d68e3f1234245871e8f3f1e7c3d1880295530284110492d803624b2467c09b119d26fe04d89be8cdf19bc29b4aa785720cfc191402b8056113416a4aa5870a0f542074aa383a2078a550c557055d2a7e257844e94df11a45374a9d87d6057a54dc5e706492a6629b88a30a1d10ae1ea8134885310a42158530952f05144cac08913291e7e0a2813f0f3d2a561f1835e952716040294a91828a022402a42a9931e0112153c2a9054d2a3e2598a8d84e614e2545c19b11fd243e0fb890e9513140428c4a87887a11623ffc1650ffd2a1619984a09507019c1b1428f84c20a3a540c2bd06452566003800112b1238628088e094ff0b542f4857493830adc4e0475d81da1d7253eca7d01e203cc3d74a7d8f7203bc3ec4a7b896614da33cc6790d0d0a6614c85e50d11282e1338a0a94ef29dc4754a7984ba0ac253bc6170c65127e24e849f08fd000e00181b494eb097c12b4a7382ee04040714a71832e29be0ff81b4928f0e544a386088bd717ac2fe4a6d86a629ae160833a94d307d404585f094cf0984456411f878a047a532c1730b25298e16784fa94c30b0401e801694bf0f542134a5d807a0b8a52dc0bd01d103660a380d894b3099c0ad89c314af02cc09d46978d2e031c35a4a558a0a1522529c55d11a929461f48432949f07644c84a4d86660d82520c43d1481292e21f81cb09452926133806703cd0b7e16b82df002d25ae005896a948f140c522c55b0a35290e06383ae9483124422b4a1b9436106a51fc39d086d13962728613075928f61f5835e9477198428747b58f721ed40a08786947318c42c9460d81ba031c1db860d075d196e32d856d09b5182e32d860b089d272e1b789ca922b149c31d46838a5e14ac48a456b8ad61a0a51bc4ad0ce9253e1f983c89253006c0228929129d27be4f783ac946b14bc15a44518a16198431f863b09c611423d1c1430f4528c61028a30946707bc2c94a31833a06e2517c41100ee0e92516c0a5074928ae1b885f8945307f40ba85f0944f05e4128813293fb12ac4fe4a2586820cfc3c54a2389ba28862b686668cff19fc1e44a1f80360d0402a4a1d878a0c8a08cc16b015e046250dc6390ce928661068082942f02fc09d4a15801215d2509c5550a91284610f826300be079a0e2c1ef03320712507c177017203a2506c17904a208341444a0b87d6019c0af4a09877610c2503c6cd140b123436449ff93fe0ad2501c3bd0a4128061c9864e93ff267421b49fd887211424fdc53b083618e434346118a760ebc308868293f30fa421849f78ab614c206cc0b30265034e06c800b01a527d61c684c893e708d428e49f18cb615b427049ef8c2619d24f6c3f3083527ae2ef83ac849309bc12449e9895a19624f3c1d111b5279621f84a093c70f8c19983d893c318d420c49df8886005a4eec4cf0a6d276e1c984ad069127662218441002d275e1d780c502bd275612f85308bc7178c14d49d383a2128a4e8c1d104a9246e48d850e8c87249431286630a1d170610682510b81158e1f183de88d711ac3218562932b06344ca8052939f00e403449cd807606c24e5c2bd12b30b9c4ac80469393051402949c78042024402349c5888a12824e1c3e902bd270601082e712b201124dfc02d00d110d61dd842f886a14ac21749bd811a009c1a28056937704cc09b80c107b126e601a80d4936f11240ab49b58786102a23cc37f082111d600980b5016e0bac165c47508f213ea164c2cb059213ea2c6c1f90b1926ce10382a31363029411049af828206324d6c36b0bf126ae0be80829353006c02242a7854e14c24d3c01b068a01144d2c92900a9260605089809347002c02749a1887e115a4c0c02f1301090e07f88dc838707ec2f84005848607e42cf85bf134200140e149a1848605b408c499f840e088213ec27d01052676103818112c1266e0c088ce9333132422284a6932f02c4074497382fa25ca4cac5810b5526361c6898c93270e2417548cf842a233a4c8c43f094d263e2db818e931b151c4c145298036021c294498b868a01524c4c07900ee0a224c3c46f05d5)) (q (ReplayFast.packedGroup 6 0x2dce2ac843696e3069410581b68cef02c433b4921814224825b7c02f01a915861c182c705d5001e2b082e7000e23fa5b6c209129a22e25b5c3e107fa0f6a590c2130379286e24684ab08a127f61c2833a93bb0ce41ec459595aa16544fe4635807e1d922f0c6350d02277420c43c98bb60f2214dc63b143617841f78b2105352da61e2880496cf11a4232886c955707c455545a1803a02b409f808f023616840224b65815a058c08d40b981722b1a5b1c09f06f60d3c034800f06752d8621f84a296bf145c3ee4b5d95da0f025adc44513a515ae2b5853a96b302ac1db485d90ce11a442e4b578666158a5aac11712492a6656783d891d30f944744a2189622a622dbc5b700891d9e510850a81df03bc076876681ef024c04b80f6942b285402349d184be27425a9c9d303a22c12216c3e708590d860338360947f0f9c51f4b518aba2942467c181119d2a8e12f8aa2939302244e44acd8aa62b32313c3e50c4d16ee2dd8579169f011400081b4969b00c44794b49843e08740414b158aaa0f8458a4acd8a02152410a8acc898f1414263854a968f0ef428e44918916124258fc2830502020a58ac3fd08652b6e02d8ada95cf13c427980c28b4316842ba4a7d888606b422c45c582be056c05985c48ec7005c0928b128ebb29f43b1875d0ead2af60bd81548c4f049c3134203840608242514a59807e115a4c5c027131528060bb80b901c527c60bc813a8ecb0b0400b47598eca1eec3ac80f10f611d963b2875f01e61f6a3b2c0ed01de1d92166c2cd067509be137829a90a3218443e853511011cfe09183da8dbb1b5413586dc8e7b02f427d473782fe044213ec27304f91cd610981b88e5f1dbc49687a8858708ac161472d807a0352395c3e915cd1c4605a80b709f51c1e28d8b1f0a311b8e06084fa86c30fac1b046e18eee24b43d6462987ca0f622c6c08300b61632313c3a907b5143625689f0892312b448e4349895a296213ec2750ddd071e133843f03a2128c13e81c702520f9455e890904b1071e248843f03a2128c253838706920cec1608457038e0c8424a86e30e0e2c5438844918692071c13383e915ce1b321a4c43f03a2129c133806707d62b5c19881e9035a005c092815a838f10fc0e884a3094e0e1c19084b104ce0cec160845b08ae121c1a483e9038e085c0ee815b022a14443308623079614320e3c1d1087e128c13e84ff094e0e1c19d82c108ae099c1a483e90a621554284823900260c840f3805b038e099c24883e90c4e0eec4dc4627890e144433086038c462c22248c701095a296438641c78aaa105424882590242020c0f6824110a2212430181c70b7e16a2301c13d10c2205c14b809502ce06421a4c43f03a2129c251838706760b0422b84870962099c1a4805b03ce085c28886670ada13742afc4ad0d8514de2a184fa8a1b14342568700869309f421f81d10946129c1c3826706921314041828716990d26284826709fe157c4ea834904b2124624889828693099c090814f010608240f3427d887e07442518b51069213fc5a581d1087e129c2518387168e099c19084b104fa0cec1608b4f04f6115c12c8487022a0484041821d03ce01440a78aef0dc20f2c31386290c061a1c395853713b61cfa29bc3f70a6d1cae33f87348dc31cdc396873d07ea12b4500434983a210fc25384a3070e2d1c5a48ad706622c4213ec1d1087e129c2518387064213fc19d82c108ae07441338b47169e09ec12c81210106121c10e81e70a1619843118051022a2d2c25883cb0a161984300827d095a0d241c986e084fb1cac337872e84f709ec13e4b51968e099c09483e5157a266c12c4b4f898a09fc0418b4d824209625a5c3e914a52d2613388db04aa048413d8082968f099c02d821f03cd0c5618e8315009d2d16428887509a622025a1c07900ee0a425a0c20705212cfe3078536967b140c2ac83b91677124c28c467f87ee19fc29b4a3f8ab20ee451f49f38ab20ef44f94b3984c20a1c0908256966f0e744b34b35877a08da1ccc3a10732020a307c60f076d16262c48394953b018c54e46418c8227f214ec29d09c12cce2a988ed071a2b32598c38508152ba61cb8ae8965f0fc420d4b2d85920baa4dcc1591372056a595c49515112ca605e80e494ef29dc20c4b278a0a152a592c0ed083523261df823511912c8e1fa8a7a964309a45764b1f877e08da58ec2df08ad0eae00880150755120e0ce8482963701ec2084b199622095258bc3f10e012c561c989e09627095c588c2270452005a587c49b09f52c362ab827f0a9927861f889e1112d288e247851e8cf30fd433c853685330a6429c450d94461432585ca8d04e60a62584c11507952c1e1df88c6960314944f748f987ea23e257fc55316012b3e12e8acf0aae2bfa582c4f704a9238e471850e91ef0fac47b4af395e6142a581c3b30f292bfe13f8ab693bf0fd429b42e188ba116417089de8c2b09840948afe81eb037430a859d01e92c062808548957f0f941308abe94c70b345314aff87b613ac2984afd806e01a257dc09f00d10c5618a803306392ade55b854c95f3236c57bc25502f204d257ac06503cd2bce3308623112d2bc603f829095df098c4fb45e384d6178a576c5531599278631189e095d7004c00780d493af275c2884ae9873e020a573c4fd0ab214c24ebc3eb0cc2) (ReplayFast.packedGroup 6 0x1df2023c17d03022c0c3bc400d808e00343aa4047808e01f460d81a5008e1df404781770ef605f43c4807d008a15cc2df81b716e206545648782834b01f400f8bda81bf11cc0dc4047801a1df43bc875501e2037c3cc8943008e069206fc7550caa037a006c07700fa06dc0068bd1009d19563c9877d01d601f407887790caa30643c04655927619543cb80f10ef20bec3c6808f02c205f43c482010be2244449f830717ca0b9a49fc46905f61e3232ac6550f2524ee49387928cab249c075807d0caa1e040fd8c190ef1249e1bb836d0f1a0bd43c8465582c21df404786aa83f703c43be40df896201dc03e81b716e206f40ce87830efe07ec493865501be1d52493c07d036e003403b8787034a013c0858792834b24ec0d287990eaa023c3c4816100fa244c3bf801f164206dc5b8804508fa06543c185730aee1e340fc8bfb0b7e0dd43ca817b124e1dea49dc07d0f0a069e3aa8789052e07cc0478651127e1dfa0d2c4b11286069c0d284a28d27024c2c7465583021df4349879481bf037c2f7cbeb0f19037e0d287830f3207ec0ce821108be004460f877901be0ecc0c0879481bf1dfc3bc879307661e540ca800d01060dfc1c287910f1e037c3aa8bcf009d037e15e801f129619542f780df0011011e0d28783033a1dfc49d847d008e2fa43c6493b834a1e0c0ce877f002a1aa43c683b30f2a1e4c4cd818112762fe40534c2388fa1aa2610c1fb0f3207bc3c2804712752fc65f8845f1641307e0be80e897e301ac60f878512262fc43bf4c1f83de30765b88782983703ac60cc1b70022039260ac36705720c92609ca330f312f5e2678790946713443c2420b88be11dc3c8820b0f0608143c282130f3207b451986310976020403e85330a6a1e54332cbff082111de102878504262f9a0e2cc0d0325011e238879700f601dc03c80470eaa028c600819997c21e42023c085003e011c2b985bf033207143c24199814a1e440cc836906da1e3423e879883331df40528791010a01ec03b801f0e8a06643c68bdf0af216bc332806f03f207ec3c4879908ee11ec5eb877901e20ecc3ca85471212104414a841503252f5e074873d81761cf2332c66517ae17e20ccc0a50f22007c5ef845f0ae624140cc878108fa11cc3cc8c11899e1e5a0ccc19903ee06d249dc0a50f22304c0508755014a1e443be8c110f0201e449d878d182a06e249dc77d01421d540788165010a0ecc49d87950ae615dc2fc8bfb03f61e2460bc98d0f31305600a807b05d5304e1b383690f1e15843c64c1183ee1994117836b06da1e1c3c487950f32303e1518908981b03ac0788c0b81c61de25f6c3b317d9302617a8792980f0db43c84bbf8302151c24e8bbf08253016051879101421e1417f8bf698070be43c84c018142020a5ffc4230f252ff60b381f30bf12fee0fc85f092af07c40fb878512ae1e0a5fcc3810a8e108c2084bf789b21e5a5fac3130f2526d64da8aa6979305cc0b78bc897e7134c3c24bf1803e272a490c1a5033a248413181e897df0a8c3c34bed81d21de2490c1a5033a24840f24beb85fa1e4a5f4c99b16052f9e269879897cb0adc3c54be389a61e425f0c4d90f092f7e049804697bb059c3be4bdb8ca21dfa5ecc16517af058c5e4cbc90ef12f561888bd389a21e5a5e8c793179f042c3c34099813207fc56146ab88ca1aaa52dc79108be07c402082170e8a162c1b4836d06d61e343cc8795014e266c3c4822f0ef205fc0748a5b01760b2a5e6c0e70f0e040c3c94bcb8efa058c5e4ca0f0ef51ed6133805b02bd1e763ce87b48e2f09d438b4bc784be1a2a39fc3e50e7d24a60438928978b00d406b4b35807a035a355c1ff0b151aa61c582ea8d270de4332468f89fa08e43a9451b8a322cd428d468b91b605e412a41858d1606140c581870d51061636b81850d551a2e349868f03121a2a498c0bf02651ede01e89308f3f0e4c20e45d18a1e174444c45db8f3e1eda1e5c5db07952f0e27984f708fd2f0628085530e0d26664cc84a4977f10441f083de977b09d42b84bbb8b4e17fc1944bb98282063a5dbc25d04b12ed600a801304552d7e3ed8b5f0fb12dee00983a70ac62dec1ec4bb384be075c103825b02f2020a5d8c267175104c621f801303a208a44e9899111b60e1c098833a975f074412f8aa303d202740344bad870e260a5d5c32d09412ea65a482b0974f024c49c4ba5888a128a5d1c445097a128a568c527116d27ae4f58ad0839b073446d4ba18a4a1962560c33315812e7e1c683851389120628284bd09012e7620b8190973702440f78074927f24fc49d4b9987e22392307c53b07ea183a5cbc3e107d204d22f5c52f03cd0b5615c83250bd60b52400c1d104b2095427b80bf158e129a3cecb9710021e72327c4890966193a5cbc1450f392b0e1bb8ac294ff008415c834314fe2e5604380468bab226413585d49727155c58f854c8f6f1e4c3db81410f751e763d0813f0f392e4600980e89003050c40046e9971e1ba424486ea971f123424586e68b9b16bc2e64b8d8ede03c43f540538036014a5c5c0af02352e26132815a970f0e141ea8a6a970b05e412889ba97070e145354b8182ca03c40214b7f878604d249fc93f04352df615e836f05cd091e111824696f705ec0994b7982fe039a161c01500260b0a5bbc03108ae06c25bac2670e55))) (q (q (ReplayFast.packedGroup 6 0x81400385f68b7f06643aa801f001a001c4e5878f070a16fa2ffc1ff03321d54003808106ca17fc001878d0bef25945eb45f3800e047c104879101060e1c3c7838b0f1a252c2fb857d12f206643aa800d000e169e0258c0d0ef906660cc845f1276169c2f987848b4f169c5fa8bf683332fd43cb819917d61e345fa879712421e0423385f30f0a13642d345f397d61e343bd87990efa001c08f82090d5608843c880830f1e0a544bc8369071a0af43ca82e702d2105c2f989110b5e18240c9839501d62894019c033009d24863bd879912421cd249dcbf50f2e066605080a303311dee3bd85a6921307d42f8477b97ea3042355c38704123002332c369129117d63c6800d000e134c3cc838d0b7f2fb43ca429f8f320e3414f879481bf2f3c06f45bb95660e243c282eb002a1cd45f3446d871e069452d4327887e116a105c3b30ef2040c07141c582d228aa0dcc2f70f2e001c4b28a32834f01b449d411f814a17d2036c00700da08244b0406d8efa1d543c2806d0f02047c3aa80c101e2069a08fc365000e151c332406d81e201b40388073001a001c117878912120a5408f8415038a26342d7845f0b75047e2a383650821030610982150b7e1e02006c745001a1e340dc877b017e030408f837706ea0dbc1b487990f2a1e3c3c8849909f615045ff8aa4823f0c9c3ca811f12f2069453787910f0a02044ce411f95921de45ea820b0f0211b43c4800d0f1a0c9c3ca86ab04161e040dc877b023e2a2c47f8783032e28343bf81d5052a23ec3c246ab88be11a460b446d95921de4355820b92de11b41028785034a2b243bc82110f1205c41054a6f800e02144bc808306fe1e422c8c22f0ef111de1178c0f0f1106e623b879915921de4006878d03720e345814327801a1e3414fcac907661de20dcc00d0f1a2b243bc8007022a11dc3cc859103721e0411787890f0e2c0c009800b0a8e2424149829f16220c9c12d491f931a1e522c8c4770f3206e43c08ac90ef208542df447783721e04564877902d600343c6811f08d20ddc2c8822f08ee1e222c8c00d0f1a2b243bc80070b2202144bc80830f220dfc5814591801a1e341bb81b90f022b243bc816b023e164c48085910f0a2eec53787550c63000406e89068b232b243bc81b90f021e1c1178789001a1e341bb816b023e164c3188469000e0a8c14885330975162e4a5878e837306e4236c01103750ca62a38590837306e43cb847108da0ba65b884a283732b240068115090e06e4109896e83732b9c5e1847f09ea030a006cac90ef22f54006878115921de41178789023e06e422f832905d21d5423b8007123e1e144b2879112f2162a48fc2e90eaa0ca40dc845f023e06942c54477840e08343c28783034a2a2a006c1b9002211f4239891f00190ba6564877900220ba423b878885d306e400382e905fe30143cb8083042a081c60943298652301c3c4432986521d545648779002211de1178781036e11dc6014c0786521d541b28007180a020c10a879905f2301a194cac90ef207ec194806d00950ca6020836515921de42b9890518121e441b6836b0f321e541948781045e306c3c48787181e029a60dc1b908be2b243bc8007045e243c3c48a190f0526765648779000e26720dcc01303720baa4cec99d014a1e244a886ab845e1e020dccac90ef20044040836507120df41c581b90f2a1e443cc878102e625e45f587550f261aac17d879686530db4194879897ab05943be4bcd800e039a5ddc4d317aa1e42564c007179917fe2ff8957808e1d522ffc9790b4f2b243c8411f83da00440db811e8653004c611411f8f0207dc3c181fd0f12306c1288bbb03fe1e64003811f0f2a0c9e2a38bbf0752104a08fc78103ee1e0c0ff8799093a1e3c0fe8789183609443bd824112ae1e4403980a9078a047c2d385ff06520c9c15e8a25184b1e34177879298371e040f88785000e07b45dd81fd0f12020c10f828897771e040fe878903da001c60d829303fe1e641c3878f07161e3415e838d0f2a07dc3c181fd0f1201cc054824104a21dec1e28bbb023d306e0ff84c30f31255e0ff8799000e0e044ab4b0f8a862c3a60cc54909de12825e7c0150d521e645e78c1097d3125c374879697cb0db41bb879112ca1e325edc36d040217c24a1cbdd0f111d1e23785608beb08242fa45ef88be17bc32acab30f0117be00384690f3206ce1c6817d8412020a006c7850f2e13443cc4007800e1e44006836b0caa1e52006c00d0eaa05f42f7400d8efa001c3c88979036600343c081610e8e2f6c3cb86550b161e540fe81f1082e1e244a1804b0af216bc0c984d5116d2f6e0be8bd18f1a2f3e17d879292f3025c3be41b382fa1e340d98beb0ea906ce4bc800d03661e024bcc79302fa1e340b082ef17a105f60038791001a1e040b08369179e1de40be87890efa07f404b89790eaa1e4c00184670f2e0c1c5e8c78b0042163a4bcc0070f220da45e7877902c200343c0877d012e05f43c481fd0be224444bc8792979f00343c083b30f2a06042df497986260c243cb89790f15001e003875515930c3c3c94007800e24fe3cb830d0f25001e0038047811e1df2003c93f001a1e040b08c090f1a119c00381fd008e1e224a1c17d0efa03c43bc493f8caa24ee3ca837518121e3232ac00d0f0205fc0c087790b7f08bc3c441a5812a) (ReplayFast.packedGroup 6 0x12ac327477b8122012a3bcc26515b51dce1b78a808ecb0cfc60a47638aba27e23aac3a30869120622284808cef021c4d440f981f219da3a2c01b17291cd609f8b64885b1564216470782ee23f232fc2610ec5185e1f38b368c2b0f9430a45eb8362067c2f541b987aa06e2152c03b11e5082e0448bb8829705ec059814b04150a8615082a50a610846188830b150506f610881bc8c270b4c4f5417d887205f4244861306f915ae1298af5162110661fa8bbc876f03742b5431d8a1e238c330865f0cd2177c30b8639075e0eb41db8b59083200a40b280ed0192025c2cd8970857f0c7c15f831c8d57124c52346999042145c40a456b84ea088c2b5446d895a11b2119c2230465069e2ae83e904ca27fc0d3467d87ce25d2335c2d11481195627f85308c63124c58345ff903a1fbc07887728bef101c2fb83dd07b205e42788550895312a42fbc52b183112a61ee83d9137613c427a8b0d0aa2283425445f58be6020c2038b928be7101426186448bdf12f44e245bf894e1284107c20f099116ee40687e101e21da2286c43906f9103e1c9850c851f08540c08547081e0a3c2a38181042a0e342098129052516ce0b2818e851f056c5c4828e881f0f941f4840e8b4303cc2d045a7887e05c419381db149911c62388b20827304cc09c817b07b1164e35b80c70d31163e4bd854c8b17109c18b857b86f60cea2b2c3711439138e0ad803502b1113e32c84e3089d136e12f81d10262071c57c449f816604d223ec03515f511ee01a806888ef129c0f4838714d911ce0e8825f03d111b61c984da879f12b4569437d85a62a7a181c26702b10a7e1ce88c283f714bc15741b982f62cc20d5c7350945069e2ae8265055d06965c688168333032c505417d85a60eb20b9c1d1094d05c619984a681bf0dac0ba85f881830254484409984ca0ac2023c0971359003601c8764800f13241c384a68007001c3c08ac90ef20034001804712261dfc6108c1c808f001c3c081990eaa00340018785014e07d40f780470f321e0c3c6893f037e2fc4243847b093e1e3a038c251144e04ec1f287b4800f1e1c5648199001a07f43c481f10f0a0a8c003806d846e08e428b810c800f000c00681f10f0a07f43c482a303fe1e640038b43117a08e42a18706808f00340f7878303ea1e640f888a90f010036006819900da000c05380470f1a2b243bc80790372069c3cc406d801a2b243bc800300f2001c0528be50f221e641b5806d0f2a1e0423b878680db011c3c6836b06da1e543cc847d0b75011e564877903320da41bb83750f2202643cc400d95921de40cc875503f62b243bc80030efa059404281990cfa1d52001c00300da1e440238ac90ef205c40b987890f2a266c5f34003801a011c06f878103e206942f881990eaa01b43c8857700e21e2c0018c2480e300845ef406d801a000c3c6804701be1e040f881990eaa069403685f10aee271c176878a80db01b4001878d06fa001c0418215128501b63cc80030f1a011c17b8bd2801b1e4c5648779000e249c3cc800d0f2a0dac1b887910f1e0304485400d924e1e645648779033200340368790801b06643aa807100061e3402380df0f020d9c3c7846d0ac1000e0018bd90ef9000e006800701d21de402380df0f0207c40cc8755034a000c3cc846906ee18c447f40038ef2000c3c8804701be1e040cc8755127e119c555866b013301b43ca400381be1e040cc8755008e07c41b481a50006117c04c879905ca17d40be8789042a06ac14f89ab0ef10a7e0b9891e84170f3c09a41ab81be1e041b481990eaa011c0f881a5001a001c2fc85730b4d05f606f878106d206643aa804703e20694006800717ba17e42b9804b01d608bc60540df808e037c109879917c6037c02382110f12084c3cc81ed034a06643aa84d10f2e0bdc181878d0f160ddc0108bdd0b1d037e00380df0f22242c3c781ab02fa1e320d5c0df0f22001c4b1417d81be1e44003817d12be1e520cbc33d064905f606f8791127e011c0cc8755000e020c1c0879908c607d45e4856481bf011c10b80df17c21e5a06fc0df0f1a011c10b800717e60a7c04140df88e6037a023c785008e1e5c0be81970f0211cc559419784161e444bc878502fa06ac003858b12aa15ec1b2838907161dfc3ca8799032e29c40ff89010b6623fa2c5c20b0f2225e43c2817d0356001c3c181f7121e16e4480858b01060d941c485930f2a16ce5e58a650ef1162e4bc8209040e1e643c4894317b515ee0ea87848417082c3c2417d808e24fc3c8857b000e25443c0878d0b7e05f43cc457b8f1a02042bd822106ca06ac02381990eaa16cc3c0877d011e24fc3c885bf0f320e342c58795122228a45f787888b7f07fc0cc875512f22b0a2c5c93f070e162c3c845b38a5e16465b8891303d115ee040874504420a9c3c3420b808e24fa0d5c0470f2e2f4402385910f0224fc22f800d000e17bc3ca81ab17d20ecc3bc8793077e038a0d5c79105ca011c3cb81990eaa0034003844b03561dfc22a831704161e1a0d5c197003e2f7c0d585b30af5164622f8ab2808f011c22f8655008e001c23284670f321e34102c2091281011e2f9879903321d5400380470f0217fc4aa80830f06255c103890f0f1224142b9804b01d62f342c840478be61e640cc8755000e2544102878d12261dfc02385be840b)) (q (ReplayFast.packedGroup 6 0x293e1998a4e95e30f343224a27850604ca4bcc557144e0ac249dc48713410e761ce857a9197155425e8ba512ae24ec0e589788cb30e6446546418c821962537c29f058226424ffc47d086d25e6201828892b327f42a4483f893a152a3b0c9f1027605ec2a7475b89461294223833a8e7f23145bc854c826f04dc0bc817b0a991cde203873e8e3f0cd42fbc4c3094112a62fb84a88e3326dc53780168e2f0e342df43b18a4a149c38d871f0c261c621bec3fd093227fc4bc8b0884d709ac139871685b30b6400b429185a60ec41be425584aa1a2c14840ef8ec203bc3ad47278e6e256238ac27504e61c5238ec08115e1118e2328463107d09ae38e826b0e4d2e5603c807b09912b4e1ba8ad2971b12343094733895a12ac399471b8a4a149c38d4b858662129a5bdc771103603c43f647b3870a19123c3c33113211d863c380f301e21eca077c0ef0ec124862ad892090df2dec232846710dd2dee41884631079001e00384a282af2dec0ab800696f726dc2514b658a86141a3d0c087011e1e82341cc1f0d05241648282ae90d71fac43e83b310d52d3e04881f10436172c2bb85b9169d000e00e801b00052d660478192890713d42788482911f151415847dd8fba225442c84d3111d2d4e1f28654966f09d456a444f8a161984331863f089d27ae1d783ad018a27aa598c01b13292c26278880293db2e343974053810e014a4d4c09716110b8622082e0929713cc4f6467d82f2252a2b5c25f13510cbe1f1832e8883110433e447788ee128a125c24b0ad501c60bc80708a37156428d4b27871a2efa58ec09517f9011e0b48046961305a45ce49ed89f22c245b5485b850e0a1404147dd90b61f724f5c2d113d5253e1d789ed0566253a58dc52d03c52c4e46282ae920b04444098c1e8d5b122c35648bd8aba10da44ec3ef172520661bf83811209204e08980b102211b7640c881307661f620e4c179117904ae12f801300162c6458981c90256020a13ec27d0db9120e241889c95f72bec0f14b0987fa20744014afd813e2bf2583c8fd025a158a582c2670ca91aa635489930a9119f616c8456853f2d844c884c30675078627f82db0cfa078414f4a8d80be0d7a01bc0370076057a219c48b0d950ffe03c8081074906fe1f083ff086506ae0df81aa93b3280454642df890e0b7c4ec8456960715841ae4afb95fa079a57cc3e10a612bd627a83d895b701dc58d4ad3811e2702564c7e901e21db2561c1e30fa2079a560c9ab02212aae0c080829373189c4dc4a2b8776155451588a7086d2a962568ba08b6b18ec45b86810b692a7e1fd833707b119e61c68bb08bc30fd42f086790c752a6629185d2951b02c42ed467989aa132c33c4a8b84be2d4a540c0b301a129c61f3843694df0ce42504a6580ce0fac0ad4a5b87e615c231ec13f0c790a3608b828c94a3157404c4a3389562b4a2dac4d10a710a3614685b50c79069e0d3876293d70fac4f544bf897e13040414a2b880610c2514c1211691289e0538b1e944b08f415a458d8802100c140858c9377099c4dd496d92da078a0acca0102b1270e5288083013e270a50ec76313f2100c4b0495f87fa257a4fcc3e913f1284e4db89d293ff0ff44f149f98aaa10da33dc393095a19ea4f5c26700ce0d840ae89dd86422c224e5c26507d627da4ddc06703d126b6255891c922b097c48a49a983a22c140b9499d933a09445ab499d866605c42528445131925ee4f18ac109ea25e61f1833302e22e141ee497591fa277400b495187c2254224cc3e107fa13d427783d9093225a24b8c9b709f5033e11480ce92df12f45ad496987fa284a4b2c3e30a61258e14284c50a95257e58684f107c22a624abc4bd14a925461fe885e91571494455494b84a204da39ec73d01c525262ae82650569250e55c846d07de12c432249418a4a2472444c0af111122361e1833a91130f0c08d4843911a210c2338888927f099c03381ea92771554593492782d2063a154c08f05512486281851c890b12f4242491f950a13d44f1425b83a6096a48ac1d113ce096427684f7030214c445e89d292270b6c22b490f8886067422c485b899e136442d49098f56051440d49058512191414942cd87a60e14166490184be0952479c8f30815131e2aa84c691ff13ec47ec3a9074e005a21ec031036210f45bb48f3882615542a54213833a00c45b881b704262d844b4484f89a2213a471c4d3110922a601881b091470fbc55c478d892a1e32448c6b90b7d217e2aa84308fff1e8c59a845a8fab05cc1c389d28fa300dc0d8416b8fa2058c0b587d48fa31ffc3e848578892073c251482184be07440f3481d82f2093c498480184ba09523f7c50f11462a32065c0cb02a91f7644884d110ad1ef600e808f01e601123dac1ef0be11e662ab827f01311e5e0e88b608f2b12b414647938a4a149c3794791895624523c7c17b026d13861c984e08f1b0b6c4d0478b85b60c9a3c4c38706751ae626089c4879329f458e4247822e0f2412345cd812a086c2e681928d2b031c34a469b8d36031c35c42c58312149c13582c484df062413747878f7a03bc3ee478590be213426988668dbf12ac36f41fd8e1e1ad40c486fe83f307f40fc88288f0702ec60f43b587ee0ed23c0c27511dd082e0b1820a8b43058c2d0477f83022fe2197c32f16f51df612f88008c9f) (q (ReplayFast.packedGroup 6 0x2dc455981e48cdf028c21b4207840e23b22a4c1bd164223b2220c4d910f50dd62958a3485c320c41ba8838833311040cc82e088b7102c2a442e194fa005c0d782e08887110c0d6845a899b148c48e866f099a2392350c3e315dd19e60c386a08cbf13f42a988b2800f10fc00341ab833a06aa0abc20302ad107620e81ea8b7f0ebc47888f886c3017c05342dd8a461b52031c2dd00c62932198c33106c107ee29581fa88f304fc49243978666239c1cb85bf09ea2d5c4f1817b08f1192625f84a28c8b073c15345c187d2259a276c71709410d7e246835e88d3099c2e2436380ce099c1f589bb127e282c0ad81cb039e26c40598a3d14c20d8a1afc32d00ce099c4eb42a787ca189c4ba42a5873e23da06ac48d01a904ee2788a9e81ab0cb423480d507d609942ab8add11ae13b415288af116a019c5058b8901660a9c09d82b0854f27c4542854713c50a962ab827f16722c3433c854a854302cc396413b95ba15342a5817b0412258409d83d506bd068624b875281ab11a4196806707d62e240d084e901aa17041508a48842312bc15241a1865a11a403383eb1712099422580d502f217045248a11137608744ad8037036206845da41059452208206ac32d08d21424225806714160a5409e80d501d6041410882a70e5e0c1c1868a82854f03ac03383eb027a042432282a70e8624b43a44645949224fc0e789cc820b03ac082887f103621943d5810702ce265400d8770820b03ac08281091046222c3d6877702ce2cc206aca0b00ce0fac5c480b304ca0a5409e85c50e5a03545008b6f047a26ec3bc8361150600640e5890b02c2191418689ed102d191640d8b7b132a1eaa2c6c18102f226e22bdc0cd15391306199805d80ba0e7c54a44bb87d60ccc09183dc88a3114410e8a1c895f005456f4469804a06a450d44518ec629444a887990b19113e257865e883b26142e2437d8da62eaa1a4c88708d2210219acba316e21202196c48d09820d2419a84ab065a114219ac33509820d2425d84ab0c16142c33486390cc20df4255844f0f220b4437a86ef11ce06241c7841c897712ec357432d8352019612f81d108e6019402f828d16222c64345885b0da60cb425240c384be07445518473051a01945888b190e3a030a12ac1d104a912be0e98b18866b12342bd432f888a0f8c07f84af06660cbc35c89c502e2073c00b8335097e2ba4546457b84c613042ab8bd509820d24255844f05a215ec305c793123915ee2ab82630666259452684e709d2017c25381cb0be913065198349098212ac07f89410e19130637d84bb8a4e26b2257c06505ba293207fc33302e615ac27a80fe84f707444e887d5142209ea1a4c44b0691111e0e88b5b098209521fdc01302690d263618a05095e0cdc0d48450866f0cdc5dd84470e050cde5dd8025088e0cdc38781fd176e143a19bc3491776009422384ad0e260cdc2548b8e866f2eec223891d0a4a149c38586f7129611cc5d789e713a22a8c061800b02f204d45cb87d507f60cdc57a44a992de232a223cb8d0d850f3e4a087008763101419b84a8866b002c583431b888e1c7a0dfc55d037d0a362238b8483ff149c146414f8a4e182a07fc99d12f5030e04e8bb2804b0ec41e7802517762e94368877905061b4a012c3cf0762030c2ab8025050629545cf8b48804b0f3c2ab8bbb174a1b441d8873701860a8c1408283027a142424b81bd104e20ec40d8b4906ca22140ff853301fe0e144b08389094a21e45b381d7012e12ec3d58649004a2a4a07fc365110a07fc2998883183205a4213837b16ce21e425d80971471030e5dd83cf174a1b441d887370a121de458f8bbb01862604584849681870994284855717761de40f58b1f00c20cd41c28389094213d427b84e9088e26dc46b82e3029e054c15a80c3047a040c07f831a866b018442b82650a12155c3228c1909e213cc273833511ae005c171814f02a60ad42bd80c301fe08f24c0cb4b0802139c3224737879e0ec45dd8ba50da20a041f2877911ae139c2fa43b18a120f3c5dd8ba50da2155c04c821d043e2f2c4c084bd0da61cdc1d886df12351cde39b84f10be926062ab8099043e09945e9854b0a9e139c277850511d212842518497084e06e45c1838503ae05541d282af13020c625d2c5090dd22e9425e82e9888a0ba2368c3cf17761b7c5eb891d0a4e1b425ebc2630aae2f5613f8bd097a7098c2ab854f0802100c5d44bd183a21df455b4bcf84fe09745e6c55705612f2e55184730ef20184514827b0faa13dc4db812513cd0f3e1e786ce976f19a431c879e879f2eec2848a0714660f3a514c1d10ad62edc545838714512ed60e889d3178e12fc00347058f221bc235ec4b30e090f3e5dd8a0517760f3c381469d8d3a23e435e4b53842a0ac2531cbb514c51ffe1338b52890b1c443ff446f887e11bc2424bbb9776142c33085df064e2f2616883ac89c312b427046d58a4e1b5223bc25f03a211da2e6c1f3052e17325e1c52f03d52efe5d7803908e52ef60bd808288df11bc21389e495f3157457c4bbb890e2ab25dcc97711ba079a5d8c38106fe153a5d2c48709022e3a2bdc4270af60c62369c4c50986020a368c6d3171a1b425cecb710fc92bc655980988dbf12b436f45ef8a0a12f457885ee9613155c28284bd0bde255c2a583850506102a578caf111ad) (ReplayFast.packedGroup 6 0x1da4029883510620da404280211382011422f85730aee179c269883d131a20b40b38bfb0eca12d441442cb901a0ddc3b441ef80a620d417d883b03de1e9404e825189b220aa0f7c74f00f601bc17d883b05de20bc0298835068a07bc41580a10ed20b34267883d04a22cb42a088b884a320bc0298835068a014403780850e9e0b2c128883306ce0e5420a84bd15b50b3640686090c0e15dc2c08671101d09461e982cd118623620f7c053106a0bec070406f80a620d441c806f082e2032070c4d9107501be41c806f106203843d2880d00a620d41b5808502d207bc02385f10c0a02e41ca8769068a0284417882b09b20c2c41d41ef864a014c41a836b06e61da4050882b03e607bc41688290972181c2fd849d10660af41a0856506460ecc40283c30fc2094438344b980a620d40428395068212d624e883286e705a419284b100a620d41b5808500f61d4405c86090c5a0e5419e8341068e0d14419882f14d612741e181f90ba60fe205cc04100ee02e2192c053106a0dac042837310660af41a083950c0e17ec1924373907a193441580a1096a0dca05cc577017112d6326882b101a05a4050876900a620d41b5808500f612d425c86fb105e1d1c304862d072a0fe419e83c314d51d1e03b8577076619dc3f080eb0f210dce4068053106a01dc023857306e5193602984d310690386037883110720384326467d89a620f2326c83301361da40298835107219f4326882e8cfb0dac010833f128d193604e882b00a620d426c864d107518be24e883c81c320340b4809d1056014c41a836b010a038426c84d3107620f424e88290f6a19f4488862e8cfb0adc417864d860e20da317c053106a027441584d3107a0dac0428395067a20340b4809b0ed201ec03b864d0766117c3f0849d172a20a42998b9b0c5e0fe41e18b91067503864068053106a221c04e867c80df20e443280e1106601bc3d2809d0e8e20aa037c83910ca0384419806f0ed2028433ec82b03ea07bc41e849d105101be0378085101a19f43df80f3028a1d164c786768cfb014c41a836b010a19c42be85dd10b519c602080770ce219da070c053106a0dac03b887b0c12181c2bb85fb0b020384415809d01421e94406876906822a443be86768ce303ac33885ba81c3014c41a81f303de20b441480e10f4a19f4417874505e61da233ecaa713160f0c1e2813d0cfa2012070c09b0ed220343bd87bd01d616ec07087be90f7014c41a8085072a0d0419f87a5105e027443d882a90cb014c41a883910ca1e9404d809d0ed220ac44d84d90e8e20ec41982f10dea20ba44dc80d00a620d4443c0470c091d1e029883509a6136441e874710752196432880c90f71364178883a90cb014c41a883906d6011c0298835010a181442dc395068a20bc420c2ef106d1e663df842b10650bb64028a730fc1040608087e080a7027c05187a50ed20bb433b8053106d10ae09e8141100a02cc215405380a620f4406809f0f4a209c42087bf05ea1e62420c5750b022722413c16902ce20e43bf882c8f3320c42bc85af05da014c41e880d013e1e94052882b010a01dc3cc836f05c220cc211877f037220b44028297135d1e662b98b1d105a1dfc41c83b30fc203f433842ed8146015e3b4880d00ee015a029c0a30ed2027c3d2801b101a0214176883900a601141bbc0eb0b7603cc49b87be80a70e64418837705da20e4052882b03ea2034042857300a617e40b1880487330bd441b42ed901a05a404f87a501461da41bc80a510560bb44178a690aee271a1b9c769101a02e633b805781d61e62029c5750b0215cc176882f014a20ac0fa80a30ed2027c3d2801b101a02141b985f902ca1f8402b8343106602e409e805286e701dc03c837706e620c44198a5f07aa0e6446c42ed85da20c41bb80a5105607d40518769013e1e9400d880d010a01dc4138a690aee241c3de877d81d61df42dd4827901a058c0b288051047283c3f0480f95221efa3eac80d0ed21e662dd879181e61df633887be8c8b243c44d429984e612cc14c456b825207442b545c5824e0ea45ab433184ce07ac0f180610c890c9e281851885b3286455d88f283330fac0338267087e066421f8ad704ce282c53280b3066226ec19381cf05b10cc622a83310e25066622c81990b89080e1018afa8ad7245455f424b84c627440e88a8b0ad61df414684f304b228441c38b931172092a3c3c26303a22a2c2b5877d159e0e1c5ca88b915f51de60e880068c6308d43184763811e240a3a9c3b910bd1d262ef862313d51d0e1ea89fc851f233c147473787861022397c26509fe155c4564375877a0dd445e472d8ab22d1a223c503144505760ed815c84f710fc56b825f03a2274c0b9878716322c445d6827b088d11de21f81c703a20c9c23b8171177d1c7e13f825d038e2f4238bcb43133d1c4e0d781ad002d000e00180448e1f025c1ca8193095a086445b470d86de17c204cc55b01311c06296892312aa07a2320c4ab0c81041612f855704fe04145e8453787ea277c59f86810d0e177c31c8b25075d095612f84ff01fe10fc3cb81d115ae0a3458c8b11042a279c5e38255113e14da37dc3451176199237ac367067e1972127c24f142d1bbe0108045174e023c40743ab8756234a1a6c34d0a610b2616486a88dab2bb447684030da51b46040894c8d73))))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa025c27103f22e040a081d70f49007e01e880d01fa1f840b281070ed220d404b8369076620e402583070152201405b85830b4617c405f882b003e1e9400d814100aa0d1c5c58a1f115502fe02980c103e620f44cd882c803f00f40838769101a03f43f08165106a025c1d9883900960c1c0548805015e20ec16880570ea224f42b985ed03ba209400f80bf10660d4c1608aad14b902fe15e8b7d142a118411284e4816f1da402b8586815320ec3b48057037205ec419858700a61c340f68083071a0212025c03d01fa1f844068835020e1da41d9883906d20b9404b805700a61d44417831900422e9c15b89c1090e15d42bb8581137a1e940258805028e052c0dc835b08f5012e0b28097015e0024112843b0cae11ac2e78bdb046100f641a8053017e00f4069404380a60cf41a2847b0f4900f602b803d105e0104406813d134e1e940a3880502c6010a01ec80d007a012c3db87e080970bbc41883090ed20c1c04b805707660f0441c88e1009610241e18165027a16945c582a1100900f6177883106120c1c01e880d012e014c0688a81015202dc058880502d61f841d983c11072238420483c3019e169408d81410f4a273c1a98562819f1da402b804b8af2012a021c09700ae014c3b48021174e010c2b98579052a16bc0c783910bf207b410c8221105502fe48687688173122424586a4813b014c1bd83a480af015c4064085899e20f202cca010fc1015e075805300ae1da402c87e101da24343df406f80a6013a02cc0eb1402015c3b480eb00a60164037883680e3014c037c9a3061220bc40287bf027e24d441c830f05fa20d41708097082e038c4bb87a480b3015c3b4805312b9015e02080f30f7e24bc2dd405380ee01643d2809b019e01643d2809b0ed202744158057107220340b48053106a105c038836b00de021403b893d0b9a15cc2bc882d0b5e093c0c988050432230202cc057107220340298835082e0dac04280b9072a181c2c08059017e1efc406807100ee04f40a080e08173014c41a8345017220ba05fc053106a015c41c880d082e0dac0428023028a038c41780b90b12015205cc07100a620d403d833d068229ac4194071878601c405c8805017e1e940a0880c817f01bc1e180b9100a01c409e880d027e1efc05a8bc4817301c409e8053106a015c41c836b00de01dc05f881d026620b41298175105202e43d2809b013a1da4415880d1736105c14b85af16b2033e07587d4817301bc038813d103a20b405f80770266094c4148057107205d4029883506d60214067882b014220343b480b917f5033e0378071027a02fc03b813304a6207441681f900ae20e40ba8053106a021406f8769101a105c06b8297028a064c3df80eb005e033a06fc053106a015c41c836b00361a4a038c80d00e21e94029883500ae20e41b5806f010a105c06f882d0f061f84071882f00ae20e41d988411061038e1a285891315037e02b883902d2014c41a841700e21e94037808500ee035c0c789a901d60a5c41580a10b7602ec07140d780ae20e40b48053106a105c1b580850b5216c431585dd07f20e5429a8341107a20cc24e81f90bf101c6029883500ae20e40378085013a20ac40680710f0620b414b81f31352037c2d4407180a620d402b8839101a105c04d80850fc216ec2d985ad0aee0b3202bc06f00a620d4042880d06e601c441780d70ed2015c37780210ae615d42bc859f0b0216bc0f78805031a262c021818f0f4a105404e88d910560f0c14b811b105a02bc126418d831a1e9440681ef100a04fc3df806f016a06445e241ef80e220bc02980d700ae1da437785730bce0644037883500ee02fc09a8ac706490636038882f00a6035c02b87690dde15cc2f38191101a01bc41a8077028207bc4028833017e04d41e18aa681af0644406806f01361e940c68141028a20143df80bf005e035a0c6c071105e014c41a809b0f4a0284415819100de20341b9898b0afe167c269883d031a1e0c40e83290fc22224402418d80a620d404d87a500e220bc4c585850b5e0284415806f101a0dcc27b84f3010a01dc3a7882d052e01340c6873d01ba1f82147c2fd1061064609e8071105e014c41a81910ed2015c4d3805b0f49064609e8071105e01bc406837300a620d404280a1013620ac3d28027068a262c2c285af09a620f4147882d052e07cc0c883910acd01c6038876906ef0c2441b437382ce0594416824d8f061f82038c071106d07be0a281ee823b1684402407180de010440682ef1062047404e882b06e61f840b28053106a0da40428057127a15dc3da882909f201dc1bb882d018220f41268b27017e03640384377808220341778831023a02744158053106a0da402b8b1d0ae60b321b9c06f00ee02ec074432587862a9c41942cd927a1da2165c367106507be21587be80df01bc41b40e1893e2012037c053106a01bc050882b06260382037c2cd03de20c4037880d023b1e943b4801b00a620d41b480850172029c16585830b4616b42fe8609042e19dc2b989bd105e04741ca820b067a0d04191c805170e20ca08ec053106a0da4042841511b20f0c1918341068e20cc1ea88050282058c0c6811d0bf209b45684323810a01dc54880550ee61e62166c06f03de026c16582cd105e02744158053106a1364183883a859b203404e882b0136) (ReplayFast.packedGroup 6 0x26fc03488050ed2002c5d389c1026a15cc1e1862b09660fe2007c00f101a20dc00487bf004220c42138a5f07860bf440285a10ed1008600788370e9e00843b489bf04ce00d4212841f0a6100d60108769137e04f4011883506d2003c406809700121efc0dc8805060602b41f2840b030220b40b68829093a075c0434021801e203400487bf004210540dc85991009008602b8023106a00344178ba70af216bc1b4800f101a025c41b80090f7e014c023808303da008440281b907aa1d0c212841300260b3c36989d30ec100860b1813f0ec5003e4068023106a025c006882f00121efc02b805310720dac0b4841700aa063c0c9813d027e0a544df8069100a1da40078ba7067615cc1e1862b07f214cc01080a91061008641a800d105e20dc010803502f204bc135882c80ab0034417883700ae16b42bb8ba70ed20a3c02b800d105e16b42bb8ba70ed220e44068039906e002402c8055076601c43f04023901a20dc17a8072801b00243df800d0f4a00e40118002807320dc1778092801b0b041a9803905c600e4029835300d201bc53683e5001901be41b8307060220d441d83870109003641b830700a60d4c53e800d007201a4536812700dd021e33e882a80df0024181400587120b1c213833d00121efc0298993010e011c0bd81810b5616a42d88805101a20b42c085dd027e01bc0028835105212741ca836d1079021e22280830816104c3248a19098d00ae00487bf02ee04744064023828a2032001c837106a023400487bf0046015c05f8769000620cc4958a1e800702fc3b48835011a00240288057000615cc2cf880d106a015c00487bf004602741a380ab05a2021c0158839082a06e45808735100902fe18480ab906a20bc4c585830b36015c4d3876900121efc0118837019200243df80ab015a0bb2049c34b00e62032043c0090f7e051420b802a80e701cc187876880e701cc41880090f7e023c04385790b5e024c09e81450f4a2d8c1ea883901530ecc411409386f6014c1d28057082a108c0c781691071021e04780090f7e007402b804480e700243df8057061e1da400e808f0b6e0c3c3b4808f00121efc4028163027e0e3c1908057031e27842d0406f80121efc19e834f15221e9202cc3b300b201561d98101106d008601082f3004220d43b4809300121efc00e805705e20bbc022883b0af216bc02a805309b2133c41582051079015620a842f008f00243df805702fe05ec3f0880d100a04fc2d94021882a20d400487bf00ae20bc41b804702c20bf43b48ba7012615e42d782fb00420dac41c817b101a201409f818e804320ec02b88350ed22e9c2be85dd082a0124419865d09b20cf44158021084d00d602b8053009220cc2b082fb006a20ea023c837105e105441a80090f7e015c029880d012e0bf43b48ba7009215cc2bc88330b5e0e0c04183bb03da039c3f085b3027e201401d8047107101265d389450de900ee1c4856107aa0bec2408412806b133c25f883c804306fc4914009906e002401083bb01a50086004841500ae04f401d87a5006a051c406880502c601244178021106a025c0c785ad0aee2e9c3b48837020e01ba010c049105e00ec3d2880d028e20140b18009027a105402b80550ed20084154404980761e940a8800900921d3c2148836809300ec3d2880d028e20140b1813d0012105402b8835012e063c2d6857706ee0b32021c33d06a60b2c1ca403b801204f420a803b105e010c3b4880d009220d4015c08700ae19dc0158579107216bc4934049807600f4417404380760ddc417403b815204f40048415106e010c3f0803b061e0bf441a883106d2038a01dc13d082a015c3b4880d007616ca021c837001204f420a805700a602c407e8935107225743b4880d02d21d1201dc5ad0aee19da004c0570012010c417803b009204f4039833d069e1e94013809d015f01543b440a98112203204ec677010e2692039c009013a00ea024c03b0012014c024834f08f5012602487690012015618788368093002401d837b0f4a015c02983a5067a24a201dc043105e00240298833009202c44ae8769106e0c3407e883b00e6034401a803b00aa1e92039c043105e014c024895d0ed200844198057027a01cc3d28677010e0d0c4d24073809220dc05880fd126a20e4419800900ae0d640a3880507ba0f1434840498fc220cc024883680ab20942268a7e8093002417a88310766012441c404b86fe0084418805700a6023c0b28b81127227042b9886f0b3e17e43bf81ed105a020c136817b02322012024c00906fe0bd4418836f008620bc187876900420ae402980490ae6179c0cb83a480931da402b80488087002401ec301106d002600488368057025c02b801b0cee15d42bc85810b5e015450f820b067a0c8a00fc09700ae161c3044009906a015c01e810701fa20343b487e1003e20c417782fb105e20ec5d385730bce010c41c802b100a0024128404380ae2e9c2be85dd0af216bc04b841706d616cc32e813d008500ae1c481b902f626d4419400980ae2e9c2ba85e90ae600844188165012e014c3a78751015e012c02385f910720db41b3883d1066266c23a82c7105a08b40398009032a005c01d80cd104a010c015407385762342025c057174e15f42ee85790b5e00840b280530ea207b4039804b105a1c3c20b88390712)) (q (ReplayFast.packedGroup 6 0x8c36140d18a4610e41118b370cae1a02067c55b117e125436440cd8ab622fc218842f0a5e0c44482406f80de032649086ca80df01bc45286ce80df03240d380c50d4e031c3468113021e01bc50783e7137e176a064c0c509661b1c29b83f50d1a2cfc06d810e817f1d7c3f282f308ce1fd205cc0b90d46123437540b78412081a05ac39314ed02c61fa85230cf602c405f80b707ea02d40678ad901a2033406440d18a66148c20a839705a21a8439484ab13dd033e56c80b7027a0cbc05a84930a06111405f80cf022e2d5433f86250962186c23f82e50769033e1fa80cf0e4a09d4318867913f5033e2558418819b02c405f85230c4624645aa8738816b02dc05880b50dd602fc09e83f5065e032405a85230c4624645aa873a817f02dc3c680b715ca02d405886ea816f02fc05b813d07ea148c05880cd0f021a0434389190c721cc4318869c819b09041fa80cd0e2a23ba066c5230d021a2448c85e504de1c8205fc0b707ea02c405f80cd15b21c8a066c4951192183434f40b7816a02dc05886eb017f0fd405f80c98d021e0205fc5df0cd60eb205bc0b50e66106205ac3f50a46178426640b196461a0434385d70bbe18e41fa83af0c7a106a003c43f0946001c5ca8202815f04941468a67136e2c640e484a2815b140c59d40ab88f22cba02ac27b01260152054c0c70d4d02760d2868c812f0ee459540938aae1c7a047c23506e902362388644810f2abc35c4071816201c2042c0b50f4501ce237848080e31a0c48b406f8ab2280c1de8b7308620c44393406b93e6146a02cc24b0f0d015e08b83cb049101560cc825480a70b5c520404b89fe235a007c02b08ed0026004855507fa255a004c00907722542004c95107760024590805480132c544a8830d009608ec0018b15001225441fe83e100ae0c0418782f5001e26843ae805902f201ac181805280d71f343e587570f861f143dc80b915a501660c1812300a61ebc11787c080af2c5445384c500a9002600480d30776254202ac3fd009612642aa89690a9e13c45b58a0d094500262aa83e1001213c45b5814915b900261fe85550a9a012c00481790252163a004c55507fa1534025861513120f841fe85551412002458a83e107fa0f7448585550a9a099c2c640538d360cb434b404b87c20ff42aa895f00a6012c02a83d904c614c4273800912d217d424e821f162a027c0f3404b87fa11445a880530246012c14082630aaa257c02b89c31692252408480d9047a15541f084fd0839015e1f0813b1031015627883a9144e1532029c55507c22dac27588d4809715545288bb1169101263698a12808f123c19340458a4a18ea021c8c5056100f652c84588077245c0ac4039897e2d6a01ac4ff14a500ae21f8173035a06bc0988339002d008e1f7842c804312ac364401f87ca15aa007ca0116f22ca41ed400d87ce0fa419b400987fa25a410a8802800b05541f64003901a00340048835082e00144198057001e20c4001882f00921da417e8836801f003c4178003800620da007c005106600340048835082e015c02480210ed1000e00480030f4a003441a8417012e05a402b8053061202dc2d68609001e063a004c00d02d2001441980090f7e015c01e882f0052007c41b830f05ea1da4418808f008a15dc386401f803e02ba010c0390019007e035803d105e0014419800d06e2015c1cc883113820ecc41b87e1061a007c010883b1056047c4374021800a20cc0bb8b690055007e02981f303ea20b44b9883c801f04f402189ce801b20dc0068838800700243df81450005003600680051066003c41882bd06de00243df805700a60c041848307106a1da441d8097003a011405b85730b4617b4173886f133620b40b38b1d17f620a455d817b02fe20143f0813f056617545c0400d800a20cc007883106de00243df805700a620bc006837f061e0c343b4883b011e270449c886f0ae6209c2fc81ed010605ec0bf88050fc204fc025400d905e0014419800f10620af41b78057106a0cfc00f83130019007e4178835106220ec00f880502f6014c26c84cf105606cc41e401f800a20cc41a833f00121efc014836f027e000c3d2801f104a113416a401f89b20774415400f800a20cc02b82ef105e0ae417a883506ce0cfc17e800d8ed22e9c54d8572800b00243df8837101a00143d2814500060bd400287a5101a00243df8145000600344178029106e015c039833d061e02743b44005801e0d3c41a880d000a20e420b836b004220c404b833d106e0e5417e801f0ed100160108831101a003c1a78835012e20dc00487bf00460bf417d8561100a1da42d083c3000a10542408408804705ec01d402180121efc4068035100a04fc0b180ad00460084007834f106a0034417805700a6011c0f68083030220b4100862f03f1011e1b48097005217e42cb80c8806b008c0078355106e1d3c01a814d0a6210940dc40358042014c011817b01060f54563878f02560a142094023801e0d3c41a8369101a025c19e80090f7e015c41c805502d2105c0c78395027e007c40280590ed10086007834f106a203404b80090f7e015c1c2832b107201540b48417031e04f409f880507662b8c3f0400f901a003441780090f7e015c0298023106a025c007807f06ca0e0c1c28387106220e402a883d02d2105c0c7813d027e) (ReplayFast.packedGroup 6 0x98c08c84a106422bcc3634085811613bc5dd802504c6046425081db035a012c22b863506a204541f685090196021208ac025022a1b1432186c6823f18841e3411d80fe0df208dc487122504662a18bcc822f056c52b815e81ab155c369837d08b5033e2a6838d0a95022e01286c50a4a022a064c20916a500f65a4821f08062e4a012c03d01aa009437b85270117008448d408584ca155c5124051864206e40ad80510d8e276c381402584ba09fc0128b0d080e10142ab8b4914f100f601e8487010900f62ab8263022e032401e80090096033c0818109011614445dd86c70cd218e4333856d087e06bc0d6811912861b0a08cc54309421c641e88ae6819f155c3ff826315420a0c08c85430762033a08cc2630aae17cc067cb490569022e16d85a6807b2eec01e848700121444333856d0cc61b1c04589e909c2149c10b8bcf0d7d022e01e84550b4e1b0a01ec03d010b0cd4219403d955a10fc06484ff0aae098c02580cf14fa17bc00781ab023207540ed81cb056210fc01e88fd0aae13fc4748283010a202c1e88931161e2792042c8590f5a022c42281f1087e00f447e8aad0aae13fc4748295010a23fc5878545112a224c1bc816f11f502163d680eb09e602142fa87cf009a050c370411989fe17bc556843f0aae06ac42280cf019223a4075811901ca098c14a885903ce2bec57e89bf00f61ddc5a7845f057d04661318557022f00942a68405080e2ea2064c55709fe23a400485090782034c28480c9047a1f22064c117019213fc2f7859309221a3406386b28193149c00780c8822f2eec27f8557149e2592087c10f1085044e21f81310791043e2318348820f0984227410587e229da080c4ad123500d61f3803481fb06bc5dd40e189fe1212051ca1909461d6c27488b28113100416c406f8a02100c21782370a2e01aa02cc27f01c225bc02c403394c60cea00cc019006601bc07e8a0680df25dc13182b5055601bc0f3855700f201dc0e882928067040422f897704c60a5440d87ab011200cc10f80a3056a214c0f581e710f2155c2ae821309a6000c44281f1093a086c43985c715b60714441403392ee1eac019804f10d200bc3e689c910fe160c18782fd122221e4332886c82031a344bb82950202206c3d58105043e013c005802f0f9a03b448489c910fe1fb42c2830f126a16bc43c89a9110504160808263056a214c037855701462e5447188788203006413186e901fa0ad4037855701462e5408040fd843e2374019845c8033098c470855b148a291c2778019056a0abc13480fd1192191c46e84590d1a1b24244810481fb232400083b904c6156c58982af04d20ad400c8a4711c203f4082868c81fb2acc00184650d1a12242ff80fd0d91041637686e501ba183a080c10108822152080c4cf109d0066131855b11922c4c3f68295056a206c10f8165020225dc02787ab003200bc3e680ed152d04062ad826311922c4c5bd868c81fb260c10a87790b7903ee1068ac081cb0a0c10f8b1f0da6128c25284ef0f65009628284330012139c067850f004a1b1c333856d0aae0394258846d0d85009627380cf004a03542ab850509e602fc40081d5056102fe36f80bf0a4e1bda072c54f13ca0f3429840e386fe2ef2070c27f04ca155c08281d1156e2a2c02d825902f61b4a061c5070da62d940c1406580ca030a02ac00f09b5014e23b813100a61c4a003c1d100aa001a06fc49508ad036e4f381d10452096414380488073016c0308067003e048409281d1154600e400a89b702ad03661dc800081af0efc00040d1891a184c1af85110cc21c141af832d01aa112c00f86df079d00de42b826707ca0cc401b82a6819f0f8c46b40cd96320fec12c4047926607aa00ac015008d02fe5c7891c808f112402340958362068c023c1cf008d023e00b8b110399011e2518789094d010e0ce87d0804f0bdc581402389fa1404164401b8712264c249865280030004353801b004608d434680010152034c34680cd0d8d006e01182350d1a000405480d30ab61a9c06e860d0f620fbc07280e713b210c4005807707ce01a2000c55b0002011c4e58023046a1a3436580dd011e125428c84ef00361fec01387e50f62119c2328aeb0fea1ff41c58652804f1fec3ed80f3017e115a00dc265004608d42ad80e501ce00ec021801300ee01fc1f482eb145a0c52000c9cb0d86272c1328023046a156c00088c5141e03ec07280e716f2010c0aa80130c4e01f403f8aed03ae0cec4cc4001819e04f40118235052a035c15180010fbe03644bb80d080030a540118235019e0a8c3ed87e7012a00044be80d080031f9c09e807900b61e6c06c87df0ca21f940f885c904360004013801b0b961fc43af85b9061606d405f87fa81b31e6c3f381a90ce62e740f240d78d92026410f80cf004608d4068803305a61fc2068c023046a1a343ac80cf139609942ad84fd13ee23a45758a5d02a61fc43cd83430b161fda067c023046a037434640cd830e1eea064c6950d5d023e0de8af080df25dc4be81ea80472294367855b117e1254011868d0192033c36480c9019a29ec342856d096601bc2ad88bf090e12ac32784dd071e085c04782ad0d8e09a430840cf84ba1b2406886be819b0fbc1fa80cd0d8d008e06780c9087201bc2ad88bf090e229406e86cf09660a4429b86c7167e))) (q (q (ReplayFast.packedGroup 6 0xac2f7406380562d32030c02b13a901760158a5280b700ac4c24059805614c202ac02b09f501463cb86be80970f8c362404980562d2a007c0ff001d011604682e8803f112400881d3044e007c0b88af6807b042c4bb40378716261a015c02b09fa1b32015c4ff004b03443644021818e16fa003c25f038e001a00cc25f000d001600c86c9000a0cb200cc00d00421afc3608019000a1b1c2f181890d4d00860e88b6109fe001400c800d177603f412a802b04be0fb4298853f019a01dc4918afa803f089c12d4005800a098409e800d0a12071c00f81d112de005441081e91462125c5c782390d1e12bc558884b0f56000c0fb819b0a521dc40188095015e023a00ac26100b6018406d812502420122002c267002a00dc01280d1001a0084002803d008a2e8c06880be808b189c1f2849d0396073c2a88719051205e4271403d801a18a427a803d094d00de012801901a2008400a83e50a1e1984300826700a200dc29e801507ca01144bf8530808b0344010800d007900de0688021001a00dc01ec1c1007900de00c80d10042005428786610c0200941f2826700a21292012c015000a0ccc2e28025098200dc25084f509ee13a40318970806f101420384c501050096199891f097601743694021802a0064002843f09fe0f9413387ff01fa2eec0d682a711fe14f41158b6113ca06e4388815c802b00940cc855f004a066400a8021036e01cc219860a804b034438d891b1476034436f87490e15008626280210102215c0e58a4b0eb62a0c57089ba804301f400c83ff07d600842968067022d008603c8081098a01f400280a30a9500660028019004a15541f488b1001a12a45828509004208fc0d040258aaa0fa4458800d09522c142848021047e02e439f80dd0e9500861f48555001228ac30b8081098a072c3ad40198032003428484a90dd20cb400485090a16198c3858aa500421c0a00cc0190a1619845dd802503c2157a012c009008a1b1200cc005087e038400685090aaa08e42548bbb0012121c08d893b0d5a044c537813703b61e72002c005001200dc01280190abe1e4c48d403d8dfe174437b4037804a001400485050a0200dc010c6e900420d7c285870b0cc62e8201bc00503c21e2a014c1d916c1009e1f488b0800b009406880050a0a009c28786670cd215b431c8029171e1b1c381846d09c22ae43cf84b1042e0fbc1f881fd006e1b12014c0250a1e198401384f30d8612b431d852700aa1afa013c025004e143c331802900422e843624029804a143c33085df17921b1c0128027067a034449d850b0cc2177c31183af075a00a43628b99112e0e4416a401989de13cc00c402789de13c4542854113c5009628086cc803327442a189d2801b0064013808b000a00d4012804b001a155c1318509007a08f43aa8435071e0e6c58f82b10a9e085c0ea84b114de24ec3b384de807b022c0258005001a155c13182af01960ad2013c08b087e012c002800d04c613fc2ab8401080610345a489790562076c2a384a28033022c002804b0aae098c01e80190802100c20f8b49111e009a01ec311060a268200cc509085e10d4189823d0031009e0458005012610fc01a826309fe00942ab8071007a00cc4f282b10a8e10ba002c0c3000a084c0138487090210ca013c50f0cd218e4333856d0cc2188c2ef86c7004e01640128943019e021435786f301560eba042c0250116012c36380270a1e199c2b686690c72250c06783ed05b6088c045804b087e009436380270a1e199c2b686690c72250c06783ed0cc2175c0d680050aae2ddc18886c5010a28444c8811d0642227408f40cf8116009414a813d0e5e2c5c18e40858382076c122835d04d220fa002c005010a030c065c1d501c9030e5dd808a810b022c5dd808b000a0a0c013804b004a021421f83ed01aa0e7c1b040858116155c397850904c60ad411e81af035a0014141802700b213fc012843f00e22c7c02d8979071e1b1c362808505be2e62042c0cb142e1b8a038c4c3063625642fb40058aae098c15880270aae1534067808b00960094284840b00e207ec0bd823d0212021416d8bbb03ba0012042c08b1776022c2ab8027004a0754362893b0a221984311854d07de264419083c680e3009c2ab854d019e0164045804b09fe0094284840b03f605fc11e810d00e20b0c5dd84ff08a61c443894071804e00942ab85090116012c0fd823d0a9a033c205817f021a110c0138059011613fc21f8bbb01fa1c440ea801714c62642013c059010a0094045850509de045422b8bbb03ba075402582630186040c383807102aa0fb4013811904860394550411984c6022c27f855702460c5a081c08b0aae021410f821d022a0094362893b02060a8c28886610c460462091c34d132104662778bbb03aa04642a084a28233153c2618083030627744c841038116155c042821f09de2eec0ea81dd022a115c061810304c62a84482854505fe21aa081c08b0aae2eec1318509047a2ee458988490fd62a843b78817034a1ea40b28543163e19dc3d0888106ca15dc0e140c38a120f0404585090a0a13bc08a80250d8a24ec042821f1776075413184a301ca26442a08aa10642144408186610c06030a08ac08b177602140ea802505ae0b6c14f408584c6155c158808509de150c2514085804a13bc04286c5090e) (ReplayFast.packedGroup 6 0x2fe0008700817b1cb400240b980021b4205bc65f000902d6000827c8167000449140b1888e0012032c00100c902be00083628157000438e40a98f1a0012053c00103f902960008aa8814700040c2409f80022db204ccb750009025e4528004812b00045a1408d8e560012045cb3d0009022657f8004810b14840024081918e001203cc3bf000901d61dc800480e30ef4002406d8a260012030c5590009017e281800480bb000436c405980021bf2029c001051501460008220808b124c002404180021b5a01ec0010db500ee24a80048073147c00240378a3a001201ac515000900be00082368053000438b402784e6008600086c08017002c3468005077e21d2005c00b00421db2005c875000a009c075830906262384014806d0f8e00bc5b78aeb01a6013c059807b054a2b6c01b800a8053000401380eb12ee205407c8a0102aa01c4363818b0d61009e00283b910e9008640a804101d603cc56489170f8d006e51f800480330014000825f0aa614040e8896312d9003602580608003006c002800d008a035c34680d90d8e006438480210d66099429b83f50002145c06e83b714ee23ac30786f106da186430f861b04ee09e42ef86230b3a18dc07b80750b4a253c01283af08360acc267803500761f4a00dc005008a003406b868d01b21b1c00c87090a6e1aac35e4019800a011400680d70d1a036436380010ab6140439f80dd0032006c475860d0c32187430d86b30bbe18dc13283af08360314079802715422ccc5ae854b0132145c064802901de1d0426a8674805300f455e8c00804f0014022800d01ae1a3400d88eb0c3e15bc134827f04661bc200dc0050032035c34680dd0ab6140439f80d90d8e00041f7841716ba1f645af82a309b21f5a00cc005008a003428080d90d8e035c2ad868d000229dc1f783f116ba2c3413486f10466173c2ef8a4300521aca006c00501ae156c00c85010e7e003200cc00501ae1a3406c86c70ab60e4c00d81050051003600280d70d1a0364363839300720064006855b14ee0fc4014802700a100e6002800106020bbc18480d701b200342a4868d0d8e03741c987e300721fcc23386ca804f05f4365401b800a036406b868d0d8e006c01386ba808b00144e5804480a3001406b868d01b21b1c00d86b4808b001406b868d01b21b1c353801b830e006a01cc0050d322b2428b877501e21fe201bc88d00b90056130801503a211cc5e5803904b100ce0028001030a1b72015c07d11e9009e1fa80b4802f014402c805309ea13b2007c3e7087e2b5c028800f13ca129c0e78045004e04e40198016804f0f9c0158037004e196402f8aba808b0114029802b002d01ce561819d163501c63d3880902861f1a008c011044e237c0cf868b16fd0116019804500a501be0e8825880bb0174438406d8fd203b440a405d90ee0f1440440598096014402c405b8786104a02cc3dd0d89014e1ef86c480a30ccc362404987ae1b12022c3390d8900de09686c4806b04a43624033874e1b12015c3a90d8900961f286c480470f843624019887e037a007c081112100360388b08800b0014366400b8c4e1b12002c00b000a1b3a005c025001a003c012800d00161b141f98a210f2d003606886c9000a0b7400681010d85003600681990d4d003635f800b000a02c4367400b8016008c06880190d8e1b24131800d006a01cc36286cf0d4e1b0c35f84ad03fd006601180490d8d002e01186c700160344364800d0092014c00c40238d8200942848239000a1b3c139864b0d96011400185690fde12c40118050803f097c0e8801f158500a604286c4804f0f643624023913217542ec84d11569006e06380f51485005600a847280170f9c02e40098ab2002c1dc8001114a2a2400d8009004e016a004c01b001600242ac802315fe108401484af00b207641ce84a48053006c0118aff0842002c2ac80290ca9008e00d800b001214042ac8381006610842a380230caa01840ec89910daa0e84015402380162ac425780090a02008c466808a8047002c1dc88a5151200cc2018ab101d2008c000806c80670ee4544801b0702008c00588a5000214042ac8803159a10c44d9852f008e025c4e683a3135601b200dc0330772002c5448097095e006c01b8afe80ab02a4346401b8ab2006a019c3b900460c5c005803f07722a2422a81b1001214040464023801600242808031011a025c0d8400b8772002c01180a50142087c03b85010ab2229454489f914e202b402a86a90065015654488a5002619b40514023801602dc1dc80010441002e0058bc30a02079401187530012100c044402380162f0c2ac83b90cde0e8c053800b87720004452800b1512009c03783e70a5e078c1f489bf167a140403c802311da025407480bb017a126c02a409580160f9c1f489bf07722cf400088a51512009c03c806c80472a244528001004601b203cc42f000222940378a89137e19b44c9803280470004452806f151215643c180230065009e1f483e7137e140404f847d0842200c57f897300d9002e1dc8559004e217c2018401012a01e42ac8a3f13fe100c54488a5000226fc034800b014703a403640958106027c5b94033892a000418b896b01d22cd4036402b805600ca013c02b004d024e01588b0811b00ac1d5408b80560842042c02b11d101ce0158af880e3)) (q (ReplayFast.packedGroup 5 0x5c00a85230dce2b5414c800b0d01009654386c880372ab402e4017804e00d200ac009002a01ac277805f006a00843658a8f0d02116431f86c90a1a006c361401580622ab400a80af0dbd005600a86c7006a00c40008a9914b612c40128093005a005c01b4015806200041348015016900c636380090062085c0008079154600e605a803780a6222a018c0350a46103c5568037000200d429180590dbe00c445b4037806a0004556852300ca02d4029881f014e12ac45b8020806b00043674033801212bc0008a0b00ce15ec4e681070052011a018c2730e1100be42b825f03a22a2c0148ac2805b2a8c54589d303a2030c27b8bc6805700fc565400380da000a00bc0350005004e01280928017135c31d4009805e000e01080090026005c363800300f21a340c5841b0c662284562800a803b0e4c361401780121b1c001801307ea002e3678001061a002c1c980b70d85004e004800300f2034c02a80a30f71002603a80038086025c00180090056283c016801300fe0d9405c80e7132e03a407580bb14ea02d43b58807109a1f040f88091003a241c0b7886306fe0e3404b80c8802700b4015804b019a025c0098b7901ce01f42648850802700b401580430006012c04b8017006200cc059809f01d2004c17580b5108e21742b440338062005c075802d0012010c0018097016a1dac42685c3108d00c600b802d005600240258097041e204c07580e902c202cc0668097016a1dac433884d102212dc06080910b0d005e016802b141e097c12b84f3017a005a016c02b141e002404b80ab012a1e0c462805301f6236a015c09d0013025c01680b30172028406189550056002448084f3044e00dc01c80bf007622a2004c097001100ae01680b90166025c06180a50096027c066897703be214404b802b00b6018405e802315b900b600b801b002e01840398311006200b45e18436805b01844bb809b005a1704034403180e60144018803b0362067c1888033009e005c2e0804d0a5e0f9c57d404d862210dc00b4033806200ec558831105fe025c03b807b0136013407485eb08d210dc208803280e7021400b404380e62dc4040808700be02c401b80431635021e0dd8b2110ad020605980b912a501ce5b8808700be02c401b852d0b2201ca028c061002f005c025c0450101005e04b80cf10fa2b6c01580cb00a22d1404b8adb00561cdc51780e30096005a067c0970d9e0fd436340cd812e1b3a063c3ef07ee008c06340cb805627d2064c0b50f09031e0308430813b044404e4009816a2182002c009000900060028001178102b60568004818b0a6c002406b80d60012061c0011681) (q (ReplayFast.packedGroup 4 0x4001800b016e1a9c022803b0d961b242558641058a149400686be8017007400580010d8612b400786a7095a121c0c4829d018a085c00c882115fa1d32007c6a7058a1afa005c0010d860e4c0018487095a002c51b865b0c7212c44518088801714940094009808a1b2a003c03b0003005c00480110d8e01ac02f800b035200d400086c90b2a1b2a000c00900221b1c038803500d6017c000800b002a12c429c88a10a46031c04c80070d4e1afc3ca8247001e1b0a00acaaf00c22d844f281c103b2074419085610caa0234029810f004600f435b80570df1004600b80350a46004431d86810a75004600884ad01521b0a008c0350022009c00d40118012004401a801f00f21b7c29180010cb60054258802e803f0074008c009006a000400880b5003601e400a401b8042006c26b84d11531006e29188b709962c2a00ac00100710046005800904be12bc558800100f20044015803f163206c40478095005202ac0bc8083008e08541ab87dc8023002c12f80330022007c000809f005d0046004800b15621e8c03c825f095e004400a810d141e307c037401580be018c17c8482802302b4295805f04be12bc558835b063e10f403188df00220122005c0350a46005400b800b091212ac2da803d011601041fa857080172ab4012801b006a) (ReplayFast.packedGroup 2 0x181a90002001c3678009000a1b1c01084ab001a0b4c36180b70d4e0b14005400d808a1b2c0a7800b80321afa003c001000e1b2402286cb004e12cc2558a98801300ec364400380061b3c01082730002001c36485950011000e01080050d8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18759 : (runProg 6 (evenMask 217) (s18759,get4 s18759 0) p18759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h80 h84 h86 h90 h91 h100 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4125 u20 20) u26 26) u84 84) u90 90)
  have u67 := (R (R (R (R Z4126 u20 20) u26 26) u84 84) u90 90)
  have u5 := (R (R (R (R Z4127 u20 20) u26 26) u84 84) u90 90)
  have u69 := (R (R (R (R Z4128 u20 20) u26 26) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z5073 u20 20) u26 26) u84 84) u90 90) u91 91)
  have u42 := (R (R (R (R (R Z5078 u20 20) u26 26) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5079 u20 20) u26 26) u84 84) u90 90) u107 107)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18759 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),Z2435,Z3672⟩,⟨⟨(R u71 Z332 71),(R (R Z7765 u28 28) u44 44),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1588,Z2661,Z3882⟩,⟨Z581,(R u100 Z1855 100),(R u121 Z3045 121),(R (R Z5365 u26 26) u90 90)⟩,⟨(R u71 Z751 71),(R u71 Z2013 71),Z3373,Z6888⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7481 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1233 u84 84) u120 120),Z2482,Z3733⟩,⟨(R u71 Z366 71),Z1634,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4877⟩,⟨Z628,Z1871,Z3123,Z5602⟩,⟨(R u65 Z845 65),Z2071,Z3443,(R (R Z6936 u28 28) u80 80)⟩⟩,⟨⟨⟨Z141,Z7603,Z141,Z141⟩,Z1447,(R u121 Z2541 121),Z3778⟩,⟨(R u65 Z431 65),(R u65 Z1692 65),(R u117 Z2864 117),(R (R (R (R Z5075 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z654,Z1928,Z3254,Z5963⟩,⟨Z1023,(R (R Z2291 u106 106) u107 107),Z3519,(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z7737 u28 28) u44 44),(R u86 Z290 86),(R u86 Z290 86)⟩,(R u126 Z1536 126),Z2616,Z3859⟩,⟨(R (R Z540 u67 67) u91 91),Z1757,(R (R u56 Z2904 56) u64 64),(R (R Z5165 u20 20) u84 84)⟩,⟨Z705,(R Z1975 u118 118),Z3318,Z6762⟩,⟨(R u86 Z1119 86),(R u126 Z2377 126),Z3615,(R Z7217 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7357 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u71 Z1165 71),(R Z2448 u107 107),Z3691⟩,⟨⟨(R u7 Z336 7),Z7781,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1600 u91 91),(R u56 Z2667 56),Z3886⟩,⟨Z588,(R u100 Z1859 100),Z3071,(R (R Z5372 u26 26) u90 90)⟩,⟨Z774,(R u71 Z2021 71),Z3380,Z6892⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7568 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2491,Z3739⟩,⟨Z387,Z1650,(R (R u117 Z2771 117) u125 125),(R (R Z4908 u20 20) u84 84)⟩,⟨Z635,(R (R Z1897 u5 5) u53 53),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z5638⟩,⟨Z864,(R u121 Z2128 121),Z3469,(R (R Z6997 u28 28) u44 44)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z7648 u28 28) u44 44),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R Z1471 u30 30),(R u121 (R u117 Z2551 117) 121),Z3820⟩,⟨(R Z461 u26 26),(R u65 Z1700 65),(R Z2876 u120 120),(R (R (R (R Z5082 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z684,(R Z1948 u46 46),(R Z3258 u125 125),(R Z6086 u44 44)⟩,⟨(R u86 Z1051 86),(R (R Z2318 u41 41) u46 46),Z3546,(R (R Z7133 u28 28) u44 44)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7746 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1553,Z2632,Z3863⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u100 Z1797 100),(R u121 Z2951 121),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u7 Z714 7),(R u7 Z1984 7),Z3328,(R Z6808 u28 28)⟩,⟨(R (R u86 Z1127 86) u118 118),(R u126 Z2390 126),Z3633,(R Z7252 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7444 u28 28) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1172 71),(R Z2452 u107 107),Z3710⟩,⟨⟨(R u7 Z340 7),(R Z7845 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1604 u91 91),(R u100 Z2695 100),(R (R Z4760 u20 20) u84 84)⟩,⟨(R Z597 u80 80),(R u100 Z1863 100),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5401 u26 26) u90 90)⟩,⟨Z782,(R u56 Z2038 56),Z3386,Z6896⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7590 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2503 u80 80),Z3756⟩,⟨(R u65 Z415 65),(R Z1656 u80 80),Z2825,(R (R Z4939 u26 26) u90 90)⟩,⟨Z644,(R u117 Z1903 117),(R u126 (R (R Z3210 u118 118) u125 125) 126),Z5738⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z3475,(R Z7049 u44 44)⟩⟩,⟨⟨⟨Z247,(R (R Z7693 u28 28) u44 44),Z247,Z247⟩,Z1487,(R Z2582 u58 58),Z3829⟩,⟨(R Z488 u106 106),Z1712,(R u56 Z2885 56),(R (R Z5104 u20 20) u84 84)⟩,⟨Z695,Z1955,(R Z3263 u125 125),(R Z6411 u28 28)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2330,Z3575,Z7175⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7754 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u27 Z1558 27),Z2646,Z3874⟩,⟨Z551,(R u100 Z1847 100),(R u121 Z2956 121),(R (R Z5329 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R u7 Z1992 7),Z3341,(R Z6846 u28 28)⟩,⟨(R u7 Z1135 7),(R u43 Z2402 43),Z3645,(R Z7268 u44 44)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7450 u28 28) u80 80),Z35,Z35⟩,(R u56 Z1191 56),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3718⟩,⟨(R u7 Z344 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u117 Z2757 117),(R (R Z4794 u26 26) u90 90)⟩,⟨(R Z620 u5 5),(R u100 Z1867 100),Z3118,Z5534⟩,⟨(R u1 Z817 1),Z2058,Z3413,Z6900⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7594 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u57 Z2509 57),Z3762⟩,⟨(R u65 Z424 65),(R u1 Z1666 1),(R u56 Z2834 56),(R (R Z4950 u26 26) u90 90)⟩,⟨(R Z650 u69 69),(R u117 Z1914 117),(R (R Z3233 u59 59) u64 64),Z5823⟩,⟨(R (R Z966 u67 67) u84 84),(R u100 Z2285 100),Z3501,(R (R Z7072 u28 28) u80 80)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u22 22),(R Z7728 u44 44),(R (R Z271 u5 5) u22 22),(R (R Z271 u5 5) u22 22)⟩,(R Z1497 u125 125),(R Z2608 u118 118),Z3839⟩,⟨(R (R Z492 u90 90) u106 106),Z1744,(R u56 Z2897 56),(R (R Z5121 u20 20) u84 84)⟩,⟨(R Z701 u80 80),Z1965,(R u126 Z3302 126),(R Z6744 u44 44)⟩,⟨(R u86 Z1107 86),(R Z2342 u125 125),Z3593,(R (R Z7192 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7761 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u27 Z1572 27),Z2656,Z3878⟩,⟨Z574,(R u100 Z1851 100),(R u121 Z2963 121),(R (R Z5335 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u7 Z1997 7),Z3355,Z6884⟩,⟨(R u7 Z1143 7),Z2425,Z3661,Z7285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7303 u44 44) u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1158 71),Z2437,Z3675⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7766 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1589,Z2663,Z3883⟩,⟨Z582,(R u100 Z1856 100),(R u121 Z3046 121),(R (R Z5367 u26 26) u90 90)⟩,⟨(R Z754 u80 80),(R u71 Z2016 71),Z3375,Z6889⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7484 u44 44) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2485,Z3735⟩,⟨(R u71 Z367 71),Z1637,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4889⟩,⟨Z629,(R Z1893 u5 5),(R u62 (R u57 Z3125 57) 62),Z5603⟩,⟨(R u65 Z847 65),(R u100 Z2074 100),Z3445,(R (R Z6942 u44 44) u80 80)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z7604,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1461,(R u121 Z2542 121),Z3780⟩,⟨Z436,(R u65 Z1694 65),(R u117 Z2865 117),(R (R (R (R Z5077 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z657,Z1931,Z3255,(R Z6014 u44 44)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2295,Z3521,(R Z7129 u28 28)⟩⟩,⟨⟨⟨Z291,(R Z7738 u28 28),Z291,Z291⟩,(R u126 (R u86 Z1541 86) 126),Z2619,Z3860⟩,⟨(R (R Z541 u67 67) u107 107),(R Z1763 u106 106),(R u57 Z2942 57),(R (R Z5170 u20 20) u84 84)⟩,⟨(R u7 Z707 7),(R Z1976 u118 118),Z3319,(R (R Z6783 u28 28) u80 80)⟩,⟨(R (R u86 Z1124 86) u118 118),(R u126 Z2382 126),Z3616,Z7222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7393 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1167 71),(R Z2449 u107 107),Z3696⟩,⟨⟨(R u7 Z337 7),(R Z7792 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1601 u91 91),(R u56 Z2671 56),(R (R Z4733 u20 20) u84 84)⟩,⟨Z592,(R u100 Z1860 100),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z5391 u26 26) u90 90)⟩,⟨Z777,(R u71 Z2022 71),Z3382,Z6893⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7578 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1282 u90 90) u91 91),Z2497,Z3750⟩,⟨(R u1 Z389 1),(R Z1653 u80 80),(R u62 (R u56 Z2783 56) 62),(R (R Z4914 u20 20) u84 84)⟩,⟨Z637,Z1899,(R u126 Z3202 126),Z5725⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z2131 u106 106) u107 107),Z3470,(R Z6999 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R Z7650 u28 28),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,Z1479,Z2560,Z3823⟩,⟨Z467,(R u65 Z1701 65),(R u56 Z2879 56),(R (R (R (R Z5083 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z685,Z1951,(R Z3259 u125 125),(R Z6194 u28 28)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z2320 u41 41) u46 46),Z3547,(R Z7134 u28 28)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z7750 u28 28) u44 44),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u27 Z1554 27),(R Z2635 u59 59),Z3866⟩,⟨Z546,(R (R Z1817 u67 67) u107 107),(R u121 Z2952 121),(R (R Z5185 u20 20) u84 84)⟩,⟨(R u7 Z716 7),(R u7 Z1986 7),Z3333,(R Z6839 u28 28)⟩,⟨(R (R u86 Z1128 86) u118 118),(R u126 Z2394 126),Z3635,(R (R Z7253 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7446 u28 28) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1174 71),(R Z2453 u107 107),Z3713⟩,⟨⟨(R u7 Z341 7),(R Z7849 u44 44),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1605 u91 91),(R u100 Z2700 100),(R (R Z4761 u20 20) u84 84)⟩,⟨(R Z598 u80 80),(R u100 Z1864 100),Z3115,(R (R Z5407 u26 26) u90 90)⟩,⟨Z783,(R u56 Z2044 56),Z3388,(R Z6897 u44 44)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7591 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2504 u80 80),Z3758⟩,⟨(R u65 Z418 65),(R Z1657 u80 80),(R u56 Z2830 56),(R (R Z4941 u26 26) u90 90)⟩,⟨(R Z646 u69 69),(R u117 Z1905 117),Z3211,Z5741⟩,⟨(R u27 Z935 27),(R u43 Z2207 43),Z3495,Z7051⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u22 22),(R Z7695 u28 28),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,Z1490,Z2596,Z3830⟩,⟨(R (R Z489 u90 90) u106 106),(R u42 Z1729 42),(R u56 Z2888 56),(R (R Z5109 u20 20) u84 84)⟩,⟨Z696,Z1957,(R u126 Z3291 126),(R Z6562 u28 28)⟩,⟨(R u117 Z1067 117),Z2332,Z3579,Z7186⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7757 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u27 Z1560 27),Z2649,Z3875⟩,⟨Z557,(R u100 Z1848 100),(R u121 Z2957 121),(R (R Z5332 u26 26) u90 90)⟩,⟨(R u7 Z723 7),(R u7 Z1993 7),Z3351,(R Z6847 u28 28)⟩,⟨(R u7 Z1137 7),Z2404,Z3647,Z7273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7451 u28 28) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1203 u20 20) u22 22),(R (R (R Z2477 u44 44) u46 46) u64 64),Z3719⟩,⟨(R u71 Z361 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u117 Z2758 117),(R (R Z4797 u26 26) u90 90)⟩,⟨(R Z621 u5 5),(R u100 Z1868 100),Z3119,Z5560⟩,⟨(R u1 Z823 1),(R u100 Z2061 100),Z3415,(R Z6913 u44 44)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7595 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1443 u90 90) u91 91),(R u57 Z2522 57),Z3763⟩,⟨(R u65 Z427 65),(R u1 Z1669 1),(R Z2851 u53 53),(R (R Z4951 u26 26) u90 90)⟩,⟨(R Z651 u69 69),(R Z1919 u69 69),(R (R Z3234 u59 59) u64 64),Z5826⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u100 Z2286 100),Z3503,(R (R Z7078 u44 44) u80 80)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z7729 u44 44),(R u86 Z287 86),(R u86 Z287 86)⟩,(R Z1498 u125 125),(R Z2611 u118 118),Z3840⟩,⟨Z493,(R u100 Z1750 100),(R (R u56 Z2899 56) u64 64),(R (R Z5122 u20 20) u84 84)⟩,⟨(R Z702 u80 80),(R Z1971 u118 118),(R u126 Z3303 126),Z6746⟩,⟨(R u86 Z1108 86),(R Z2344 u125 125),Z3595,(R (R Z7198 u44 44) u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7762 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1581,Z2657,Z3879⟩,⟨Z575,(R u100 Z1852 100),(R (R u121 Z2964 121) u125 125),(R (R Z5339 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R u71 Z2007 71),Z3357,Z6885⟩,⟨(R u7 Z1145 7),Z2429,Z3663,(R Z7288 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7322 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),Z2441,Z3689⟩,⟨⟨Z334,(R Z7768 u28 28),Z334,Z334⟩,Z1594,Z2665,Z3884⟩,⟨Z586,(R u100 Z1857 100),(R u121 Z3055 121),(R (R Z5368 u26 26) u90 90)⟩,⟨Z770,(R u71 Z2018 71),Z3376,Z6890⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7491 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2486,Z3737⟩,⟨(R u71 Z370 71),Z1641,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4892⟩,⟨Z631,(R (R Z1894 u5 5) u53 53),(R u62 (R u57 Z3130 57) 62),Z5626⟩,⟨(R u65 Z849 65),(R Z2080 u120 120),Z3446,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z7628 u44 44),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z1469 u30 30),(R u121 (R u117 Z2544 117) 121),Z3782⟩,⟨Z440,(R u65 Z1695 65),(R u117 Z2866 117),(R (R (R (R Z5080 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z663,Z1937,Z3256,Z6030⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2310,Z3524,(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R u86 Z292 86),(R Z7739 u28 28),(R u86 Z292 86),(R u86 Z292 86)⟩,(R u126 Z1542 126),Z2620,Z3861⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),Z1765,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u59 59),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u7 Z710 7),Z1977,Z3322,(R (R Z6789 u44 44) u80 80)⟩,⟨(R (R u86 Z1125 86) u118 118),(R u126 Z2384 126),Z3619,(R Z7223 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7413 u28 28) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R Z2450 u107 107),Z3707⟩,⟨⟨(R u7 Z338 7),Z7796,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1602 u91 91),(R u56 Z2677 56),(R (R (R (R Z4752 u20 20) u26 26) u84 84) u90 90)⟩,⟨(R Z594 u80 80),(R u100 Z1861 100),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5396 u26 26) u90 90)⟩,⟨Z779,(R u71 Z2023 71),Z3384,Z6894⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7588 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1353 27),Z2501,Z3753⟩,⟨(R u1 Z392 1),Z1654,(R u62 (R u56 Z2786 56) 62),(R (R Z4916 u20 20) u84 84)⟩,⟨Z638,(R u117 Z1900 117),(R u126 Z3203 126),Z5730⟩,⟨(R u86 Z897 86),(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),Z3471,(R Z7032 u44 44)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z7688 u28 28),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1484,Z2576,Z3824⟩,⟨Z477,(R u65 Z1703 65),(R u56 Z2881 56),(R (R (R (R Z5086 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z686,Z1952,(R Z3260 u125 125),(R Z6331 u80 80)⟩,⟨(R u86 Z1054 86),Z2323,Z3548,(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7752 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1555,Z2643,Z3868⟩,⟨Z547,(R u100 Z1845 100),(R u121 Z2953 121),(R (R Z5186 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R u7 Z1987 7),Z3335,(R Z6843 u28 28)⟩,⟨Z1129,(R Z2396 u106 106),Z3642,(R Z7255 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7448 u28 28) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1175 71),Z2454,Z3715⟩,⟨⟨(R u7 Z342 7),(R Z7851 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1606,(R u100 Z2706 100),(R (R Z4785 u26 26) u90 90)⟩,⟨Z599,(R u100 Z1865 100),Z3116,Z5510⟩,⟨Z811,(R Z2052 u36 36),Z3390,Z6898⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7592 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1439,(R Z2505 u80 80),Z3759⟩,⟨(R u65 Z421 65),(R Z1658 u80 80),(R u56 Z2832 56),(R (R Z4946 u26 26) u90 90)⟩,⟨(R Z647 u69 69),(R u117 Z1909 117),Z3231,Z5752⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R u43 (R Z2210 u41 41) 43) u44 44) u59 59),Z3498,(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7696 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1495 u125 125),Z2602,Z3832⟩,⟨(R (R Z490 u90 90) u106 106),(R Z1735 u36 36),(R u56 Z2890 56),(R (R Z5114 u20 20) u84 84)⟩,⟨(R Z699 u80 80),Z1959,(R u126 Z3293 126),Z6713⟩,⟨(R u86 Z1103 86),Z2336,Z3589,(R Z7189 u80 80)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7759 u28 28) u44 44),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u27 Z1566 27),Z2651,Z3876⟩,⟨(R (R Z569 u28 28) u44 44),(R u100 Z1849 100),(R u121 Z2961 121),(R (R Z5333 u26 26) u90 90)⟩,⟨(R u7 Z725 7),(R u7 Z1995 7),Z3352,Z6876⟩,⟨(R u7 Z1139 7),(R u43 Z2407 43),Z3649,(R Z7274 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7452 u28 28) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u86 Z1210 86),(R (R (R Z2480 u44 44) u46 46) u64 64),Z3722⟩,⟨(R u71 Z363 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u117 Z2761 117),Z4853⟩,⟨(R Z623 u5 5),(R u100 Z1869 100),Z3120,Z5571⟩,⟨(R u65 Z840 65),(R u100 Z2067 100),Z3439,(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7596 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R u121 Z2535 121),Z3775⟩,⟨(R u65 Z428 65),(R u1 Z1672 1),(R u117 Z2862 117),Z5006⟩,⟨Z652,Z1924,Z3245,Z5837⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2287,Z3505,(R Z7080 u80 80)⟩⟩,⟨⟨⟨Z288,(R Z7734 u28 28),Z288,Z288⟩,(R u126 Z1530 126),(R Z2612 u118 118),Z3854⟩,⟨(R u43 (R u27 Z503 27) 43),(R u100 Z1751 100),(R (R u56 Z2900 56) u64 64),(R (R Z5126 u20 20) u84 84)⟩,⟨Z703,(R Z1973 u118 118),(R u126 Z3306 126),(R Z6754 u28 28)⟩,⟨(R u86 Z1114 86),(R Z2345 u125 125),Z3613,(R Z7200 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7763 u28 28) u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1582,Z2658,Z3880⟩,⟨Z576,(R u100 Z1853 100),(R u126 (R u121 Z2992 121) 126),(R (R Z5341 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u71 Z2010 71),Z3359,(R Z6886 u80 80)⟩,⟨(R u7 Z1146 7),Z2430,Z3665,(R Z7289 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7353 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1163 71),Z2443,Z3690⟩,⟨⟨(R u7 Z335 7),Z7780,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1595,Z2666,Z3885⟩,⟨Z587,(R u100 Z1858 100),(R (R Z3069 u91 91) u107 107),(R (R Z5371 u26 26) u90 90)⟩,⟨Z771,(R u71 Z2019 71),Z3378,(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7529 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),Z2488,Z3738⟩,⟨(R Z386 u80 80),Z1643,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R (R Z4905 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z632,(R (R Z1895 u5 5) u53 53),(R u62 (R u57 Z3131 57) 62),Z5637⟩,⟨(R u65 Z853 65),(R u121 Z2126 121),Z3449,(R Z6996 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z7643 u28 28),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R Z1470 u30 30),(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨(R u42 Z453 42),(R u65 Z1698 65),Z2869,(R (R (R (R Z5081 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z683,Z1940,Z3257,Z6031⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R Z2316 u41 41) u46 46),Z3545,(R Z7132 u28 28)⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z7740 u28 28),(R u86 Z293 86),(R u86 Z293 86)⟩,(R u126 (R u86 Z1546 86) 126),Z2623,Z3862⟩,⟨(R (R (R Z544 u67 67) u91 91) u107 107),(R (R Z1788 u3 3) u36 36),(R u121 Z2949 121),(R (R Z5178 u20 20) u84 84)⟩,⟨(R u7 Z713 7),(R u7 Z1981 7),Z3326,(R Z6791 u80 80)⟩,⟨(R (R u86 Z1126 86) u118 118),(R u126 Z2388 126),Z3620,(R Z7244 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7418 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),Z2451,Z3708⟩,⟨⟨(R u7 Z339 7),(R Z7844 u44 44),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1603,Z2694,(R (R Z4755 u20 20) u84 84)⟩,⟨(R Z595 u80 80),(R u100 Z1862 100),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z5397 u26 26) u90 90)⟩,⟨Z780,Z2030,Z3385,Z6895⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7589 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1358 27),(R Z2502 u80 80),Z3754⟩,⟨(R u1 Z398 1),(R Z1655 u80 80),(R u62 Z2789 62),(R (R Z4938 u26 26) u90 90)⟩,⟨Z641,Z1902,(R u126 Z3209 126),Z5731⟩,⟨(R u86 Z909 86),(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),Z3472,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z7692 u28 28),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1485,(R Z2581 u58 58),Z3826⟩,⟨(R Z487 u90 90),(R u65 Z1704 65),(R u56 Z2884 56),(R (R (R (R Z5087 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z687,Z1954,(R Z3261 u125 125),(R Z6410 u28 28)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z2325,Z3574,(R Z7168 u44 44)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7753 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1557,Z2645,Z3873⟩,⟨Z548,(R u100 Z1846 100),(R u121 Z2955 121),(R (R Z5327 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R u7 Z1990 7),Z3339,(R (R Z6844 u28 28) u44 44)⟩,⟨(R u7 Z1132 7),Z2401,Z3644,(R Z7256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z7449 u28 28) u44 44) u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1182,Z2463,Z3716⟩,⟨(R u7 Z343 7),Z1614,(R (R Z2714 u84 84) u120 120),(R (R Z4793 u26 26) u90 90)⟩,⟨Z609,(R u100 Z1866 100),Z3117,Z5514⟩,⟨(R u1 Z814 1),(R u100 Z2057 100),Z3412,Z6899⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7593 u28 28) u44 44),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z2506 u80 80),Z3760⟩,⟨(R u65 Z422 65),(R u1 Z1663 1),(R u56 Z2833 56),(R (R Z4947 u26 26) u90 90)⟩,⟨(R Z649 u69 69),(R u117 Z1911 117),(R (R Z3232 u59 59) u64 64),Z5821⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R u43 (R Z2212 u41 41) 43) u44 44) u59 59),Z3500,(R Z7064 u44 44)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z7723 u44 44),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1496 u125 125),(R Z2607 u118 118),Z3835⟩,⟨(R (R Z491 u90 90) u106 106),(R u100 Z1741 100),(R u56 Z2891 56),(R (R Z5120 u20 20) u84 84)⟩,⟨(R Z700 u80 80),Z1963,(R u126 Z3294 126),(R Z6738 u28 28)⟩,⟨(R u86 Z1105 86),Z2339,Z3591,(R Z7191 u80 80)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7760 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u27 Z1571 27),Z2652,Z3877⟩,⟨(R (R Z571 u28 28) u44 44),(R u100 Z1850 100),(R u121 Z2962 121),(R (R Z5334 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u7 Z1996 7),Z3353,(R Z6879 u44 44)⟩,⟨(R u7 Z1141 7),(R u43 Z2413 43),Z3651,(R Z7279 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7459 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u86 Z1222 86),Z2481,Z3724⟩,⟨(R u71 Z364 71),Z1633,(R u117 Z2764 117),Z4854⟩,⟨(R Z625 u5 5),(R u100 Z1870 100),Z3121,Z5572⟩,⟨(R u65 Z843 65),(R u100 Z2069 100),Z3441,(R Z6928 u44 44)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7598,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1445 u84 84) u91 91),(R u121 (R u117 Z2538 117) 121),Z3776⟩,⟨(R u65 Z430 65),(R u65 Z1689 65),(R u117 Z2863 117),(R (R (R (R Z5074 u20 20) u26 26) u84 84) u90 90)⟩,⟨Z653,Z1925,Z3246,Z5852⟩,⟨(R (R Z969 u67 67) u91 91),(R u100 Z2288 100),Z3517,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z7736 u28 28),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u126 (R u86 Z1535 86) 126),Z2613,Z3858⟩,⟨(R u43 Z506 43),(R u100 Z1754 100),(R (R u56 Z2903 56) u64 64),(R (R Z5142 u20 20) u84 84)⟩,⟨(R Z704 u80 80),(R Z1974 u118 118),(R Z3315 u120 120),(R Z6760 u44 44)⟩,⟨(R u86 Z1116 86),(R Z2346 u125 125),Z3614,(R Z7211 u44 44)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7764 u28 28) u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1583,Z2660,Z3881⟩,⟨Z580,(R u100 Z1854 100),(R u126 (R u121 Z2996 121) 126),(R (R Z5346 u26 26) u90 90)⟩,⟨(R u71 Z749 71),(R u71 Z2012 71),Z3372,Z6887⟩,⟨(R u7 Z1148 7),Z2431,Z3670,(R Z7294 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18759 ok18759)
