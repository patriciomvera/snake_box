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
private def s38701 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 999903583229689918) (lf 90117)) (node (lf 2080595991) (lf 1026940571136852058) (lf 2080595991) (lf 2080595991)) (node (lf 14027366537) (lf 9371864826031473524794) (lf 14027366537) (lf 14027366537)) (node (lf 16040878251) (lf 8191020976244990836744) (lf 16040878251) (lf 16040878251))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433771) (lf 10469425180) (lf 1433771) (lf 1433771)) (node (lf 7449731143) (lf 1035947767908483156) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 118756651302924) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 85767678558219) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 13690830902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 1103475376589717516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061708849987774) (lf 891813891221798932) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84122774184073) (lf 918836583665713163) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926222913568) (lf 864793387331960886) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 1103503965637296166) (lf 6913024067) (lf 6913024067)) (node (lf 3244321) (lf 101166210138144) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3359067) (lf 122060287705182) (lf 1138823)) (node (lf 53330676293661) (lf 85772107743256) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175202411205714526218) (lf 918839882871832640) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826438291535) (lf 118759604944904) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103365905563788) (lf 85767678771228) (lf 103365905563788) (lf 103365905563788)) (node (lf 14027448525) (lf 1117015860944044118) (lf 14027448525) (lf 14027448525)) (node (lf 139654621749478) (lf 7674638245168773726220) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14161191059) (lf 12885426183) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001951) (lf 1103509461987557396) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293443) (lf 747680004065984534) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 105558753935371) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 1116998268757737526) (lf 6644342851) (lf 6644342851)) (node (lf 59930162274341) (lf 134703463465030) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260715) (lf 999907975236206624) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1071975472529522768) (lf 1409392645)) (node (lf 12013838499) (lf 126454038577176) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 6051198665889813790732) (lf 7449747505) (lf 7449747505))) (node (node (lf 385035) (lf 864774700399067160) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 864776896133988380) (lf 12819243183) (lf 12819243183)) (node (lf 119860928987282) (lf 9371972933313251541088) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360920) (lf 8191264172823892541452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548445) (lf 125358016593996) (lf 1548445) (lf 1548445)) (node (lf 140202699612367) (lf 1103509462390210586) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 1026932871938015239) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940561512599404548) (lf 139646433132598) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808365639) (lf 134704671522884) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522871) (lf 936849888703545382) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 1026904284635758616) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 8486484170782192386124) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007667) (lf 7010438364923710062604) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 1116976278524854283) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 1116978477548601372) (lf 450611) (lf 450611)) (node (lf 136904298930329) (lf 134702523547656) (lf 136904298930329) (lf 136904298930329)) (node (lf 140753864720572) (lf 7010456383720266088468) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84022336846697872777953286) (lf 112159246352438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117051) (lf 17046683734) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025212113) (lf 1103490771363348516) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 101165404782618) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 139647037456468) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165251) (lf 1144039658134208566) (lf 13893165251) (lf 13893165251)) (node (lf 9076870068535266394310) (lf 1103512764549021776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 118759605223466) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 118760410644548) (lf 155659)) (node (lf 6375596055) (lf 1026943867054456839) (lf 6375596055) (lf 6375596055)) (node (lf 15638143185) (lf 1026922976333430842) (lf 15638143185) (lf 15638143185)) (node (lf 15973761194) (lf 972859992011096072) (lf 15973761194) (lf 15973761194))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 10469670940) (lf 12550791339) (lf 12550791339)) (node (lf 14966989007) (lf 1117015860944044116) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7305658327697637818380) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 1026906483658555403) (lf 14026940553) (lf 14026940553)) (node (lf 12886417560) (lf 15033172022) (lf 12886417560) (lf 12886417560)) (node (lf 15101305051) (lf 1103496267310956556) (lf 15101305051) (lf 15101305051)) (node (lf 17249067233) (lf 999900282278887444) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280507017) (lf 102263641784378) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197744817) (lf 981886979388424246) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 134704671309866) (lf 15369789635) (lf 15369789635)) (node (lf 3195173) (lf 999890383049900064) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1071984267011932264) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 8486204919017992585240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893214411) (lf 8486421113790339317824) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 972881982243979272) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479126669) (lf 102263641554955) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 1035913683047727132) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1144039658134208598) (lf 14027432081) (lf 14027432081)) (node (lf 25233924214) (lf 999900281742016524) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 12885590080) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 747680009770287126) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 981890277923356683) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 981896874993221686) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 134705074077790) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 8781695136252470034526) (lf 4630683653)) (node (lf 15235080355) (lf 918817891968008216) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386436) (lf 9372062987713613070400) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7047094321) (lf 828743704692031500) (lf 7047094321) (lf 7047094321))) (node (node (lf 647215) (lf 83572212531224) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 134699570651148) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854496202495295672) (lf 1044953870201847820) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 702645114753925252) (lf 16644104312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823350956091) (lf 704596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479582) (lf 134703328296992) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162383) (lf 8191210135125922136086) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 9060401236) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 126450683002934) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 134704671539270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 1071957877524906022) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 981868287690981400) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989769868) (lf 9150593979034708475980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13651140118577370775602) (lf 8781325796003048243212) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7600842271574581133446) (lf 10470121500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1103490769484300296) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 855765297221861396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 711652314142883974) (lf 9060401206) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551866527) (lf 136354072559706) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961617) (lf 1103509463061299236) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 119856096297046) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382981) (lf 7527136375461634375738) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 1103509466953613406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 936849889374634032) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 1044943977549987910) (lf 548883)) (node (lf 14966579355) (lf 1144037459110920203) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766020804) (lf 1116994970223034426) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 893029) (lf 828753600028393480) (lf 893029) (lf 893029))) (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 12684976293) (lf 125354795368476) (lf 12684976293) (lf 12684976293)) (node (lf 16040714443) (lf 1117019159478976596) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 8781397853597086302220) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1144000076319801372) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 17046683702) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101304989) (lf 675621316220600340) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 972885281584218132) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007061) (lf 1008908580172857402) (lf 119309428007061) (lf 119309428007061)) (node (lf 9445602264933595545776) (lf 1144016568389681206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 1103490772168654896) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 114361557975072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1044953873557291070) (lf 1597587)) (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 1035933474257272896) (lf 13893198019) (lf 13893198019)) (node (lf 140203773452495) (lf 8560226073697495678984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13758472325) (lf 702645106632753163) (lf 13758472325) (lf 13758472325)) (node (lf 3154468903) (lf 7527109337371195686940) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 141303956299961) (lf 8191210129628363997196) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1946329107) (lf 688139) (lf 1946329107) (lf 1946329107)) (node (lf 855787295844155546) (lf 125357211287616) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658228184424664121374) (lf 855766400827375638) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178761) (lf 8560036930209727168534) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 1116998269764829248) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1117004865827602486) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1103489673596534846) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391797) (lf 999917875538673700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 6778298403) (lf 1008889885857595416) (lf 6778298403) (lf 6778298403)) (node (lf 12249124497688531337228) (lf 1117004865827668044) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657385142991847472) (lf 7453151215494289850380) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302673) (lf 981868290710913048) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 134705744666728) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 675621310113693716) (lf 1007725) (lf 1007725))) (node (node (lf 85772108734596) (lf 17046683659) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216705591) (lf 15435874388) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 16443441184) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 972888580253368342) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 119852807913483) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1026940568519524406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 1103496271471706186) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 972886382303821862) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 8265123213309972791320) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 119852807929940) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7010456379322219577356) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 864776899422322716) (lf 3288473613) (lf 3288473613)) (node (lf 102266595197074) (lf 8486511165991677591580) (lf 102266595197074) (lf 102266595197074)) (node (lf 12765696388194831515674) (lf 118756383612936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887647) (lf 828752501322055700) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86871553228934) (lf 119852807667723) (lf 86871553228934) (lf 86871553228934)) (node (lf 9371810785588751483038) (lf 136354475212896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214564942040) (lf 134702523793446) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 7674638252865355120666) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 125351037157387) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564335815) (lf 8265006138411358617658) (lf 14564335815) (lf 14564335815)) (node (lf 8121032807) (lf 7453115184498247565320) (lf 8121032807) (lf 8121032807)) (node (lf 3260743) (lf 972881984928333872) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 118761215950928) (lf 1138821)) (node (lf 999903581552459926) (lf 1144039658134208523) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044953874766020744) (lf 8486529196882861523002) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8523735143) (lf 855785093397463048) (lf 8523735143) (lf 8523735143))) (node (node (lf 1663115) (lf 3383707) (lf 1663115) (lf 1663115)) (node (lf 12685025421) (lf 837755296490635292) (lf 12685025421) (lf 12685025421)) (node (lf 1712209) (lf 1026940568519524438) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8191120057635816423436) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1138742) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957909034) (lf 12482953274) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 134702523645972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 999917874464931860) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667668) (lf 1144016568994218042) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620096901296) (lf 981890277923356726) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930162520101) (lf 1103509463866605616) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326247) (lf 130854232637472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3408225) (lf 1044953874094161990) (lf 872488965)) (node (lf 6644097059) (lf 10201251864) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 8412697187890150195264) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 8781650052977196253192) (lf 7449976913) (lf 7449976913))) (node (node (lf 385041) (lf 10201686040) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 8412553052910864777244) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 9150612001129799385178) (lf 5839151171) (lf 5839151171)) (node (lf 141303956185305) (lf 8191246158425383026700) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5704458261) (lf 15033171979) (lf 5704458261) (lf 5704458261)) (node (lf 1548475) (lf 13690896460) (lf 1548475) (lf 1548475)) (node (lf 140202833862875) (lf 118757323137046) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 891813891356016662) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 112159246434380) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 123151745450038) (lf 1613893) (lf 1613893)) (node (lf 57731273482279) (lf 1103503967247908926) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522869) (lf 855785095410728998) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 918817892505059352) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849541) (lf 1117004865827684428) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 1008889885857349643) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 85767679016988) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 74775045341192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105533) (lf 7305586274501646270484) (lf 2105533) (lf 2105533))) (node (node (lf 47832447000599) (lf 102263909990454) (lf 47832447000599) (lf 47832447000599)) (node (lf 96114251527134608856825886) (lf 15033172054) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457250336) (lf 1103473179177041956) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 1044953870872936470) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 136347495596039) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027664488512300269574) (lf 1117015860944044086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 134704671621200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408193) (lf 1044953871946678310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 9371954879332323426328) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 136347495612500) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 85770967351324) (lf 5435957257) (lf 5435957257)) (node (lf 169328146415636) (lf 9371972895929856196636) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 1103463281961631756) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 8191102047635353419796) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143619768329) (lf 136348502523958) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 139653278580836) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1103492970520854566) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 7674755346455666966554) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 139647037456470) (lf 2214846491) (lf 2214846491)) (node (lf 14564253833) (lf 918836584336949306) (lf 14564253833) (lf 14564253833)) (node (lf 16712016103) (lf 7231790284410349322248) (lf 16712016103) (lf 16712016103)) (node (lf 3195211) (lf 891817192172601406) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 1044939579503476798) (lf 155653)) (node (lf 4228112411) (lf 1117012563415990362) (lf 4228112411) (lf 4228112411)) (node (lf 15638143173) (lf 102260353433658) (lf 15638143173) (lf 15638143173)) (node (lf 16040681643) (lf 6124994647185017716744) (lf 16040681643) (lf 16040681643))) (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 12550758563) (lf 102265050841116) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 1117012562409111636) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 688182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 1103478675124649996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153061708313116862) (lf 909828289731313684) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101715094462613) (lf 102263641767994) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 918836583665713206) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1103509463195516966) (lf 6913024035) (lf 6913024035)) (node (lf 3277089) (lf 891803990382395424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3391835) (lf 127557845844072) (lf 1204359)) (node (lf 53330676293657) (lf 702645108377616408) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175256455500821782538) (lf 8043699256020504772672) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826438291503) (lf 999900281473581064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797105876965343236) (lf 83571943604235) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103365502861452) (lf 981870486713974812) (lf 103365502861452) (lf 103365502861452)) (node (lf 123709085573325) (lf 1144037459110920278) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 882806691430170636) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701903) (lf 1103512760522489876) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 105562176667712) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1144019866924613686) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 134704134553680) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309867) (lf 1044949469739221024) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 8781650092559614853200) (lf 2483134469)) (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162629) (lf 9371954901322555981888) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 6124985642184786214924) (lf 7315726417) (lf 7315726417))) (node (node (lf 647179) (lf 918817891967762443) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 8043645193033766928412) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 9372063005305799114848) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 8560199054298754662412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 15435874315) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564735) (lf 126457528238156) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 91267719807008) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 1026932871938015243) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 119852807929910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 56631493189671) (lf 1103509465208782916) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 118759605190694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1035911484024717336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793800333) (lf 9150566957436944203852) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1143997877296545816) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 1144000075715477532) (lf 483379) (lf 483379)) (node (lf 16711884953) (lf 101164197568520) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 7453178241490100633620) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 9060384822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117039) (lf 123159932829786) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 1103496268921569316) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 855768595756744730) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 139646433132555) (lf 103914386186381) (lf 103914386186381)) (node (lf 15503777987) (lf 1117019159478976566) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 134705074339934) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 999900283755282474) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 1044942878038360132) (lf 286731)) (node (lf 6375858207) (lf 1026943867054456843) (lf 6375858207) (lf 6375858207)) (node (lf 14564335753) (lf 1035930175722389562) (lf 14564335753) (lf 14564335753)) (node (lf 15973564586) (lf 747672307484590088) (lf 15973564586) (lf 15973564586))) (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 10469687324) (lf 12550758563) (lf 12550758563)) (node (lf 16040730831) (lf 1035953265466703956) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 15301640246) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 134704671064076) (lf 14832853197) (lf 14832853197)) (node (lf 17249067201) (lf 1044936278552674324) (lf 17249067201) (lf 17249067201))) (node (node (lf 119309428007063) (lf 102260353220619) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115557171377) (lf 1008908577555300406) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 1103509463463952426) (lf 15369789603) (lf 15369789603)) (node (lf 3227941) (lf 104465953177632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3539291) (lf 972886383914434622) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 9150287705672744402968) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410282221763) (lf 9150503900445091135552) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 8191210127429340741640) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758505101) (lf 9060401163) (lf 13758505101) (lf 13758505101)) (node (lf 3288719399) (lf 1116978477548355612) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1117019159478976598) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924200) (lf 1044936278015803404) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161240211) (lf 13690830859) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 12885606464) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 1103478675795738646) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1008918473160097846) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 122058139721822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 972868789983297572) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 83568521297944) (lf 12013887651) (lf 12013887651)) (node (lf 100344827885064449117683724) (lf 981896874993287244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657385143260479568) (lf 7010429357724455305228) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81605370723245044590002182) (lf 83571944112152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 9371810766343270563868) (lf 12819226791) (lf 12819226791)) (node (lf 186922681532436) (lf 134701986570288) (lf 186922681532436) (lf 186922681532436)) (node (lf 1040507) (lf 8781650055176219508748) (lf 1040507) (lf 1040507))) (node (node (lf 85772108734610) (lf 16643981323) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738356211759) (lf 14630469716) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 134703462531104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 972885281718435862) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 5772050443) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 136347495612470) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 1103503967784779846) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 972881984257245222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 1008889885857857560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 8486529206778466173004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 85770967105564) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 8486484144393913319452) (lf 3691405347) (lf 3691405347)) (node (lf 12765696389844703002698) (lf 1103492968507588616) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 891794094777696276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 711652314142883974) (lf 5771804683) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864796144299262110) (lf 139652607492186) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345441489) (lf 1103512761596231716) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244315) (lf 7231889373497756303386) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 123151745466379) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564253893) (lf 864793388674187322) (lf 14564253893) (lf 14564253893)) (node (lf 9076870067985174806694) (lf 1103512766159634536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 118759605272624) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 1071965575314260038) (lf 548899)) (node (lf 12819095703) (lf 1117018060974129252) (lf 12819095703) (lf 12819095703)) (node (lf 972891882010476680) (lf 1144016568389910586) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 893005) (lf 7305658325498614562824) (lf 893005) (lf 893005))) (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 11476967565) (lf 126454307012636) (lf 11476967565) (lf 11476967565)) (node (lf 14966972615) (lf 1144040757645852756) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7010528436916257636364) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1144000075715018763) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 105565599039546) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832738461) (lf 1103473178103300116) (lf 14832738461) (lf 14832738461)) (node (lf 1157564758855778496) (lf 8191237155624174780436) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 119309428007049) (lf 1026922976333217803) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151800) (lf 918839882200645686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1103492971191943216) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 14497021984) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3318163) (lf 999917877686157380) (lf 1597603)) (node (lf 2885984291) (lf 105563317338136) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 1116998268757901376) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452463) (lf 999917873659625480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758603405) (lf 702645114081869848) (lf 13758603405) (lf 13758603405)) (node (lf 4228243499) (lf 837755298235498524) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456473) (lf 7453367388276404027404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5704425491) (lf 1106006) (lf 5704425491) (lf 5704425491)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424395685918) (lf 1103490770423824406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211529) (lf 972874286601994262) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 1144019867529101376) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 1144026463994478646) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867796758692) (lf 1103490773108179006) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424565) (lf 828755801064947750) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 6778298373) (lf 1035911484024471576) (lf 6778298373) (lf 6778298373)) (node (lf 114912724082885) (lf 1144026463994544204) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657384043480219696) (lf 7674512144379207122956) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1433745) (lf 981868287690473483) (lf 1433745) (lf 1433745)) (node (lf 4362477615) (lf 8412634117704157593628) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502367852) (lf 6124994653782087483412) (lf 25502367852) (lf 25502367852))) (node (node (lf 1237015) (lf 17046790270) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 16643981396) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 14496522272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 972891878788300822) (lf 3326223) (lf 3326223))) (node (node (lf 10477894764999764770828) (lf 125353386082388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 1035947767908483126) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 134704671572042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 8412697165899917639704) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 123151745466452) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 5435957261) (lf 5435957261)) (node (lf 3422855189) (lf 9150593952646429409308) (lf 3422855189) (lf 3422855189)) (node (lf 122610379350219) (lf 1103503963624030216) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358887615) (lf 828753600833699860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 123151745204235) (lf 1253401) (lf 1253401)) (node (lf 1144019871287591070) (lf 139653010145376) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1153045214564942032) (lf 101166210834470) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 855785094605422618) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 126452897726550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077639) (lf 8412580091001303466042) (lf 15638077639) (lf 15638077639)) (node (lf 8121032805) (lf 7674476113383164837896) (lf 8121032805) (lf 8121032805)) (node (lf 3293511) (lf 8560145030894435418160) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 999913478834339920) (lf 1204357)) (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044953874766004360) (lf 9371972912422530613306) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449927727) (lf 882806691161735176) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 12684927117) (lf 864776894657511452) (lf 12684927117) (lf 12684927117)) (node (lf 6510223439) (lf 1035947767908483158) (lf 6510223439) (lf 6510223439)) (node (lf 17114800375) (lf 8560054939110678544396) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 119859250413626) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 1103490770289606676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 1044953870738718740) (lf 3227907) (lf 3227907))) (node (node (lf 7969822186296669536392) (lf 1144016568389681163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4765294659) (lf 1008911876090232886) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1103512762401538096) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162411) (lf 118760006991904) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 8560289158177139441734) (lf 1409359877)) (node (lf 3422904355) (lf 119856968712216) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921925) (lf 8486484164185122619456) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976881) (lf 5534689831825006821388) (lf 7449976881) (lf 7449976881))) (node (node (lf 647185) (lf 83571943850008) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 9150422815860589019164) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 9371972930014716657754) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 8560181039900245147660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946329093) (lf 15033524320) (lf 1946329093) (lf 1946329093)) (node (lf 12685107357) (lf 13690912844) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195679) (lf 1103509462121775126) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 909828289865531414) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 112155958018059) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505150531) (lf 125351037141046) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 1103509464806129726) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 882806693175001126) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 125355399856260) (lf 8043699234030272217112) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1144026463994560588) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 1026904286984699928) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 981870486714220572) (lf 12953460881) (lf 12953460881)) (node (lf 12618104419007622332438) (lf 1103472077786349576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007261) (lf 972859992816402452) (lf 2007261) (lf 2007261))) (node (node (lf 47830836371475) (lf 105562176487478) (lf 47830836371475) (lf 47830836371475)) (node (lf 96114251527134608588390430) (lf 15301640278) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457250336) (lf 1103478676735262756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211543) (lf 1071975468637208598) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 136348502523988) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736546106338197510) (lf 1144037459110920246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 118761215451216) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 8560289140584953397286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1342097980609806346) (lf 8486529178191163850776) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6375989323) (lf 139646433149012) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 101164465258508) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 85767544340491) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 9371981903129110954012) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066907) (lf 666609718919331852) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 828759098391920660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619751945) (lf 139647037456438) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103496269055787046) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 8560226083593100328986) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 139646433148939) (lf 2214846487) (lf 2214846487)) (node (lf 15637995657) (lf 8043699252721969889338) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 7305577260705321746440) (lf 16712016101) (lf 16712016101)) (node (lf 3244363) (lf 909831590682116158) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 1071961177267748926) (lf 286725)) (node (lf 6375596059) (lf 1144034161180262490) (lf 6375596059) (lf 6375596059)) (node (lf 14564237449) (lf 981886979388637242) (lf 14564237449) (lf 14564237449)) (node (lf 15235375275) (lf 828744803935240200) (lf 15235375275) (lf 15235375275))) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (node (lf 1400995) (lf 105563585773596) (lf 1400995) (lf 1400995)) (node (lf 14027448523) (lf 1144034160575987796) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 6272640659568023879692) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1008892084880637959) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 704566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 134702523580428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1148553160883421374) (lf 936849887495585812) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307280507029) (lf 102260219002891) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691421873) (lf 102260219002934) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 1103512761730449446) (lf 15504023779) (lf 15504023779)) (node (lf 3326241) (lf 936839987327189024) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3440987) (lf 130856380727406) (lf 1335431)) (node (lf 53330676293649) (lf 7084252369413516525592) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175256455500754599946) (lf 8265060184905422045248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 1044936277747367944) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887797112474236461066) (lf 85770966892555) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103365905514636) (lf 1008892084880850972) (lf 103365905514636) (lf 103365905514636)) (node (lf 15101206735) (lf 1035953265466703958) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 909828289194442764) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 12886040640) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701855) (lf 134700240994326) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 118757322391574) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 105558888153099) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 112155823800374) (lf 6644359235) (lf 6644359235)) (node (lf 13134568226422340206628) (lf 16443441336) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178801) (lf 122060286967840) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 1044957173837004894) (lf 4630618117)) (node (lf 11476983971) (lf 139648178307096) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726385) (lf 6272559594774731063308) (lf 7315726385) (lf 7315726385))) (node (node (lf 385055) (lf 83571944095768) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8412580074508629049372) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 9372063007504822370404) (lf 186922681647172) (lf 186922681647172)) (node (lf 9445854497302812229816) (lf 8781559983183671934988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657349) (lf 15436177510) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356244535) (lf 136353133035596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479630) (lf 134701985955872) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 1117004865827602443) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369543875) (lf 123151745466422) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 1103512763743715396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 1116976278525345816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769924) (lf 9371927886321861476428) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 972859992279531532) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 1026906483659030556) (lf 417827) (lf 417827)) (node (lf 136354476007576) (lf 1103486371437723656) (lf 136354476007576) (lf 136354476007576)) (node (lf 69826438225983) (lf 972862191839690772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 5637586955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 125358956118106) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490649) (lf 134704671260708) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408153) (lf 909811792090497050) (lf 3408153) (lf 3408153))) (node (node (lf 121506572230797) (lf 119855827861590) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503843527) (lf 1144040757645852726) (lf 15503843527) (lf 15503843527)) (node (lf 8781695141208057757862) (lf 134705745428584) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 1044936280029069354) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 118760544862278) (lf 548875)) (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 15638077577) (lf 1116994970223018042) (lf 15638077577) (lf 15638077577)) (node (lf 15168258218) (lf 101164196823048) (lf 15168258218) (lf 15168258218))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 11879669925) (lf 119857237147676) (lf 11879669925) (lf 11879669925)) (node (lf 13893198023) (lf 1117018059967332436) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 8191102043237306908684) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845489248239752) (lf 1116978477548142603) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136352328261784) (lf 15435874358) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853149) (lf 1103509461450686476) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 981886982408585274) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695665) (lf 1026922976333217846) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892579) (lf 134702523875376) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 107764488110112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3162463) (lf 972891881472655422) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 9371648634557661675544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758980291) (lf 981890277923520576) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8191246156226359771144) (lf 17114718415) (lf 17114718415))) (node (node (lf 10537246853) (lf 136348502523915) (lf 10537246853) (lf 10537246853)) (node (lf 4228259887) (lf 1144000075715231772) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1144040757645852758) (lf 15101206673) (lf 15101206673)) (node (lf 141303956300009) (lf 7305766414088694906892) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 119859653066816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364418591) (lf 134702523662358) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 972868789043773462) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 1026926277217255488) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1026932871938015286) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 134705745166440) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3309873) (lf 118759605174308) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 83568655515672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 1026932871938080844) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385143260479536) (lf 7231790286609372577804) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187979) (lf 83568655269899) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 918820091528314908) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 16443179131) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 8781695091172493295628) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 16644137080) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211743) (lf 15033172052) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621381278) (lf 134704133701664) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244303) (lf 972886381230080022) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 9328836692) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543813) (lf 139646433148982) (lf 15369543813) (lf 15369543813)) (node (lf 128108608643239) (lf 1103509465343000646) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 8191210143922015158310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 95668720124038) (lf 1035911484024733720) (lf 95668720124038) (lf 95668720124038)) (node (lf 990906280989720716) (lf 9150611993433217990732) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 85765531074571) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 9150566931048665137180) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 1103496267042521096) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 909808493555613716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83573018345606) (lf 9328836662) (lf 83573018345606) (lf 83573018345606)) (node (lf 1144019871287689390) (lf 125359358771296) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9445746397716005191888) (lf 1103475378334548006) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 123154631229526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15637995717) (lf 864793388808405050) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1044936280431722544) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 936859785516154954) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1117018061242564708) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476048404616) (lf 8412697184591615311930) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315693645) (lf 972868788104249352) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 12685025445) (lf 136349911810076) (lf 12685025445) (lf 12685025445)) (node (lf 16040714439) (lf 1144050653250650196) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7305676342096147333132) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 1105974) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 1103475377126588436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162371) (lf 8191246162823429537812) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 1116994971229945914) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151792) (lf 105558753935414) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139264549) (lf 1103496269726875696) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260711) (lf 122058139484192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 972891882009526342) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 112160387203096) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 1144019866924793920) (lf 14698504387) (lf 14698504387)) (node (lf 1144045712428351662) (lf 1044953869933412360) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7526974222789667537028) (lf 10201653272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8043618171436002656284) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456441) (lf 8191237151226128269324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946361877) (lf 14630838362) (lf 1946361877) (lf 1946361877)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658223678075989245982) (lf 1103496267982045206) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 1144019866924613643) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 5772050486) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1103496270666399806) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 828759099599880230) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069256880132) (lf 1143997876691976216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121510062301387) (lf 981896874993303628) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007735) (lf 972858892767887372) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 981868290979348504) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 8486421093999130017820) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 675614719150833672) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 6272568606372032331796) (lf 2105589) (lf 2105589))) (node (node (lf 47830433718291) (lf 102263641554998) (lf 47830433718291) (lf 47830433718291)) (node (lf 96111964126363120197550110) (lf 17046683732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818512) (lf 134705073340448) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195157) (lf 8560226081394077073430) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635348) (lf 125351037141003) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687883331) (lf 1117012562409111606) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 1103509465611436106) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 972891879862042662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 8486484142194890063896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 125351037157460) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 972862191302819852) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 918820094950866972) (lf 2214731785) (lf 2214731785)) (node (lf 20669939748) (lf 9371954881531346681884) (lf 20669939748) (lf 20669939748)) (node (lf 122610379350171) (lf 1103509461182251016) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310388959) (lf 7305658332095684329492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768341) (lf 125351036895243) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019321196232862) (lf 126459138850916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1153045214564909264) (lf 1103489671985922086) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440925) (lf 936849887898239002) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651824268) (lf 136348502523990) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14027382921) (lf 9150449853951027707962) (lf 14027382921) (lf 14027382921)) (node (lf 136904835916005) (lf 5534689829625983565832) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 999917876343980080) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1044949475108126800) (lf 1335429)) (node (lf 35736342732825) (lf 1144040758250029158) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 9372062984415078187066) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 891813890416492552) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 103365905563812) (lf 918820090991263772) (lf 103365905563812) (lf 103365905563812)) (node (lf 6510223437) (lf 1117012562409111638) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 8781415867995595816972) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 12482723851) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 123157785346106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 1103496267847827476) (lf 53332690001999) (lf 53332690001999)) (node (lf 3252619) (lf 6125012669280108625942) (lf 3252619) (lf 3252619))) (node (node (lf 972878684850667656) (lf 918839882200645643) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5033730115) (lf 1026926274868150326) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 134702926594110) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195179) (lf 1071961172301299744) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 8781650087062056714310) (lf 2483101701)) (node (lf 11208532131) (lf 123155503644696) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9150566950839874437184) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 5682263784414951669772) (lf 7449944145) (lf 7449944145))) (node (node (lf 90119) (lf 837753102634795032) (lf 90119) (lf 90119)) (node (lf 11879702699) (lf 9371783744745506291740) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 9372063002007264231514) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 8781541968785162420236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5704491029) (lf 15301927012) (lf 5704491029) (lf 5704491029)) (node (lf 1581245) (lf 119860458373196) (lf 1581245) (lf 1581245)) (node (lf 140202833862863) (lf 1071939182941552662) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 936849887629803542) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 126450682986550) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1103490773510832196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408183) (lf 891813892429758502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8412634115505134338072) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 8265123241897275113548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007715) (lf 5682272791614206427148) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 1035911486239457304) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 1026906483659014172) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 1103473177297993736) (lf 16711950553) (lf 16711950553)) (node (lf 2007229) (lf 6125012668180596998164) (lf 2007229) (lf 2007229))) (node (node (lf 47832446984211) (lf 105557411676171) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691405487) (lf 15435874390) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556703776) (lf 134702523777060) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227927) (lf 747682203089240090) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 136347495596043) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 1035953265466703926) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 1103503968455868496) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 8781650069469870669862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10994520702000933650442) (lf 9150611964845915668504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 1008926169741606996) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 855760899175350284) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 85771235786780) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 12482723894) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 134699569905676) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708850118878) (lf 855785094202769428) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1261025489527685140) (lf 864793392096739386) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 139653412798566) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 134704671277094) (lf 6778806339) (lf 6778806339)) (node (lf 3178785) (lf 8781587012478017601562) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 1008926169741606923) (lf 4228128799) (lf 4228128799)) (node (lf 14564335813) (lf 8412634134196832010298) (lf 14564335813) (lf 14564335813)) (node (lf 136355080093924) (lf 7674512142180183867400) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342667) (lf 936853188446388286) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 909834889216999492) (lf 548869)) (node (lf 4228112407) (lf 1144034160575987723) (lf 4228112407) (lf 4228112407)) (node (lf 15637979273) (lf 1008908577555513402) (lf 15637979273) (lf 15637979273)) (node (lf 15973761226) (lf 7305586267904576503816) (lf 15973761226) (lf 15973761226))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1532075) (lf 112160655638556) (lf 1532075) (lf 1532075)) (node (lf 14027448519) (lf 1026943867054456916) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 1008892084880637963) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 14630469686) (lf 136902151184537) (lf 136902151184537)) (node (lf 990912328639266970) (lf 1103490769752735756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067257) (lf 118759605043220) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715094462601) (lf 102263910203450) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 102260353220662) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876195) (lf 1103478677137915946) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 118758396182560) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1044957171689521246) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 8412417942723020161048) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 1071957875511640072) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537279629) (lf 1105931) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 1026906483658768412) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1117018059967332438) (lf 15101206733) (lf 15101206733)) (node (lf 206716307161192) (lf 118759604977676) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 13690830855) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 112163071557696) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1103473178237517846) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 972867689532129302) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 981890280943468608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 112155958018102) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 14497022075) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211569) (lf 127557845188640) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 1071984269159415912) (lf 2483200005)) (node (lf 12013854883) (lf 864774695634255896) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162573) (lf 9371972915721065496640) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315529777) (lf 6493920523659648335884) (lf 7315529777) (lf 7315529777))) (node (node (lf 647199) (lf 83568521052171) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8486367050803601473564) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647124) (lf 134699302215688) (lf 186922681647124) (lf 186922681647124)) (node (lf 9187586568371679461560) (lf 999917873928060940) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 702645114753925252) (lf 16643981319) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244527) (lf 139651667968076) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 16443179040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 972881983183503382) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 1144026463994478603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 125351037157430) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1103496271203270726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 1044936279760633894) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 1143997876692221976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936861435992506508) (lf 8412724216084984234060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 8191029985643268849676) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 10469212171) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 1035913683047989276) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 101165002129428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87421443301523) (lf 9328820278) (lf 87421443301523) (lf 87421443301523)) (node (lf 140200551866543) (lf 126458467762266) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490641) (lf 118758262661156) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162395) (lf 118757590827034) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 119852807929867) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 1144050653250650166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 134706148081774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 855785096081817648) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 999907981276201030) (lf 286739)) (node (lf 12819095707) (lf 1144037459715145824) (lf 12819095707) (lf 12819095707)) (node (lf 15638143113) (lf 1026922976333447226) (lf 15638143113) (lf 15638143113)) (node (lf 130857051963562) (lf 118756382867464) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 352267) (lf 3441021) (lf 352267) (lf 352267)) (node (lf 11879669901) (lf 123155772080156) (lf 11879669901) (lf 11879669901)) (node (lf 14966972619) (lf 1144039658134208596) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 8560036924712169029644) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 16644513944) (lf 16643981366) (lf 16644513944) (lf 16644513944)) (node (lf 15101305037) (lf 1103512759985618956) (lf 15101305037) (lf 15101305037)) (node (lf 17249018049) (lf 972881983049285652) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280490633) (lf 981886979388424203) (lf 119307280490633) (lf 119307280490633)) (node (lf 869299194305118384) (lf 1116994970222805046) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859779) (lf 1103489672657010736) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 108863999754272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3244383) (lf 999917877283504190) (lf 1335443)) (node (lf 1335331) (lf 10200989720) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 1026926274868314176) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 972891877848776712) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093893) (lf 702645113813434392) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 7084387479601361141788) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1144050653250650198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956299993) (lf 7453340366678639755276) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220629) (lf 1106004) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 123158187999296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 1103486372377247766) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 8191102048734865047574) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 1026926274868150283) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 1035940071326974006) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 134706147819630) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375413) (lf 1044936279626416164) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 981868287690719256) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 1035940071327039564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657385143260282928) (lf 7305577262904345001996) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1187975) (lf 83572212547608) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 918820091662532636) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 16443441275) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 5682272796012252938260) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 17046757502) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 15301640276) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915530023070) (lf 114357464334368) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260687) (lf 8191246163922941165590) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 119855827861588) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1008926169741606966) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 1103512763877933126) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244351) (lf 972885282792177702) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 1143997876692238360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 9372062994310682837068) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 837755296490422283) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8412724189696705167388) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 134704671031304) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358953199) (lf 118757188173844) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 86871620378758) (lf 119855827861558) (lf 86871620378758) (lf 86871620378758)) (node (lf 1144019871287689374) (lf 126458870415456) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976714764496) (lf 1103478676869480486) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326235) (lf 8191120065332397817882) (lf 3326235) (lf 3326235))) (node (node (lf 990895282651873428) (lf 125353386082390) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13356277897) (lf 8043645209526441345082) (lf 13356277897) (lf 13356277897)) (node (lf 7047274597) (lf 7231754255613330292744) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1044946176573243466) (lf 1106053)) (node (lf 14966841503) (lf 1144039658738401380) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874094915720) (lf 9371954898024021098554) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 3359103) (lf 1400971) (lf 1400971)) (node (lf 11879620749) (lf 139648446742556) (lf 11879620749) (lf 11879620749)) (node (lf 16040845519) (lf 1008926169741606998) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 442379) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 12482936890) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 1116994970222805003) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231119024) (lf 105558888153142) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520133) (lf 134704671359024) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309863) (lf 127555697704992) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3375457) (lf 999917877820375110) (lf 1089541)) (node (lf 3422871587) (lf 10201235480) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976937) (lf 1071975467697684488) (lf 7449976937) (lf 7449976937))) (node (node (lf 139275) (lf 10200743947) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 8264979100320919928860) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 7453376395475658784780) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 134704671146006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 882806692101259286) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 112155823800331) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 119852807913526) (lf 15235375299) (lf 15235375299)) (node (lf 57731273482311) (lf 134704671473726) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506485) (lf 972874287675736102) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 864774696976515096) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 1026932871938097228) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 1008889888475185176) (lf 1302667) (lf 1302667)) (node (lf 1369129474381430800) (lf 9150503880653881835548) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12618104422856248672326) (lf 134699301470216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105565) (lf 828744804740546580) (lf 2105565) (lf 2105565))) (node (node (lf 30238650343447) (lf 102258474139659) (lf 30238650343447) (lf 30238650343447)) (node (lf 96114251527134608856891422) (lf 14630469718) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 193520556818464) (lf 134705744511008) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227925) (lf 999917874599149590) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635340) (lf 126452897726548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687948871) (lf 1026943867054456886) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 1103512764146368586) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 999917875672891430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8486511163792654336024) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 126450683002964) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 8191048000041778364428) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 918820090991050763) (lf 3288473609) (lf 3288473609)) (node (lf 20669939732) (lf 8486529180390187106332) (lf 20669939732) (lf 20669939732)) (node (lf 121510733373595) (lf 1103512759717183496) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388927) (lf 972868788909555732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13745439023113) (lf 126452897726518) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 1103490771497566246) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473693) (lf 7674701303260138422298) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 136347495612427) (lf 1302559) (lf 1302559)) (node (lf 15638143175) (lf 918836584202731578) (lf 15638143175) (lf 15638143175)) (node (lf 15638257893) (lf 828743704423596040) (lf 15638257893) (lf 15638257893)) (node (lf 3162443) (lf 1044953872617766960) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1071971072872398928) (lf 1597573)) (node (lf 53328528777241) (lf 1144050653854679160) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 918839882737614912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735087) (lf 936849886690279432) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96768433094796) (lf 85767544553500) (lf 96768433094796) (lf 96768433094796)) (node (lf 12396644407632502292496) (lf 1026943867054456918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783975) (lf 7453277316283856453644) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 12483387450) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 125356808634426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 134704671129620) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 6272586621870053474326) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850651272) (lf 105562176651328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 5570601027) (lf 1035933474257109046) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 118760543928352) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 999917878491463760) (lf 4630585349)) (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (node (lf 59928551710789) (lf 8412724209487914467392) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944113) (lf 666609712812425228) (lf 7449944113) (lf 7449944113))) (node (node (lf 253963) (lf 837753097467133963) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 864776895999770652) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 972888579582279692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5704425477) (lf 15301959780) (lf 5704425477) (lf 5704425477)) (node (lf 12953559197) (lf 123158993305676) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862815) (lf 134704671178778) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 118759605059606) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 1008918473160097803) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953868503918561476612) (lf 136347495596086) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273252903) (lf 1103496271069052996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 909828290939273254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 8486421091800106762264) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 8412697194487219961932) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007699) (lf 6272568601973985820684) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1035913683047972892) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 1103478674856214536) (lf 15101272217) (lf 15101272217)) (node (lf 1810621) (lf 828747003763834900) (lf 1810621) (lf 1810621))) (node (node (lf 47832447049751) (lf 105562444922934) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405471) (lf 16643981398) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212121) (lf 1103489671851704356) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 765696601867157530) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 136348770959444) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 1117018059967332406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 1103509466014089296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 855785095679164458) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188963496839159814) (lf 3473785) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12550791339) (lf 9371981900930087698456) (lf 12550791339) (lf 12550791339)) (node (lf 6375989319) (lf 1026940568519524436) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 909804095509102604) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 85770967367708) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 12885426230) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 1103473177566429196) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708850118846) (lf 882806691967041556) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1261021641035644936) (lf 864793387331960843) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047604256) (lf 139654620758136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806307) (lf 118758396878886) (lf 6778806307) (lf 6778806307)) (node (lf 3211553) (lf 1044953871141371930) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 6375612447) (lf 6375612447)) (node (lf 15638077637) (lf 9150503897146556252218) (lf 15638077637) (lf 15638077637)) (node (lf 16040878283) (lf 972858892499451912) (lf 16040878283) (lf 16040878283)) (node (lf 3375437) (lf 118760007991358) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p38701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b2139c07104e5478e01c80a2a3c3035416e51df8e6a1e7a38ec0f708f21c728eec47100ca0e8c1ed51db80ca0f6a8ecc0f708fe16fc38e474d81961d3439a807a8ea71d4c06551d780ca05e40b151d58e6a202a38ec0650e39474e07180dd04d9467e0bc919ea3a31d24065511fa23e09928e7c345069e2c92435c88d10d619a28e6c34915f9471e03291c6a2331cd43d4407fa23201fa8e5c0f52393019403f51c7807a01da8aac17901ea0aac3cb512b80ca00fc03c479780ca4554419879704c6003c002912aa2ab019439c876122a9451e8a382688fa3215c3e851c5858245f2898c015019644c438c51c382364706037821502d51f9e43a87e6a37f08fc15051bd823605a20b6c06f02d91fd63ea87f4a3770e1c16e51b982360532392c725019546de0b9830e8e971d2c0655133862e032c89981a4a36b465c1c051b3a2de089a8d8c06501da027c03c91af8e6a1d028d6c11702c109e618b8278a35712dc28c84eca3531464660518b80e2462a8d3c2c106e14676071919ca34b023c13c51a386920dea8d0c89b0f8b22343e2519f80ca03d40fd822702c21d743c047a190ae1e828cec0d105b9466e40687d50e8d1e8e02d814c8e8b1e8c4198744a3330afc16e519790f61f6a8cac2bf04d91a9e35391938da621e4446888aa2a3034406e9150a32301bc08d816ca31f060c1c9518d896a4432395c72b1029462e15f9112a16b42d42ab51898d0e1a9a8c3c89b10472234411487b90fa21ea3a8c7510195461640f883f113d20464468810a1e70b8c17b47c386f643cc3e146eb8d22147c375518385c60bd28c0c2e906a20c6a44bc899112e44128bfc48b01d145f6107837482d301bc1098168a2f709ec8bcc0cb22621e723cdc8850f3545de0808086a2eb03940738374a2e708d42e2826aa2e321d43c9516f8f021cd643a8734a2db019c065914d02c945ae44c87c2a2d30bd48b3d1030d4d1cfe443873ea0cf19a4369906710d1459639786eaa2c7416442151618b4a448e3349123108545660478069046a456413d915f8f22452e443879ca28f452c3c9478f80d24562392c749110a1cf2391c7f501961c943a947178f1e1e5c38b87230e621fcc8a347ef8e9a032a38ec0cb0e921d3438b871d0e621fbc8a3d14700f5457643a87eea2b71e5c41987f2a2b308d413251578746134c1ef515580ee000c0b05153813e0b5c39f87a7910e1e9a8a8c04f010d453e04c848501d145268a480ca8ebb21d43ae514d8eba452e43a874ca2931d3c84e81608f5b1c8c3d65147800e0f6a3acc8850eb14516033803d01ea05e48a1c0772233032c88c8730a2830b2c89fc07104d944f642b876ca2771fac3be5127a24e1e3a89cc20102c144de442878ea26b01b40434769910e1da23f5c8850fd544ce3b49131910e1d2a897c77d0451071604a81c4a25b0dd416083988ebf1d7c42b8794a257058403b91298eb2449e4428730a24b1dfc3aac8870ea9448e44c8868a2431c8c3cb511f8f2e032c3918750838f02540e3511d846a098a0e3c123038d446e16b80cb0f4a44664428748a22f03440698374a22b01c41659113847a09b2430c64d0e531ca44305111a0b61a9282ec6e90e5f225c397888991121b4a3e0c095038d0dbe343905c86db0dbc071836c8e5b1cb43e050dda1ba1f0a887c247049219fa886c4c722172054354872b8e562202884c21f0aad441e054846ca20b1a1c87050cba1961f0a881c8790f6322343d8472790f61c9c880c7db06f543fe168837aa1fb12cc26350fb842e0dc487cc0e70a994396369855921ca222a87bd0e70aad43d684a8034a1e71cbc3eb50f18aae12cc41d90ef9026131a876c6930dd543ae111837ca1d31f5c3ddc8990f75439e40890e5911a20e2871c22106f9438636586ea8f671ecc1be87270fb5437e44b90dd91321eba86dc2f7212f1b4c84b87b2a1b312cc85f50d782b20c0a436c86d0cd143563ba881390fa204a869c69b0dfd4346414883f0f95433e407882191322082866c8212197226443b50c98e4e1efc18150c78cd2209443e886ca18b203c40cc8991031430e3ba90c190fa1eca85fc69902b21362837c66d20dd42f619f86e0a177142c217846490b71b2c373864b112e226442d50b98d4a42de2aa90b590f621f441d50b38e0e1b0a858c693069e0c02857c4b3098942b6120823f066542ae1b0832ea15301b408380868acf0ebc2b346c98e1a1b22853c3390665429606880d50a8d428e38590a1867a1b8284fc7f1213b215c3af509b81b6038401a50998da6211c84bc87d111d425612082430cfd424e34d8544a12301cc360869d07cd423e24b80e8a11b0484260508b8e1e1b22844c69d0d8d421e018814e905b221441650858a1e11b2841c4dd0d91420634086c8a0ff1a0434d86c4a0fb127c3f58885100d41ee16186348acf026424684368a93159c2b086e08a8b15240728544a0f31b4c1bd888b111a1f6283bc66f20eb144c839c3410dc141c6337906f867e41b628986e0a0d713ac834c6d31042419e44c8888a0cb1a9c2d28879108b223442250638bbe09d2830c121025607ba82fc4a5095a03a282ec6a70dd2416e43b90599132225a82bc68b0d51415609581c2a0a71a3435450518d52413e32d82f4a09b1b3c1748345063109d612282c504e9412e3668519096e13aa224c6130891) (ReplayFast.packedGroup 6 0x1b8294cc039088a01e494bd1af01414a56874837aa527041c9245291803644d2947c5870b5949260279248a51b061c854528b881e0662944c2b50fdd4a1e3988078a50b085c1b55283862e0acc3b3879b2506003c8d25283862e080c0d2528185820b721afc35f01d149fe1608217240149f610b908e8f1708cc13d878b04a949ee31a92798b1a183293bc39b07b149d608d8170a427084c0379212a4e71cfc3bf5269892e49a2938c49307cd423e167908ea4df161c306515ba2b60f72936c58d0bcd49ae8b78228a4d31bec9255267807203b43a2526585c60c62931d18321ba0c62930c4450141497e06980d106d5497675b85bf1d85496e17a87b10fb20dea92cc5d107cd495e3af826aa4ab058c84e871ea4a70a6c3704461820a07a423080b4a4a30ba418d916b1111493e3fb87530e621fd403d800707b149362698164a25f1fdc897524b859e18d2924c18d2269491e336860ca48b085c2a35237a46e0daa921c3a707cd490618a836aa47f03dc11a82a904f6486c3cf523d8b6a0f9a91dc73500f548e60289134a46f0b3c37e52358b7e48ce1cd83daa463121c1f3522f892a03a2916c611107d48ae19f81eea4531bec1678372a44f42642d35225879241bc2d6522389ae488640f886ea43f0ddc185521d842605ba90dc7352391486639a8078a42307e40e5803b00ed1d1604f874504f5477e8ef807aa4071b4c1d6c7df06f90eae1d683ab0cfd47c610287f6a3cb0b3c3798372a0ff1c1c83f478b8f161e7a8f1c72f0dcd476e0279134a3b3223c8ebc83d0aa9474615591b0a2a345440b551b181e2010c8a95181900a223a8b9c11b02d544e60bc9138a2cb09a48acd15b07b5421e00f9086a2a7022c8a9472581161c9288fc069223d451e0349146a2af1b2c8b2471d81221c728aac2ab23b11c8e23c87228e2f01ac38b514583f6451213cc08f04f143b607c849ea12302448f85083856e479244cc06b22e5225623d91569127022c8d848918d024242446c1fb2421222e0399202910f07ec8eb488583f6455243ec47323b521d604591e290db0ac48ac48638d9e46021b7c6cb06dd216636590ec90af1a04841407b80ca01ea03ec06500f901e6032807889df1b3427744eb8d9a13aa0d2c08d0349098e03482628147022c051427b811e09ea0d3c08d034d06ae04681aa87b701ac1ed409f8116027a210c09108410f6603583d887bf01ac1ef43dd80d60f720d4c08d0351099e034826684d701a4135426580d20992134c06904d10596033816482c7019c0b1416180ce058220fc091083d108e04884228143022c05040a581160292224c49d0891109604884248dcf1b2c37343198d9e0c62278c6cd09e113b636684ec86431b3c190431f8d9e0c7a18ec6cf06390c6e367831a8dd31b2c37446ed8d961bb2043c06f010d214e43e886c90a321f4428481d90fa20723dfc87d0f7d211e43e8846907f22344454801911a20023b9c88d0ee51c6e43a871a8f1721d43c5475790ea1d5a3fbc88523a11c5644287148fc322143fb47df8fc21f7a3e6c7e10f991ee63f087b88ef71f843bd483d907e20f2414c83f1051207e41f881e902b20fc40a4805907e20123bcc83f0ef1213e43188529007218c401484990c62122390c8990e4120d644c884e8fab1f5441a480d8faa20323f4c7d50fd120ce41988588f1b20cc3c6483190ae20c23c1c8570f051c6644387188fcb221c3f24789910e1e22369c8950da5223e44986d29117222c369487391221b4a438c88f0da519a6439866890df21c4334486990de19a2390c8690cd1005639080148e3f1c7c00a471b8e36005238cc71900291c5638a801480ef03d40328076a23b01a488e5139822e019c89c517783f245da90bc101009a44d28cac071232946ae36691aa8dd71b2c37550b38d0242ca364c6810d9142263409088a1171a048454437813210da2d7c6830b5d418e038906284e301c4138426f80e209ba360c6810d8105c60378170816b024c05a416b80de05aa2d6c6830b5916ce34185b28b631a0c2d846c38d021b0a363c6810d8d1b1634086c4a0ab025482a41c3812a070a0e0c095038109d60388274a42b1c243705213859e45fa8d9c183232146b60b9919080ef46cc03b5177811a044c0e581a483db163c01a416f80de05ba0f5c1ed0dbe07aa3e9c2ad01f60de416b47a7809a01bc8bb479d8f4e1e723d0c20300d20bfc8d643e780e60f9a3b6c7a10ed91e4e41987d2872f1e4c43a87ce871f0e5c36c838e9e773efc17f8f3a8f2f081c3cb47fd8faa1ff2854c0512151021e02780868ecf22143b3426d80e200bc1365211822205d40b0520f8546483608182dca41700c41e85209812a0844900511380e2444a903c23d059a44fa8bcc23d04b51d3e06880d50a9d09f68bc827c81971d3c0655177830e45da902c4df0aed480e085848701d1480608591ff891203a2392c72501452abe54c834f155d021e0c08086a3fb0b0c16e51fb85820dd28fcc379044d47de074810303e947d63f587308e470194048872323b9219e43387e10fbe0e028f9c7690fd947c61d18424a28f451c065511d856244728f7c10b23d91fe644387f8a3db025c15e80e88e9301940658749110a1cc403d8005223d4536065914d02c547ae08191e980e20afc07451e5840602348f251e785fe1e5a8f2c11705fe)) (q (ReplayFast.packedGroup 6 0x4fde2bd9066a7eb026404a850d0a094fce15887f6a7e305647a053ef805644fa9f6c2f10cfd4fae9bd8556a7d3129c2bb53df8132024c9ef486f90de4f9e40a84c4a7cb144c23453e390f2414a9f0c6350c1d4ce630b86e8923f3b9c76f81cd1c91235628488d4916722cc4a69339123d4f7e2538468a7bb0bdc9e7c7b911061aa299cc919067a024c04b82a3049e1a3486bc8fd0d51425e049809705413b762d28ed590921ed2767c2e1026a0bda735c2e105ed3976049809503d527a619f93bc939b20cc3a8498786a20dba4b6ce5d1cd60bfc7384967a6721b4a4acd097230523f643c87b12305235604c80950a721412459c30727a622ca467d3d5119312d426348b3860e22cc467895912ce0b8c17b87b7102a43f44b648b3916604d409e88c8916722cc09c88fc919f233c01483070032051c9e78097012a23244c382e905ee1ebc3dd89cd0d3205647678302919f23a448f8029060e00640a380d9005644fc9e788cf11aa0ba404b809505ee1ebc86b8ecf02b20bfc4f481a31db93b3e76a83171d9d435e17487bb22d60c6c0d189e91ddb1a6486b48d585d2025446a82f703461ebc7678edd22d60bfc18d48cf860e026404a88cf0a0e12c417493d893db1edc40a84c6919f0ba40148019028e142428588cf05ee1edc40a90fd13d9233e17482f70f6e205487e88cf0132024c10f84cb1c7e3bb4220892ca7b71a640ac813709b2431426353d9898e4f5e17b93d58f72205a9e9c0930052006404a814d03d54f46049809705454f3e06b802902e13e761108f9ca79b21cc394864aa7970cf40498019012e00ac85193c9a59a0a8a430c86110e54f1643988490b454ec615080d9019a0b7296ac47925a9463e00c802b04b54326367883e9dc31b7c36b918e9cfb024c04a8e7d1dc13ba634693c49cfb4ec477481cf1cf93d8e864889c9dc33b847b153c78c26223a9e2c3030d521cb444153c385c6436a9e0c51b09d94efe01c8079235e21d29dec093012a14440f850efa1de21c29ddd33309894ee636f8398a76f1a9443c93b5908a20fc32e85a4a767220c3524ee19dc2074473853b1839607347254e81839e3a029d7c2bf27554eb604782a90ea14eae11e826ea75315349d3c0d1095d4e9603482310e294e8e2e283dca743045c8a6539f812211ec3fb539d856e082c3f7539b841e0ca40e053998d1e1ba29cbc61126b1225e44b8876a073411c7ec85c520714e5625a84eca7274de4074809506654e4621e843b1c994e3e326938d8e5221fa960d2c107b14e2e8c384eca7130c24362538788e64b441ee5385807210f4050538389d2107a9c0c5df04dd0696100811703494dfe160836aa6fb46bc04f537b907a223a9bcc097058e03a29bbc111022e38f29bac1290f814dce38c8732a29b019c8a653718e121bf29b7c2db067a02ac150479d85520b5c3ce91a4a6db0aa4119827aa6d708340918170a6d3083c19482c706d54d9e86087daa6cb144c05981f4a6c7137c2b853618732084c8fd535ba6b60e629afc4e10d914d7624e885aa6b749fc2bb53598af616929a7c4b3269d45862bd9160a6af147c9aac6eb26a7155c9a8c83d113d4d3e37584c7102622729a6c5110ae14d2e38786e082a304740e0414b82a2006c0a553498c2222229a3c34307254d161a486d30f9a0c729a1c2c706e54d0624b8634a67f0414257533d8e1e4cee18386c4a6731dec0ec533790e61ca4329533585c21ee417a5333902a223a998c811108a168c33184c4a65f0ef4227532d89662044262532b86920c72994c61310e14ba630992e8a64f0b841a78302a64b1f1c86090f2a6470a1c85353218b0e181a98fc343065d4c76285842f0a014c662869318a63720e42aa5319836e140a98bc58b00694c5631e86e6a627146c277531191021aa2987c08d01224b7c25a90ef10490c7e333831ea61b1a1c354530b858e0dc2984c8790d514c1e24e861308994c162c5858900694c0e263812f03e94c0619c86e0a5ff465c1be52fd827a076297dd16b0ee14be61438608a5ef06440f752f58da6195435452f391120b8c8b5831ea5e30a1c19652ef9006209a976c2e3063d4ba6048808b25d14bae8c986a8a5d3127422652e78df20cba972c08d0116075e11081d6a5c746ac41292e190f61aa2190c2e906a20c8296fc4b509e145f6163832922f91fce03487f322ba44843f7800b04c94b76285850690d317244278868a4e7089c939809ea5b7016405a52d980b6096a96bc73f0fd93a8607c80ed01ee3a8296ac3a325a70f6c968d1f500f5427e03384d3112a427c0b252cf83a2027a966c68304b54b2e01f92c981ee01ea963c58d0c0d0d5615683790ea21e4c1aa52c58a2207d2961c03f07b64b068fa8078a57f3b142e28eb6a57b013405a457589be15be2ba86d70add4aee10382ff02c11d1615882350e894ae60798045088a028a95bc1c1038a04ac28052b580aa0532959c03d00f507b62c881eca563139c2a352af891215322edc031023e04841f385d78bae176c33f5221a442136a1d9d21703d50ec61d983b10cfd44ce04782b3226509f604782b3062e09f2956d12704c93fee8ac82649e773cec7fd52ab85820e1c95152a9896a13aa953c231238e4a968938262a2b7456c13352a382160b72950c1cd044d4a7e23a87f6a53b01bc10980e8a53700e403c438b8716) (q (ReplayFast.packedGroup 6 0x11a2988c68b09ae207c98854bb8e7e027aa5bc1d1296d52e604782350e3152de07780a0a96b05043ab876aa967065c46f54b185fe2212a57d26b00f152b62c285aca957520c1c5c38d071552a630c85c6a94f18641a79398a94b1ee417d54a39f9e232aa50c6a522060bdaa4fc0f705561fdc8a68731000601e2a4ec235223d1e3e158878ea937008c00b814ea933225c8c45497a2e20992a48c69b0d8152168b38e6aa8db008c00b8173029951a632d82f6a7cf21e43d88e6a847308e411b8720a7431fc48ae909d0fde00240b152d38b0a16ba485c90b044226c2961c7f90f21479e15b91e68bd31ec417d45e58bd219cc2f24f5d83f63d7279bcf3702f23e3290cd2190e81496e34386e6a3af10bc30350b3816611b2824c33b06e1410e1d1841ea08308049d0503f90f21ec417a503b8046005c0b9814d1f9d40d6009800525a540ce34d90b29fab0ceca424fd187821f943994fab8046005c271814c82333eac08c84e311693f3e037806d20753ede30893ea9f572454a3489328233046424c8fab208651ac38386c1126617ec49e904328d61c1c36085ed00e601b420985f907722504308857b0b46212c4978815215d3eae08c807300de3d5c81b849900e601b449984d10832104c2fd85f90bda0ee449e89410c2215ec2d1884b27ce24ba7a9c49d12512196170925a8ab70e6c9614119a09205cc81990430ab651ac38386c10bda40fc34085fb0bf2046407080cf126e24544a08f5310ca12ba76ad3971daa0bd2432c915127a037c06e807300de21947a682ff20560daca21892300e623941108f9e90cb18442e2864b23ae219208cc017004a096c06780df05ba01cc038806f00da018c70a8d7f1faa3cb47e88fab1f6e0ffc01e80f71f9e01e44538915128224f41cd859b0b421cc434b82e104a21c5408c90669ea70374039806f1ea640d417f85c5205a48a4820546b81c203742a65049a07e0c24824504381c20374821503fa0920c1ca358932a06741242ad806f1eae40cc1839474a067156c039903700e23f5c0378f57207e24cc9f880df01ba018c453891502be057417f902f06e61a6c38386c1290617e41ff8ff5128240cc15580f704be0f5c1ea803f22614fc60368e329f9b0d3c7e650498ab6408407080dd20921c1c2a6504981c2037436290438d36153281dcfdd207637dc037806d207b05d4702503b80de3f740368e0c9fbb3f740bc817b1dad3f7677381771e450596135875f02c93f6e01180170299235e0bc8f948ab7235c06e946d01c21534821806f1fb6156c936897727e227ca7edc0e101be01cc03885b50c6a40ec7ed8fd30b763f7281dd049207616f481e50498b7e171482450438d7e102480d48d7a8da038406f80dd11ae52442da840909c618d42a688e30c32410aa48c8d709c617e446e48d789c6235a936c07300e21a7493648d7a8da038406e88d711c6524445d94970e1e1534a4c8343291e2162a4cd00106a222f419b8392a92f22eca3688e301c2037c06e88c106e60d3c2a69000a92b523c87054938c321b9aa48d46d11c6235c35b88bb0d265244a4786e6a92301cc03886170bd2186446e548fa3ae227aa46c34f10b2522e1bd94898fbe2282a43c34126c9521628681b703dd51ee3d882f6a8df51bc85f546da8f6156e27188b5126624dc497946d1246088c2ad88391022519aa41c0df019e0b72a40c337072950a647c94289307260c09c88bca8ff1434370547da7aa43caa3dc4e30d3601bc859840928ea3cf2a3cc2ff117551de039806f00da3ce470e81791f1d51d645a893302b22452a39c07300e251c62c285e6a8df206441b546d860e51ae48a88b528d324bc862c4b328ce431485f5467827243f29e4c6dd2791519639b87f107b2518e0038078a8c3180c30285e0a8bf0aac88f47178e2e0992126c6790cfa0932a2ec129023e07baa2dc339065d5166106818902d5515e28681f4a8ab08c4a29c2b904c951461ed80c904c948ee24f923b1015513e3f387faa89b18a42c685e0a897116ca24c3a9086d511e15780f10fdd511627d87c0a21f443c89f5443867641b2a20c4e9035550fe100811702c950f603382090ea150ee1db867ea873033c06683a900ba00d2a1bc4fd0acd50d6158826aa86701741e85431824e05c20a8c1dd02a150be1a081f1258a50b608e87c0944f50b4513813915b950b609a813d14c150ae037806d032d50a6457813d118923e609a813911f1509e038826f005603a2a12c3370dc1508e34f86fca8431a24352541f8e224282918c4172462106aa0ec6590cb64f62a0dc5110ae55066148926ea82f10bc23553f98b0a4fe2a0ac8051095504e2c382810c111146439880308a1504628d84eaa3034604224540f868202cc150540d878a0f3401a520b8036482aa05c34f06f949e604c809724f1501e1c882d10c994ff69fe833d0132024c04b926f0c1a24fc15082a30c1615e430882d1049e185c32685a510bf211c42f53fd916617b4a0393fd2806502c4a653fda80e4ff4a05c5f112894ff69fe894ca80f501c34e894d2813026404b9408a80f026404b9407281317cc937893ea80f22cc2f694031299501634e94038e1e1b0aa00c7b105f14ab6956807aa7ff203c40c84d8a7fb036c06c8099012e19cc34e869b27c14fee09b90fca7bf143c9ef53f98bee16b2487c13d121d) (ReplayFast.packedGroup 6 0x587e36f851103860ccab0ec4b31939441e2899106ab87570c352561b8272131a827c7b9209d586630a83bd2775585e25a93baa6130b844359308ac2b0ef499856138a4e327ab08c1392b05583e110957cac1b19ac33685e0ac17070c1b98330ac13134c72b560786c2544ab02d3d70995576eaed884aac07147c3735601896627b2aa3c24f0772551aaffc2e10d2e1c8298bc5b30b5e0f3c98b50ff868643faafec4b313da39aaafdc4ff0cfd40fe81f9052abdb0cec0db95ecabf34f5ca3355f785a241e2a0ac69b0df9169e22794150b4d57d630b959cabe70b8417a55238a1a0ceca91543b876a50eaa52d4a50da557c619b934aabdf06dc0f855ed8a0619bc37055eba66a1b4aaf4c13d2b05579e02b80b4abcb0b84aeb55e3869e480aaf0c2d10539560ea0e9582aafb0d3cabe55df877a04f444795d505ee205433384c8abbb041405a55db902a132aaecc13d283a17a2aebc24f05e957563db87b9102a1b4c32f84c8aba704f4aac5537aa6e1322878c51f21e1574628f93eaab9f10440298418875b0eb44505513aa261c02ae6c4b509663262ae5d0a7065a083c0e155c98616065281fc2e1207d571e05882a0ab8b435487e55c390f2208c82555c1a1e60bdc1708b8c8bd317a43545103a2061aaaadfc6e70c721552adec0e506e556ee28f8c98a5c31a1c97055b9867a4d2aadbc7072a7d56d60d192ecab671a2c97555b1858e56be1078370a637208c98d55ad83424bb2abdc6112af556ae018801f02994c0e98186aaab530b8417c55a7895203a2ad2c13905ed568e340870d0dc146d68da86a8a31b04e48c655a1825e521aacfc7b10cce0bd2acec693069e1ba2981c51310f22044981559b9052227c37355998e161bf286ed0dd24c94f0e36793c2ab2f0d248c490cb24c956562649593902a212aac8d0f322064622ac7c69f0bd556361db83a90b5950862f89420ab17437c374558987924fe2ac3c3b90b59561610681230385560e354953990f21ec44089538ab03093c1dc85b0aaff40fc355557d8f6639aaaa1c3612a8555ee2f99532aaf321e43555469907e21c443c90c128d21a92ab9c5f50b0a55caabbc57b0bde18449e254ad8bea52b2abad3330991524e3479492aae71a742f0556daada1042a08c51b0a3e31c2516c13d027228b22f4c5e910f1433625a94110d0e4332ab7c13d2add433e25a92df219e1312512c13d02722892ab8c05f04b555be1108e6b26ce0e02ab6c41509c644d28cbc381232e1a92ab0c4b32ac155ae00f825aa19b433435255698cd61b82886c4b3221940d681a819caacf0b6c15255438e16550a9a5c6812695559697690dd2305225e44b86a8a6ab147c1a4822126a9558e09e90fca9b304f411094d921f9558609e910caabf17e42f1555d879216c2886c68b2219556e1e5846ca7cf4f9c82955598f7239aaaabc3cf04b216c2aaad0c105ed4e6630c9398aaa7430473555518b7e4442aa7c6cb107e21e48c4554d90f21a92aa5cf051dce154c7845549827a551e2659545a7aa0beaaa1c6030e0555061f985eb0bf954fe34d8700aa7b4684374553b86860e52a9cc4c72a6f199c17b52f38d9e4bca4b3c13d12cd54d6365868725d554ce8c986aaaa63147c888542f9aa2154c6f14ed58bde3b5291dc0f9247544ce288942e8407080c899427d840609f28a9c0f122a552a634794a8a8cb03e4a3254478116511a9cec06927394ea624493a8a70f03e49c3509f8412427a2edc4950bb51c8e07c8722a11f024c84754b980d252e2a20c2052881505e2859416a74712049d1526181e649829edc4b327b54b3e02092cea53303cc94c521182f64842a97c2b304f154b623c909091330ad444c489580d62252a92c50d2a49091e1238270a9ef11c4a7b54f1857e53c2a76c21129d954ae108856aa96f0104a5b50b38a2642caa2cc12328b14e5e2f79396aa530d3c42c5229842e48a2446c067111921d60768874a1570cdc85548578e1a215aa22c21128895246383949088c3015423050d38e0e434aa93c5c50e2d54960db8504aa4706dca90c5030cfa0ccaa8fc08d011e4bb2a8ec4972a370b240745519a1860bdaa8bc49d0aa9545636586cd140d544e33b832c8e571cac82b551190f61a92a87c2bf04e55436017801b04b5542e11e8270aa1319ec2f355078b0e16baa82c17923cd540e07b8716aa0344a403c503582de49d40cf4717a06a1c5aa7fc497042e1bec2a55435846a50d27b3c7090e013a0602d814e983317cc2f88c189ceb39d47408f66a9fb042c2b754fb820e0b72449c039112551160959444a11f01b4080908ea9f308c415b8262a57b040495e51118d0e444437354f7873a10ec20f54f586ea0dcc19b8332a9e704ac27f87c0a9e3174c13954ef8096167c1e054ed891e13f42a554eb8b1e10b430354e9850e0a72a73c6190dd222743df8851060219942e454e58e160e4a1abc6cb0d9e0d5aa71c6150b4553861709066a8a71714a2954df8a2607d2a6ec7e10841536e25a84c4a9b3204441c855ca9af1b9c82d86a8a9ab08c4a2f54d3a24209929bdd37b0ab953462b192b08ad713f40e145698ad215aaa67c1fb01f645322b5c56b0dc153360e8927381de49caa65c92f027a239273ac1d1039639d2a64c13d1391531e3c68254a98b0824a61c4d302c553061bb830ca97f184436954bd8a16)))) (q (q (ReplayFast.packedGroup 6 0x26415080a716d22dfc2888617161e1a4ca3580e9035e0cc40f78343025e5a24374546b8c2e0b3c19881a127162d7aa00c35f0b0e0a1c30680990c120d0405985132aae503c21682a30586095c16e80cf006a06cc0f84c6386be161c14386090c1a12441a08683086e0ea42d885ad049e17b463185110dc25bcc16f946b052e4b1409786ab280221e2a35c2870b0e18243068491086e0ea42d683410b62093c01380990542029ca3556f38682429c19681af23c951ae2f6828706825bcc07481af28d6429ab79c5ed059e0cb4a35c2df2afd318e2c382870c1a18242488437075216c42d685ed049e0ed401383410d06318ca3586ab10f21ec4b259649865a58c637b867ea8d7034c9aec5f70c69318e1af8587050e1824306849101320d046318c7b8c5e03a41b496f098c71a8c1a086830e264c0422683310bee492a226c341035e079407482c305410d7e2c382870c12183404c86832dde51ac22686832dde0a1c2c3860d0c121244b7683410132107430b835f086e009c1d496f306ba16b419885ed034206bc07482d90542026c0f295b918c6588427888271052200c44f8c7b26ba4c1c661535dadbe32843734c7b98b24e2c6374c63996a32746318cbd0a3e1a44309935c889b1a0c14385870c1a182424896ed2c9219dc04c85132aae503c21690a32cc241ec2fb947286bf0a1c2c3860d0c12124404c841d0d0610dc01383a90b5a0a1c1a096ed2de60d7419881af01d218acb1885ed05b20a8435288791046026c0d096ef0c2e0d7c27892df096e31cc9898c7a86bf58c4352887910020d7c309844d093a2d8a1afcc5d18ca54c462a435d86ba0d7aa35d6ed068206dc28695210662428ca35927cade718bc1b080e92de306bc19856ef8a22507ab24c0990682429c19681af036e0d740748027086e59241c4940eaddb0d0405382db05415bae00b802700da01cc1e88412ab9f1064ae79134add306dc28356e79fd640643209024adcb034c0688372a93f0b041b94ff18d161a9a7a3c34f06f53c3e7f88f471c523f2c7878067041205dca4f56e3ad3a2222b70c691230a1b9ab6fc6910d262f2ab6ec69d2db9581e25b9606adbb1c3426e96db8bf21b029c5c6910a4e12dc9c586e6a7d31c3426e93e8a6771c34270933aadb31a4482e472f869e1cbc9cc56d786760da40d7832eadab129c90256d389c20c22b10c4b52c41595e1b396570659128e25584a301d15906b208bd0a63f1a440ac9529230b461426c44ed90f221dc4119059263e13b2b50c87910ee22044088819107a5a8244bc687112d4b8637592e111395b4611181591e455b3e345868d17855b360b98310ad970b843498852a30f146c9e0918710b1466e8cd849ead9359ec41f96170b3e55e2984c68d2611581e34c9606ad8f4f5426456c5ad3a1ebab03c1592c0e13b276ecedd29215b0e34884b70a4e4e2c87056c1815e537a423c847272d569617095a4a6a74d4c87056bf8cb213b29bdc49d26f55af6a9490dfa1be57cab5dc51b0a3e29a2433c8670ca558fe41f834310ba58fc86956b9a1d64d9c17b56b78f621d92b03d60709b15a6e2478546ab4f1284ad3522f80e648ba9cad69b27293b7617a85ed1db95ad609c9680a66f127499b56b38a32155ab58c3b107cd4f5e09c93d6a56b07bc95a81f0ad5f0b3488753ff89664ffab56c5fb29215aae354905b0dd14b8e34592e2ad53125c2a356a7824e05b2a37d46f0aa95a9634f86fead47581c82556a1a1fa1364b4fc1750aad4c6e98d84eaad3b2084276569b904a204ca6d508b89c60c1c84556998a3e524ab4bc3432b6d5a562718308ad2712dc28c90bead2350342d6568f849e57aab46c2df2bad5a2eb318506a6870ccc9a1832e898300bc01984c0abf304e4afc5689a802226ab43c0d50a991bb641f889b0dd95a1628b8554ad0704e4464568185c2436ab3fc7150fc60f02b3ec5170e0142de85b86a8a0d341a49ca567ba5ea1ee417a86610cb64baa9e0c4b5278141462628817102a1ee44409050acf31a343448bbcacef1a4c37454e78d26539ab3ac25d2ce70b843468300ace312cc9dd566f8a8a4082b36c095004240bab35c06d033959a6b30832caccf147c86247979e7e3f0c7108feb1e0e3ffc15b82ff02ee03dc3cb56318d0e58c2b32c48f09225052b31c48f0a9940be1978331012e5982816c095012e0cc27cdcf9b205a154c817566185da0bbc01a565f812a024c0f9565d8d52596e346868b172d59661b08392a5eb220c97a565785921bfab2ac6010cfd44960a091250451594e38583610e01594628c931b2095593e2fa86c6ac9b147ca47925aac970b7c17a548ba9161ba2b24c6832885591eace834f291559160d084f093db27b417c562da7ae43f29dbd62d276d590e2719088ac831a3497556178d9a585ab1fc6170c9958f609781a103dd58ee28f9108ac0f207441254158e0e5052aa1c3372a861c2cb035555aaaa195433093dcac73185444741d5843e0752b1bc4b709d556ee28d95baac6b0d3c375557d826a0874abe4ca18a4e146c650563385c24f72b18c6890d1632b28cbc221232d58be33d832caa3342d435441d985c204d4a8c81d8aaab4bac438865b2aa958b632d957eac5703eca6a56298442502a98fd10503424c7ab13c34f20f11c9e39386a4ac4b42dc8c45623869e2192b10c4b718f1) (q (ReplayFast.packedGroup 6 0x238c28f88caaebb1a6c499975b8a3e253abacca1f0a3e27d2babc0dd00465094370833f03815d564b4851f12f55d4e3e28318a1334264a71538da71a1a92ba8c07300e23ef42698fc4ae9f1b3c1718720a6e74dcc03d574d85d20d14180574ba65a21e2978c33925e15d2697c82872c5d51960ba9464acb31c2cb2c446b816611aa9f4c50f27d15ba628696e8ae8f1c44a0d508f842e423aa74c33929d14b3e07792ceaa7f1c1ca9f51cf8a1a473a8a4c06722910d560fe8354a743019c9d051598b8a4564a29546583f6383a960c7950e6e221e03c800504c9000e0bc9465213a221c008800325815d1616d82d901d15ce638485092e714f5ea3382e327ad54fe34d86fd059e54faba1c69f0c661bfaba0c13d21e55cfe27086c4a5ff4bfc352573d826a4f7263dc5f118f55cee1b2836301d15ce629c8572acb30cdcb2c57378442155ab9ac51b10b1559e0539566ae67025404c8506ae6319d433b812cacdb0cec06b80d906e659b2b97c7690e655cb619f92c4ae5712d426457298a2e15c2b93c21706e15c96985820f03e15c8e2c582570b5d5c860fa81f1023a1e8ab82d70518915c7e01a81b3205d40f628f91d89fbb0d24ac591829c1b3f74706903d1bed5c761719712ae3708440f5571984ee4992b8bc6d903e901860a280609bff02646ff5715842e0cbab89c34906355c469578504a39f06d48e7570f8a9a1412b86c2bd05861822b85c05f0b5949860229260ae130834091816aae0f083c3e04dff875200d265accb51dde37fc0bc8eda9c1f04440b14cb5996a38240bd8f24996b05d40bb8e0e876b0ed421b444b8b0e112a64ecca1193a147c65a47b38f660bd2993c693264d41062699040ae0b30741a28be6ae070d241be561d9ffe4084372902499075884b0e8c82ad2b06c428151a1ad2a4682b80c03b00f15be65888b25068a2cda8e6d6f9239a2bfab7fc1270cfd5bf606980d106e15bee10a819c8897112c30456f9869e0d4458956ab859a09baa6bc6872d55504634394d6a3432fd41a88ba098e75044639431d869243848d0831cadef1314a6d84b3192d283e0d881ee940b283c502851913f15bd605993e4ade738844498ea6aa7b0d24a9e831c98fb0d241a78b8698e731cc2938c7cad775aec538852714d529be28c8a6e87570bc41d556df80ba05325cacbeb06a22e52b4ac34f06922e3ab44c7bf1139592628895a2aa43184c5fb5473823e048433f545d8d865a5436053ed8d0e5b7a9aec13921e1437e095867e88d7144c23550cd9c6a224c7644b918a1a14024c8d183069243722e7c9910a3e2622228c8fd2311113686f959c8897161c22685af04ae16b402f860d0752112c04c83410d06173c28684510dc21c4c5c8850d0b0e1a0c34e94730cfe517401a4b918896161c306844d0b5a16bc02f82570b9e14341d484510922026431a80df01c600d40da90cc8b9f0ea42488099068210dca258513281e0b0c16e80cf006a521c08e81f0889b113422585870c1a12442d58b91295a173c1af868306821c4c37085130b0e183428684370062095c1da93ec9723161c30684910c6a096412b844b0b0e1834248809901be038c1618b910a1a10d401a81b5097e43362a685029723503c2c3860d083a0d7c21b8031076a2e42631c34927312e4612b85ed0d060bc433f86850bf6503c1278b9116d22dfc9ae8b0f16e2146cb5e4b918d4a21e43d891832be62e2c5c48b91219a2e12225c5870c1a0d7c2268c63089551ae30986d2a803029c0f8513381d2029c89951cf897e140a63dc6130d4d318e059940f085e0b0c16e80d1226511361a082a3053a029c8fe444b86be0d0428895a30b0e1834248824f04ae096422685ad075210dc228844b18f61a146314865868a2192631d1cf26ba318c4328345069e3072631cbe71762318c5c7535d985631245fa86130d9625628e7d35d2802473c43254019602184ca00535d964e184ca354c638d9e0d24309907888a3124404c8675097e00d406f94730c69112e1a082d10542026c2c3860d06be1444ad1868304ae096422685ad07520ee4185824f083a185c63185b50c5644fc63d868526ba1914324844b16462d14367845088975004a3595f30f6a1ebc4019059089656745a3546b96261b3c975540196221b2c975535d9f8e21b47f24c7b8a221a0c63d444d892202642268435280212fc01a80df26b9500621a85110b0e1a0c63185cf18f719fca2e82f098c7144424880990c6a037c01a86a128ba19fa226c4910b0e1a0c21b8031076a0bc433f85cf0d410d7e1a08587050e18241af844d036e1434a90922906611136a3586830b0e0a1c304860d0922500421b83b5075216b42d8802718c6026420e8341089a31ecb2480d1014e0b7cb4486d70bf60b7c1278b692de607ac097962105f21edc40a84c716a55bce19385472a255a2612786e103e207d438381a1025e2da417c87af10425884278444d8b0e0a1c304860d0922500421b83a90b5a009c04c96890bee11328c3c34f230d11361a086352496034c2268330ad1351ac1af86830b0e0a1c304860d0922500421b83a90b5a0d0437085fb0e2551ae3418587050e18243068491280210dc1d485ad06821444370870928d617dc83d546b86be50046318587050e18343048491086e0ea42d8868306821444ad186e12de60b7c384824f004e) (ReplayFast.packedGroup 6 0x22960af83590cea145c28181a119b207fc49b8223044a088428e86a301be0374452830d115e4c641b588bd068a25b2452c93706b21a140af86750a2e140c0d08cd903fe0894110851d05c2383c9ee451d926e19d428b86850d5221e43b987c5114a1ec403189690a3a147c4758e13263225544b18dab0d9e0b8c18d9183068e4bb42598133027e1fbc119886b0b021c6a66cccd906b138b647f93191311384e4bd869f12ed336634289370d52220c3ef837d07020ab410586750a2e21e43b987c5114a220441e806d00c6157423a80ff0fee1cc4323967b25d65554023807b19b1229697288a492db01cc0378f3509a63fe225dc111097613621acc68512da057c1ac8dab1c1f04bc351806f00da57226d5c6a910f2204487e93dd05c2258a4b6c35902be1a14351806f00da25a417093dd11c704bcae444b993460d3c4b4435982be12e41ac86e301ba1a8c070806f00da153418688d79e82235c71148dd8c1209dc97644b986b2057c4608897069e22ea1acc6a302be0d6418694a306b21a14097963312d10d661ac815f01ba1a8c49b80e1061a12e44d9854d11c6088c7ca44b98d0a24dc351815f0d52220441e88770f760c34039869f0972230446e88bb12da5cdc17086f50df222bc9ee812f1faa22f41a2974d1a7b40142e28ff889731a7c34286a30d5221dc40c87bb10f21ec4186867700de008c00b94771f9e04bc0a3896d21e61bd437c84b912aa06dc4e9c33b065d12e61708159217e0be47a2830509721204118915886b3057c06e89370d461a14070854706b21a7c186896d80e601c4037806d1b563d048078fc51c463e54268817911ba22ec2e1930886b326cc47186a9044642d21abc07100de3f5c17f8f5682bf0d641ab89372eba057c351807300e21a844b694110c2e17942f685f713a625be308954e92db1a8c35086cb00e601c44b694110c2e17942fb957b13dd25b635186a10b6a0ddc34286a9072f12cc43c887711025a844089059103220f487e90af220a496c26b85550aae04f41cd81fd09020e5a0afc6a306ee1a144fc89e109661a844bd85b5218a1aa4a8c887910ee22044088819107a43f485784d909ae155409e839b02be11cc1cbc0fd044e44ec1ed435986ae5d74335893701c2037438583590a8e1be44b78d3d0d0a19d41cb88f5885e4b721cbc6a9110220f40678017016a15542ab839705c24f744b6849d11e934f627a975692df1c2c335898c86b35d741ac896e9a630b84a6593dc9a53068c8d5496d80e201bc0e581d112d9285e039806d1c5a171471c496f8d0a1aa443c88110f62246c34286730d9e460c975824f0a420ee42d085b11279148649990af125d0d66385833706c20a1ca894357926e5d741ab83590a4224ca454c13d1cd5148634286a910f2134c28c85210e16082428b88a9125d2446aa185009153204487e813d122225ba452c8a52a3e4c64454496f8cd625bc475898d8a1a42f2488c7c50cea2444097817306ee01bc03694cb126a143498c81970a06246c70981a105fe0c6a488c12f0b9f01bc03681948a43145c34286a910f21ec440885210b9e24444c688bb11d65dacb9e498da85239aa488c969119623fc170973c8b9f1a1433b80dd0046070c85585cf05c62444465973d11fd244628c891112dd1486385833f0a4226344b4851912dd26363858685067e148448888cb13ca46344e449118a32056446845cf931214644c645218cd651fa18dc2e306350d661ab8209126e5d743428a0506b227e448885cf05c6285cbaf852127b9285e17184e70d0a05cc35493dd10f2044470794c90f8a1d6c3b481a710c625a2488c93706b2281428b975d0d0a19d498c88ff2eaa0b84a6493dc86b30d5c26789370a3e5d74342867320ae21e43d8881106b2266436782e3230621ac12789e1215e0ee42cd85b1142d0d66bae893720ae21e4408851f140a145c33a931912220d6487e89e086b304f44f04357926e0d5cbad835899ab1b3cad949d780de01b427289e121fa04bc0ca496180de59aa1acd75d06ae0d644b44521827227221acc9f9140a145c342867505c21aa4774887906a21ec42e7931911fe5324735435792661a7c37189372eba1a14290851d06ae25dc17090571dd221e443b87b10f760c141ac84b313ad0d661bb8359056e206426d82390e420e947fd4359856e1b3c17a83590462525c3e74357926e1464290975d0dc6145c1bb868500de01b4bb486a910ee22043dd8819107a136c1ab82e1060a3ba42e1826126121b3c66a93dd06b200ec3e7873500fa01ec0bd80f90ab90d5e34286a910ee206426d887910221ec41bb807100de25bcbb5835712c23cb21abc68500de17142e183570e421bdc69e496180e201bc69487210b6e3cc4204840321763cac1cbc49d12c10d5e03785c30e4234c417a8357072e53e2bb5c67505c6255498c88eb2ac6258abb4c4b3125d5d9e25984d6aecb185ca0855518b8a55427c1c06f05fe3d0277ac9f513b601bc011801711be0534272815902723b6a709c07300da01c470981911dea3e0c09e813f00ed45be8b78078aebb5d744a45763926e5d6407080dd0a9a276c011801711be053427281391e313c4e15d85550aae11dc07e81fd01961fdc3c18731044e072409e814f1c0244ac78957618342218abaec9372eba0462502c937140a147c28d89e4aebf))) (q (ReplayFast.packedGroup 6 0x23447d583d709720cfc286934a8977580487944b9918a50a4afe43d7926e146446880df01ba01cc03788c106d63f54457942904423bac2698ed0872f0d0cb3e423991be08e445e425f80e601bc79284d31f3d08e617186cf0d16415c43c87b11022460c462824f096656cc857886b0b420ee42bc85b111b5086e1a3837a82bf0f5c0ae823904be057c10d8937097225ec82b86a3243e0e5a25cc3d702ba08e412f815f0d46139410d80e101ba153449b8173032225ec28f976500e201bc036851f282212e47978f891c2e12c477c44b980e601bc2e28a171f423d3c78a84b181ea223401d950087af097c0af893720ae21dc82c868b01c203742a6807300de0b844a786cb0a3e1bacb1a9411072e0f5c17f85c51e9d0f5e039807100de3f4c79785c109a21c821cbc51f0d160e5c4974381856216643c5421b926e415c43b905910f2204435180e101ba15341c0821b13ad0e0649b905710f2204435180e101ba15344eb807300e2147ca08900f1f8a185caa889770b1a17aa10dc0710a3e086c375415f84be057c09789f9261a21e43d88e6b12d108962c692f882bf08e412f815f07ae27e44d1930d11061f7c455893700e601c4037806d00c605cc4e49583026604fc1c085250a4612e41be94d706f60894157914d0fde457439a80791c064e8c7034381a61a21dc82c952912d1057e0ae823904be22ac4fc893701c203742a6806d00c6008c00b837707020f5c0b9815f139227949869411112e21e44408811107a536c1dc8f1287af1a8c272438193f2038406e854d140a057e34386cb1392057c1eb930d2b0621e4a6487c511fe0e04286922a87af01cc03884b10cf2179c4f989690d524c2443c857b102227bcac384c482bf1a1c2f686a510f21f14408815f0962131ca6488ff0a1a0cfc0f781a1036e25a4431898882bf1a1c2f686a510f21f14aa783810a06142c0af4381834225a44319583299238b212fc9330702097c11c815d126e01cc038806f07ae1a6417081590976046428f89e1096604e4a338ed71a223b64769880f0d7e1c842bc85c30bce287225dc25f07ae056407080dd0a9a24dc0379759236e3d021ebc25f02e65d8c49b975502310e06a36825e86af1a447b186ea84bf097c11c84e31291097e49b88df2ebe046211cc25f01c203742a6893700e601c4037894f0d960e04343930d10ee41641eb851f0dd64fc481b8fd71eae3c641ab82b709a25544088820702ee058411c925687af097c037806d285612ea1c0c94f04be038406e854d02ba24dc037806d070227d408c852307ae12ee65a88ca87af22ac06f80dd019e01c4037806d267a0b741b984b91e1d0e0649b806f00da147c08c93f11eae3c640bb94b286b3184c8c0425f84be27e4097815d0046005c4f0814f029a43f440b88150f7222044fc80e101ba153406f90f313320cec82b8a1f02324cf45028373263206dc33e832e84bf04bc07080dd0a9a24dc038806f0046005c0a7814d039205cc499851f27e204647eb8f571f4a03d412f8357056e52c49538ff51f620a5c4498ec684bf147c44b934f13b5086e7c18fc482bf184c4dc415d82be0d6428e86b7023223c44b688e312c6046434289370a3a1a7c50d897905c2276c259817307aa0f5c456867300e201b403183811216086c11284bb0f7a206c4ad866909b2057412f4669823225e445686850cee038406e807100da018cba68301132a0d0c1a5833b10821fdc1978a030a8e1cc40d08e1722564e5212fc2e104c2097c2e191310cd221bc0259334908319dc33a884092b719dc33a86cd0d9e280c4ca8841836e4c6419d92e689770b84037806d0f622044af982f7215e04bc0ca8197097620fc36686cf1406265428681b706764bda25dc3b9049e16842d88a12870312cc1708557107220ec42087b1102220743ef95f305ee42bc26c84bb07020df402582ff1a86382c43580f712b5258e4bc893700de258a471c3590d6e04644bc82e102be23c4342806f00da276c77a84b309ae206c3d888e305ed25b647883590d6e046449b8685143e1b2c4b689db0966135c40d881f103a20fc44f883b2b7d25b635b811906b2057c28e80e101ba15344b68a1f01be0374038897906e63f324b6c0e111e203742a686b702320d6450f815f0a3a22b449b868501be01bc036897906e60d3ca4696bd1c563d249ab9495055611cc8a248f186b21adc08c89f48d6f057c1ac851d126e037c06e807300e223c44fa869b0d3a0dccbaa89f313f20d3c35b8fff20563f2c35a85bf20611ade34d89370046005c35b84e3029a3f3cbaf496391be0c34b6848f191e20d644a4495b8b064dca4aac07300de40342698f3e91e324dc34d975a914b40342df8fc28a3b24dc4d881190d3626cc28f89a286b3057c28e83590a2e1a143398675114a268c4ad903f049e1aa443c881105c240fc9ee899f027a42bc47883b9263225f436795b30b4216c44d648a5926e269c28c89a28a3b0d6449b86850ce61aa443c87b110221474366851925d625a4af9824f1392536c1dc85a10b6227ba28ec9350d46057c037806d0046005c28e850d029e22940b984e5196922960118017029e1a8c037806d114a57a4ae488c4914b008c00b814f00de01b4ae488ae8a3b1a1449b86a910f21f141ac85170cea140c0d08cd903fe0894110851d114a38b4475c3450635) (q (ReplayFast.packedGroup 6 0x4f451054b3892a0f9aa51d4a30b7a16fc6e754a39b0a16ec6bb54978d020c2c670548984ea4ebc151547b89064512a3bc68106263382a36c681061636b2a27c01107b11b0e36096d30d85502e853820f065928a6514813915bd39f6a058e7ca823093ca744b8b86920d3c5c5540ba816088c10f8a84a8172cbc10e8a8e9cfb28f451982211441152e2a58e7d01d130d609481c09827304c5e683451869502630a883ea80f11642798a04a37301748dc53f1868657da010d409004116562ca9066a7df12742ae43358132025c04a8331066a1b7c33e8506a19704f486d4e75a0a6432c8264e179cea385a49fd2ff127d4e5628892149c5738aca9453338cf2183273ec0db01ae026404a970e8043008406d802d24f20f9a50ad33321f9254e24e94d8929b19dc33d85e08bcb184497f8a14804325349ca80d901ae4fbc49289190bca23a401093f106e6254c1a78e7ca7e34e542f68e5d8d361c1ca2e45e59cba00860978919124a008406b80db019a036469c85ed06120b8417b81910f5e524482c87bb12a6567485886170b7a17944a253ef8bda40cc9f0c0db01b2026404b927ba4f6182a9cad3fd0042035c06d80cd01b217b469c8097012a4d3c1b094f50cf64e5433b9508a7bb15342848506a7930d448ab53a38ede1ff4212539581b6036404c809727c14d5e0e68228a69f025c04a91f2a67f025c04a8339066147ce19b8330912b22548f994409f3f1a7c2c68f9ea66b00cc01882f09f6316147d849e1806212f496e89e10a012b1e5659399158d4c5619c828f05820ccc10780e8a3030d048c041bf8b0e00c414382ef25f249bc8538491037e10da97fc097013249ba973c287067253a4931c2a324b7040c05a42e785ce04c417b52578922492a525ca4b027a288a926c4290c0d48ae36e9096a43f04f454051ff8056025c00c8093279147de07c80f71b2908de118823705e9099e1188266a363123c24b8606a31b1a348b395f28ccb199417a5185872a0c2a8c0d7450729448e89185a2a2cb0ae41558d9aa2b308c48a8c2ab04c944ee8fa807ca24b116c1e851198c2215ec9e2510581f244aa85fc6110c26315a85ec6db0daa085c2b850b98d1a4bfa85acaf3027a322281bc13915c1324664685ef1921277e2f885f31915243e09786db0dba1a04b2f890f13bd40ae36d86dd23ed403e36d86d5095a15da7fdc6db0cde036cb9985469feb1d8417f879306b53f5e2c686089fa7163431386089fa30d14826837b04ee57827e6c6cf20f13f2e17192629f6326e42f54faba66255327c4cf890bd53e8614190a69f3f189c2f04f898596443a7c1c6cd10e13d8e21795249ec3125c24792c69eaf0844b8a4f4f8d3e189c2f14e0780ca019c0358e069e93154c1154f4180ca03dc15480ca9e6b0de415691b09e6300cc0158025003a0cecb344f2f847a4b62795c9f9238d2bde2f98af69e331a2c28c90b89e2b1a448c290e09e2704440fd91249e1f142428881c29df31b7c1504ef5873a1084a2783c09dd70d4417483189dcb57ec1994e13850e0cc4196867b025254ac3064e0b9dca382c709485b8bde1864347885a9dd31b7436d81ee9dcb07447094ed98b7e0adc8b24ed38902549a768c03f073a11047e88ec781da01ea737c1fd01fa1d4a3e1d04d068a1f0a71cc51b20b22084b5f86e69c5b1c2cb9d87009c575224a054e179caa3b940e68eee9c2739ec0e58e6e9c1f00c40b84e0b839e3d82701cd4316ee17bc5bd4daba71a194a6a1c5f30be22dd269cd3ef01d11eae3c187aa9a2338840bc8f3e99b300e404f4a1f822e058a50ec117034d286e19f81f0942f123c27e94489427083c19492b6940b123ca244a0383f605e403b49f9a2320b5a4f9c5bf0e2d27be15b87f693cb0e8c23c83da93c308440e049db842a05ba4ebc08f011a39b21d5c03300620eaa3f4c1751c911d1e3f48746939f0d04b2449c98e1a15da4dcc245058a44fa4d9c11b22a126c60839198935b013c0a649a7891a0ebc1f349a38fe60f6c006c00d133f004c88f49998586478483d499580ce01a418249898a1214e42814983859a09ca4bec13928f525ee43b905692ef17cc4b6c611276d258e247843692b70d0c42e940692ab10d4280490b84160d4c47fc0ff08ea446a47cc05f1bfd23c622b933e91c720e444d93150aa9236e38684dd0d81234641f93eb0fb2145cb4b837c918b5d2c98648c189d23da245ec5c50b7a4042457c2ab2a0522b63498f6310b11d36032874c915700ec08981cb01ea069cb9780788d6f0f9c01982708cd30424036821723fd170623c83a307b1148e08981f9034d048e091952a8a3b082492644b9820a121422b80b5003e10da1ebc5870c1108e6499815f02ba24541eb82e10472046438394910a2e1c0425c8159116912e61a181190d3201cc038806f1e9a3cb469c8303099a1ef443585f90b86250211cc4b90a3a24dc48a815911be0b841eb869901c2037418688c11f26255481082210a8e4f744578239025e3f5228ec915097205641eb815f00e208e41b0830f1f860bfc7ff44b987ae01bc1878f3e87af24540af84e507ae0564383815d0232145c3808343126e146434c82e106061ef43d8881128ce3eac4e78e6b02ba1c1c08c85170e0223e425c8fd5130512e628680df01ba0c541b5833f26950f5e383815d0232145c38089370a32) (ReplayFast.packedGroup 6 0x1e6e3cd915b9cb2102472a479b8f363b6607a8e3e93470bfc2df84d31db2004c8ad479bacbe056c72181f72f02393c2df89a3056e392cb68879b225344a48e456d1842638fc0bc8e3aaa070ae4a81566b8b1a180c2f1565f81765414a97ce5708fe5e04727550582b6390c0fb8215042e38ec72595051c7d530e4d38e50a3a703ec71f479b83ee084c10782171c764ddca618e568493084c1078e3f2f5238ea0adc15b2cd637b20adc15b01c65e7c124815b1c7e03d41068e3d0426392c07180790e621e6c89f89b9045e54bc722424981c600f4b6842338baa09ba0add66b1c7e38ec6f680f502f2056c72d91d3047a390401e80790e621d6412481f7041e08cc9bb816282b737b4b2f815aacd70344071913f003a59ac89a565f9caa38fc0b980e302f238ecb2f979d1c85597ebd6965f1cb205e471d83f71c9e03d40fb80650426392c15d820d1c7a02343f7915d2f5e100cb9783daaf5f17141fb8e4eacbf597c72a57adaf563952b2fd7ab02e6038cb2f8e4327425e7471d57ab890211dc72783f11ca5597e15c81f71c7e03d4a8153a182f238fa13cc4d307b9056e30b80d101c644fc4dc8273047a3914720808f056a09e49d0815b1bd909e6071913f003a03447248249226a064c72a4249acbe092472d8ded01ea392c0fb80e300ca462c720803d130644fc4dc80790bbe08bc72287310e6a393c15997710f3611fc72b821104f238f2bd4d1391c79597e0718e471e5737b47258379055a03d48898f2b1c8158264dc808f1c89092630b91d304920914304547b81f21d329d0c2171c7e51ec72b415b82b6471eba58e4e82b7007489a82451c8a396c15a808f047a0b2c01785b50902056c1ee91c72f4638ea8e3c1731c7e0b2c0a981fb274203ec07e8e471ca6102c95183870331056e01797a31c76056c26982171cad056e7208e3b1caa134c72b822f0056009400e80e90912123c7298e5102b637b4b2f913482b70e8c035803d23ba1c8c3f6815b0e3108ce1228e45047a39040158025238e177c11996091c9d471e1228e45047a3904019802b004a52cc72784d31cae395493e8217238e5db408657a78bbe52cabd2c2b51cb60aa47238233238d5d76bae85b513055e8e1098170aebb02e4bd18e4723165d7472057a385525e864dc8e44af3f05ccbced13f005e05b2bcdc471073a1082bccc6031c895e5e0048160af2b5e3c72d57938c7a394abc7c63f1c8d4eb62da96ff1ca60b1472282bf1c8e0b3472d8067054e4eb4419862501ce038c37186e51cae5e36bba854cadff0afc72382cd2e79003e103806705fe05943f7916d22e2003c13541658012002c0b2543f84d61d7ca1f5145af0e08b2119c5d31cb2035406880d3019a08cc6f681092eee1766b878e52846703ac01e807b0e621e6c119936d1c8d08ce0858e53046611cc23b8e4f0bbe396a119ce3f0216394c07580d501a200f42da808f19f208cc72793872e0a1cdc3c19145018a0acc15a8e4b1cb617642ee96ff1c7605e42698e570df648a42a683770aa208b2b7fc1712d430494b7f514580ca4514b5087f68467042c729803d2e0a16d439891370466390c2ef85d51cb65e2e31e8e58846708cc1588264a24f449c03d51c78216394cbc680eb020e37b40858e531c7e5e2c72180d3238e393cbc7826ea38f38fc0838ded02f207ec04780650216394c075800309a6471c72b87310e6a1fdcbb882b51c965e469348e5aaf1f00cc06a83e6af1b11c42398e51134e393abc5c08f02f207ec158914523ce11d423b8e491c96395c72d9789870e48a2bc3c17302f25e160b58e3aaf07134cbab578187e23952bbfc4771ca54f7610b86fb0c064f742a7577d8212394c0838e4707f65daabbdc0110026058c3af8264aef30fd4729577780da041c07457758ac63952bb9c1fd055a1fdabb8c08f05661fbabb7d12704d147be15582b11c8e47bc722576d89161bec2b1854caed7192472c5769881e3952958d2b129ed578610482052bc15d8e3208e46aebf00f4b82575d807a4b52baac245047a5d54badc33d05455d661c38e48aeaf05c471d5755848a08f44d8829eae970fe472a5609a4fa5822334c47f0cd2395ab9ec6411cb55cbe1cd8e4cae2b1904729570f8c92391ab82c0f900f55b4e0fe8e3eada3444c720549d811e5272b5fce4526d238f2b5ec1fb2d4307e4af0d5e11c755a5e20696958c7e3962b3ec5c5090245748b883db0026514ab35ce552cbf064c724564981fe58d615c8ed28cd311e42398e511ca6026433455038b7a4ab4a8156339ca616d415592ad004201d41688cf90e9211cc23b84751c9e396c72b80731c7e043493e8e4b296238ec10a9632a55b000400592acac6705c4a1881250bad57ee0b78e4903163952afbce3f03f257869b58e3cab934c9418d4e0b8682029c0fa491f9c16247a623c349162d306e617834918112f865f08c47068a306a8d0d1a1173a0d445f951a1869e0d245c64bf1a3425c125cdcb9b06a22fc2adfc339281530ce619813d1591299e5168a669e6f1434b4a4e1b9e6e386a78bd5bf1e2e110472955bf888a10ec7284ceb99ce449467555558d0645e2aa8c111229155366f58dcd0b8a360aa93d46310f9549602f83d0a77f03b49df551980aa053a892c0590d064492a84c05d029d44961d49124aa070ae43a454f98d020c4c68c54c9946e))))) (q (q (q (ReplayFast.packedGroup 6 0x20ce0078e4f0b9a390c2e295fb1c76043c0118029001220cc075826123a6427c0748e531c8e0bfc24484851c96392472b8e51070e490444a4833801e393c24085cd1c861714afd8e3b0402023403384230ea21d4c89087f5247a20cc723969728a637b4009800507be05648a14833abf638ec2e68e43247a392417f8e4b001e393c240820108460234033875110661714004838706e61b8c312543fa3ba394291ec00f1c9e1204afd8e3b0402108c04685cd1c8617148a3509f801e393cafd8e3b021e008c014800901d609840748e530912121472b909f1ca117362e691ef805e09c23a4c6fb0e9d17363a48e590ba617343b04355abf638ec0468067062e0d5471f4761937218223a4d5fb001e06842f68749059a09b23a4d731129a178433c812c801f57ec71d97b3001e390c01495fb1c761d8417f8e4b084648f42da91ef287e37b4a8180091c925bfc72383871116394c130949d1c8a4da471e808d0e915bfea1f8ded23de48f42da842323a64ab43a4550385820b1c7238e4523a65272007d23d005e177c2ea9195001d50fe3b095fb1c7600bca1f95031c9550fe91e8023005200241f283fb2efa396407482cf05825e528f7d1ef287e392a8f7d1ef1bda1d84afd8e3b005e540e17f8e43227e5bfcbbc543fa3de37b4237802300520024bbe80e9059e396c1fa977ea3df57ec71d93a123de02ec8e451ef80ea11bc3b095fb1c761cc489b97811ca611dc23a8e5b1cae47bc72182ff287e392c7249789021950fe91e85b50ec257ec71d802300120bfc3c78e4b26f239129c0d5fb1c76008c0148009270148f6018923d07cd4e0693f810b1c9647a417f8e42a47b57ec71d802f01ce11bc2498487092a09bc72b8e531cb6390c10482612e9637b472a950307ee39623b0c761090e1254a1f8e528ec35ec484e87372e9637b43b08e43247a391c72a83eb259639328f7c47723de396a91ec02f001248f415f93808ec35d2c6f697b1213a1cdc3b0912108465edcbdc8e47017648f2bdcc4232f6b5ed403d57b7a5925ed60028262af6357ec71d97b12f6707ec71f57b1abf638ec08781612e964e846f657afa55a451a91ed5fb1c76019c21180312f5e0afc16082bd1c86392c7228207011e48f43f782612f02394a3afc75f28695ebeafd8e3b0846043c0118029001203a4bbb80eb1bda38fc0bc81fb02c2452484e80010e6e01e29c0d17f2702396abd6c2bf04d948f68b8923d28695ea63b59171046a0bfc13157a7801205bab4bc6412d2e394aafdc0092bf55e76bce8e3caf3f39442da89a6af3b07e471f572fae5e5e5e76c8decae5f0984b2ad72f1ca551069558e48a12311bc24a84970922393c72b8e5109d242429d1c02300520024075826101d2122c7294423854e00bc89f8422a3df00c4bd347fda8823942211ce430562391415b8e4b2caa0ca49d182b91cb600242118e570edf1bec9ee84bf0a9d108e72182b11c8a0ae472d86031ca20adc7259655065238f418a802323de394c064810f09d251043b787fd084a108c1d193912da3393c1f58e54acab390c1558e47001200a415393a3056e392c01180e905b60daa9d1ce43056e392c15380092caa0dd415c8e5b0922394424a8e4f0746125c72b82b11c8a0adc72580c9021e0c541948e3d09d24e8ca205655857218b472d51ef8572396c004848b23dd541637b9654aa031bf43398606a98700cca59943f9cb644a4bc553778bfa380c72c51c78572134c2e2943ea2ff11dc240847d1ca6393c7288099111533ee23b82bb0fdd1f46b698e4a8f9f17444d3479b859e041c8dd42b5858645fa003c799226e1fd439883db000e01f213ec2b504f5056e2da815b0493543c721415baed237b42da847304c201ac00485c51cb6125c161907b24d21b8c725815b23da03a47228095046a09f471e415b856e01bc71d820705fe520c71f837702f20d6c3e787d10eba5e5c065400f9c8e396431f8e5a80131e6c7298261001211d472b800f2a0a37b2004c0091bda003e00791c6801338fc3cd8e5304c2056c7218249011a00040048e3d041a083c71d8e4b02f2540495d42499c7e1e6c72982610492056c72181f719f64ddc72c95050e92395c15b82ab0aa6392cb6891c90e6e1e0c116864320f14dde00792359c9e44a61fb8e5484c303f471f4249801e393c124974b1bd9092691a815b1c860adc1308e4b2da244a412452358b6a39540078e4f03ee0fac726803f0e9a0244a61400f8f36394c0ad8e4303ee11cc0078e3b042608347258e3d1c7e0adc04680fd246a37b472a87170b7e39642018e4d007e1d3291ac79b1ca611cc0078e3b041a38f404681f702b6390c0348e3f01fa084c72582b71e2f1fbc8ae8f171ca9003e3cd8e5308e6056c721806903ee395471f80fd001e134c72b82170422392c71e9377056e0bfc04687ef229245740bc8ded1e2f103c2028e59246a3932007c79b1ca638fc07e847302b6390c03481f7001e392c1078e3d011a5e7478b87ef22ba0f7278bd79d0f36394c71f800f1c96085c72b855308e603f40018ded1caa056c72182b90562396c722840507ba39348ae880b093e180c78b579d8f36394c71f847301fa000c6f68e5502b65e74721400f8f36394c71f847301fa000c6f68e5502b6390c15b800f2f3b16fc2078e588f371e6c6f6972f88163952b2fc3f31c9d) (ReplayFast.packedGroup 6 0xad60ff939e852b0fcc72c80210012222cbc7426d817654ba134c10b056902ee71f8ded02f209b41348e470a6a01cc72784791ca202ec06480711c863924067846f19f20bfc9538e41052a52ac2a48455095d09b615e800904da0b0c90042bd813200847288e5908f2597a134c1790176031c007800900e2390ca588e4b239248a439b83770f0645142a8826884db38fc6f68e4704da390c15e8ded02ca05e479542bd88de002437d978c84db05e405d80c70192003c00494b11c9648a41bb82690aa2451493487830b6a4b02134c6fb08de15320b2c2cd059e390ca588e4a801f33e40078e4f06aa38f4094812b02ca120423f847908e6396c72b8e511ca617fc33f86f52eea53b20b2c26d1c86059472b800f1c9e002472a826904c2474c1ef8e531c8e039c2b1938105860af42a38e5b1c8a1714a1a92c30a3909a6afd8e3b2f6609b4721800f1c9e09a4725842305820b1c1678e471c8a396c04782350b8a517a211c423084a14cc72d442384da390c1348e4b001e393c0b28e570b9a09b472183551c7a57ec71d80670846527488f8e4504624da4720828d06ee446c72345cd8b6a1714bc84269801e393cafd8e3b1caa09b4721806708460bfc1348e5b084a1fbc39a91710cd216fc72c97b50b9919a6211826d228e390a2e6c40f1bd909a6134826d1c86003c72784230b8a451c299c00f1c9e09b472185c50c2e059472b83551c7a008c0148009011e02444a18e451ca2123c27e80e90e9e1814ac7426984da390c0b28e5706aa38f40078e4f0012039c134808f0122391472882c909fa396c2a786050b8a563c4a1426984da390cafd8e3b00ce108c3f7917104d2396c164911d1c8909a60078e4f08461714134426d84da47bc15f8e4723a657ec71d82cb1c96081c9d6451d86aa38f40078e4f09ce13f4a968e5087bf008c014800901d6098407484891ca5059601781651c86450472581651c865eb472391d32bf638ec104802f04e24eb489f4165abf638ec0b282ff0b9a392a0b2c3df1c8e003c72785331cb6171428e95fb1c7608242698423021e427c0b2916c8b9b38fc1ef8e47001e393c2998e5b0b8a147428b83551c7a57ec71d8423021e0024724838726d20dcc7229415011e173407a94fb1bd9173610484d32d9a453228ec00f1c9e57ec71d810f057a0b047228e4b05fe1d7c28e4535a882392a299c4251c7e0f7c72382c3274657ec71d8209001e393c2698423021e45348b681790fd20bfc6f6879b1c950f7eafd8e3b0412003c72780670846474c1ef8ded0a66396c2128f168a67474cafd8e3b0412003c72784d3084600362e2800c87bf474cafd8e3b0412003c72784d3084600342e28e5b07be10960478091210639121efd5fb1c76108c104800f1c9e134c08793a1229900363f9800d07bd0d560078e4f2bf638ec0338423011a08042e68e430a6a391c21291d30b6a0d5472b84d308fe1d4c3fa899f07bd0d561aa8e4b005214d47238895004600244198e5b0342003c727803100361bec29984790f263942299c8331cb60d5472586fb005214d47238895004600248e9853301d257ec71d8201011a019c211810f0e961da41ba83150356139c3a743558a6a391c2e68e432bf638ec17f83548a6b20cc72d85cd1c8657ec71d8201011a003c7278423021e008c014800905864e8c29980e92eee042c6f68e3f1ca605e42398e492082452472b82ff2f12392a299c8331cb657ec71d8201011a003c7278067084611bc24884970ea6394472b87f50a6510964198e5b2bf638ec100808d001e393c03384231c8e474c44287530fea109424884971ca2395c299c3a309a60f62212ce4723a657ec71d82010846023403388850ea61f543a5914b0b9a390c2128e4905fe392c44a88331cb60684018801b004600a4004876f1cae1ff472286690b9a390c11a800f1c9e57ec71d84d31066396c10084230062002467c86e30de614d429984e709d2394421b91a5062a0dac1c18e3f0dc2154c22a8e528ffb003c72795fb1c7600240d088331cb6391c44a84250b9a390c17f8e4b1c921dbc72b84d323a60804211808d00ce22143a987d50e961da408787fd0dc614d427490838c0639423fec00906ea180c18a87fc8edf00a4011803100361bec9148375070659843b78332910b57ec71d85cd1c86109417f8e4b1c8e22544198e5b0342003c72780310036008c014800908fe11e472b8e510df61e4e301866986ea5984a7a44259c8e22542e68e43001e393cafd8e3b06aa392c21286691bda221471f44259c8e0d5472591d31066396cafd8e3b040202340078e4f0846043c8b684d306b749a472b4355912a474c4198e5b0b9a390cafd8e3b040202340078e4f00ce108c01180290012471c3a5875121060d543fc879309a6391472b909101d2180c72883a3084a139c3a786e306b60de471f51c7801e393cafd8e3b004600a4004846f08e603a472981091bda52c471f4895a3a620cc72d85cd1c8657ec71d8201001e393c211810f0012039c16782c91c96391417f83172f520d540d5847f09ce395c317854e9067173472195fb1c7608040078e4f084617142408833112a391c8e9923d05fe540c72548959066039c0078e4f0b9a390cafd8e3b0402043c00482bd058239147258235062e0bfc8e38899247a395c72a879104c21da472994d10355)) (q (ReplayFast.packedGroup 6 0x2ec72b847508f6394c728914f02ca38fa05dd7ab1cb657ec71d800d1c9e17341f58e4d04c602ec72942638b9a37b401f80c7001a393c0ad82331c8611c4b828e510e62108c4d3400d801a0916b5e8e3e801b003c0048171048a394c0ad82331c860aac2e68ded23a638ec00685b504c6396c38b847f04c1098e2e68ded02b608cc72182ab23a63b4a006ce3b02b608cc72182ab0b9a37b48e9806504c6396c2e28481001a250c88f91470fee00140ac928684c738ec1228e5302b608cc72185cd1bda456c2df8943115e4554130c0bb1cad09161e9815b0466390c15585cd1bda474c00496490a3a11cc72d87170b6a09147228097059203a40378e3b04c2229c03287f70fde1d34927873122e200148e4815904c5098610382c51c9509161198e430b9a37b40ad82ab08e6474c38b85b52c92396c1e9851d048a392c1678261058a38ec94e80952f390b16104835a84fb13d40e142618466390c11a808f08e617346f6815b0556474c032800f00121fdc3f7924f0e6245c48e4826302e60564bc242458466390c11a808f08e617346f6815b0556474c032800f00125b4c3fb87ef0e6245c48e4826302e60bfcbc2423382b608cc1668e5b2e2a08cc0ad82c51c8a023c1658e4b059a396c15391d30b9a37b431f8e5907e60ffc7278e4d090200fcb69874c846701c400482331ca6453c7288261048a393a130c2331ca601c4004848701d200841f98e58848b08cc72980710012091472b848901d200848ad424988721082122c2331ca601c48ad815b0b9a37b4004802101d2122c72d85bb055e578438e423382b60b44119970f1cb108ce0ad82330ba65cf2119c2331c9e056c16880092ec609bc122942684671754119415b9c8e092472c827d02b6390c2ea950e82b70d5472982611c8e09f4039815b0012172c8f683dd08de124c24684951c82395c7288e5b04620244a2a82b922421dbc88f45cb86aa394c1308e4704fa01cc0ad82491cb217346f680650012391404782b10f1e45c489087230b9603a423784930ea2395c3b7d5f7287a38ea2e5c0990b962512391ce45011e09842e68ded00ca0b0c1608e5b1c961f4467d45cb8b96174430743dd851a391a1aac3551c8d09f6124915b07ba393c0ad80091ca61e34728827d1c8a025c8f691e91c861e4c0378e3b0b9a37b4bd98723056e1e6a13ece4f02b617346f68e530f1a394413e87e91c860ac43b787232bee38ea3f4c3dd001201c415f8d3884fb1e347288e4f1ca609f48cc8e4284fb056c2e68ded23ba1fb48a5823523fa09f472d478d9c9e394c23985cd1bda09841ee8065001e002404c91e91c861e343c98e4505ba47f41608e5b1c961f44bb8917111320bfcbab47938012520c8f6478d87ba002404c91e91c86393c0ad87931cb60b0c074806f1c765e643b7c4730b9a37b413080651c920e1c72587d105fe5dc48b8943487bb393c07383dd05ba11bc0ad82490b9a37b43b78e431c7e03d48ad8e530f26396c24b84910f1a395c728915d01224e743cdd7591c951e4e15c85cd1bda0984769478d8b9a37b48ad8491287e394a3b7c6df0ed326e48c582a287bb039c67c82dd071639221aac24922b5056e1ee8e4302b647f472d85c51c9e09248948e5882b7092472c923504920f74721915b1ca609842da8e590b9a37b400780090b8a11cc0ad8e5b1cae0d549bb87691c8a180c1468e511c8200f403d87310fd617042698e3b1caa138c0b547699cae09842e68ded00ca023c15882352eb2392c105917a86ab394c23983d304c2092472c85cd1bda003c00485930ebe39042d5828d1c9a104c722839b011e5d64725939d22ba39241aa83d88ebf08c401e970504aa1e3439c47538c2e4c821eec5b52a1d09261ee85b504920f7401080090b7a16fc72d8e4f0e970b0c917426784ce00f489343dd9c920f743a580df23751d2e2e68ded00e2390c0378ed91c76003c0048e4b040e17648f343dd8e96396c01085cd1bda00241ee8e4305721d7c8f680e91c8a5e5c160878f1c9644dc39891c902e65e9c71d8e55040e0bfcbd597ae87bb1d2c72d80210b9a37b400491e90ea6393c8c58e411db20f723a9c2bf004200243a943dd8b9a37b401e846f001e002496a807b1ca21cc424787eb1cae5e0c1ee475f857200842e68ded0012039c237972f0e2e393c3a9c88b2f251d2e01085cd1bda002413482c31ca603a42488e51092a393c8ee87f50e7609842e68ded001e00248e485d9af0e38fa2e6c5d90b6a1d2c3a985cd1c8d1d4eb2a97692ed51766bb48e590bb25d2c72797691cb21d4c72185bf0b9a391c32496548b9b5d2c72785cd1cb65da472c80211c7e01b40048269058614d416e8e5301d239441bb826108e6125c1d18e5707b607fc2a987f122ba1e0c405822d093e05cc9c8805380a644d23a9c5cd1cb65d54b55474baed239642ecc107021217622e6c5cd2ca919a615787ee8b9b5da4bc5453589220b0cbbb453388e648ca28ece4f1c860aac035826108de003c00486411cb6124424b8e511cae02441d1851c848b396c2488e51092e395c1d1809100d60984237800f0012091472282a90a3b57843f7915d2f060f62119d4c304651096a8784931c8e0f9c01996ab2e79108e24c82ab23a601942da92ad0fee58cc23b8e590ba2396a1efc5870b610d562698e3b031605aa15ec1971169) (q (ReplayFast.packedGroup 6 0x216a7a0c08f1e814ce607b91c8a6330cfcab352c38d965b2a821c47920854b0621d979aa55b1c449a6529b895a15d2442c50f110948f623992768a6b026429a51eb812647aa7a7c58d1e9d26ce076929a830306044d94ffb81ae3fea763c0391d8d403e26f900e91e3121447845238396148a016c02d2479298e3848a6293af022c4eb41c7841a071a953c6cb2bc54a7e19d971ea50f1b34b6445a78c2a169a927c69d2abd490e284961ea48303dc96a523d803259b291bc50f2da9283e2868a0ea46b1434af652338c0e183424a951a9df3096c11f8ef88edf13f43b750f580b643d2917c0ef26ad287e1008a1ea453083c9bc427d842204740f0827c87130e141c486e0a3df143c25383c908c947a620684072165479e16582729f570ef47d54e41896a223cb0b88291c8213aa63dc68918f5474e169861b0c99471e16884990ca546ee2bd85cb0bde564c3fe51a58a3e52528ccc7bf060142ae28f914a89f719f433a965309f642aa8bfc57b0b0659fa8bdc5930bf945b619595c72cc1456e28f93c8a2ab1a74ab99471240e4b4a20dc41b248610628a6c5f928093e8e7d186bf1f21452e1108e2a9067184c41942e985d23bb28a4c7110a220cfc9ad8722a28f143c90a514583465b8a8a0d38f0d4944a61dc93f8a24f1a0c3704f998bf2590a7a2c13d0995389e7cc8f4502f2389a890c611158943a62a190e90a0a140410786750e09427e84f90e98dae540284fc5050a024adc33a86792ca61c149b4860ea123420c07485431c59420e2a0862d2b3141a631392c6a0cb18343039063859218d238bc6190e2d4126047917aa08305645cb4f579f023ca40bc8e109e6b3ecc18b8fb89e5715ec3fe4f1783964faa76cd0e90601396e34686a68e8f1b3c174886a8e5f1b2c39743bf808a0efc3a380a09cb321cc36988490f7219942d24e578af2195c99c86089cab0f7433c88f49ca723f49864e4f86921baa726c2cf042e1bec7268e4f0df6085c16784970a9e06dc1ba400388e6000a728c1fb0451393e0f88a1b20913936286851129fd22ae0bd88aa957f04d409c8abe9c97161c1ee83df0526505a724c5d31305298e34f853d0c621bf2514ca29027a04d45314e47a46e1c02722c5670826390e24284369c8310ec21f91d89c7f0adca3d4e3d88f64e0a71dc0e5274d38de0f8805503dd38a6438865d0b4537b619c8287037e0d7cae54d39823a070a67cc0552bb9326e02a80b4972f04d40be96b71cd527e62f585e70c2e17b4888499f98fa2e5a4a2c60d05461244a254899993a330a44ac53b1e6d2216335941e90bf0a1c19c82a29067127432547fd877a538a3f9c65d20c91fc636b846c8fdb0d040f747e98caa54ca3e8c68b0d12326a3cdc4a721091e4e79e8f0502ee387a3c6c6df07251dbe108969a8ea35aac30447238e220cfc1c9471d9c6638dc3728e288e2f18442f7857b0c96217c2d146699a223e4a2eec61707ad17661a081b306660a4c0f5451d867614722e6c143290d172e25983bd0989147698c96e91eae598a212c2170a99108e143860c87bb10bc306435b8d9a41a21aac47504161fda162c1730296383214ac0fb0cd109b60e88f3484c30cfc1ca42458dae5c5a119c20f03d501fe07e929e801f01646ff400d8c6a124430640098012390cafd8e3b001e003403f918b1c825e94bd0407f8012390c2e68ded001e0034723810d055e0aa403f8e5b1c8a393c8ad82752eba17b42ee94611ca10596194939b0f82056e2868e0a80133924afd85cd001e0adc72582ab1c8e0e1c00480bb86120c2c35f81968013003400782ab1c8e0adc72583870572396c00496e523ca0c2c37b945c80ff003c1548e45055e396c15590631c85003e00785cd01760034086807f1c9e57ec71d80d3052a09b472d40bb801e031cafd8e3b001a03ac06985cd1bda0024085917f1ca638fc72d8475017605e472b8e431c925e248f38e4a817701fc727847508ee395c72d85df084901feafd8e3b0b9a11cc240847f1ca6098472d400fabf638ec2e68ded27420034075815b1c8e003c1bb89f9001a03ac2e68ded00f20914000807e801f02ec007407f80fe00320adc00f1c920e1c05dc0bb2bf638ec0068e3f03f601fe07585cd1bda019403f40bb811e0234b5f400fabf638ec00680eb0b9a37b472582071c7e05e400791e71c85003e2e68ded001e00f4720823d001a034c89f400fabf638ec72582070b9a37b4032800d01d602ec00780090bb2450a05dd5fb1c76392cb048e4305fe245a006c0bb02ca394c0068e4f00e6056cafd8e3b040e08041048e4b1c7a395c04a927d2e7902ee05d800d1c9e056c1198e43055617346f691d3058a393401f874d255a0244bcf42c586aa391404b80bb001a393c039815b0466390c15585cd1bda474c0328009058a1fbc0488e51091a03a41648e5b06b616d4956435b801a393c1198e4307da250c2de8e5886ab02ec0ad82331c860aac2e68ded23a6019404787ef058b17346f681651ca61cd41318e4d001a5b42131c03f2e09059605d800d1c9e01cc0ad82331c860aac2e68ded23a60194004848702ca456c01080e90592391404782630fde1cd496583e91c99098e0b2800d1c9e01cc243800922b6008407482cf0fa1059672d800d1c9e056c1f9969481773954afd8e3b001a393c039815b0b9a37b400497ab1cb6) (ReplayFast.packedGroup 6 0x3b5c77f8efb1bee3bccad4847302ae012c07f82ab0e99018e49788a71022252434680c700c6137c0af89332a5a12cc87e90af123604fc09986cf1da61d1a7adc3b91a6342bc49949a38d1a34c24bcc711067e0e624b0d5171066145c30b9598929f10ec275494188e6156a491c70b02bd22ee36686a68ebb137ca15425f89be0c3a10ec06f00da19a2103c4e112c1033e08b80ce823311cc1ec40e189ce10da067c4e7034d031e45d8239040e031c26e8948818f031c0678941040e17e44a440df8bee2502063c0df1176031c936830c81bf033c4a040dd88fe268a067c94f127a033c3ae949101be16d407086350bde40e2067c207129222ec06389230d021aec45a80cf20ea23949f4821d0232097c49940cf81be033c16e894f117603740118017004a096ca7489790382239405a81471c2d25e607080cf139e25e24a7c207129e17ec4a4494f840e252407085b51176037c03794910c6a253ca3a86191eb540ee17095f89f5704e4a9b4f398c224baa769cc7b22fd387617094aa917722ec4974ce38682338a702c5ed26ad25e625796ea917722ec48a80c700de01b44bc85ed0eba1a042fc85fb0d7602ec0978941127a39ac83a857b0f6a24a442487fc99c702cc1524979917625e43ae9491139e057a4bcc0c709c60c2a45dc20700de01b401180171292138c45d48df8e125a92465c06f00da008c00b88bb829e065a451c6151f551cae39590ae8ebb0c2c0634207a746031a0cdc6150af64262063c92f20763b4c491806f00da25e409780c7032a08e2063c133027e04f4097807100de15440cd84df11be232c34590570966220c3ef82070a2e1d7467180c72ea23ca2063c0790e6e1e0c451807300de22ec063847f04523ce4a3c837c99c703d407b91b4917701e439b87350f064e741be879783fe08a23aec07300de01b470284d31c39081e82b88830fbe21dc40c868b11461544038806d09ae1364103837d06f607ec07d82290f021df439a875d00f222346718e11207e4c241d293a4840f228c2a8807100da018c10394791c225d4445d856306963e047e080f508e644ba0cdc5510336237c465806f00da1a2c82b8f3f1c42220c3ef879703f627d607a94ae8f2f01c4037806d236a0df416883430f2d25e6769958313ea43f440b87b91cd625e2b64c06f00da008c00b814d1c195b1649996bfa1fa24bab5ec69d0d893b4e769907f1ff3138c26e82389da7253c48a89232d7a17e406f80dd06e6038431a80cf05ba0d3c039807100da3f9c8028ff91c323ee416982d51da55af642b903302bd450630885f30d1a450281cc07300e240e2ac7c6272b1d5ade8eb8679263945fe2c0917e8b4715ec2f785a2ad5f0a1c99183310ce219ec10b86e123ca4be24b4c68b0d1a25a2b55d73b29c95a5e344868d1619253633d86770cfa179cb57894c833701b4037819aad2b4874adb55d5879216b2abad5d505ee19843339574ad2317ec2d94875887a21d2b3fc6d903dd59b60d192f2acc719bc338812cacbf3aac0e88f96acab1b5436e83989e8b0dacacc837485f33d1409e82f8ac931b3c30989589ce7022c0488e72ac8713e424783b4ac670ce4196475b8eb61f941e04bcd8d162f328bcd1790a8d587e3849742ac2b19fcb09c4bf097a00d28bcc54f0e121bfa166c23d00a226e489f82cd07ae45e27f4c63f1fd158263209028ac07014412d55fb8a2e545aa4ac5fb292957de3848570a8233a04a8485b0a2331b3488c4f5d8846124497c4d7f80ae096a6b3c2d1282133c66ed8d7f19e21d7c6b34c1d8d961b3c60e4f218c2a4bca78ec235056209ea100cf1d03f208047904f1d9eba3c72af6c591050a1822af1c07b1d8e00ec00455e186720a1c150551d827a529296bd23d25ae4ae28f8c0972a392b2e04691f0957b083c1938c34955f2abc5658abcabbb584c66048fd91fa1a92aedc3370659416e829905b2b39572e36595eaab8f050c0f540db81b610cc282850724fa19e4307559383d607d42869706aacf00ec07a817b00f1557e04782a90fdd554eaea82f6aa5f49dc01f913a9d2b023c0458e94aa5b1c2c1b08260aa370a1c1eb5503877a576c3fe43ad875a4e62a7fc3411529538e2489448a9a3184c4444ed99db20df2a61c611219152c610881c4a1a3434498954ab8d1a5282a4ec49d0ca552561e4928ea9071074834547d8bee4b4a875c8390fb2088c87583970aad51861e483dea8bf0c2c0cc545d8eb25192a20c491086d2b8e049829e94cf0b3c1b84a2d945a299c09a8ae2a87f09dc7eb543d8c22184c5fe5435ad9e5282a13c62b258d4faeb919690a7ab068cb6290f2a7471a8c1855037953204f45c24aad955a04f45e04aaf95962aba3d5c0fb05ae1eac1164acba7462b2c1a88a9a94cb51f44644a2b945604d481b4a2b94ca04f451553c98d9e0d1490153ad8be2302a9d3c3490d9622248ab916b0cb65c4a9d1c349068a2ab29d0c2212e053ff67fe8fe70c8240129cfc61116814e6eaa98774a723184452e538f8c0a19fa9c1c2b705663eca8d0c1cb2e050be69ea82f897c346845f05381824a5e8a9bbc4b70a4e135a9adc35110b12f36346868717992f9e9f6869917cd4b861a892e0997b327465e522f83f248ba9abc6152c2922ae0fc88aaa69b085cbb6427988fe09e24f0c6912c0510ae21589e09c270ce4709485b8c22)))) (q (q (ReplayFast.packedGroup 6 0x554e170813d077a554ab71d6e305395d4617090caae9714e455e8f66abcf0414af35749aea6226ab9ec6870dd124deb9e8936ae8b0cdc9a35743a07e2c42b9ec65f098906ee98481bb25b95cee0c88392ae5f0d04893571fa96649c437e5717878e16b2b8ac3d724de18b421b429b8d060f248a3829b0f355c3e0558468ae0b49fc19e8394ae07015c02d81f4a0730e4c2b890390aed5bfe06980e7095d4ade284853b0ae51d4613a87509c2f5c2470b51b5804217b48da92b70b595bae6398b54a8e30fbc166947088cf269c2334a67841e299ab71d5e705415b5609e90eeada7142437053ab84ea4eac14e56d1abba32c2b65c6790a01515e19f9456ad93147c5ad568781a25a1ab62c05903e95afe07a855aa65b4cb444d56af8a021b6c33f56ab8a9a084428356a99e7a05e470f56a5853a35fc15056a1a53a0672b3ac21701d159a68e792b4acc3125c16180e8a7d7137c38493eb2c9b3f3c2bb56458a1215dc2b8853b1f9d4d9e8c19367234558be3098f8289db149c25b84ed20ad585629b84330a01460624b91808c6718cc31880e891c7147c4719615107d4176365905c9c2f046c70b56158c8618dcb2649ed896604f44f6561385c6432c54855a986725d22ad3c11d029155e61c394e8aa8b191431b96469e2705d4789553793b63cfaa65c50f0aed52be21a8606a9570d04a4dc0b30a2607c22cac59512b151e60ac8356a8eb146c8ab544d82b2149c45648638396218aa15c71104c145264f49149255924be289892ea85318a431580e8a81b18a4a26848d258d4fae29f8570a083087c82053b5868659d29d2c0170dfd401e0d7927e9d4b043493e4ea39d4a10f421d8ea29d4b401c2228ea4a7470c3c1cc539d8a7a14fc9c9c3632265471e8e390b2a6f710bc83449238682248a907d20f05394de6b8481eea58b506c074810525894dc610781eea6af0d8438596532d521bfa8f8d2ad142614fc7ed40738a7201ca509c5111425005e00b91f0a62f005cb555315802e5852984c0172c2543d600b90f481b7005c06d5233802e48ca982c01727d548a600b9228a293005c8a45091802e42428b6c01722d9453e00b914e801f005c00748f9802e23e2134c01704d14b5e00b9314a303005c8c052b7802e4c122a5c0170a9540ae00b902a9c5b005c716529f802e59a293fc0172e8949f600b973aa4db005c94f4dff802e37fa1aec01706b9128e00b84a2a267005c8995209802e569a900c0172cc140be00b902ea3db005c98b51b5802e503284cc01723d941c600b9378a0d7005c9c9505f802e49f281cc01724fd3fe600b92089fb7005c90040e9802e03a27e7c01720bd00d600b80349f575514a334f6390e243047add5a11cd53d4e0f692f89df706849914ed384423816309937a9a6314e498e4a138e1215da4d1c13d097525a624e861323b1255695b850492930ee485d493d86f609dc168940e926f4eec32c92ea926b005c34f8a631c5924ce1a1831a8b3b16842ce957e925f0d04059846b03e61074b224929867e144c9a5492381660a8a48dc01729ca0d94ba28398922b026c0f54911a6ae55e2472cf9f1197159c83448b58c5a5052453c3392d5d1e4e143962f08451d763ae832911e91d7621783dd0c161634934474da63a3d8c33c85cf8a1610bc1ee8a130a09148600b961312aa00d2036c50900d90e0e28485390cf219cc28085ff02bd0af60f6867e828f0bbc0a341ed802e07b211cc63f06f508762848570840f189c112415f8a724dc20aec50b0dc1055e9da885c81bf0d9c31786fe818f09dc2ee4073aca619d4284891080e3189ca11406f8a1610bc98e850520e212fc0e0406d8a7257da031c6cd20d5009e19481c4804b134c96b4023ad4205aa00bc025018e009c18388b500c6031c0128027060e01bc0368023002e053465a402780c608740128027040e22d2031cff90049009e06380250e1e009c0ae8ff90d89009e01280c7060e08e2012c027004a3f6a013c025116a3f3c187802580de01b401385ed1292018c49b89330d161a9443c881100e201cc0ca815d02be0094a438f5280e704bcb5f40719292009c2f689330d161a9443c881129965b12031c0270bda25244b489150eba0b8409794a0804f25240ab802700e601b420a83b912d21aa443c88110a41009e063849900de01b426f815f126e05744b486a910f21ec401281952cb204bc0134025818e1c2c01283870e02145c85b4025818e009424c807101be25240ab8063122a137c0af868d125e24dc0ae89330e161aa443c90b70f621f1428b851911521c04b29893511ca0d0c1c1891b0a1a0c6c0d092f680c7031c15e8063067e248c1cc42bd818e173c4bc949a82af01cc0368915125e105c34683b90d5221e44088d3081bf0c3cb6488b480e3009420485ed00de01b40388197129204bc48a8969290901c60388239018e0c3c4bc40719292232ca149583125d018e49794cb2b05009e879891a804b24544a4807300de01b434682e10d5221e43d88811004e104c1dc8025079224bc49486132aa63eac09782bc804b268c00b802504b6338cb7540279292268c34686a910f2018c039806d004e005c012892f127a096c67183d11252381420a40639292268c34686a910f220443d8807300e201bc0368023002e229c4978f5b082a037c03188b5029a0c3c09c87931e02) (q (ReplayFast.packedGroup 6 0x112458a49878d060f3435196ef1f59031e4c380c71dd52b361ff84030ad9112643f872910f220042244a57827a5074a9c86a4879b0f3458195e9150124de09e96c711510f361e68ddb07be541c20183ff07725fd4566868d0d4a21e44089533126e295a566c3df1bb61a34352887910221ec41dc8613159e2ce21e6cddb0d1a1a9443c87b107be0f341dc97f70d060cf4bfa8c472da609dc5668c171152184c352887b0d4e58bcbfe4c178c261a9443d86a72c5e305a566c87910221f143d8980318962fdcada8acc959f42bc4548aceb00722a4a6d8ad0b003184ca4e57ff8d9e2c92881d10311515ff63678ab492ab10bc8eb850b0846419424b80e512a95fee19c828712891eae15683790f555fe636f82a4afef1a8c7d657f5a5ce016442f4fadaa0e0f7c2c9840307fe101c185979b1f5933c66ed85930c2633c4a994fad9f5a3f0c80c875f1c415fce10880e8afe32ce4a6d8b3caa231954a884449889220cc3a9c41d0ea55fbe2e8856726415fb6a1491c6ada71c44b69515fa4d24c826edc5ed2a0d295e3678a571bb5447690b90a905413c7688e915f1e395fae27295ceafd3122c2448702afcf127451a57e58bda3d3c6a157e3885203a2be7c69f0c4e5f3abf0c9a72966182abefc5671c861052beec62f0c5a03a2bedcb17163e5eac58a57d993723cb2be6d50f04c1258641c885d12c1491634f862700e21bfcbe6924498cf184c63357d78c261844613539f8c264e7abeac2772fa7107493757c98d3e189cbe49068afa31c2c34f862720d201c437f848f06ca151abe4d7c9214524d646a89352e715d8e3459762af9f0f5c99085f7137259aabe6c48f20d15f2e16c964c9957184c5d2419b877a066a5f1ccab17961a545f14cab8d2e1a646555419885e5062be4c4f32b315f1e1b281c09887104420b848518853a963858ea507295f162f6928eaf87129c7214c8999120ef463457bd8e12189c7eb807111be0a04bde4847908e21c25f7c6cd0d9e2fbabe0d715075249babdfccf90aed5ef629f836aaf77258c37e57b98c061bfabdbd7070f82084438157b58c12182c2c78436af6748744ed8700af63071410782110e015eb62a18f36af4b10c4b7dc62d0c0d43a6973805510bd427e874909ead7f1bd44b18606a95f10dc50297a4a38f5e5c04b81ed295e00d22e4c57b0b9134c624b906497f717c45ee48a38d9a1b3c32a91a9180a30644518bfa8b9f14e41c18d310b9e471a60bc6cf180922ee34688ba9737305c5c58b9a878f0f1c01a55bd907e1b4c3ec87cd1fa1565628b86172d6d1ff61de95950ff9225644a80e886e70cb4a05837281b3164406c5199adf640d284dd09b06a20d3c5f4509b97060d245c940d983da036404b979698fb039cade4c43821212ba60bcc1718860d145ed4c1381a6035431a40d983da180406c909a933f267c6094bed8d261ba48cc889c933f267c1a88c7d17d9478e36591e2990b1b2c3668c84a4c711fcb5f43e1875e0f848324c47a4c60a725cacc4717295eae2f98910af53184439757a78c2618446364c2198b62e9c1a78c20a723184c9c857a58c5a1c0a8d4c6cd0d9e305265dd1a91975426e2c79797213618d2bd0c42d0c195a2eb458502997b390c2b38410993b38947cb81791e85226664e8899197a1464657579f891e5662bcec42d24dd564e122959307295e6e4dc8e4907ad5af638796bca0275e6c2de85bf20255e6e7de85bb1f9100360068608af335e5c83d800d0b1e426abcbc6090c1602640f657958dee1a82bc9c4d3000539ee07680f51cf53b86bd18ee0aed35da41c950099e7e4084753900d20320094804488781ee0aac16b87a90e6a45c44435791888a4efabc7c03b00720022bc6c0f504595e2e37c8394af1348744ed8f66af0f2c0c0ac8b48aa0717bc2bd9502ae3b143489351a1ae3a46848795785abd22eeabc1d18317115e065c28b8d12222e0abbfc6a51c5321e443d88451c514ec604b8093276124be46494db025e24babbec03924e55de61278fd0ae9712dcaff48eb868a23ac0e590b8957f29dc24e8a5e94af2fdc24e8c06944b289455f8a56a38f19d47b34dffa16637fcb7a4d11a38e338a0dccd112de500a601481b8a8030cf4a004be78d162f9a9bbc69126ed33660768cd88fe719543f94f4981fa3d22001c0f5000547b69b991ecae2f19dcba54027841e009a2d1c6110b451e4e19c87928857142c21553738b125c5a739c08d1ce525164a286089c7f00f471f514380ca450a8b6c06526e50c8e191916c82cb083c0b246c38e1a1b0a9eec49727b94b5e04992d6a2ab17d48aa45d985de17623f9c6d10fe55dce07d977280ff07fc03f4f4983fe3d224acc6cf12b14a7e816929eae9719f4ba589888c6318c498b42e986a20ba2835c36906ce41aa497c3b9125d5dd636c829caedb085c8fd576ba43a0e4a8a2c4b70a4e4512bb4c19d1f1a5e8abb1c68d16095d762f88a9295ef17c457b575989be5d5e3888576aeab1c4491b4935894a12b493e89350a7e587c7e74f458912122c7a25753977657a45534f958d161a345e34f8f8c7e535a7c6c19f02360672791cf951f2239ec7c68f8f004a3c8ab68c20f23c956eeadd96d0a05f1a343448bdc84ff460caf98b8c83730ce4018801b253e40bc13f81b901d12536338894cae375c6c2a34a5582722952b7cd1cd2df1) (ReplayFast.packedGroup 6 0xdca562c031038525b636586cd16d525362f9809d0a6f093c4b6409d8a6e031c04e8ad28a6f2b14063809d129a14dc57795612f0a321c829822127dd2bbe063809d0c2614dc56295b3154e456c97a872d15de415c440883d10fe1ca466a85ed15ee545c34f8f4f0c4e145c9da870499ab1b3c55c8aef293a0b44a744ac5818e027457295e918e9253602180c7013a2b14af48c2e8a6f027402180c719aa4adc97395610a6e4cd42f881d7191514de66a80c7013a4adc97386132ac251a472d86cd18fe031c04e861319aa4adc973956128d243fc72d86cf2e2e031c04e8537129951a604e80c717754b9e063809d008632a497385f103ae3292973c0c7013a184c7d7813d18e94ade309953499ab02740638aa715ca010c309953515f2335455c92b703ae2bda95bc09d018e396c3668ae92e2e14da8add53515f143feaa7915b191d438e1de84c89e1f1f643ed9511107d14de42f92e726464bc4a7482b90036083c0e18f0f1eba14dc21996ca8e3f4bc487f94e8869b139c2b341d7840e5ef204ec5f3013a2c043468a870d4a21e43d888a9167106ae7e88b14813b17cc30a81ab276e094412980430d460c2caa792d71f5e0ef41dd82f315122c0c3468e5b0d4a1b343678ccd10ee1eec4ca809d162e2d345aa8b4b0e12142498041ab80862bfc0218a85256e2ca204ec68d0d4a220c3ef8881107a21fc39488790f621dcc173822125ca438c38f871b069a0d2c89e81ab03ae027422287ef1066120c2ac52d7aefe195c32a93c4a56f1854aa9509f8d9621c249ac5410866427a465cf9f126a232a8f8d5831605469617086cb21b5456e09e8fafa8d2195433094a09f5704e47d541bb803606ea7b0c58f2f49273638892b69237163cbd048e38d22238a45ec33d123522be348915a91470334b824895880e51c20ddc0d7037521564f491f08ebb1b3cabb4521988e14823a6c75d0e99189623988ae88631a448d240db81aa036a191c09506450ae608192d68087225445183610572010c16d836527fa5f7215cc8a3112a010c063979b2eae0cfc84b931906ca5f72021c895114610c4385804306ca508c93c8f6124fd010e44a870b018e5e6cbab88a306c25d8c218838706c60d940e486a30bfa479c9fe8faf1f8e3e5c93f846f20520ae437189cd091e3f6c249860b203a22f414780fd0c4a3aac42a8043297527362379029057201a437190272a0207fc2b38485117a40744a1862501fa2732218c0c7112a5e6cbab88a32ec60cfc3519097263249f406384312fb65f442fe559983ea0474b834431867e1a8c84b870b018e4c64152927d015a10c424784930c0e19e433d866d0b1e07b485183d103ca07a41cc812d061e062c0c38416886302b4af6833f0d46425c38595992a0219d433b866b0862428c01a83d103ca07a41cc97df025a061c18757dbadde14f43359598aec7225445180c72f365d5c1b1850d2632428c9e5866b212154e6bb192ea940b19d45c848a38d462254063979b2eae1c2c13082d905b65b1c502862727fa5f74b4b953911464e7c9755539af5a19d48484a058e16098416d833f2a721bfc381866b0ce61a7c4c686070c1217f42b3876f140a123c14781eb095e0e4c9498414af371a8c70197e50c4e16343b05757912a031c9cf971d2a661b3cbed571d867a1c2cb09c36125c1563e3088e58aa734ff419e870b0e0614f429f9411a4fe0e52970c2871c26544a874c2e105c62bf285ec361066e3fe6385839491bf189c46f494d9572295c6044895aa7217cc0639539266a22544a696c716da2c7c58592e116b5253635180c72a722534ac790e8929b0084a74828725ce0b6c00f8e030b1a08947ae95b528520d740de91f2912b54e406386a3112a4cd42f9894c912b17b4b779319217a19bc335866d1c060b647fc940d112a18342b384370bce00cc8ca494d818e25349cf90e98d962c7cb098b4e929b54e438880210bda031c35194e910be4b9cbfa90e905b20b6c95e801f1c065044112858d144e0c3ca1492f72b6a3c1c95b83f1129954e6a9c971d168e24445aa557b8d9e55ea881cb11152e440c5aa571daa72031c5bc56c7a9d2217c98c8093015a401c1ae8f5d0cf607b40d99322ad8b5844626489593d21444b0a8894ab6b108c7ae8436ab1f184c569cad32bd23132a9cc0c7273e553aa7ec68d17814fbe440883d27dd401e143879323e656a424890069ff30b64288833d051e5cb40f8917d0e460c3c0c897571ff24ab297bc28725f256fca14800ca17b5bbc288833d12f250aca74829d061e0b1c8be837525ee42f2a08c2d90e22137c0cf96451c8a0e1c3c953358be62de27d6ca5d15a658ec62b4cf1a66a50ea623c095013214123a7c74f29f9305e1a0971c80c302b40304bdb90f658ba5dcc1452d892b3e259974e930f590c30348c58b62100c2d743cda8e65042063cddb018e0f7c1dc83cd2a0e51f4201840707fe5e6cb4b86a519e221e44088ba529b62ea2224c5872fde563a1e6c6a31f5a0f3406389870a1a0f7c1dc8ddb0d060cfc370870b179a1a945678bdb08922ee44628bc497b72e944628ba6959f2f6c5d984490d55031e06383df130e376c1dc868d159d031ebfb83cd0a1a376c34686a507be0ee41af89870d06428c0634acf8d4a21e440897f108925bdc5a640c790f21f1456780c716e611245a34acf963a))) (q (ReplayFast.packedGroup 6 0x56ec65448478c22211ab4fc3390e160d841c592e0a2c7458ca49488da64619ec211475b9142393a26bc4b30d1e147c4f0932d2dc2226c44e889f1022207441e90fd09ae155c024888d07aa1d6ab18c51f09662784b70889b113e204441e969f21f9415619c86830e9a161ca8d82872aae246c94f9201059e4c8cadf837320aa58c2b65c24f12b15b0609e8bbea0fb111483e8532ad1711c421d90ecacd30c9c9ba53f3811e4fcaa27c7590fd6134c23f944f29893e1601f8079220a03d47c244c18982425265dd5bb197558f622a86e087630ec4b8f5625ab6e434c29f97dcac2b0a0415151e181ce4782acac9b92a1e0a7aa1dd43b086d55ee584815916b155de0848576aad70b04869501f8c92407aaadc50d2d154ee636b93b8a6e7222c2f551ed9f7a11fc7e251a7a616469c15045cda6e617348f65531825e382a945c5470df906569458194a3db5c8c01a825923d90f3e12c83cf07bd162e2c582570b613fc63658ff12a6218e4b1255538a1656e2a9ac21f14e554463409510aa5b12749a851fba3f642caa88c70720e95406ba486e8a9871b3428c8968a97b161c00654bb87724a3aa50c6170b0e475a9a8c51f218715549a894928ea308f43a84af995f204f464748ddae1a5e62429c4351a6214822bcc2e30d221b2c0d184b7271634a430b88251056214c3e6857911b9076e86181da92670684499549d827a2d4a4a4c9490549198e3658662a8e343f4873963a8cc74eec33193c4a8d302ac08654398d222d72a13c6cb2ffd0be651b82f91441505e51a83bd146d0f2e8b99378815f0f2c0579416a8171a4429391e288d710b423553e58c224e729dac6cb20794cb699689e0a73b1a5430c939ca2c7458c2d1539d8a3e478a981cc6f077a32523c6c6d70f194bd698e91d707ba23d4b438211002d4abe2a080e8a55b4c742178d30894310bc85d84a120ca19e447a931d04224aba939d4290c1149b6142852085070a0c79840b181620f2c3cd46299fae183431483b495c7025c571524d8a2248128fdc0b30682144ca43900703e147a628980af2ab546060d983329a6334c430351078be6441a8bec42d0069441e0dc842b220e338c0598513225b0d04b904ce381660d04289892319c6521c0f88281050a4a8c08e82dd27ca50e42365107885602cc35181b9061605cc8969023220e10bca0b83fd2de944b60598439249a47a475393bf1c41441e308842b016654cc9db824f10be197c36786cd01660d049818c048a4314348e78520a0ef12a488345e38bd60fdc2f141b98be606e2837c6752c2925de289833f29be286c0a1970687c744b41c943e187c60f820dcc42b12ee06e47edc51327960cfc3859569214619c48be906f20ee02cca438a1b023a46047ed8394a3035c1c8eb86fb263945f638583612dae594c8c086fea00f0474b6f4fdbaad21c0437f821105863f6c3e084fd08d109062fe8dac837325dc21580b30a26286c120866d037245f41c4940e9f4f301c87a4241885625dc05985131436025419f85930372083c8be940f26de248c16c91fb2e06096c12092f68717401caf041b9885625dc35185930166521c1bb81c9037205cc7d391e907165bcc926c403081242ca1c5c1730166144c0e48191249a0e2c67788931a154936a078ce320070a1496c4fa782e63e9c8118f9720063aac0c781fd24e600e47124fa782e606340c88fa720623b2471a81fd2ef906e6a4380b30a26286c08e833f06ee0724b9096df029a5c244d6830f12464c6423590b3006e0a048a781f7249a10240dc8f92a49b3e5c64e92731d55440e10b820f2cd13ebe0a296c09d7710bc054c0a9095252f2747c6090c0e0a24bf14ab78a2610bc0d8850490ab2adc16c8854980f00ccab54befadda0d724bbc043049e25da55bc9e9255a50ac036952d273925bebee95a8929b43ccb1e831a85170a2c9364949a4a65c82475d7dd24991fa674785c51d75173e7e989b91e9d10ae2f9894d12de3ebc21592f5231910ae3f48faf12de10ac4a686110b9e252470e868d0d4a21e43e288eb0c2204f472d86cd18092526346842b17de1a9a2e7c6110d1a1a94440883d10f21f1470e813d0b9e252447592d7077242ec9da8c069293530c5f547e99f5e1a344b7894d0c221fa488186a68fd3173c34686a510fe1ca472d89490d9e126455b864b0c2e1fa485b53ef901a127a9dac221093215727d7c96f129a3ebc30893b725eb093c835c339050e217c05880ab1236024c900929f281641acbee84290c153ebe9f7896f276a18447d7813d206e2edc36781a30d4e4bcc97a9678a7df25bc4a6842f20d25a5c35288790c22530c81b8faea76b55ec54c52f584ee3f4a15cc339050e53a442f891b012602c4900929f18fa0ae2973c2df049e1c7a95bd59d2b2a54a28adc57b2bfd0dce143837285170a2c94f47e98a2e5ada215c5f30fd106ee2c6850b0e9a456c217842b284e4b1c1ee8285006a06eca1492092e1d1fa619e896f0e16584c30887e90c2225bc4a686a510f24adc41f86cd0d9e440caf48c04a56f4adc1dc8e28a2071b34bfe496f92de440a95bc70b067a142c217815d282e4f2c335866d01561834140909092932524714515b81620f2ca0b50ff8c2e08923a6c42f08461e4c33c874c99ab0a1c9788f5d26de0d72643cc0511522ad2577c6cb24592b4e14382250c56) (q (ReplayFast.packedGroup 6 0x3efc0628e11020e5c867da82af05523f243018fb2818b03140758f812e423bcc0bd81d124d749ac4d9572181463f0423a80eb2ace1cec40697eeaacf01d406895671365009e0518fc108ea0344bfb880b10121cd43fc873f004e3ed408181071d0e3e04708843d296e5c844d9556782e645cc7ab402781463f0415682a91f723eccab38e87004e3eec76383ef1c21009ea7b926109ce13a40e480271ed1559e0808e111f024ce4ab381731eae46f477957f781463f04075849f087a10ec7438fbb02065fdc7da57fb81463f047e297f11d0e04040818e111f6a5fec32487cf1f8e3efc1f6968b1f755fee70880651f02028c7e0847501d6201cbfad7f5159605cc7ab97091ed15fd6032880b100e1cd403f800100f11f3e0518fc10c8219247e487cf1f8d5fc60518fc11f8a11d4075808b2fea3ca403382090fee5fc2bfad7f51f015fde32483ed1f8d5fd604580a31f823f1423a97f500fe019470880852dbd5fd60518fc101d65fc640397ef893e11147dd97e587d63f0aa2cc0671e514a86779856b1f7d128e7b494591e5106260c48f28814704140848e871c22128c4d980a31f8515ae0e481cd1ed204742b540a381463f247c081051d0e5f4cbf28ef307e24a82bf2c7330e7e4b3abe9c1ff03fa3f149a68fb8a5433ef439b87830946028c7e481091c2201947c081051d0e042c7da80eb01a25f4c23c91ed1f7e158c9a6876f1f723da41bc92a0afa71cc404597731f724d347e2944f1e52511e0c2917289470424066ce111f02034406640a3821238440828e8700723e0407584a31f8a028c03c91c382e63d5c0bd91c31de5028e66c8fbd0902128c7e2810b1f6a0abc0848e1100ca0414743808b1f0203ac39880a30fee07e47b44cd987e23f0a251cf8103fe041474381091c22120c0858fb52fca3eec03294470e6a4b2a23ece111f02048e4d980cd82e65f4a051c7330e7e1cc4bf28fbb02163ed415781091c2201940828e870072022c7c080eb019a1fdc0fd8f29014611047df812303923362066c0d101a60334240847d1f7a3efca1b84fd09464292bf2c3e91f7a12040858fb5055e04247088065020a3a1c01c808b1f0203ac06897e5288e1cd48a195672e4305ccb908f56afcb3e040fc81fb1ed25f8e9b58f28afbf52dc77957d59f023844be9cf572e6f05ecb90d1731de54a16383869b282a4a1437f4d219a421b82b60c6810e0e510a34bc697069e1864a45506d8d0641b2912c70f0bf64892ad6c1f32a8709dcad6536f836e0a1c9b7549b868a24f247ac1b5097e23d2936c341054a0a74056926ca2f31a7436045cd951204d451b446ba0e2005c8bc43c78a2602cc1a0858725fe17342c3955725fe0d04a43949b023a11ac49183df050a0f1a235d2ff0b5611acbbe45cd8b5e1734b905523ae821ebc410916b25be5f5497654a1ae1a5b8a9b7c8a72a452536367861329a21b4c8b5894ca1cb0d0c38086ff0a2e185c87283790c9d382e36b8e0a927b521c09790f30f5e1ec48b587d9127a4992709d4a10dd125363dc894c86470cf497882872b521e4c709891b0cee0cc49b784911c5a41ec1915209867a0a1cad487931c26550c2488c1320f65b8a6ffd20923d237fab13c2872979076e09a8ecf043e076aa10c1a127814fee285866f0cf2428c4aa531b84ee5f4c27850578d96589a2bccb6d16b6147c82b8a910af228fc884883910224fec5a7457996da415c5488b5b0a3e1b8c2bc889d113e5cdc43d883d1662545c5a0931b16ea50845bb83072aa6138cb37531b8af2227443d97e31f330c1c7cc45798a3e1b2c4f096990c2e2dd49638225163e15e44b48b65085e2d0282bcb6d16b6415c41c883b106e208c43d905913c25a64bef861716ea2cc4963841d20962d9428695b92fc5415e5b68b5b0a3e1a44b60951716ee2d0482b89e12d32185c5ba92c7083a10bc5b284b7263618f4ae1505796ee2d6c44e887b20ad5cde44f883d113a21ec5ad8b6d2e6e2a44b6097e3a0ae2ddab9bc89f107a147cb9b56c196da2d6c28f96c12a2e2d02b60cb6d16b62d3ca888b790a260d049a58b312d82203c82c97df93c21bac7278617068656a458f56c1ab4243f2897c0f5225d523e93c9428a8a75b04555528989ba57da82dd05b0c763d1a89dc51f291e27824b1c4fd12c504b62449674802719e433d812c800f12042e2800728a6004c002913b07b5423e04792889c9b423c72657db89ce1512bdec269092e15ca7d8c3d72642159c7d845dd8c2612742ee864ea5f74bec97e57a5867e1a0c385906cae7f1c34b9f564f8d3a593abcec29303e5413e369904f0d4d437686e90f299ab161caab8339050e4be4211979d253e480492b8cd515a55e862c3835f050e0f7cbfd83dd2fe95a2634983012d122162b5cc2e1069e5ae29aec22326b95e6e1b083372f3543ae09c90eb2f331ec44089798af370d7c970579985ee199cb0d5785849e376aadacc072b694a06b729280aeff1a4458251a18fbe1ee43e691a0ac170ce4143960aaefb096412b8034aec75e3c03c5757948623f451857498cfe425409488f8ae2f03f424f822d0c260b4c83c570f80d6024423c87eeae0b11148bdc7410fce45741cd8533078216d48bd56f583ea07c408e89acade71c3c13056df82de05b40689290912b22549fc55bb8db2467484c82a2913322640dc8cbb9976) (ReplayFast.packedGroup 6 0x154c1bc87832f1a048e0b997d4819f009c06681c9157a3ee409480d103820cac7d980231f8a082c0518fc108ea03ac0678fb5020e3e04708806502465dc2067c027019a072409480d103820cac7d9808f157a3ee49c180231f8a082c0518fc101d605947088f810aa6033c1bc81d1045a3bcc0b9804f028d05960518fc100463f1423a803928f503367c080cd1d0e028c7e080231f8a11d401380eb0aa607fc0b28fb927023ca40b58fbb044e14bc3ea87850452175c7ab422780463f1426997e51f7905ae222919b24c105960118fc503fe028c7e08553019a3a1c01380eb01a2033c1148f4902e60de47da81071eae04940b540cf80463f140ff80a31f82154c045847501d61df43c2882d101a14c424f86e5087a3f247df860327065fc43fb806b1f7903360518fc100463f1423a802701d604040818e111f6a3e040328553019a4e047dc838f06f20ab47a4877d06aa2b2c4d58f690aea5c22066c0a31f82008c7e28f810aa604040758f291eae39443c0873509f1008e01380a31f8203ac7c0841f02ca3eec0118e11019a3e1401f87310e661cdc3b3873f0f06089c7b480cf24c201dc1148e870aa2040c8528fb509ce0de40d38fb9022e0c92067c0cf1d0e3e041138f6903963bcc013811f04565462113c1651f76028c01180cd1c223e1439887e10456009c7e080d10252070ca95856a819f05947dd80a3004603347088f850e621f841158f81004e3f0406881cd04963da47df81290386139ca7b402384563e0401381011d0e008c0e681d11ed23bcc094804f029d008e0b28fbb01463f040808e87020e3ed411580271f02107c930873d0ece19047e4802327022af43a48f29019e3da2011c0a31f82040474381651f7649843a18783020e3ed411580271f02107c33d867701d603446b88fb9071e0de40428ac1044e008c79481591535186e1fc8fbc845707240b28fbb01463f041158e11019a4a640538e86845707240b28fbb004e3e0420f867b0cee028c7e080eb01a235c408381011f6a3a1c022844524c21d0c3c186411f9239347dc8379055a08ac11381730936008ca2c872482cb059470885d7880a3f0a20fc1fd03f63ee4192d3811e5105960b28fc28497074420f41a991563da20b2cf810bae3ca40fd8075019a019401380a31f8203ac1f58fbd08e606a40818fb523961cd4aaf8fb304960594048808d1f7e3da4094800e82cb009c03a8f8107d63ef40d481031f6a01942eb8f2903f6028c7e0847301d603348e587352abe3ecc33e80d10c363ee414a8fc9064a4f74094815102c9186e03a8f8107d63ef40d481031f6a028c7e08473019a0194bb9873109f1175e01380d1024a05c22b5c4e729ee3efa27cd1cb1c2111f62388fbe883f15ac7794027804e3f0a062cd391ed1009e0518fc1004e041c7da840f0189009e27c841f1f7a009c7c081a99d0e384401c80a31f8211cc0758123021a11f43a0876b0f021fec40582d113661cc495c8fbb0352127c9178439087a17067b48a171f7d06a604580a31f8211cc03580eb0aa2429427385c1087a111c7df84fd1ed207340fc822703521fdc1a38fcc8b8303ac06894b70142410c95044f9804e107c080847d09f23eec0818fb501463f0432484031f8d13e67c081031f6a040470880a31f823ef4239806b01d600fc2ad80790b6a1cc439a87e10c823f249348fb903fa5dc4960861b1f6511f67c091c31c21107e0518fc107ee3f1c20f8e87020610863248fb4883f35c406a802707ee3f1c1f58fbb01463f04222841f1f6a041c708847d0c7a3f2421096b10dea41ea210cfbb01463f04222809b004e03ac6b885d708423efc238849f0aa2189cb43447d9f02202c40487350e7e559cbef442189f2590c84290a4883f028c7e083f70189009e0518fc11f8a009c2a98f80818b19247e340279f8a009c7de80c51d0e3e04045806b01463f0423a80eb03fe107c03f87ef100e048c24f8e11088a041c7dd8fb50c92101c7e3441f8842028c7e0847508fa38440838fb5055a0aa47dc8fb3105e202c404915d0ff2180c7df83a3087a170471e841f09a63da42738f290652071a417c0a31f8203ac24f843d0c37180c7df447d83fe108430b80a31f8211d407580d51ae6048c405882f093e10e421e8447088a3efc7dd94490c06139c9c185312db214ba091c07501a2048a210c0a31f8211d4075847d1f7e0e8c21e849f10121fe4210447d9f9220c47da810700d6186c23e41238e6a048a30dc8311f6a3e040ff81071c22028c7e0847501d6035430d861f20fa3eec91d880b105e127c298843909ce512291dc0d122ba1cd413c89b31e5205ccb9b447d9f02022c0518fc101a201fc398847c9063028c3208fc0818b009c7de8fc5018a20c2707c6411f9120c67df81011c22028c7e08fc51c1e20c47dd4e0f88ea00fc21d923a9063040c7da80a31f8219244188fc68f9f180c7e440c59f0207fc0818fb500d6028c7e0847501d6031432486411f8e3f243018fb32abe383c8ae87ce9c1f0e6c7dd883188063f0a3e7c0a31f82040c7da86411f9211d4075849f08723e040ff81011c22035406883d910fa134c2da8f290c06304c7d986e31e8220c429884e71c1e10da062cf810202384403580a31f8211d407588072fea040cb9040279f8a5fec0138fbf018a3a1c08187cf1f6903167e297fb004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc439b8fbf0eb21e0c04c848d01d2137426f83f7054e3f1c0b78f2928ca39440e58f6902423f1403f86432b6623820a4d10523aa5a2a090c493134e13f41fb8f4f0a9d033631e94291f9101f69b58f6880ab27348ce40039f86000c02a84df029501560018551004e072403e8e8700aa07747c08f6903f204847dd81491f8203f411487810e6a44147088fc3031e03320a4c1211f7601f47438f8103ba3da40fc80030392154401381cd1c2200fc4fa412180fa3a1c0f38003024235c42b48fc2824301f47438f8103ba3da40fc81c9000615440138fc101fa08a43c087350bae13e2043c43908b611f424f407d800607242a8807d1f76021c7088f8102423f04050c0ed004e26cc05087371f8a1e0c3cb412180fa045c7dd408780fa175c7dd407d844e072400185511f86021c794807d08160fe47e08fbd08e605aa03ec1c90aa2009c7088f8100fa3942043cfc3000607242a880270046046c0c291c11f8a021c7088f8103fe49aa03ec7810e6a26ca001c027000604847dd807d029207240b2843908ae3a1c022820104570734708422781de3e02100c9b301da4a5a0b2c00302ca01f20a4c07d0006008c0a48457193505260a48e11000607362058fc28293000c03e84851d0e009c01184af08724efa03ec1211f76000c0118fbf00fa046c0438e111f8610240c28fc70402052402a805b039a3a1a100c1211f76008c03e80871c2200fc7df80270392080474389b301da110494b420180fa3f0c08d818523823f147df8003004e11840ee8f690a0a13a451d407d9e523efc03e8fc2839b3ea42cf8ed080fb04847dd8003004e102c1f88e111f7a11e4a97800307e23ef4269807d1f890696244803f1f7a00840338027004603d40fd8a032256156c39890130ece1fdc9a682a71f7203a41a38211034a3da203ec00309120fc47de847902423eec2058e11007e0e74011807d0e621f8412484ae80fb3844013807c8243000c08bc3fd1f85000e0018fc2814303f4013803913661ccc39b873f0f0602849c2922f08721702064c0fd004e486c40540039f82009c090818f030a3e047088f2900063ef41f583f71f763f1c88287310fc207347e281171ed2032421041cd804e441439d880d0e6e1e0c07e855308ea394487681c90401045e249876f04224ac47df40c9804e441439987e50e621d64010803f1f7a07ec03280fd004635c46b9808d022e287c89c8699019201fc3fb8fc508ee11c47e48fbf20be176c1d78fb905fa073438c822f006a016c0a28fa9040253ba0e6c39f0742488a064c027220a1cc43ac91390e76203439b8783007e07ec0118d73054e03240e68fb92e2e154c7e284932ce907361a59383140607341478e86800704847c081851e5207ec0c78e1100ca3f0407e84730006134c2688fc5044e100c7e3802104563da4046824b0e821dac3f782eb1f6a09f47438039039a02842238a1d270a018a175c023052a0ab47e4905f1f7109f6090818f1c223e040c28f2903f63f0407e800309a63f14113840304563da404681171f8e0ee426884d509c6009c6b991cb0e621fac3ac9139052e3ea401e827d1f7e116c1d49507286509f61d189e522da16dc175886f0e4225ec5a9424b9c22009c90d422b9f8e3844013876f04223efc90d802100465c3c15380e9092e051a113c121030a3ca47c08fc1031e384400184d31f8a11cc1e980fd004e008c6b98fbb082a00fc882839b0ab617b439887330e6a1d6439f92b91d0e089c7b481dd04fa1dbc2328c9a844f000c26884d503f6019407e808d022e44e438c82eb0b0621ac43487bd19f60c02090cfc10046089c090814a8403008c21c844519363a1a090c02702423eec03a8f8103924a6474381dd1ed202340fc822a82433e04090820123723ca2100c3eb1f7a1014708840301fa009c00184d309ca3f14819824b0a8a139c0fd81c9227a28748038f6882430fac7de84051c22100c02e8f8101fa008c0a495a7021e048408d8f6904023ca400184d309ca3f14819854509ce0c9489e81a7039a3a1c96d845b25b90c96708802704971cdc8e4422b81fa009c0118e1100ca00fc88280770e621cdc1bb87830452126c3fb82a705a60b747da4227a3b638420e0c5ef0be229f20b2c023090a12ba013c0271f01051e31e8fc88247463c7d340a3ae123ca2013c1730046009c70880a31e5205d48ed8ef2819b008c89a40a5888a0efa051c1732e12009c70881730046028c0528fc2818b008c052d291080a3eec7b48ef3039647047e2840b07f23f048f680fd0aa605ac90b8e868147009c7088023010d009e03a817b1de646b47ab402381a2029474381010246029474381011c2201940818fb500463f147c081ff01463f042a980cd08ea009c07580d123961eac39887371f721e0cb34822d1ed20b4c56540a580463f147c080a31f82154c23a80eb028e127c404873f014a05947798f81019a03440e481cd0189051e0518fc1088a051c7dd416581463f040118fc51f02154c23a80eb008207440b58fbb028e466c0504147819a028c7e080d5087210f4a248fbe819f46bc95c40cd89ce03340678f69028e3a1c0e68f80828f009c27380cf1ed203340e48f8103963bcc08f9518819f03340e480a31f82008c7e28475004e03440948abd03823ee4195820b1f66033c7438101020638447da8f811e82) (ReplayFast.packedGroup 6 0x72c8bb8a030f86058202cc0291f7e01fc7de847900d602440018ef3004e008c7dd80590912102c2048e111f8e03d42ad912b0042404c39897d30fee0a9c0748211042a3da479481cb034901667dd80291f7e01fc7de83a308f2009c7e0843b0142103c02c40a19f763f047de8fc701423da410880210046192431e8fb52cc23f22050c0291f7e3f0421d80031de6012423c81cb00223a1c0508fa90b3e3bd2050c649052e3ed203fc0291f7e009c1f58fbb073a0fc47e0847108760fe402cce11220a53743984055ad561512014c0031de63f0c7c080291d0e074400883f100523a1c7c080031de6074400880591f7601247e18027031210e420582011c2100a602a84571f823e0403f8fc50aa611d40148fbd01fa10e47e1849f07f20324708407f80523ef47c0805508ae3f0407e8fc300063bcc03f83f907ee269c7b48e111156139c05085511e9e151203fc211024100a60018ef31f0200a47b481f902260234066807f00aa115c7e0843900b23eec04c80231ae6050415380e9042e3ee415d87cf27050506239839b00d603f402487f70fde44c43f1915d078214cc12888468053033402a845d1f8635c401481e30dc215943b7402980fe008c04c80cd042203a427e952b296200a41b3854e819b015422b8fc100b23eec2398f8101fa10e40018ef3004e3f140c781ff0aa608a424f81cb101603247b4915d1c22028c91e407f80aa115c7e084731f0203f421c80031de6009c24784271f8a063c0ff85530452127c0e481cb100e3da4a2795851e5101567c080591f76000c77980270046051c7e080fd00aa0394237848d091e12447de8fc5031e3f240ff8553045207240e592bd016a3da4708801b220a156c0e1873109ce20b430c853080ab01547c08fc300063bcc03f8fbd0ace50dc27383f91ed222ac708407f80aa3f0c6b8807f1c224af41a080cd0aca157c37040cd80fe384495e81c9028e3f04239806b00aa3e0407e80031de61dbc7b487ed022614342a382171f72080c7d98603051e050203fc1471f8211cc02c8fbb073601ac02a85171f0203f40018ef3009210740138d73220a156c39887eb0ece48f434a807f0aa21dbc7b4808d022607e40e581a722ee1c54b1b84b705c6160c863407f804e051c7e080591f76441439b878308e601ac02a8f8101fa3f0c04c80031de6008c03f80e9054e03347b4876f09fa258c2b2854f00620edcbee92f92f6d033604681f9039644ba02acf81028e3f0407e80591f76000c779802700463f1423a81ff0aa6063c114822d0392072c1bb92bd016a3da4708801f220a10dc39884e7105a14c43718055044e3ef202acfc100b23eec7e18055019a083c0de8b9b1f71063e02c8fbb1f86009c3c08735220a384430d877d004e01647dd87810e6a4414708915d1f8a3e047e18003247a028c0b2944f018b031479441479f023f0c1f8818881e711cca6284d300fb1d8c3fa927680b3000c77980591d0e03cc03e801081e73f0c1f581e680b30ea422d805907a20164011845b016a051ca25850d01e5051e7e1840307fa3f047e38491028d03ce7e184030046116cb91800f00b202d4a2581b501e505067078fb481e7000c3f640a58226072ca5a91768143124c1d78567087202640018ef3004649c4050807f0422085c3bf877d0f0a3da47c08fb90e7e20340e5818f25063f047d98603093e11dc7e440a18b1a03a42a3854f24e641c4b0f409b80063bcc10681a91f0101f60e88f808023000c779801102223ca4089807c80233f0c7e080f300063bcc0208027014a38440088fbf24324e12008c0a51c223f0407980031de6010404d80272ec61cc439987670eaa05047c08fc1004e000c77980410402111c00883b9039a02847e285510ede585c2918f68814b1014008cfc11f76009c94c8e1100063bcc0208d731f86004426180a50c3649843a087e722ba1cf4222808b00d60e6c91e853307821c5434a82510bde18441729160814b000c77981110226128a008d2610e821d5c0798041014a00440a041e788a606247c041cd80063bcc0e88553014106260c4840b1c2106260c48fbd00063bcc01380f5039a1cc439b878303ce07240e88e87097213f47e28227a89e5f8a0f3c485004612bc01385510ac608a40ff8fc4839b03d40018ef30076009c03c418980063bcc013840b1c2200ec07a916f1f7a102c70880f500063bcc01d8f6903f2072c24c841d004e08a41fe807911563eec39887352ca21fac3ac8189143e49dc794821523d9063e0018ef30872115ca5b8e868313008c8a7848500063bcc3b5917703123ed484c82c11e6906260fc8023229e06247e48fc3031e0fc47de418f83f2023403584810529062601382c3059e3ed47dc816b81f647e2051c4d30146059626981891f85015602a83ef00aa3f0470880f900063bcc01d802707da0fac03c8fc70e6e1e0c0b280210046192431e8fb50e963f220b2c5510ade01fe0018ef3004e08541088f291f023da40e58e5080ab15447e080031de6009c7dd8fc300fe07dc1fc8e11220a03e439b878307ee015423a8fc504223e047b481cb045101567e380271f823844882873b101a15440a48fbf21da192421c8fb500aa159a066c027004605247df8099134e0fdc0668fc680ff3f0c7dd85511f82000c7798027004635cc7c080fd07f2384403291050292)) (q (ReplayFast.packedGroup 6 0x28dc26183c92f8a1a9443c881121fa0f1ca6444c394861a2c26a83b92216130a26aca43018e093c51e8a370d165f143528879102243f409797e71e3228eca648fd52ead130e8578a36897312dc293885b2926226c4228823129e168a258caff04422a02251c8cf1cd511f6385979a81bb4bfc06e41138d2a044a23dc177096105ae0fe816a81730d0405c4477912a51f2238c06927e5119634595c288c3542caca43bf81ca0efa1dbc11b076d0ebe38883ae88bb04940b6411f823e3a0222dd69717c5115e1079668871b0e34be54449a0720e6221ec6732d7d10ee19f9592884f1b348a244218e1622f220fc5ef22310f862248f4e87ab163c1f043bf81ce3d1206cc58d01b10ede7709190875f034445143a3827a12d40d193d5072e57221d0c70d073f4d7c27089c90ae210348cc41d5826a07521c1d4790cce4c7a157c307055d0dce309904e86ab1a34b11834f049e376c393434ba6761b0a1a3c2ed2d490cb6170959d2a52572c858848303fe5352195c5fb21150c8e1919208864b2044411814686330db4186c33906e50bf61e3905485d7185ca8d42e5878a4fe215dc61118cd0abe387839284771b3436987cd274e5c4c9958529047641220efc683214503760b097a0810f5694b5a87b70cbe2054b0d407382722d32036c5a3108a217442190590c2218649cc87172926529c485864c808304f45a6402980521c2429c8070805300a426e806c805301b426f802913060102014d73900da1024039830d00065ce4014806d0a7214240ef83fd08160fc4043928f1c1a037410782af0fda0542157cf0b1e1237dc77f8f011dce070493140dd843206c40a88f0b1dae3c2478080dd1df9077eb9c88d51f9e18bc020415f8fd23b32014c0290296137c03640418a7201cc1c1870902be1c0c33a898926d21822014c7090a1200a433a898903be55a2014c5390e121c040398029041e06dc72340298e1214e43808073246a497c28485390e124d8c01497390a1214e4282914f0e121c041a09102804b5e3c02080091bf238046fa8dfd004a37ea020c041009237ba076c0ed26fa578a0a8ca2b0856289a039c5090a721c2403982bb02a20b9428088d5067a1b84335802902be424430182db2e72041415041518a72215446a9747057606c41578363067a1c2403982eb258a49fc4bc819102a20c3c38485090d022522175c50920de3d12172c675097e5f1c38042bb8e1214244c4866f21410abe384942b2fd249fa153d68117b109f6bee8f5284975a8cb4942498bea45e211bc6cd107d08b6384869b09ba4e22115c50f2601089eb86920c840726e488a829c840348741ca41f9a06e0bea0f3c13d2ae9078eb8585ae839b137c8cc41cb8346548a0c2c1852371070e3708671065906f68c89378835350a411241a7974a2ef4a968bb4834b4ffca33418f8d22147c25986cb2ba228549da888f23c6455c0fe80fd103e11dc15d955109b10626a3080c682cb1a0ca0f41618b0e108c12b8259037e10d401a4149a1ce545a08bc1170c222eec5e39561221a568455341178312052434686110d5221e444187b10fbe063c82d81650d1a1aa444187df0c224f9c81f824f20d605841a2811706f5063e3088c2f115244820c4c68d0d5221e43d88f5a82930cf40a48513016607d409793e6829318440a481650d1a184408c86a927ce40fc43c824f0f8a41ac0b081892eaa184434686a910f2208c9f3818f027a2a420c7cadd18ea2d346948c7e83131c2c19e937b0a16057421793fb0a0e19b4aa1860c82cb2be49f34161981204f455c414982325d543088578828f12d449741418d564c3499a41219ca64c3412788790f8a048208cc611028204bc08c8a2682834f9c8f84119a90e0462090c513068202ccad689228233184c30896c52721045e322863b06de0b4c309868d05c242e4a4286a5008e21e443f88770f161ec43e2884f0f760c64b398303132a08dc08882550f0e1d6489b946504ca044c38a8a19138641ac4c9411387aa16042e340cd81ee4db401e91de8193186455440c5af46066205cc0ad0541028e2f8918c814314349b7409b869e522a043d70913b65a9c2814079a6b221343dc82f50cc23962035c50f0a22027202cc6611db900a629c815f059e3d9a013d0e905ed008e0f585148023035c10880130069000e7c0805900063f042a980291f7e009c0118fbd00223eec0a48e1107f23f0a011c0231f7600460088fc2804700a47df83a300b2000c7e0855301fa11ec013843b0292127c708880b0136457408c40118006004474380591f82154c07e81ff004e008c202824b0f02202c0358228800701640ff80291f7e000c7798027022e3eec02480871f86102c1f88e111f7a03d403c87352e1d021e043822a8137016400180a309a605940628fc2810f02e40018ef3022e3eec02480291f7e016423d802700f21cc466c8fbd0ab6513c7e18f290812021c04d8fc71f6a00841349012813700a47df820d1182026a043c023055a0aa41578fb91f663f2404b921280d7072404392da80b33f0c02c8fc48023000c77981d100210166035805880ff4274a32406b80523efc03f8fbd074611e4035809100063bcc013802307fa10142018fc11c223f1c07e803b00f2008412587310ed61fac3ac83db2026417c7dc81fd2ee65dc47d98017042208547b48f290226) (q (ReplayFast.packedGroup 6 0x1a1409e8133027e04e40d382af818a08720d3c2e1151e186425986cb0a3e5a6499693512dc2226c24e806710d615ec8bf85fb121103261578639034e2c0c09e8aa10192135c55240c9855e069c581813d154212cc09c8a232d7a0324097819902a60e8428496e10a4e2a8a0d3c2af0e1e5af434091490c862d3483a81a68c87452409780c50c720abc09c8a4d09ae294231cc12f2d7a2ef409e81391552031452942afa0fe2ab483f812f018a29545e040c5867e1c3c362867720fe0abc1cc8199018a0b049b582132b8e0a3ca7a44d78a3e1864861849d27ca135a062c70f018a0e4a30dd05f072917868798b1c8bb717cc5fd45d78be617c45fd81591949171e7048f2d07de16fc7a645b793be32420e0c1c114f612c62f98b7a884f12c458443d3858655aa1d9c5fb20650dfe77b817502f63cb470a970907650cae36992270f7219920ddd1831639015628f86cb12d201541bf832b0a3e16dc0dd935507a6171c41c889b2c764d6c2138bdc87a71b8c365855109420ee4aa98c4518621844b3841bba6aa0cac93c81c9037616dc2fc869d0b1a0dfc2eb81a31a524e2c4128617103a17841e993768baf147c34885d717a230e41a88f992a6a4d4a2ebc51f0d9618447db88af043e2e647cc8a4e884f250c3088427031e32022e3c05506fe1b2c411922d1a5232da2dbc32b00aa16dc5bd837f0392147c2e385d711364d6c5ef8611084e2da22ebc5b70d96208c9168d291971171e93c81ba80ab0dfc19585b70b6a1864b4c93e51136227c3e28811104620f4694963b0b8e323418a8c7f03921b8c2a8850b085e255453086790ce6138c98e8055267a125c87d8c1b1f3a30ba1bfc32b292a0cacac485930b6e2dec30c96991136227c3e28811107a171c2db8b5286570cac2eb81c90a3e1b2c1bf85db0c364d6c44d889f245a20f46358f991f59186e28f86cb0c36087c7db8bac8c372ebc7cc8a488bb70c5428f86910bb6426c87045db8d96226c450922d0fbe4e84613432b8bae147c1bf832b0bb64d5461445db989e17ec8458a5f27b62eba195c5d70a3e1a44195861b0bb6023c0468839063a58ec4ce8f9911850cae2c986390dd6228444f87df107a58ec19593a1183d18e61a88ba48baf16dc4e285d706fe2dec628861b8a3e1a442ed8839113658ec2aa86e70c724d6c0c745db902244a485745d78b6e27143658c6d2f4e48b445788392c76063c62845b78a3e1b2c4718ff086ff1b2c30c969927ca226c44e889f0f8a204443d883d0b6e171c628861927ca5a6444d87c51022227c41e85c72c7622843ef851f0d960cac60f8349044215641bf8647107d171e28f84b309ae131c4318556865731341958a588b831a747d845b78d22238c352458f8b0e1824a5e8c132941160e75080ff01e237ca2c0c1b31236510c0f6929f2da218222b5c69d2db5159626e870d0bf60c248404539893a4cdc32a8daa8a631a34297d0c110f657ccbc286a48a5310e4b1780c70a034304af242fd99aa11f417e44fda0f2256436982d1049e1f34b8c829c89f3146c376442d86a259da1d1c1390b990cb6334821d8a02087451f83a3146a185427c8a450d9621c441f888910a2226c27e842c85ab1b2c41f889b0fb221c43df834f20ae0df416a832c89fb1b2c10e8a3f0d3a290451c8a2f0af657fc2f79493099a52a2216c529085a13f451e452989f2291410e8a3f074628d430a8a37282e198a27cc5010e0e1a0427c821d147e0e8c51a8615146e505ca649617147614348394501843a28fc1d18a35148617cc4888a3689fb5f9c9da8a3889f3087451f83a3146a185451b94172ae90e8e10e8a3f09f213f4519821d147e1a042808a3d0a1e1c341d18a450d964c045188349127a28848d094be87470e8ca888a208747140451e80291476143c34d870d0d024c0451883a3146d140628084fd0aa214a473e8a451466087451f8611254e28ba294c21d147e184452286cb1ec628ba280d511043a28fc510850114621b3c1718611219628da280c4fd0aa239f428085290d9a1d3451d452989fa23445194501843a184451f44fd89fa28842808a430e1e14a4522869b067a554c51d8a370746584c51845298d9613f4510821d147e28dc51786112ea1140627e821d085628fa27ec21d147e24a427cd107148510b62f688da85f31444b97421d843a290c0c48a39043a290c34586a910f21ec417c8a31049e460a17cca39043a290c34582f90d5221ec2168a350c2658bc51d8029148a1b2cad9442d94720874521868b05f21aa443c882311720f2425391ef0f3610740c490bb085a015c51d8a3724023bec96f421d85f2087452284c389ba5ab210ec21d146a4fa417c421d85f21b2c3868a390c2620fcb6e84dd11362904a4985170a4e087451d42f9898617ec2619495251e0ee4a83824f09f228bc17082f889f328f4bf384f9098628e427e8a4526a244ec5208617251e0facab944fd946e28e42598a3d2fce13f42aa8839102252ec26244fd89861c1c51e8519182e28ea27cc4c3147213f429495891482140427c939d147914a627e84f9147a28e426197e70a5217d4a4893b5148913f651e84c3144213f451a85290d3a17d436094910e1e291451986cb1da514a651e97e71472130c52093510a035ab452244fda92a130a27cc613078e28d226ac6132cf5130e51c8a430d16) (ReplayFast.packedGroup 6 0x5bac7194201843a5e1c79296a702de06f44ed8f370a223e945a5851916990526387800504920104183821d048e0524097845d04020dfe1bf8f8688bb01040a4812f1faa01145a58b0305c20e7c183821d2f0e001422e834306c251345aa445d867e010418383e308634dac22e832e87c717ec7ac4201829204bc020804516060b84387800504922d441cf8307043a5e1c01c85ed29222d543658155096e3f545a5414980821c3c0028249048e011458182e116a20e7c183821d2f0e00e434096ad0bf62d5436581490402055425b898d1695080679691b31ded05562df85b9244105267ac91b31e3501161cf8041060e087400295f906be43a201cc6950d322c32002c929067e0104183821d073e001401c921d26d611741978b1527ae2ce201cc149008224a4002839f02aa0c1c1bb8f25273e0b84493892b0d32087459c84b3027225f43b287bd103621740bf8eed060a136426d80f503fa0adc23f911b0fde27ccb3e864c800b24a419f8041060e1c3c002921d26d646cc0b6816f13b608040f58031239e038c07295b7051e10dc93d400582aa0724020830706ee10c41c380051e4e135c90b83e2800b0ddc020830702aa0e1c7928f3301f6001491c83e2800b3ccc0e480d3014e399426b8f2722263cb4155915305ae001402280390f523d2c7049171080e09942e38f5889af3994799824f23a25f6414f4431ade60554020830705b610c41f1821d24923b6c09c8b4e88635bcc16d814902aa0104183821d073e0f8c90b8053249239947a594572e5a0ef42208b4b04962d321f1c041060e087465a815512520cfc387868126962634ad5943303d23d2c73284411c8a3d420a4c041060e0e7c4948b01043a1c3c34090a10a1a14445838b03161214640a4968282ab273c4948041073e0c1c10e815916022c2cabd83e32de60b6c020839f060e08740ac8b0b12522c04abd83e302aa1c3c1bb849d0862354c70244319602072410e8175233e10c471784af2fd21224245871d162110c602992491e220ef458143e38c2a0d0c1cf849d08622c44a48869b06c217b457e90c912c10e8690b96f4873f0e7c4948041060e052c545821d16920e8426b8b5887434fa41cfc041060e08745a48b050e1e1a0459d83a116b60f8c545814b09ae2d64309839f09862d8226bc1390943087c77743e3827226342518b568743010459d8b49060e087438783a10ad62d721d0c1392a050e7e36596b4872305b4100801b24b50d5e03489ee848f09d412391e72bb50d46525813502722a7a157d1e72f99067e60395252461032690b923905490316a8687a28083031402080c907720d4415783910a2e067c064870f210217ec5ad851f0a4e2db41ab8b64872303140cf949311361ec41a880411cd50d4638790810bf60d4458543578a122b321a8c70f018a067c8408b050192186436583b90bda1b14342857b0c22168c8b18843108a416441a885d273252a43268343099a0b448918391066e43a2199c613174d0abe2d195591099067e06483b9018a0104387908120fe17ec5b08b790b46212c40a90fd16a9032683f80c916221c3c84085fb01922c2c308833d018a186438790810bda1b1434286cb20ba20fc4ad40c98e1e42042fd80c90aa2031402096bd20fe069c30896810aa21b2c4b684a1033d069e2bc8b78833f2d845a391bb16a9032606280410e1e42042f686c520fe17ec0648b73033e2db2064d14905c20324365819f15222d3c8658885273d067e36586112d0103265b08b5516f212cc2bd87fd110a2d1a062c70f210217ec06296bd20fe2dbc5be8b5d161a2dd40648611115d032638786c52d7a41fc339867716423d7497c924b25e1031602096bd0e1e1b1434080c50c2603240cf8baf067a5b4c2518c60833f1c3c44286c48193221462740c5a2920104b5e907f01921b2c06280c90d96067c5e4975115cd067e36584b3234a5b5455440c9995a2f94afe8c92818b5a045de4041819204bcb5e907f055e010406283e280830d5c15781a7019204bc38786c50d0a5af40cf8041169a313c28f80c515be184c02a8c0b2e8a455a020c13d033e1b2c1ab82af034e032409796bd018a010456a849d0c2640f20cfc357055e04bc38786c50cee45240cc819f26d64af41d086df0f1a4ee41a88333051a217a1abc2af019204bc38796bd018a0d5c020850f073d0d5e83f96bd019204bc15780c507c615441ab43e395f604f4649404180822bc21abc1a70e1e1b1433986752d7a41fc28f92ad2cdd0abe06496bd145224a406496bd055e313c09c8a5e855f0324b5e8a292292069c83f835714fe29dc55f82ae86af04e46498b4d093a0abe28f9019275240820d3c0c92d7a31dc09796bd019204f409c8ae7018a29b2064c1a71692069c83f8b550e1e03241c980c9034e04bc15781c90b9a0d4438786c50cee06641cc936b123e0a3c1994351a0fe1c3c9b08198819303240d3812f055e072417085cd0dbe0cdc58b835103320e840a9835716990abe15783e3034e2a221f1c1a7025e45240628b4d0a3e28dcbc384d6855f069c83f8b54834f04e409e81a7025e41fc52280c5152d069e0d3812f027a04e48a4870f0d8a19cc83f821d11d206641d086df0a121e349dc874f04260b041f18f5d2539069e09c813d034e2a2c09782ae89af54dc81041a7819204bc38790810d8a)))) (q (q (ReplayFast.packedGroup 6 0x250c2d389af133a12e44da45a7aa2a169c4238a188b4f211c046897513aa461c4ff44b98122022c2bd85a7077a272c25c89d088bb198c38381290526112ca7680a7015a02cc34080b7017a02fc0608089011a26ac4df8a110576282c22e89fd04762c740d781a9128612e44f5445d9356023404791cf036e13fc2909797163a425430b86852a7904a6331870701660224046808f0cca065409489ab14220aec58e86cb2689065605380ad016602840d781b3050e53a40d484d701b22372094c0890cc61c1ca7688f103ba029c05680b3068204a438388f100620f5421a83a90f82071c22e828f2ada1aec35c81950192104a22ed19d2ee904a6094977508ba14848f0843688bb029c059845d2bda06c4219948f20f504a638381e5015a0d0434082850502181401a95af20c204a433f86af2df23e6a332c5fb2a0d198e0f2868120e517364f8898b1376272c1de875c8b8f3a3476585c51d71074e0e9894b0b3b1374002424b9eba076e1438bee83ab5bbc33892f083a7074c0ea894b03b2076c2ce88c70b3a02444e5824b12c91676048808d25be20ac3e6882710062094409930f0e1e1a040459683027a547c45f88b128864c1c46141db83b6279a27dd3252a3d076e0ec88d313a2519c40b87b92b4a25c20ecc4e3000907560e98a0d13fa27ac25b808d012213c441587cd2a3e2c740ea89730d365964b2983070a2e581c46c41d5942225cc4f58005011a149cb0381d883a707540e9894a83b3138c46c41d383a60014387868103b2263427188b083b300140ec84e3118d0766002808d011604f497e8775102643f427188cc83a71c3c34084fb131a07640e989131202599c47641d3811a022c10f813703a61dd440990fd03b625aa0ecc08d011625cc0ec890689f72d343878681011625940ed898d11f5057e4a1808b011e057c2ce8e851d12180c2dd8e9082bf250c27d808b011e3a6c301815e8b3b022c2de85bf1d7a180c74a44fb8122022c92e8e8a86a320149e341d5811a022c2e381d506a2265ca8f87cb0ef213ec48692fd13b913ee1a889972a3e1f244018fdb25d227121a8c70b066e0d8427d89f706a224340db96e910825ee41984351811a022c4ee813d2b8a4bf20eac69b011a02442ce86650b9a07540a589572ca657c41a884f509e63b8a0eac59d11ce1734046808b2a3e1f2c3bc92fd03aa231a2e6c8e7011a022c0b986630b991996473808d0116076c33188b70b9b1994a8f8985027a4bf486a85cc8ccb023404587cb0ef24bf449846638d36023404896592ca657c418384f509e6052c463813d1dc517361839659130a43f44c545c7811a022c506859d120e2d3409e92fd2b8a27aa2cec6810e1626322cdc2870f262234b68860a8b2f06e42e686632cb6597443c86651046441c21581b90b3a307c5c984b30e56171c5f487470b36165c4ac45c78142171c611459d904610ac0dc86150b3a43245f580a10b8e30b2332c6630b9a441c0dc8c250b3a2d322e3d2e30b8e412a331c1b90b9a2caa321c6cd25d518e6826886d2e9917362f981aa8b3b1a2c88585ca835710ac0dc81ab0c2a4b5c9db8f0f077a093ca99859d0caa02842cc8c848b3b185496b83bd0d9e2c5a276d26d0502029c2a192ae835713b40d591070d5621e44088593174a2e9cbc090af21920b8c2ce41aba20e1aac43c88830fbe13b421583410f8a1ec4af9824f035513b627686ab11061f7c351820708b614de21585370b330a1c19d94e910be1c7c9e882d1020602b4177872704fa0d0cb7844eda20e1aac44187df10f2204421581b90b9a02842768bb318a6316c63282e1215e167494344ed8d5621e444187df0b9a553c0dc842b01420d0435588830fbe21e488385992afe463416f8ba709da2ea22ccc6cb179a441c0dc824f0b3253a438f82d105be1c9c7a3886b184212cc5d245cd88560d043e287b1220e2bbc5d98c012ef257ca2e3c1a1083a22322dcc3410a1a49b4b8185208b23347468b86411a4515e628590a28943006425044dba53e2b1419844d9a37e0a9226bc03308b9128601592ff07c5119e36986a70f7257cc2ed445d8b221172121c25b04861176142839e886300d49008fa087c7096c9e843b1813245f21cfc609288218321c8cb35152a08845b8437fa1b60b8c59142e99a321b82157d3ed17ce32ba123d7052571080611e8d7e82db0fcc23341559372543c14e41498d021a6c1d84041892649c42fc889080731b34ba54005800a0104183821d073e052c1d1803902922a045478a8902b24314b338edb0a2e5a5454b414980720e7c0208307043a00141d1814b008a12845844045a08240ec5a640398072143cadc40398e1e0104183839f000a011410e83a30296519c9eb880f0f7600e45408a8302b20b8477683371db60d0c2184039873e1c3c0208307000a011410e9467102e1ee41d1814b004e0bec19b824f029200e442f414980820c1c387816d0722385a022c21d0746052c54497871db605b40b789db1c2e15c400d80d10a1e02d201cd217196900160208005060e0e7c0228149162e00e4581821d21e61ebcb5687bb05d22d5201cc041060e0e7c19f804504021c3c0028249055e0874097837f02f6305c022804102922c5c3678b0305c21c3c002824916a20e7c183821d2f0e00e419f8b4b096e05541f1921d037a276cb6f85112b6e) (q (ReplayFast.packedGroup 6 0x4045809100c6030c7398a671d5e02dc02e81c71cc600bc760823b09a63adc75f83eb1d6602fc00594ad197502fe0458091011e418c74b400b811602440478e97001603042da85df0ba23a2c76182ff0b3e09ac7419171051a1ea474f87d31cfd02de02e80c30002018c01788b5011602440738e73038e398c76095af1d5e02dc24a81991d6d02de048808b1d8204a47624063805e030c02e80010d02022c03180e701ca5994248848d06e202dc05f81c726ea53cc302867f0d3a056c4a1827502be171a031c02f01860174000868100c6275c05b81450d365444adb8457287505164eb808b011e299c74981ad281e46740a241ad811e022c4eb81c71cbe3a642b38e950333134c11d41458f8200c408e9487086d02de01780c3282a0db40458001011e3a7401794151d32030c02e81291d25018e01780c300ba00040458603282a018c34e836d1286269c13a80bf0b8e071c05b4063805e030c02e8603282a1a04031930b017e4dd4a79938e817f00bca0a80c300ba0004046808b1cee39e40948e7080c700bc0618603282a00041a0808d0116018c2899725028a39dc73c81f31ce21b9409780be828b0d04a7595ed000202240d694df006a016c67140b782be056a031c02f282a030c02e80010116159ca248437006205140e3970702b608ec0af8e671d723ad42688063016e26aa031c091063e20dc2aa8199138e281c221806282bf08ec04581291d7a134c734415b81163ac47568e6109a627ac4fd851b13cd0516017941501860174000808d011639dc73c812906da39c2094c6e50476284428c8a06805f0174000808d0116023c0178211042e39cc736860321a61512017c05d01860004b4d90930d0239cc3e09375288a00bc33f85470116024407384970926163409489428187030c0a281af2955051606194ab01865b040a28329293e503a0a2c28301860514144940f058656a20a2c0c3011206cc6ff40c380ba0004340814501861a6cb32943b050e056c19389d68187030c000815f0466527caf0415f800201740a2815b90be0d7cad485ff2b690516000808b0122023c1438e9682534afc1378e8a8187017400080c281b3016c12140c390be135c1af92d880bb00041a0850d2bde017205fc4fb133501761a0868100ba1c1ca3f405d8a1a00041a0805d03e102de5c58a1080bb06d428680010112036406a968700ba19e45c880bf0c0a030a02ec0d92d0e035406986810a1a41cc0da80010682022405b8b91086a02fc06182850c0600d40ad804f00ba16e40858129134e52240af86b9082504a634e910f249d030e1a082a30f4607d205fcb91086a14341a0868103ea051429084d9050a57b483d8129054502de1a080010362469c340850d20e60224048808b011e13fc74b8eaf1d82181c8328285261208ec05b831d079502de2da80b7018602fc06080910116398c2698eb71d7e177c35e83f91d163cecbd78df0847726944fd83491315036604480010a1a03641a0823b063b05140fa40d9836a06c41a080d9063a00d426c82852bda5c34a47800c863b06d406c81b100665fb4429423b836a1434000834103ea1e8c152961505b904a634e90f480030d0434080010e0e51fc09480b3047602340478369063a26f4790898e863b023404886cd063a4b7a1b4c08d011e26dc7908984863b20ac3e688292a3e58e44c0423b82520234048823b132627fca8f87cb10524b7c4ea423b800202cc11d82930cc908ee2c397c103bb17ec2d64129800204a405380ad0682022405ed323050e0bbc198836904f9003ea8f897e800302cc05b80bd017e030404681dd001e00040cc89ab047626fa0ccc08d0122022c047831f0ffe4c1c22e899c801f28440cc89c680030d0409481dd2a2a029c05680b3063a26fc30980b3137e029c0568341039202dc0008089011a023c991888d09ae0d7c143867b05de003c505979706623dac7ae8973077a0b3c94e8f5f2d023c4c78f431d811202340479323111a0a1c17788f12f2e3db4198905f1ebe154c7b741dd825202cc28681dd0b4e02cc046808f01420c742e686291eda3ddc149828f058e5c9c9364629811a023c24e89c713024cac3e688a11c9e26ea2e6c0b30b9a12744e38349130117361a08681011a02440478f791eda0a3c301947f1ee23df431f8f750d763dea2d3c8f11c765c4218ec08d011e26744bf861325e5077605989bf0c26028450886cb135602340479345163904a63318707025207740d881b5014e02b406c86070c1a0a1400b852083bb198c38380b3011a0244045808f03ba0c7418f87ff260e26744e3845d930226f4868932a863f0234047916b063e26a4503932b131d0c7e8b58821011a0244047931309e20c7c4cd431d816e02f405f80c1011a26ac4df8a11047727f458e86130475077609486630e0e02b40d981a981b2108a0ccc08d0122022c50389fb260e4bbc8d5412982520a4c331870729da23c40ee80a7015a1a040d491cf036213fc29084352f2e4254a4786ad0d621abcbf0936b0332573a0d4c45d0cc61c1c09482930896093c05380ad01660244045951503520c744e384b986a24c1a18ec08d063a26bc4c989ff13e20d24b61431d8ace0a4c4788681063a250c34e858d0c525d242fc956c863b093c347808d011e173425c851f133a0c744c041a98166029c04481af0352) (ReplayFast.packedGroup 6 0x564a3c851f0cce3c52135c26b203e3fba135c63d1fd1097619e870f21165dac7a1837707323e5c16d81fb04ba485c89a8eab006e013c785817529990976387833d21165dac64e821c8477492c167962722e908ce16380972d4107ce1c2836505b6128493e97dd0c12182c339979e83a755742fe41b5827a12ec87e8b8f2ba6205a0ccc0290cd615e4021824f036a143434286a910f21ec40e981f310fe1ca4408870b072a0b44146903f033107ce335857900861c2c33b81f283a719ac2bc8043049e1a6c385869f0d0a19dc70181d303e7576c0eac28d0729074eb3d88fd287906d6335870b0dc106b6af9945305f506660cc9183206d06662f085dd174e43f45d2415f827a05120adc24f03110516b0082fa825755740634129961e17c458640c3969a127462540c189125fca05fc3610e0609a485e409187725caa047c49d0c260f7ca8383b90bda0d643a993cc811b0d8419f870b2d3e0a1ca8995a9014e0cc410897dc80db0004036408ba1964b9ca8e40898d9e0b8cba7886f20ce1ebc2d09182801f16341ee400b8d425f74bca82188003003c43c80010112245c34686a50be2250c10389510016245c007808b0112226c175959c811700040058917001e21e434686a50be2250c2f980891136081c11295f514310226044891d001e21e43de80010016022c346974d0d4a09742f689511e9e17c44a1408b801e21e4000808b01821a92045c08f011a559412780011bb617cc4ba4089801e21e4000808923120234047800b00021a1ca9e800f0fb218fc8d14089801e21e4000800b12ae462444d959d0fb218fc7a34063a0d60ae202ac0dd1bd9003e3e28089001e01544db951f130a018c17e89d480c7015400780bf136d015600788230002023404892df00aa022c031910713fd018e3a687c50002441c031408b8122023441192df0f8a1dcc0058377011626f4a8f92fd1302028447b40bfa20e000202ac091011a208c96f87c500aa164c4de951f018501561e3808905fa0152007c0bf01220234411812925be10e43e2812b049e003a095c00b06ee0004063809d13fe0284031400f8f8a1ec43b995f32a3e003c4ba835f12ad04a621c87b100022754063824f2be6259205fc801017e24c2005c00100161a34060c68b12d5002e000800b0d5102fe048808b0c2a4cba031d51f1325003e046808b11da4bf44b2400b90f220043e2800b000206e403180bf08fa0154a8f800e817f1c2c19e80892a3e264c1b0969f050e4b848f981e50385018e43c8001037221dc82c88010f8a0224048808b00c625d450c868d0252264c14380c1017e0d0c1c581d50166282c98389c2817f1ba49cc80be8253023404783208183242443c8773011a022c97e89d4817f185c7eb8942816f5e840df82e52ef9018e43c88010f8a547c031835f001d018e43c80550f62022417e97a102c2093cb258dec80ab1f14a8f8773011a022c02a405d850e0bf42c7405591de4bf44c2400f8d060f1cb77898125d22c72005c95d0002022400589af00aa14c43e3800f20aa267406e852913510156000808d011e0d7c1e3897f016e031a005c00112ba1a340468091085617cc35288790f8a208c00780a1135213c425b89a48003023404880550eea1dc4860882100ba002c000890313a204f4735897080ab000402a88e680bb4b7c27884b713950156498808d01164bf2005c1d3011a022c03180bf0016268497e813d2735002e031805d1296002c38380bf00aa1a04046809125ca08843ba877921821f74454837d068656dc4c2930109ea13cc7b2405d801600a405f8063011a022c02e87b70ef2030202ec02911522d32005c0bf00c6002c0e989b5025201745084129a5ca1dd486088a913c502fe00580bf03a626d4031805d14224b943ba89e3102604f487e89fa80bb0154005899b067201744a540bf805225cc03181d312ba2594972813d0eea204c87e896a80c70004473405580021b3c02a951f0f9a23ec369951f0f8e204c000808d011e5594480824f215e0ee42d083df1211015602a808d0116018c01481291699018e005808d011604a44f1405580aa4b943b8916b2a3d015600081d3011a022c05f88f2801700040e9800b00c623cc095874d12fe01544d2412b80c6074c00586cb133a0d449744129a5f6547a031c08d011e002c03192e50ee245ac99590590eee200c3bd86cb0122022c98394bf01861d3495b89568187260406e89c280c7002c36580010122022c031874d097223da031c001001623bc03189010f9a1d6a005c94b0d0200040e9808d0116002c47989ab0e1a1424980897f017f547c3e5877925fa2682005c6cb1296002c19c874d01ba01744df8a0b0c2a024404588731006113c1de8b4c801700040e980bf11de262c34880c3069e002a061c6cb011a022c06189810c26259c4c240c38d960234045898512ce4bf430887711326416470940c1a5fa2d3205fc08d011e4cac3e688a118c6250c4a596dd127102de127956480c700040e9808d011e23bc99588f280bb1424ad140019296074c4e78000805f04e4b5c400b92ba0d244ab40018d020244045808f00020174061802f00c63a5c739800b2b6e5054b83845702565412005c0b70002018c739808b0122023c74b80c300163abcb7e922880170244031808b0002002c762805d018600bc0948ec08017))) (q (ReplayFast.packedGroup 6 0x420c2a1927e81e3057407893fd03be0f340c5819103c61aac43c80c7049e1ec42c3825904ae4c24341841b2c9619fa20dc6f70c0e471c27b9730879b1c2c60b833d29ca0d9420d86f7126a0f3220dc33d0e16420c1e6d27f0731078e1e48e4a81e3062407885ed0e161a0c4c6824f0b56392c35588790f62460c1e6861301ba16ca078c6830af203c40e7cddb049e5f141dc870b0d0626342e7847d023f5d74b4b9549275a40fc36785c7160103c6a83858702ba1a0c385833d03be15e4b9197c901ba1d4420d828d05260a041ca858703c64bfc984870b0d0626341b280f11efe13dc61a9505264103c67fb8ec901e23f6415580690b0e078c97f93092a0e1c2c341898d06ee047c98a95050df2411c8228483040a115a08fcec902e619dc08f90911e3602140e790cc88371a0cbe495070b0e1c2c3a88fd90af203740ae898d02e6198c0f9833d06ee3fdc15096e32bce4af406a8e35110e16d420d4663867a1c2c0cc90230e0222cc2a08543282105763858683131a00a435184e502961a8c0ae830f1e0d0576331824f02ba199434197c901ba28a434485f118f623f42d946658da259ea0aec6630d061c2ca0c815c8cc71a0c2bc80c68cab57cc8c18b82827f04fc9f346298d2a2b3a22dc6a308b61a9443c87b123062c6c78c8b188c0b2c345998b5d1642093caf987af22d61eec34c86388973161c0df930481f75674a948483069e0b843ef87b90e5a0dec1be95f3216203ec0ff84b88bff0cecad1428b86760a2a2fbc5f50d3a1b0a2f0c58725f2504c94245dd8a3251ba2e6d0db0cce43ba0b5d71b0e01032e0fe82ad02d61e0c06545c78c264baa2d9cbf714ae2ac20b2c50f02c9169e12c9557018d01865dc8060879b413c32a866122d10d5e34183cc800300041ab42d580020b522d0c00124a916660009550831f00040c74567800244ba2a2c0012c5514e6000917e8a6f000471f450180025dca14ac001052913fe000914289f7000467d44f5800239ba268c00111fd12e600094d489270004a6740cb8002032a246c0010fed0056000801488d7000438d445d8002447a22bc0012235113e24b86fb0849110e14793b887bb3f2c58e43cba0e21824bda866d20e90e3e29e846a870b45ac41081a326364bb20aad50b02a90dc64388501011d0da67eb8b7a86a30b2c15f838e864f07642fe43238dc6028a18fc69b0a7e15bc18486bf069501663688058845b31fc574813d2869028e5b5822d01460a0c1af828885070a0c1e382888507031c1278283279e0c76af9978285071f442fb88e48213093c35288790f62460c55a81091809028e5b5822d063a028c18f82832d9e3ce2190c0d301aa44ca141c6cf163610ac30896cf0be61a9471483b90fe6093c44187df10fe1ca443c88451a220a0c29b8c3b18463cac616431fad9e30e418f86d12352081c5e88cb70be24634787824f20d6166404e431f86460c8460a8c3918fe32644d1831f15d10c8e500870906720c8c8a3850f094e19c43358c7f2cae3264ab093eb23f62ba2191cc5f0c26075c5e88cb70be2396a051c31d0b2e30e465883230146317c309820717a232dc2f885391ace4632051c32320d6081c5e8824f014632da191d1a9182a31fcaf48ae9063e0c8662f86132c810c7ea4d8bd0863b0c741638b1b0642093c4ac8613063e2cf2190c0c7063f5e94144431d83722d92172c61316790b1e1b0933f0119097e42a825f0e4502361b0808d040e0c8a15cc5f7119508b65b5822d16d10ad68c1918d17110a2654695e916950a0e0eb8596848b0ce4970422d845a0912135ccb72dba32c2116c26b02e60ddc383869b169643ac1168b6284d70ddc383869b04d65244b56856b0bda2d2c5b28b0716ce18441708ed5049e0a2436782831636037c906885e8513066c8658b3d2a222a32141c6cf29d22c6a122c245165a09be002826b89c60872122c24509ba001459642458d36091461b8b4d192e4f5c5e78b1d0d320564b298517034909165ab8b4b0e0e1a6ca3393d7102220e45968b1b2ca64d5c1b083370a2e08441ca90c5221247cc14696c71545042609e82fb2d9e459a077ccf1086d032609c979880a74ad40a5400984ba087490b80ef01920b6c854826f00a644d4027800908163c1c09c826b290e0e8a004c33d004208740848393048a3bc477f80091e0a167c31e84451e1a2d0482f879b2a962db2122c21d02720914135c04316a509168f483a282131c443f88245013a2a545b88135043e3b9a064d217067a0e641c780c905421c2c06980d1050e0dd2077c26b0b6a485c19e83771f2e3aac077828305b604241cc8fed054a0a8480e870b0e220b343208003205201a4155860305ae405c3d29687056a409a141d2171d56014c89a900b009e3c2c96790230e82102c1fc915d203a14cc808426b843a485c1bb826b1f2e3aac14182db226a006c0278f0b02ea597c96790231e861d0c20591c10f0640747a49026850709ac19e83991fda032438581091826582480e426b84ba0cf4701826f073203243858109182609aa137c2db2152014c2d9425d867a40cc3879403280a19cc12e839907260d0c141908b10ae42a42d7821d034e17bc1374283a116001426e833d0e1e5dac1c9834307320974a029033050609bc10e4283aa1e000c2de821d0bde389c11d81a684df2c345be8b5d16de) (q (ReplayFast.packedGroup 6 0xcf400c909700220d9400581df00de019c2c38515003e12a4a3440d791fa40da033c0190e165e94351833d07320c3c12c8257049e0044101909706ca0d0c00582c70d0601bc2c383e1004649f405396ed1d4a09dc24c83dd00ce46d422d4067ab8e4dd486f40238c5a3d84bdd96fa80231c2c19e839500161c2c38080d90032077c03786a30a8e019c3c68211061e064400883c9018e0a5c01140118d46006438581df001601bc3c6830f03221c0406c8547042a162c06b80c70b620f3c2c4801081af0064385800b00de0b1c14682832f8a1aac43c88230e02145c937841d2c6e4aa45a4406780161c2c37f870101b20b1c00c81df0d0601bc35185470f1a035c10a830f032e019c1d58081018e5e9423183570c025d6a040c6830b5251ccbbe4067801601bc38586a30032077c3c6830f0e0203642a38215032e035c2c5800b058e006434185870312169ca39828d006a33c4937400b858e020403780190d3e19cc0cc85ad02320a5c14681df067a002c03381c7076e07ac28a816d033e4a340f994e4833f0cf400c86830e16074c209406780321c2c16393fd01020b6c16c819900de1b8c05197c500ce0e1c35588791046067a0e9d63d24dd067e339869f02320a340cf86f50c11067e381862d01d2086493781a1083a067a033c0190e160b1c34f93fd01020b6c3398119051a0a5c0cc85ad0016019c19e94e52ed21be420683fb2011019e00c870b0ce61a7c08c833d0d460c3c88e976b1fc23cfca728e211f2619a4753806703f61bdc93e89b31cf640942378735211d002e35184e500321a8c34f8673033201bc37180a32f8a020416d8119051a0b1c9fe833d0c1207cc93786f529ca1074355818b10f2002c41181a1033f13c496f84b71691066600c86730d3e0464040828d00de0f141e4971481030cf43858395010219cc37b86088103006438586730d3e04641278685058e0cf403786e304ee0204303841d033217b4051819f03421dbc381834307ba1a9423288790f62208c96f91831805067e03786a300321c2c16386730d3e04640cc85ab0bda0cf40408607134e0a4c13b824f033e09841a1839908ae07ac0c6819107ba104c24c845a833f01bc00c86730d3e046419e80810c0e095c2d381df033e0ec428a419f803219cc34f8119058e01bc19e80810c0e0a4c9fe81df0a2a10a422a8ea50032077c35193b9061e061c0c6973083330064339869f023201bc19e80810c0e0a4c12b81df0b5a23e422c81990a2a1a8cae3845683330064163870b0ce61a7c08c806f067a0204303958d0b5a077c22c94af06860ee420e8277049e1b8c0d080a307ba4b8c8678b4882331a8c06381d30b5d02c6af48b84810717b4aea40818dee3fe200cc083003202043858365295641d4108866b0e0102063858083067e00641b2839304c202c403786a31c76010c187828d180e549460397d104865f841938051082900ae0f8942d03e9007e38597dd11d64a2a00cc083067e01bc385808100560d8c00c866b0ce655a437b90750c0e1284721914f090a49fc00f80a71df24c6200cc02b06c20d8c0408083067e01bc1df8fdb09ae006493f80e90086057496c80a708750206040802a81b31c0424b86fe8057020c037870b005609847ed927f0c5a3d8437f843d0e05020604180d9015a02cc015808100de057426b819e81b3020c1b0806f0232144c0cc81eb0086301c06c419f9ec200d20ccc08300de0d8408c85132e0e0576a86804282330cfcacc8a1a80570cfc015801980320f8a040c08324fe49f4053810d01060cfc385839906c201bc351845712ee063404080431df207d205fc085061d02c6041833f00de1a8c38589e9016202fcba3853d24fe42f49c98394817f1a8c04180b110aa27a4037870b0ac602fc19081190e020efc71641198106215419f866b0ad102c61b2825e810715e404e824f0e1601bc041924503721b8c05186cd0d4640bc7018467231a0662041c0b100de5d5426f809d09ae301c12d9525010639148348327033d02c6037971d037202c4313902f0b6502c608c81b92e3a01bc37180a30e163e5419e95ed02960574a7593df110a02c48a397b12f12598c01a415d8d46054436683350bda23940ae8a65183116ce37180a30d9a1a8c0a8815d1192205c3dc95c082bb1a8c0ae411980de1c2c92281b900de1b8c05186cd205e046435188710d4e43040e08bfb1d9e2bda2bcc06f0dc6028c36681b909ef3e54241415d8b6e057219ac09d049e46a40e7953282bb046435340f1a4fe0b6c29f8e2c80df03c419a81b900de02ae04e824f03c501be07881b902ba01bc7ca833d0a861504385850b279655a493f86a910f21ec427b824f053a0a94055927d274913de8c1903f1719120e08b92ea88af0cfc38593a2866b143419f806f0a86150419a870b279655a4bee927d0dfd106e3b781ef025e570219ac06f0e160b6c13086fb0a1a00a44c6866d0c0e1dbca00406f80de0cd420d80d127ea0cfc93f80a709b216e220dc33527ea1c2c93e8e2d0e0619d4bd697dc866b10cc502908280df1c2c0ae841b0e020d94037809d049e03c419a441b81e219d498e809d079b093c19ac1b903c759ec0e7d03f0333184c5d6415d866e0d8419a81992ca6150c2a0870b24fe5202078c1e301ba078c07885ed039d03c6385833d27fa03c40cc83950e02) (ReplayFast.packedGroup 6 0x1aac43c88830fbe022406b80a5814a2f4430983251759035e05183252fad02963e287b106823d6c0e7824f1fa250f2044c7b10b2e2eec3098f5b1899020e317808301ce57b414094132f6a42ccab889228107038c02496ff0a26020c36c80b30055020e06980e70c5e038c00583cb0dfd01be1a0829d09da0a92035c57b0c510126005804906824ef403787090a2241cc00881d72e5e1a8c0358311048101be384851120e600440eb972f0d4601ac18881c12f66175c696406b8a221c2401493eb246e039c31782812f69019e014832280ab531c00a40498092004435181d700aa380c2158029205e0b848c6822d049e1b3404e81170d4d0156024842b2ea5012602480550312093c8c640558016161c1ab80110d461c2418581d703124bfc01485ed01065f14bae84b92f825ec4149891e809300440eb8189049e01243dc8883161a1a8c34481290d49012697f918305f60bd481b82df00330bf402a400b801601ac03393df0092006438486850ce60be417e81890106093c8c680d72b0501ae335800b00ce012438480290d0a41d408f842b2352120a033c0670092002c38486850cd6047c01c842b013a093c9e7827e80cf002c38482f90092006434f86850cee031c12780552bb240fcbae88fd15310126033806f00161a6c0148c8300321c2403583df2a0e0ee41e2840307fe10f42b68511009101ae00580290dc6028c0378067003219dc0358055001619ac0339395049e1b3434d806f003206b4860808926522ffa044c66b272a1a6c0e58a9480d7093c035808185220f5a035c6df25fe1a6c31793eb14863eac5af4049952a24dc587401980160064014869f0d0a0204008811f0312093c035829b0d4a21e43d880490d9a0ad2035c1890be21812024c6a50d4e21e43d886130ca9006634d801916a500e628890728033002c38486850cd6006435488790f6201245dd80392be5012600587090856144433590728073093c0359073013900668838b4e80171a7c34280890016165c00c8b4d16521aa443c887711021ec441187bb103220f40248bbb191631d473595f3008e04fc0b58c7f0a325a4cb5991ab007212dc98880a50b865d3209fc08900321a142cb80490d3e322c35488790f62165c5dd95f3049e02740e48c4d10f62d342f8962f027e31fa024c08900321a1435488790f620124063824f2be632acb3d40498112002c00c868516522d3433986e302d6020c3548881107a21ec02490b70aba08840b68519078e2b6a0b6c3c715b1012697f80a31f06191c3939197078e2a7c17e834515650066044859700921a1435488790f6221ec0b680190c2643240cc8bd7163a22a4b1781c710820c8a0ccc0890b2e05b402480190c261a1432180890b2e0124af486850d5221e40b680190c26432437180a3033204fcbc08841154d066634f8c1910822bda09fc881107a545c28b887f0e5221e43d898012be6071c168824f24d9006600586850d3e1aa443b87bb10f21ec45d68c6b1382315c61388a9027e39ac259872b2be6071c099819918be21045fe80191cea06ec3a341998a7200e2024c68501121aa443c8823102205b42cb8673018e093c0e984b529b623241dc80492f8a077c5ed819f03322eaa0e9c16d0112031c12786850d5221e440881d3098e04f419186850d5221e43d8903f09aa2a74420865483bf40fc199967a83a7031c127959f10f1071e04e95e5154d06ee1c0974c83331ec440884c52b0257ca0b6c08902d61a14354887b02da045c7c1832282db1a1404486a910f220440b586e302da0ee4a6d80a282db05b4044816b0872165c34286732f8a16c4352824f10f22044411819921fa42bc0248323033f3c64825849b1de90666be286a510f21ec447e92ff2be60bf45c3416d811205ac34f86850d5221e43d888112dee0ee40b697c514ae06620b6c597197e17c40b641998ce619ac33b92ff0b62093c0dd8a8f28865b5c83b86ef1d1d05b62cb8bd7022e22ec658411f8ce619dc08f416b8ce619d48eb86f526390516366851906b63c5c50a411fa5e21bdc97c40898d362dc4033808900de1a6c5878b450233184c1b8408981021b3436786610d362d7c5b48b2310822a5409e962c80df0204033869b28c2093c1e3808900de2f2a044c69b05c22d7c4f68a9481031a6c5a9406780ce1a6c5bb406f977e514c0a240678d362c3c170869b0d3e2dec2bd868516be2d4c8dd84b3168a3b54044824f20d62c8a00cd0c917f9004600880670032002c0b282b925fe01bc0ef806b0e160cf43518081061e5a5c94d85750932129493e83950e060b4414686172f825f149c68650810300640ef800b00d61c2c19e839302da0e62033c01925fe161c0ef800b00d60cf4341870b0a7a14fc2a4927f1d4a0e5414986fb0c11004600c92ff0016077c385833d0102019c29e853f0abe49fcbc5801081031034200928e80cf1a8c2b78575081e0c3c004401180324bfc005847d0b0e059419e868300de1c2c01180f101de4c841ca86fb0add002e005824f0231002e08c801100160b1c00c870b0d0601bc35182cd00ce17b401097c51e9e0ee41d580810b52020c08f971500460a4c0b58421017e49f2033c2c70d5621e43d89183207e2bf2008c01100ce04640b6c28d03e5046600c83df00320f2406340678032077c19e8067018e0a9423183de80cf))))) (q (q (q (ReplayFast.packedGroup 6 0x34ea0e1c3871b5907063408b2282bf1a045bd827320f6360c2e28dea828307dc1bb866b0daa1b8c93e8f9f0e0236ec1398211042a071a03bc66d02bd0186030802b0cda01dc0a0815fae1a0b720a0c4df0d061b6c33686dd0daa5d54224936300860e3429d8c07051a0e7a03bc6830b2e2db403b83b90d06165c0af814116b5057e02486db0cda1b7436a84150822064c6a38da30aa65c346d481ad084a152c1c9919c828301245e686830b2e126485b851f16f101de03b86830b2e01245e686a910f220443e286710dba19bc39594db099632a45e38c99025e04f4572851d141e556cbb08c0e80ef1a0c2cb8b4e80c31a0c024802b01a6034406a81070216403c20a83b9179a165c354887910222d3c341872b099604bc09e902b15c900ae341866d2e1a01dc8ce91e111165ddc074900f02be0124015824f028221e43d88683009219c4186859704fd00ae024810307aa0f9c8079687233a1b6c33586dd054600ac04e84690ed259aa015c6dd05460a1442f86db00560184290415f8cda5c3403b919d23c203a48079777111605cc08186830382075c4d3824f2a1a0a347e9810303861b2c6638cc902be224a0e1c6810d064674336970d05a21b6c36e86d50cde2cd40ef8b2303860d0c83c837b2f4e1f6497a87b12c1654c417d41df8d061a048c193670f7252fc66241d78dba0a8ca36860303ae36bc31e8da283831b6c3418681038211a4bd341d78d020c2a03bc66d2e1a1b6c33886dd0daa1a0403b900f2eb25d5426f93eb11160fd49b1964507aa4bdc28b80c1042a0e7c0cb828f051a04bc0f8809d190606ee3408b2303a64f545b4407783ae1a0c335868103be01dc701940d03c6173c340866d2e1a19c416d927f25ee3074591868105c60abc336866f03e606ec97a8c830c220b8c2ca41bb8376502441c951683e71a043418b530cde145c0cc8f37263a074cbd390ca839f1b6c36e86d50cde0e4c10b820f039e36a20f1c1d7036b1a043418b7680ef075c1bb81730d0619c434081e3194e32346f283f907d636b467a8dc3070e00fc6dd92f11aae07f40da807683c7075c0ef8cd103ae1a043088b5316be379425983f107d65b546ef8a95093a42cc5a241df8d022dc20ebc6830b2e01240d3415f8d0232bc0af8c9483a71a0454a41cf8a0606620e3cd3b1a82360c3d082b71fe9070636d84690d022d4c0dd81c119da3744684844103ce224a0e0c681093a2dc20ddc681168906c644993bf088a079a094c0e501aa039c3368269025106b633691b0833f19b433586710cde10ccb5741998d061a0444c412b9aa235f46db8d6501ea0adc095413f827e34b20b6c6db0dba1b540bd817905d245cc69641178db61a0c36e86d50d02052c08b416b8d020c2c6ce867125e25be20b0c66d0cd609a49b941478cda5c3209fcce102f2351a09bc6811c0504ae11892a5256504a68a78606822f05441744115826e51c206bc5110bfd02f6226863b2c4502c641f86d3113603ea02ed3e106720d7c02e40afa7c20ce402e40ab8da61ee441f889b0f7a1a3c2bd94e12b3a39ac1a793272a52480c82b81150c4618840ba84cf092502a630c868f213e417491693cd23c6214442e820b0b92193415b84d0814f58fc83c40a598c646844504097a94e03ea047c72f05a9020e30996cb011d0126024801781062d3c0248083002e57a45484083802e10aa024c017009206241278083207e02c454c40838106062412786a3207e0b8c094957e80930a1c1eb92ff0b0e1a0c00b8049002204ac2d3905502c20ce428a86e10de6136c068919d2dc5020ebe78017010610ac0554089822e20fa041c6e326f6028c3668017085613da00bc0170676072400886a306be0284143820700de578415193af0bfa350c185946d2762301ca868fe51d56000c158823524ce389402882430b0210c2037c33b0126029c05680bd036606bc13e4017868201242cb80891f2a020c04b91cf0a1a311c00b80490b2e0044044800b0d5221e43d880a5086a02a47e980af01ae093c151806f014e02b447897dd07a200d4bd689a7049a53c44d8841481af165c0f140afa39e1c1430497970cf202e4bd6937e8153473c286860305020a1438291c706d6083c71b40a58a1a311c0088505172206c433c8e470c0e0294bee40978092165c041850d01123e5435488790f62025ca9895c0814b57040978e0a812f020c2a085430a1a025c05297dd01324cccb994097812e0a0407440a58092165c04480831f2a1aa443c87b10a1a0d0420d860a802f020c005842f11ea029475d80170c0e182c33c867b0cda025c05782bc802f15042a1862f01d2005c04a8e54814b10bc2868c472d6e2adc05497dc8113020c024800b25fe161c341850d0682305c1e385a7018e095c29093150de20bc41eb93210ede51ccbce4083810602241e380c709ae44fc12783e1014a035c09f86ab0d525f1432c83b920a104fe43c87b110f61954b17831c81af5484b3c90d6814b02241e380c7049e59ea044c0490b2e46a409f85ed0112222444792eb10422054346902f16062f440a388e4811301242cb80110dc602245948b9d01ae4f8a044c13f0bda0d04044887920a61aa42ed8b03283a23940979364811304fc2f680490b2e02243ed887b20a6176c5818bd1064a2392044c597014a022209fc0490b2e46a400886e32a72) (ReplayFast.packedGroup 6 0x360c3d181c92592043c39994b90e7e362c04f82931a19001e6e68117000e542c6c1400782ee00046cc80f72e021cc4a278de90eb2044400392bb1bd649a46dd41178cda19ac081d60d240e179a030c00f0d061a0420485fd00c20c3c007810302a6065a081c6832a1a463c00086db0cda19ac36e86d50d023cbc96c8e810bd6136411f940f09160414257936301b3417c8c240618d021a0c00785fd0b6a54348c780010db619b433586dd0daa03640628f2f25b23a0403081730bd6349c26c823f281e34ac692848b110e0414257936306f2417c69740d98d021a0c007950d0812000436e86d501b20c4c69b8169072903660078409032e01de341950d00021b7436a868106165e8c1ca406599ea102467740618d06060c062400f801e367c029c05f00021a0c36e8c07259a0f4422f84d8801f093c0078dad08123692011c2ab2ede4b22007c00f0002363432286810d06380c6668023094e014c5bb8b53077a2d12029c0011b1a18fc6d786810d06380c33886dd00924cd43158ad3239a0c646ce40238d0619c436e868112b2008c024859715a62c7a011d5eb161d003e0009654801300fc01e8d5e800347fc00480010cda53c43b040018002008c00780090d060c9a000c023001e002436d866d0cd61b740008053020e0fec20685eb2eb218c436e86d50726113c336866b0ce219bc0e78da90a6a5abc0cc405380460b6c029800f000201dc03086dd00461b541c980090b6a019494e846f07ca5da40b984031a8e33846cf8da31b4203f42ad40658dba1b541c9866d0cd606741fb85e3089e351c6708da31b4234b4bc98da880a71b7401186d500020e4c004800f0d0619b4335868102161024aa092130339000600480770046003c36d86830daa0e1c00084df2eb25d542b8964d2c8a103410a819709ae4b646778d7d1b6e34dc17f812a8003008c1c3800f001205cc00083fb07e60fb42e883f719de37046ec8db700ca03e4882873500a5000600480d903ee03940688023070e16d400781730206045c00084af081210e46778dc11aa237249df80f50ab6342c23c88f11ba500060b986dd0daa104cb9d818b000235346768d7b1b6a347408d8d348003000466b8d491a9603e44a040019c0e00046748d1b1a6635dc6d9811b85fe11ea000c0fd08e6046c0008d750ab6337208dcce50ab636c2000c47301fa0adc00084f50e621fd429983db28c6339a08bc40307fe33bc6a88dd91afa36dc6e4806501f20adc23984f5091a1fd439895268207008c1c3800f02e600240c3840d081e4a4c075cd371aa237646be8db71b92347c17f80fd056e11cc2cc40d980460e1c03b80090cda19ac33886d50cde03ac1fd840f2eee17ac06c8491092e5abc0cc8de281d7008c007800902e617b408180eb00922f343528879102249fc0dc80490cda19ac2f585b50d0619c4337846f0922125cb57819913f235546798dcb0146323c07a855b29b503ae08180eb0369040e01183e524fd03ae03b816100460e1c336866b0ce219bc2f580eb05b649fc319846f0922125cb5781991bba35546c08cf31b7207f429b40eb8cda19ac2f58617001217b4168861102ae193203bc2d90045018636d86d509be07342b8402380460afc36e920d0ed1014e6a88dd91bce07f427d402385a2003c0b9805300461b6c9f5800900c253ec90686810d0617f42da82dd01d60124340830b292e000c6ae8d0504ce224c59a8b532ade2dc2030c6810d060a347e985fc80a7002401192a3001e05cca7d82dd241a03ac807968700a60a34a4b86832a1a1a0403b8061061636a203bc6810616368a030c061285e154c2018cfd2f223522030c475169a018467e93bf088e06c2030c06503fe01842b3889319fe0ac46804061839204f47408d131a2a5d8c238873080a7008c16e920d10be5bf40b54023858619ac336919d001e002434186810bfa17ac2f183fb061640d2007c6db0dba008c1d08681061e087400780608047052c36d86dd0daa1a04011830f05d1008e341868102a1003e6708d470db61b7436a813f02f60834174811b00a5002603b8009001e008c341866d022e36b4b8680e90206350a08bc00f025101de0048681001e467418780490db61a0c36e86d50726085c1078117039e506c95a84a702b900260078077233a1a0452186dd0daa04a40048393042604fa094c681061d01de340800f1486008c0a382dd061e01da081c00f00461b6c36a868107ca583424597bd2fd501de00480619a8e05b4670402385b6008a015c6db0dba1b5467a8d571bca05ec0bc8d21030a34ea011c10701a2087434083131a8e51dc0bd813f22e653e2007c02b001e040c16d8022806705cc36d86dd0daa33d46ab8d0d1b5a224c0c881d11a41008e341866d0cd61b74340946d0ed2007e2f38e02801f007c336970d00ee018401586830cd619c436e86d50d0219bc701940d1f3e179c93f92f70ed2462c4dc91950c1a007401991250046003c09480b52eda084429d8ee92e76310a011c68116a6320c21b80231246074c09e81ba82533cdc98e925a80471b6c0cc97c32eb1007e03b8061005605cc36d866d0cd61b540a080e5035a04a46f4819f2eb2066400f802282833734336970d0cd619c493f814125ee057c2da85e7137246546c5822f0382070c6dd82b3062e09ec6a0879f04224dac8ae8de904f2)) (q (ReplayFast.packedGroup 6 0xfb489295251aee35e405991dd029e1fd4689873b2e01008e01582930db6001c11f92cd00be11b402d80370d06007c00780010d024e7c01e8583004633b46698ce70c92190495c844519ea33dc8bd85d119d1008e2da86830d02012c6bd8d091a3a0aac03d802301da1ce40e481d1293a1eb4024842b05ae4a9c57c404b8b6a1924320804b1b8635d46e286250ba236f2025c5b504c61cc439987eb0e7e14cc95c8d0d1a1e1744683403d8002365466f8d031b1e033c131402b803e003c00380010cda19ac01f8d9519be356c6b7803d0bce36643af859f0056363a01ec001007e356c0078d6f0462337c01e800723ee332c6ca8681003e16d42f692b304ce1d7c39886110fd644dc132945522ca450417085d116a636449c3853310fa1a6425983a5224500fe007801f0b6a001c00086dd007e012c6768cdd0c9219048ac8cf519ee1e642e887f5054a014e67489e50a6633aa025c01f001e00fc2da800700021b748fb804b1af619243208d831b0a17441528d7725661cc43f591dd0a6635e48928d748097007c01f803d0b6a456489b8731259100fe2da800f000e336c6ac8d630c4a19243208d611ad217446b5402b87d6365a00fc00f000e000434186810bfa380c67a8d991bbe360c8fb82ab0c8237ac00f86031baa00ac6b492b30e7251b43d6837705ad00ae1498d0d1d8e46bc43a401f8d021a0c70185fd000247dc6c58235003e093c0158b7b16ee4e5c42687b900023664a36837723061e72015c6810d0617f47018d8b231a3c7200fc0010dba0a72007c0010dba003c13a829d00021a0c36e823d2d49003e015801f001e001c2ea85df1bbe19046f5402b803e003c003802b19ea33b42e9864119ed00ae00f800f000e00ac6e38dcd0ba619046e7402b803e003c2da800700021b7401f85d31bbe105401582a51ad2449401e92c90096375201fc01f0b6a001c029806100ca371401f85330fea1cec96440658c82007a030c00123ee1a046f08dbf0902156c0b9830f1b45014e00086dd00560a9489280531ac6374401e924080a719046b58dd7007a4b24025d1f523b9007e0008007001e36642ea8d911b2a007c6ad800119be00f40038d951b2203e42da804b0806363c9688532809700046cb401f80021a0c340802b2aaa08046c78037048e340a007c001001e337c0038d950bda16d431e8d9b0bbe364420a8419003e03e4000802b1ab65d7c399873f0096340c01e92d5224a364a025c6810e6e1e0c8db8681061e00040c8818b1a2e351469594b703a21274728401f80023634007c5ed0b6a001c007863f0c9237842ef8dc7082a007c015c05f2aa9007e00091f70dba358c01e92d500963742007c0070c9233b2003c01f19de007c00080071b2d00262f784b0800f001c007801f1aca00246e9863f1bce180c0668d888013001c00f8d65001e00ac6e0859f001203dc03d87330fca17b420b8487004219b420e8ed1073a342c1e083c3020a10e421f84af00a6038c919405380421b6c36a80e90ae2333c341812d018214ec6a88db71a7e57341bc921121dd00ae00f800700a600ac6e9405380021b74025d125054900ae00f8cef0002365c0038d65007a0fa46e492410b6a00aa00fc00700021b741f8801f006726e414e402b80ca003a00fc00f0bda1a0c336866b0d02007a007c04b081233d400383fd001200046cc92c90e621fac07b83f11b9a00ac340800f0ac64d342728ffb1bd658d46c182cb025a0414019400f87e210246e683fd1b860e6c36d86dd0daa1a046f4847f07b60f642da84d31a76084ca238d21001e122c92582cf0092243c7e784e5031636b2007c2130b6a19ac33886d5001e1bf4165936b04ea53d2025c0070d061a046f28d6507e601842fe402b8056012c2048cf4809700ac000804b0812366407b92b30e721eb40298d56809700ac00384091ad100ae0038d650056012c030c5b5000237946778d971b920ffc01e80f71b8201ec1cd87310fd644dc1ed84811bce174c6be823128a1012e1f98de4805700040258d9919ea001c07b8dbb005600246ab807b0e721eb43e94053800236643e98dba80971a0c34085fc80130024673804b19b500ae1f483ff000e35a46dd8dcd19ea00f40008d99055a1b6c34186dd0daa355c0fe802b08f2375489283a908a63434a19826d1a4100ae67a80011b3203dc01584fe800f014c003400fa9465532003c0010d061b7408d800f00ee040c0978061000e17b4336866b021e179c1f881968207001c34186811c06001c000810307e2365c003810307e233bc030800702060fc408b8d1f0b6a05cc34193390e6244dc09490031b1104a63c78d7c822f000434185df1e5e348c31f8d16820717b408b4061800e17b4336866b00c2040c087c065000d027e2df8b7a80cb1a0c09b4061801e0004341868107e233bc6cb8dc101ee4b2c39c87ad00c2347c7978d7d0556530416b40618d061a040a880611a6e05dc10e40618db61b740de4007800e0fcc1f88de4800f003c00086db0dba1b540328061082e36646e18dcd007e0e6c04f8d21000e34ec0c58129021e1ccc964412980021a0c36e811b847a26e4b52410f8002366407b8dcd0db61a0c336866b0dba1a042f38d832c6a37ac08d8d8b2972043cb8492b502a1046e245868120c601246ab817b1485027e0008d9901ee1a0c79781910296) (q (ReplayFast.packedGroup 6 0x21dc3e290590f762cb4583959d294e185c31c8b1b044a2d9a01fcb6903722d94015835f16d20f1c063824f167a592458d40338c2e18641b4402b960e0184051808f0512012c015870d16d100ae025802b007a0b92015c02b165a00cc1448b68806700cc3088b648067012c01984e104922d9c58d8a8d014a028a019c21d0066019401f96cf00ee2ba40ad85e880ef018401f80a32c2255f45db4065885600fa030c02b165900fe02580612dba028c0b9802b0aca00fc5748ac315d61844347861900ca2ad41a4905c80cb018401f802b009605cc05196dd15d6159457485ef0e1a1b2c01e8ad103362b6a01fc02b009605cc2b2870d01461544032826b007e30e40528613182a00f462f403f8056012c0b980650aca028c01f957d17a100fe05186cb007d0196308813501461b2cb408b0680c3028c0158aed187a55f45ea4053815602c2025cb6301462a34583802b165a0b843498221069e55f4b0790ab2c52452c1d68ed90f6604ec09887db0fae149403482310f7e4164993959d0b42187cbbd403f80562ca409e85cc807b00041154033826a04e456d402b805600cc5b44037ab160bda019c03300222dac34386cb006e2cf4583852f265100de19e803300222dac01b83c92f8900de34392ff05fa04248c488790f8a1ec42c383df05fa251413b80371dd6321a01bcaa314ae2eda019c42b16c900ae00284dd03b2028c546821d16ae2d8c08a8b4a8047008c0249335009238742158af9004700ac011834f1f1d008e3468f47291a026c30b842b0a2e1f7c3ec86cb2a8a51ac011402b869e10ac34686a506de526443c888310f61f7c1bd85170c2e1b2c31d9329004708dc5a096b716c900863d787b120b21f6411c86e8803f4d9c31f8fdc801f0dbcac884510c3e011c3c540078be2001c436967317da1efc31f9100800f49943e187cd0c7e2284b9e4001801e00846f380011b2e001c011840d003d008e010800f1bce00046cb863f1bc9008600780070d061a0401080232c1a102c701800f000237ac6cc86411bbd008e207800680430fe4003401f8c823762007c00700021b7400f802300a24b3411f84d9223a1e9c0b98193007e003c20683fb080e37240158d371bb237046f1811101e5003e0078007003e1b740118051259a08fc88e81931bc9003e00386dd003e008c02892cd047e44740c982cd004217b400783f50079003e2f68007003e1b74011868300a24b3411f911d031a0084340800f1c062d4c01b8033290e074c09e802a807f001c00f86dd00460144966823f223a063401f40378046001c02892cd047e491a019c01f000e008c36e868300a24b3411f911d031a1b6c00084d9257a07bc166866b0cda179c1f7866f03260404603876f197a3cdca474023803e001c00086dd0066064c01140338066008401b890f025e007c00380010dba379420683fb080e37646e48dc1054a0a7408092170f4e0b246a881731a6e07ec08880f31bc6417c07585d3275500ce01080010dba17b402580330079012e00383f50002012c6cb4037803e00ac01b404b8c92376201ecd7d1bca19b433586811b92179c04f402b800e064c0154037800e000436e8023a42e0a92010c0490c2e008c28b803d0042444402580371459012e011803d025e00fe0038085003e061c0c980010dba1b54340945f2456186a010c023003e001c00086dd0daa1a0401080bf01b100f601f801f007a00fc011801f000e000436e86d50d0239341ca8037030e0634a2f403f803e001c2058193081e00fc01b814a807f000436a86db0dba345c68e86491a4100de00386db0dba0e82011c01f000e1b6c36e8037004600fc0c983a0807f001c36d86dd0742001c015c18d1a3d008e01b86db0dba04bc0fa801f000e008c0c99216804700dc36d86dd025e07bc0e480230092185c0008683007e00ac6cb8d511bc6376407f81ff08ea50bc5a6813904521df43c2880d093e0ef45048cc10a02535a01fc00707ea10049b58d371b9235446f18dc109a6519423f807c806f007c0038037007e102c68f801f006e012430b800700021a0c36e86d50d020544215818715f2517ca9d94d6807f007c01180070d0200fc0c984e4807f007c01180490c2e000401e8d971aa2378c6ec80ff08ea50bc5a68139027a241457a80cb29ad00f668f8037800e06340a5402b800e00046cb8dd91b82101c3248de48047001c36d86d50ae6102c2b8401f800e00046c680231b5a3694205801e8047001c2078da4803f19246d1401d892a4962007c6db0daa4812003c00f000e000400f85b50046007466f8d871ade47dc3c791370e62000434192b300f647246ad8037007605cca86814d1a2d0076011801f0b6a003c00380010d061b7401f950d2d4a0074117803d23ee00ac6bd82ab22a245c489b87a90e620b5c1bb804a805700048fb86dd0d065a94117801d2a1a16d436d86d50c9200ac1bb805300f6472401d8173029a344c69085910c4a174468d40538e621ce489b87ad22a20b5c1548d6c80571a0432480010dba1a0cb52822f003a0a84603950d0b6a012c398913722a2000cb66802a809701ec8e4803b02e60534a7c403d8046000436e86832d4a08bc150801f0b6a003c0038ced19ba1924320915119ea33dc3cc85d10fea014a015cd830b6a00ac6ba91050e621fac2998d770ba219046c2402b8d06) (ReplayFast.packedGroup 6 0xd0c598833103e20a4c0214089a61a21dc82c80412a522c2a03dd30d110220f4020801f1682001c28d9516803f0104024807b16f100460248b78801f01040078b1f00922d3c5bc95e92b062a440978121001e01040248b79163e1a1c36785c71681003e00780490022007c6ed824f1ca65d0a00fc6ab10f21ec40ad918280232a0caf48b16801f0f1c063824f2cf6184c81f8b00800f003c003801f0022025c00e8088812f0cf40b280ff008600ac12790e905ea4304b178a87162a072c59c4011803e003c003801100822db45848a8f163a2dcc298889d169a10b484f813d0c6e387200fc00f000e010403b8b6d163a0f1c0218b3f049e5922007c0070082007c0e48077001e2db200fc0070022010400f8b6d12762c245b986cb0a624ca417e8b3e803f0cdc008801d0086093c04480ff0056025c5808613003e2c4204bc529231a24b42f684b881130f34021401f8d96007c540951d1605007e298909e801f0d7c003801111d22a3c0b280b7015d001e0038089000e003c1a083c706be031c12780bf0a2203b422596f904ee007c5a3894d1649007e00f899115f9007e34395f300424632007c007001e2a04298889d0092025c54b400f800e012406d800f003d036e4b6803f284d007eaf48b54801f010434380db01de2bf40079785003d03be2c38041127e5e8497c842305fa00fc12794e316025f141b940db8a620d5444e959d0c76023a05fc007161214c444e804916e6025e04783550c765672044caff00470624127903e800f01045b68b0b05c2010459880230d1a0d0401c870916f2025c1a78d430042001c2c682f5163e093c143829d044e0a8a020c5f30082441c0dc81ab164d0106215804927c2185405f804100561b34bd585f3011102febd580bf0be61b3c30a8089a326022205fd7ab162d02ee081802a81430b4c10d4097a31221dc82c80971105024e7ea802a81031b2c28d947511121964b4e405f83660a1c0d484230c1602e42c68998808306dc2868287014247ccb7680db06b900a6037885e803b143c065401b80022a5c49b84b316c10006386801b09ba001483f9491003a00040498105017d000600e801b00521c3400094150ac20104603809f05225f0c3054041803a0004a0a856100361c3404091268003007400d80290d361c3424580410ac21bec02f9127019a0a4493792ff2c4a12ac000405f8036543460380290d36017c846810880bf006c26e907f2922010429f950d02e203bc00280ba80831374a48801d091603bc00d907f000a1a6c3868f672a7e15c495586df09b24ec426192d9095a4a7405d401d80be137400d94910986301c020801d2829042e1d194c880831c34020405f89ba03bc209801b00be1374a4885ab04b600a434d810e81df006c014869b00a2043c261825a8037137400d810d0216041c16d80d10d361c3483f94911426532c2b5811b2e3e03ba08dd49120fe00c4843811a821b006c1e984dd000a0b7200dc01b2ff21a6c14f810d2512048e014853f071d043600d97f90e1a1374abb84ad021a006e26e800520fe2b8c00d9491020a0c7c28786df053a144495e96dd0d3604a409190d3025605c409281270c02026a095cae30036143c28892bd09ba5b74002907f2922041409480ba8247524483f8005024602ea094c56f000a41fc18f9491257a421c93880ee8247001483f831f29221c349c0814901dd0416288850f257a1a6c0828cf90ac23d9ca0a92130175006e26e801a81d35ecc162821c80371c3401c8ae32bee14fc29e80e901a61c349f497bf0a7e524483f8005257a02d400d811b82e202ea074c0e9020a2722077c5fb000a104c90581712a1202ea000c00101dd00e60008038822f00046784115800241ca087c001098104260008122820700044c640ff80025b4a07cc001288503ce000838881db000490a40eb80023b9206ec0011f1103660009074819f0004a3940cd80024c02065c001283d030e0009424817f000492940ab8002428a051c0010a91027e00086e08137000433f408980924624a7e86a480fb142c0154015a9a6005203dd30d10f21b2c044407780025bba030d2ff0476085c88b941301d100fe3a680dc8057028c365803f005601dc0309225000a076426e807b00fa2f0c638809b18a901f603d807d013e58c4061913a813f01ec3658b4d179e317404dc6132d6901f601f861700fa18642e08cb280fb147c03e881b103a204441d855528ce030a03ec51f00fa18645e990d9190101f630b85c1007d01ee01f8a7114d2296c24e9351227629d430b85c080ef00fc03b84dd000a018203bc001007e01840ec870f014600ac03b8bcf1786293c5db851f28ce4f5c4088b891072510c2aa849d175101de01f806103b201dc0518b570d260b84365807b2d7614b42958c7302b2519c09c84b312fa203c3b287bd0e4205f40bf8eed060a15fc2bd80f506a6117203dc69300f62d345388159034901ee5a59667043901860308b2c80ef028c030803f1872326400281d909ba29cc6588c7f2cce2f42030cb0700c20c8c5b580658c22014e365805280c32c1c0518b650056023c30983c71679012e1a484fc801f0d240079596807f00fc5b4804b160e2cb43468531113a01841aa94a72b3a03ec31f93b280c301245b5404b96ca0004015803f06822da42cb85f32d9e4e543528b6b10f2)))) (q (q (ReplayFast.packedGroup 6 0x1274a6c81568023047c0084097812e002c0e3808d0d9a026436987b901220044069c0eb027a03fa008c58700225a34bd040918d9a21c440986d30f72161c86d82fb05be093c00883df012203fa04bc1c70d9a023404c86df01a603bc36987df0f9a25641278fd1012d034e0e386cd011a22240ae8384819704dc041813a815347f4b7140a3a55213bc0d1807a813301dc289808d8c2602fa040cb4d0106053a03bc0890a2207340408077025a1b3472040818a2602fa03bc0770a2207342898081028214640a440818c261b5c28b800b0e020d0c28881cd0d9a00cc36f80810a32054427e8b1c8103073436680330dbe055c27e8b2a80ef144408781cc80df0ef420f405fa2b6060a029c4b70bb901061de832a806f07440eb81e2806700cc1af833b0392081c014828700de380c0aa85fd231e5784046919d0616000c7f28eab056208d49338e2529f642a40428367037900ce0198077006e06bc0d98053008200e4016949f23ca02a2029d2f1006600dc0db81a100ee014c412889d00be56a420e861725be0424594959d0261014e860803305be00dc03b95d7005a065442f4037867600dc1438330806f52ac01985110fda04bc19d8e3700a60d0c03b934305de00da029c34300a600cc288833b01ca4dc4a55808101c22232040c031025e0cec01985111c6e52ac01bc18900660d7c0bb8077005a06449918f5305be185c01b810902fe55d2029c0330a220cec0f880330a2201dc01680ad00a600fc01581d10861014e01980770a22229a019c033039a06dc19d8287111a0454198809903ba076c389403382560d7c0c8861101021b2c19d828726464f8419880330cf60d0c12584f900a50206096812b03421b2c1af80a302ee0204ad48617019502061af80a302ee04ac0d083430101032e71c888881730a1c0cc864b3002185c16880a981723d4a051c2870166144c07c940f0e2603cc0e0406184164052029c10d02a2014c093401d89661322007c01d067a0714065806125fe028c007808d00b9018600e80cb038a059419e807700c202a409483df26420f1407040a9803a018419e81c3053a03c4065816500ee002c05480d30245070e19e806127a2071493f8711003a01840e180f1019607142c383df001e14fca03906483870cf489340d3803a01841ef83c502ca071407081c301a2034c078801d02ca01dc1ba80a90df64c82078c01d2f42018600e80f100ba03c400e81c502ca01dc3888061041a093c17d87b7102a1c442b981c711920222065c1c70195018619e858f00c20752078c01d0016019c127807702ca0834388979b01520bec0ae87af10424bfc07841c5894a00742c38211038a23142b742118a7a123c69841c5803a161c7ae8165067a01dc054858f04ee05b400e8165067a0834388824f051a0bec3d787b9072a45ac1a1926528d60412007c01d00ee0cf40b280a902524c8400780e08253418c2c740a9841a1c44033800b27fa1bf438082cf06ca3f3c0e28575061e052c76f8f0909d23c0c2488116803b00740c881771c06060c2bd820d017e02a40338089096a1ff2054c12903060ddc09586cb0151026e092809a81e3019c19e87110a2e14f427580f1083a457c1ca420d80ee0834108818b831604fa108c4e10009083603b810a82eb3cf40ba8f908417406c2748f748407087c5cb41fd8a3e0d3c1c1415b961a17bc58540219cd60d3c010410f82b6043428c810e83f301f40ef81ec822f045c07041f589ce14520f9c4e70a9d071627381c48057140c01541ed8a0a00aa0f1c5070055077e217802a83bb10cc01541d7886a00aa0e9c4f3005506de0db802a83a312f401541cf897e00aa0e6c50d0055071e284802a80334bfc00c40c18b0e077204ac0950181070e06a83ae83330cec0cc41c1a69e0e2a0ded33f12dd06ee97f82fc83731b3c9284185800e06120dac13d21e106c65818b11031e2c220d6cb2b16c206ae1a78b0480372d5400d8b10834b19e44c3419f8296042c77f419985de46020c9c339068d004e00981ec800f001c85a4191800e2dda019c0070065063600383908317001ca4e4189800e0aba0c3c00706fd061600382a68307001c5bd417f800e4c0a0bec007191105de00397a682db001c60e416b800e53fa0b4c00717e105860038c3282bf001c2f2415d800e58820adc007194105660038c7882af001c6084153800e2fd20a8c0071881053e0038c50829b001c5d84149800e31620a3c007185505060038c68827f001c54a413b800e2b5a09bc00715e504d60038ba08263001c5df412d800e2dc2095c00716fd04a60038946824f001c5ec4121800e312208dc00718dd043e0038cae821b001c6614109800e3252082c00717fd040e0038b8e81ff001c60640ef800e2b22075c0071575031e0038b22817f001c5a240b7800e2d7a057c007166902760038b0e812f001c5554089800e2d4a03dc00715c1012600389d8808704e49e14041865256c201fd1cf0055008e4dc827123ce3cc200fd5f3230607e200bc58d137244fc31586088023026c7ae8423076a0ce4211828701d5003e3508116800f001c0248b1100460042003c011001e00fc008800f000e00ac28d97652a3500460208b0b002e2de400f8011013a093caf9939f2182427a008c0410022003c19d80070082007c03d802b0a1a06dcb6488970112) (q (ReplayFast.packedGroup 6 0x1a002c007001a0c1c0028139043900162e680070c22184c002800d0d7e0c1cadc802505c2128cb02807d077201249478a5c8093001c00680050d7e56e43098611004a128c1709605077201f481d928f217d0096006802500fa299446488170f720bdc17d82df049e01245c6957925e10126003800d000a1afca834025800e003400286bf175a541caa3928e801b003403d810b000e0974003807b0b3a0124001821d012e00340a58077004a0014204840f07ee100c7828df71e02067c23980990736098c39887eb07b61714786863501ca05bc162409981c600240b78f0909a63b5a024c0770091025e5a4807716ba01ec10e80c91136001c19e80250e1e2d849a3939880f707640034077a29a001a024c35104e5009600390330d360034002870f03b2103c07440138766001a006c007067e1c3c04f800703b20874003800d067e07649e9870f07320b6c002825d0d664c5cb3296592f66100c2fd808907260d0c03b807b025e07a475180c5000e0a8c13b88b521ba145c5c18bf7218a2fe2006c00d000e16740e697db000a076419f870f04ba102420183f7072607248de81e91e460874003859d2fb60014201840f0bf60ddc03d88d71c36154c07e8f4908ea2d34aee8785077a4fba006c00703b20cfc3878399004a4f4c8a68393058207ac22180ad001a48740094025800e45340ec859d067e1c3c1c981c9000a5c2404b9659036e0ca4bed802304ba000c20783f70806102404c81e503c23c8c03b80250092388c7f18ea901ea1d1204cd5b9000d025e003809720660764b8480ab03c201dc10e4097800e1c3c19f8393238a0e62048c0070e1e02ea03dc5ed081e102403d40899252001a03dc0071f465aa435f8e3102f23d52030c0e100c101de0038005081e3832037c1b713a500a619d902d00520a1c42f96c7032a0cc2024c04914de29e2024c5270091019e1ea94b280bf001c002836d16562d744cf8f9b193e2f14bd48ca28093146c535404395222cc45b68b0b2c1e2de2019c007000a39f47914011a862026a004c0e321f1001e04480b7001204b4021800700be1c2c01980490022030c03e8145027d0046008803301a601ba021c4b30066012403b96d5027d0026021805f041a0044024800900ce03fc0ab86cd1429010e09586cb00be083402496810139004601986cf00920b8c008403380be00cc7ed8006806700cc048812b00be08340248089025a031c021807b016d02460b68049030d017e048805f027d02460448049011b04f42e6813d0117197c33093d880bf00cc02f408383be07e40f186791a61017e02f8169018e1b3c0248083026a048434986d320ba1f3430b861924ca50fc0c1408380be05a406380990106022c49e814c81170d0404c894c81070d04024949b011e253408d405f800e031c02f8b29293604c202fc0af018e020c25a8049013a1b3c36987b9111245ac41f87d92bd6413473580a1008e09dc3c58fd300bd020e02480c70d9e1b4c3dc888922d602741a281b92bd6413473590792406148c3b6936c8103077c2c692c70c1a185c13b950080f722bc0c740778d9604aa00ec13d003901be25d80c6809302340af8611032206ec1e380c7027e003c0444037963a003e00781cb00f9003e2c395572e82072c3d781df22d6183413b828525da068401b81e3039e00d2004c0070a1e1c240614007811a00249e1818b017e003c0048007011a0cfc05b800b0e160224367888922d612cc87794c312d204bc0e6851703de24cc380400f817e003c003804929860562024c0090d9e001c007808300de0642007c009011a1b3c00388711026003c5948b2b0d9e172c0418190801f0024171808d0d9e003c008c18b21b5003e0038009011a1b3c447883d2bf6023403b8007093a002417186cf111245ac43987291006002c86d812f001e068418d83430e0a185c32783791c09003e0f6841d122a4c1a003c12d0e12019c003869f0c4e237c2c6942320d206941a680dc800f003c003816b0012060c033808d05c61b3c05f80b729a21a5425b93f7070a0642007c009025a003c1068067062a1a7c3138a6311be16341a190dd04ee045c307400980921b340408339058e00242a88007800e03b2004c033040e023436987b90022064405f81830af621cc0c28009093a01ea040c105011a01247c18813001603fc25a8081163a1c2401c80d30122438c0c8408181fe012408286cd00de064408c810280df1b341de806f06b2520c0c1407b90921ca42d28d670ca501260338049018e00cc1038e030bfa0b1c185818d1f2d012606392ff0b0e03c200cc587003201242114071ad4a08f4bba404983ae4802003c097010206440468099000e071c36686d300921f7c3dc813b029e5d040458104800f02645a6800702fa55d2024c099111220840388049108e060a024c25104a6093c04c86d30f7221cc39488491112208436b8071030600242d1819b23a60eec0be807b0092071c173846b0f3e09ecb3680ff048a4fc4a7440718dae41a40388207083a145c0e980a3255203fa04bc1470102064404c80970cba1b3c32f815302c22ca410380090ff9025e0a3809901de02040c8808d2bbe2ca2040c0af012e023404c80eb0d9e0b8c06590cb010103ae04b858725fe02640fa80eb01e306fcbd0842303ae5df2075c099012e03ac08280ff163a) (ReplayFast.packedGroup 6 0x5cc092945b026e38647b98fe71dfa0aac07b803b09fe08148008489092e04340b04007809a00cc015816b021a001c4ed816f01c618d4b0e4007809a00cc033800300560434003805100be04d408b817100620f9c09b8fdf1a7a21b202fc051000e05cc026800900ce000c08681371c323f9c91f8fde80a3001c0268033001200ac033810d20c63e340b9800300d205c40fb813502d6043409b8e19200a3f9c7c5861d052a03dc90d4007809a00cc9b58339065e19dc09f8006809b00cc9b58009021a04ac0849381243a02f411990a68067057c004c10d006604d409d8107028e4264004804d2c6619dc176808b0122050404c9602809b04340ac4009806604ec09a810d028e0474015811702d6485c14c961d021a00240f980e9027e071cab44033800e01dc00380e900e21034019804d2ff215da026c0e9242e0404026924d016900ce038805f00a2026412d823f081a00cc89a8007249a020c36f850f2dc5020e2068577000d00ce20380510132543420683fb021a034406a8101010a05c477c912d0aee1534019407181f2001a033c067137201c404180df0262022c1009774810709c44c195ec80e304d409d91ea80cf26e423080df0262022c36c876900e1017e0748007800e00ae05580f4800f043400390212d0e00240b280b72dce0434b4380092fb64ea404a807d0105001e086800716ba006c28f8b6e800f0434073816900ce408c073810d1c92000c015816b0b86017c054800702a6495c7ff405f899a147c584809d25862274a53402b821a006c04580e7021a019c811851700560574054805d00be0332054c10d017a04a47ff405f8dbe304c03e81cd0152418c143848b00bd00ae33a85171b4e134c266851f0a4e3cfc04c936b005607e40e68b4d05765b54547416b821a006a073d025021a186400d406781ce019c81285bb0b7a403435b800280cf04344c180671149039e08680e7027609cc7f580030c7e16fc812816980ce40320b2c0092681058609b8ffc82bf0674196415d8a362d620acc1371ffd010e3098b3e800b001402140a9800a02a2003c00503590006000800682af00142f08006814f029c0034155800e001472e405980b2001a0a9c0050b3505462b58006829f0014213414d91a2001a0a4c34b000d051e002949e828b5b040034141800a56ea09fd73f000d04ee00291e0827354440034137800a5be209ac005233904c6b27800680c70014031412d800a338a095c00518f904a6002899e824f00148e64123800a2aba090d155000d047e0028be0823b0014a7d411b800a39f208cc005158d045e0028998821f273c003410da0fe001a016c0050059042600296e4820b00145ca4103adba001a07fd415000d03f6819800681f31b2400340f5a112001a079c4e3000d03c626e800681df138400340ed8d76001a075c707000d03a6386800681c31ad400340df8d3a001a06ec00515fd036e0028a9a81af00145c940d3800a2cc2065c005124903260028920818f00144af40c5800a2ca2061c005164d03060028c26817f001454240bd800a0db205dc005187d02de00282dc815f001462240ad8bea001a055c5f9000d02960028b9e8147001452340a1800a2e7204ec005165d026e0028b32813317ec00340978d7e001a048c6c7000d022e3628006811300145d1407b800a2e0203ac005162501ce0028bf280cb00141844061800a4a02029c0bd2b9500863498020801b0034544404f801a2a7a01fc005165500e601c821d000e138c80c4039807e00e470f403fa032001c0298173080a103c819806502ea3c1402789ad2b56052c89a811d01aa41dcb438061007d0196002805302e6485c7c881812e123c140f5807304462892029c00709ba406201ccf9100ea05cc0bd96a923223c1200dcb5516c2006c09e95fd1621006e5b08005152e006c259803900a61b34a1381b7114e4c8c33e802a80a72de43089619168e3d8c5884039952e00e41e38b468073036c003861309664eec1dc96912d1e2c4200dc01b16e600e454b8513039a2d1ca618b608073001401c801b16e62cdc1108b6121ee558a01ccb61000a2cdc00d8b730a3201f40e68b4712a62a5a00dc00700361c345bc8065168e00e4029401b80f6001ca1380c10772035c00d407b800e01945a38b110bf6184cb47950680ef4fa4003406596222d540328007000a2c443868b3701f2526c5924065952e04f445487b7102a43f45b04053952e2d5430a83bd03cd00de0dd8036808b184c3088bac801b2d240068045000a2ca45a690ab160501165818005000e00345aa8b4d1cba17ec2fc8b4f000a0b84594822116a2184476a93c9049e2c5c012c007000a0ce4383869b050e037c907400d800e00045aa8b03001a001c0028b29069e1b2c3868b4f0bee2d449cc80a520b22c5ca68803d167100360028b2900ca2c0a002c0070e1e001403b8b4d001a009419f906d008a02ec3668119167101160028b02804b0094002807716062a240228b48801b001403b8b4d001a2ce424e805316910036003800d060e01ec044810a80a7001c006830700f6042c0038077000a2d340068307043a014c581407b800e00140068b4f0c222c0c183821d00ee2d3438793c3162e5e1c5a48203151203e459c849d00a7014c04840778b3a001a024c21d161240ec5ac4005800a022c09c802584de))) (q (ReplayFast.packedGroup 6 0x2cfa00ec0010272010c00e40238002008400480230c22184c3238b6d167e06ec4328b1c804700040468b4c80430084004800505c257cc3da87b70e5220f4011802d04425a1409c80050bda03fc30b864b0c220264548402d800600ec3d983970ab1008eaf990c10272003404c80230c22191cab78a90804704e4001803912b2007c7c1865d00fa01640668b1e804300142f68021093a02ac04c8b4316824e7c03c402180420034004800500462a1ca6c8b3a804700e42f68613004600b4af9801f0f6a1974394805910660bac548402d8c2617b41108867029a0b4401295e12bce353a011c03912b2007c32e805901322c7a010c009000a007404c939e803b57ac00180118d9a00c2004c0110011006605f80d90185004600280390d961b3432e86cf0036246457e8059004a2c2c12c8018801702ac5864009800a17b4003958f1615001e04c800580e21b2c002824f003a001c00f86110012002c585400980e21b2c002824f000e007c308801d00a6002c0694007803a001c0088071000a004c0aa80210016301c87f800880432c0c003833b02aa00b400e8071000a093c365800b00c22c2c9cf804116010026127869300a60314004809c803f003436994a50f7257cc90f401d800e055402e8007000a0554a86828700be045caf0819300ae58cc92b81a880130ce400481b70342146cacd93c08017001c19c800a800f01c4002824f0d96001c36989590f7257cc57e4007804200440388005049e1844309800704fe008c3d7801d0d260b840299059018202ec03997350101001e009801f068212843098021000a093c1e38007003a1952011c6110042007c02280a1127a2e32010c12700e1007e0388127000a093c00f801d00e21b2c00887b90da6184ca5f87af20b2055405e80210dd2185c31b863b1fe60a347eb40218cb61a4c02780210142036c03d80d7018e003a010c14f0f6500763d7905900e24e640aa80bd003a50e4374401d8f5e416403893990d961ee436987b10fb252fc00286170c6e18ec7f9837b051a0f5c057401180e20014127801302aa052406f8685003a14440e380210022007c3d7905921c24e640324021803a004c0a4867701be00140aa805d0045007600980e900e200141278155021e03340a4868501de0044074801f0f5e4164b9490e08023052433986cb020a04a4087801f02461edc3dc8815297e0074ac3811e8017001400984a1000d0026856800900b6015c0f54009805a00d40a185d8800f4fe409083a72efa03cc0084005800e002400280710bde184400586cb245a023c44d80172efe1ba2005c0dd01361a4c081809d00ce455a004d507001600240388007000a1b2c0ad8b7527321a5c017889a8017002400285b525a601c43658b0b169e0084058813d273e04b45484009aa0e034a003c071000e002400280710026031436585ef0c22049c06e80f301360b840a881032196027405f93492d022084097800b2842024a004c00500e2004c0248155069e00242c9815b01be052430881b1160900260388007aa0e00fa002c013000a052433b80df00e21b2ca8380330686049c004803d0c3200fc308804b0966502c03796d5000d012e062834f160500fe069834f161500f6586834f013500ce0198013000a03bc0748155007a01da019d507002600140a4810f273e055434280df00e21b2c00688710da620fc82e90c11136005c30c88a901f60462002d50700660b840388693000a0554365803f011e427c41f88890f7e226c8b5804b22ae4174181861700a201343908e5704ee3bac03a404b868600a409b403f800a04b49cf403380e2541c00b80050d960d04096804510c20b44a74804b01b90016019815500e22c245478b4d027a1b2cb4086112a0e0012019c00d02aa01c4019803f2a0e2a040478611034d00fe03880bf006704f4019803f2bfa0372019c13d0066583c5824077817a40c2038c155003501860098c0702aa521c0598faf25b20a2c03084d88023161406f80cf08ee065c0b3801080cf147c01f401584620052032c52716b9005e30c8617002e2c32025c04b15f9005eaf680df01563f5c00b966b258d017eaf68339050e56a403096a480a3133c01f404da9d256a497c8287028e19ecadf404982e6004a001c0ed000500ee07080028073025c0014031839a0452017c645107d00ae58e849d1629008e99192f1050e5434107924280270194001400b8dae59fa003ca81069e02fa001c02b000e00ec0058003000e03cc05580fd043a006c01781fd26ba2c0a005c0dd018a002c00380f30439002e00180ab007e03f4b33801a800700c4015800701e6002c0248013007e031400190c50439000e05280a30d2a4f5ca33807b101e20440119059103220e400197670b8a278404481452a2e035a009c02b0062002c024800701e608741118557107220440098b0528ce2c0a009c00701e608741118557106e4164a94801b02aa004c2048403007242cc24e939f010e2ce2005c02b00160126003803b969a03cc024400b800e03cc018803b0036087400580eb02aa102401c849d009a04e48758b38809b04e4061403b8a3e00be01f821d160a00bc5a44031805600c40034033844206d2018c0f30296042c08d8ee6805703c40034009835600fa003c067021a000c004803326d6013400380e508de04ec0b7927502e2) (q (ReplayFast.packedGroup 5 0x4e40128a91163e04f425d8b5a8003003c00980070012093c002800300020034581834100160094ade8b168017004400640018012093c0028003011a0004012800a800300040028009049e02340018015002e0d0406c8b012b7a2c5200bc88915062a440558a9300d62a2a00ac009049e0092000c009049e023400b8253077a55d41798133004a0014001800100171b3436780311505000600080050bda0ef421c8009000600ec41f8889014e066c9e287bd10ba45ac16986570afa002c4ca8639002a00ac58e90e50601005e0468b0b15220d040128b1f0d9e56f2007c0130002002412780050006031400b800f0132034c00d809d018a17b41de883326622172007c0cb018a184430980d301860064007802500e9005e30b80170c22055c0694017800202740628003002e127400dc08d0031005e30b80ff0a2e000404e824f004a01d436791d88027004c00d80dd0d260b8406286cb0012093c002809901a61844865801720ba001400d8619003d005e01080be8027006c365801300120014001801d1606008c0148017161602b45869399113641643d894d11602017406c921f004d005e00d8611002e4174347800a8053006c365824f0bda049c1bc97a1002e2c2c3088860804700140048013003a006c1278023161a0eb409380292f422c2a014cb0300361b2c2f6819b00c62c02011c0ab000900861a18029024d007600d86cb02e60b84349834f003a0df471583ad1db21f643ed87d700d21ec43df90591cd64c9cace80470412044430f80152ef6133c390857d015602645ba401d869e0b840b985ed011e184400e802100462fb4858863b2529008e308834f0462008c31d945506f61e443ec87890f6209540238e6a804707fc1a786930dd2591c44d889d0a8a45643d887bf0a561e54735807f264d00861a7861929ce4e640348231113622743d887bf10a239ac99380470222095402a87870226517200ec611069e0b84a4688592d1222b431d889b113a01a411881fb0f62214473580470222095402a87870eb244dc0b1811322a10026004801d0036014c06580c5003a006c365800905c2008c01090ca8047007400d8009017e03240628005000617b4011801912b201d41af80d3077a01b400fc0ab013500760028003003a007c05f802312b201d419d802d0d9a073404f402d800202744ac8075028a030c24e80cb0bda0d7c069940910ba02e2011c6130031007e00e80cb018a007c010c6110c26034c061800f037601d200fc08d018900760008009000a00e42f680212be61ed4394801d151e008c016801f0c96197430b805902ae2db2016c93b169a18443098b6d006e) (ReplayFast.packedGroup 0 0x12093c00280130002184404c939f169e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38701 : (runProg 6 (evenMask 217) (s38701,get4 s38701 0) p38701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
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
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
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
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h80 h84 h86 h90 h91 h100 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38701 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7738 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4628,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1857 100),Z5541,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2758 117),Z6745,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u7 Z1996 7),(R Z5763 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6942 u44 44) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4087 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),Z6054,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3260 u125 125),(R Z7130 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z574,Z4379,Z574,Z574⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5418 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6438,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3471,(R (R Z7413 u28 28) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7763 u28 28) u44 44),(R u65 Z24 65)⟩,⟨Z774,(R (R Z4733 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1894 u53 53),(R Z5599 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2842,(R (R Z6844 u28 28) u44 44),Z2842,Z2842⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z4957 u91 91) u107 107),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u100 Z2057 100),(R Z5800 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6987,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4137 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,(R (R Z5110 u20 20) u84 84),Z1473,Z1473⟩,⟨Z2408,Z6162,Z2408,Z2408⟩,⟨Z3325,(R Z7189 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4431 u106 106),Z599,Z599⟩,⟨(R u1 Z1669 1),(R Z5441 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2579,(R Z6542 u28 28),Z2579,Z2579⟩,⟨Z3522,(R Z7471 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7845 u44 44),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4763 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u56 Z2888 56),Z6887,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3998,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z4982 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5842,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3118,Z7024,Z3118,Z3118⟩⟩,⟨⟨Z462,(R (R Z4170 u20 20) u84 84),Z462,Z462⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5142 u20 20) u84 84),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2441,Z6286,Z2441,Z2441⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z646,Z4529,Z646,Z646⟩,⟨(R Z1735 u36 36),(R (R Z5472 u91 91) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2625,(R Z6614 u44 44),Z2625,Z2625⟩,⟨Z3579,(R Z7592 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨Z935,(R Z4862 u106 106),Z935,Z935⟩,⟨Z1965,Z5727,Z1965,Z1965⟩,⟨(R u57 Z2944 57),Z6908,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4043,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5019 u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2287,(R Z5990 u28 28),Z2287,Z2287⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7059,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z514,(R Z4326 u91 91),Z514,Z514⟩,⟨Z1583,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1583,Z1583⟩,⟨Z2482,Z6374,Z2482,Z2482⟩,⟨Z3428,(R (R Z7297 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z685,(R Z4586 u106 106),Z685,Z685⟩,⟨(R u100 Z1792 100),(R Z5498 u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2660,Z6686,Z2660,Z2660⟩,⟨Z3620,(R (R Z7648 u28 28) u44 44),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R (R Z7744 u28 28) u44 44),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4649,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1861 100),(R Z5545 u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6760 u44 44),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2012 71),(R Z5772 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6964,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4099,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z6082,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3293 126),(R Z7134 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z581,(R Z4386 u107 107),Z581,Z581⟩,⟨Z1641,(R Z5423 u91 91),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z6478 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3489,(R Z7420 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7768 u28 28),(R u65 Z28 65)⟩,⟨Z780,Z4746,Z780,Z780⟩,⟨(R u117 Z1900 117),Z5603,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),(R Z6852 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z288,Z3919,Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z4961 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),(R Z5806 u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6998 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4146 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1487,Z1487⟩,⟨Z2415,Z6183,Z2415,Z2415⟩,⟨Z3335,(R Z7217 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z623,Z4439,Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5456 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6558 u28 28),Z2596,Z2596⟩,⟨Z3547,(R Z7491 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,Z7852,(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4802 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u46 46),Z5652,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2897 56),(R Z6891 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4012 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z4989,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5879,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3123,(R Z7032 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4182 u20 20) u84 84),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1557,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1557,Z1557⟩,⟨(R Z2450 u107 107),(R Z6318 u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3382,Z7262,Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R Z4554 u106 106) u107 107),Z652,Z652⟩,⟨(R u100 Z1750 100),(R (R Z5476 u91 91) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2635,(R Z6638 u44 44),Z2635,Z2635⟩,⟨Z3594,(R Z7596 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z4868 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1974 u118 118),Z5736,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6916,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4052 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨(R Z3233 u64 64),(R Z7073 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4334 u91 91) u107 107),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1595,(R (R Z5170 u20 20) u84 84),Z1595,Z1595⟩,⟨Z2491,Z6394,Z2491,Z2491⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z4592 u107 107),Z696,Z696⟩,⟨(R u100 Z1845 100),Z5510,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2664,Z6702,Z2664,Z2664⟩,⟨Z3641,(R Z7692 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7752 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4671,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1865 100),(R Z5557 u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6808 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1107 86),(R (R Z4915 u20 20) u84 84),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u71 Z2019 71),(R Z5781 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6970,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5101 u20 20) u84 84) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2390 126),Z6103,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3306 126),(R Z7148 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z588,Z4394,Z588,Z588⟩,⟨Z1654,(R Z5430 u91 91),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6506,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,(R (R Z7448 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R Z7792 u44 44),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z4754 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),(R Z5612 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2868,Z6876,Z2868,Z2868⟩⟩,⟨⟨(R u86 Z292 86),Z3975,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1141 7),Z4968,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨Z3104,Z7006,Z3104,Z3104⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1497 u125 125),(R (R Z5121 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2425,Z6199,Z2425,Z2425⟩,⟨Z3351,Z7225,Z3351,Z3351⟩⟩,⟨⟨Z629,Z4462,Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z5462 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6570,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3564,(R Z7561 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z873 26),(R Z4806 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1950 u46 46),(R Z5715 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6895,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5004,Z1182,Z1182⟩,⟨Z2204,Z5947,Z2204,Z2204⟩,⟨(R u62 Z3181 62),(R Z7038 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4187 u20 20) u84 84),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1566,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1566,Z1566⟩,⟨Z2454,(R (R Z6334 u44 44) u80 80),Z2454,Z2454⟩,⟨Z3388,(R Z7279 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4559 u106 106),Z663,Z663⟩,⟨(R Z1763 u106 106),(R Z5482 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z6654,Z2645,Z2645⟩,⟨Z3610,(R Z7614 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4876,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R (R Z5753 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6923,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4070,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5037,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2320 u46 46),(R Z6015 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3245,(R Z7085 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4339 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1603,(R (R Z5176 u20 20) u84 84),Z1603,Z1603⟩,⟨(R Z2503 u80 80),(R Z6410 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3451,Z7348,Z3451,Z3451⟩⟩,⟨⟨(R Z702 u80 80),(R Z4599 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1849 100),Z5514,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2671 56),Z6725,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3647,(R Z7701 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7759 u28 28) u44 44),(R u65 Z20 65)⟩,⟨(R Z754 u80 80),Z4691,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1869 100),Z5572,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2830 56),(R Z6839 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1116 86),(R Z4952 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2030,(R Z5790 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6979,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1469 u30 30),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,(R Z6130 u28 28),Z2402,Z2402⟩,⟨Z3319,(R Z7167 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z595 u80 80),Z4418,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1658 u80 80),(R Z5435 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2567,Z6526,Z2567,Z2567⟩,⟨Z3506,(R (R Z7452 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7828 u44 44),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,Z5626,Z1924,Z1924⟩,⟨(R u56 Z2881 56),Z6882,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3980 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z4973,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3114,Z7019,Z3114,Z3114⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4163 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2430,(R Z6219 u44 44),Z2430,Z2430⟩,⟨Z3357,(R Z7250 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z637,(R Z4518 u107 107),Z637,Z637⟩,⟨Z1712,(R (R Z5466 u91 91) u106 106),Z1712,Z1712⟩,⟨Z2617,Z6590,Z2617,Z2617⟩,⟨Z3570,(R Z7588 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z909 86),(R Z4849 u106 106),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1955,(R Z5723 u107 107),Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6899,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4023,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u86 Z1210 86),(R (R Z5012 u106 106) u107 107),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2212 u44 44),(R Z5971 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3203 126),Z7046,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z503,(R Z4316 u91 91),Z503,Z503⟩,⟨Z1577,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1577,Z1577⟩,⟨(R (R Z2478 u46 46) u64 64),Z6350,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3422,(R Z7288 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4581 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1787 u36 36),(R Z5492 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z6674 u44 44),Z2652,Z2652⟩,⟨Z3615,(R Z7628 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1044 u22 22),Z4888,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1990 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4082 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5046,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,Z6030,Z2332,Z2332⟩,⟨Z3256,Z7104,Z3256,Z3256⟩⟩,⟨⟨Z551,(R Z4362 u91 91),Z551,Z551⟩,⟨Z1614,(R (R Z5182 u20 20) u84 84),Z1614,Z1614⟩,⟨Z2507,Z6426,Z2507,Z2507⟩,⟨Z3456,Z7383,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z4618 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1853 100),(R Z5533 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2700 100),Z6740,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3663,(R Z7734 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7739 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4642,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1858 100),(R (R Z5542 u106 106) u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2761 117),Z6751,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u100 Z182 100),Z3864,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1054 86),(R (R Z4907 u20 20) u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u7 Z1997 7),(R Z5766 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),Z6058,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3261 u125 125),(R Z7131 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z575,(R Z4382 u106 106),Z575,Z575⟩,⟨Z1633,(R Z5420 u91 91),Z1633,Z1633⟩,⟨(R u57 Z2522 57),Z6442,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3472,(R Z7416 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7764 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z777,(R Z4736 u91 91),Z777,Z777⟩,⟨(R Z1895 u53 53),Z5600,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2843,(R Z6845 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z270 u22 22),Z3895,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4958 u91 91),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2058,(R Z5801 u107 107),Z2058,Z2058⟩,⟨Z3071,(R Z6993 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4138 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R (R Z5113 u20 20) u84 84),Z1479,Z1479⟩,⟨Z2409,Z6166,Z2409,Z2409⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z4434 u107 107),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5442 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),(R Z6550 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3524,(R Z7481 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,Z7847,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4766 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1936,Z5637,Z1936,Z1936⟩,⟨(R u56 Z2890 56),Z6888,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4007,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z4983,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5852,Z2145,Z2145⟩,⟨Z3119,Z7025,Z3119,Z3119⟩⟩,⟨⟨Z467,(R (R Z4171 u20 20) u84 84),Z467,Z467⟩,⟨Z1553,(R (R Z5143 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2443,(R Z6299 u80 80),Z2443,Z2443⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z647,Z4531,Z647,Z647⟩,⟨(R Z1736 u36 36),(R (R Z5473 u91 91) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2629,Z6622,Z2629,Z2629⟩,⟨Z3589,(R (R Z7593 u28 28) u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z938 u20 20),(R Z4863 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4046,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5020 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z2288 100),(R Z5991 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3211,Z7062,Z3211,Z3211⟩⟩,⟨⟨Z515,(R (R Z4330 u91 91) u106 106),Z515,Z515⟩,⟨Z1588,(R (R Z5165 u20 20) u84 84),Z1588,Z1588⟩,⟨Z2485,Z6382,Z2485,Z2485⟩,⟨Z3430,(R Z7298 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z686,(R Z4587 u106 106),Z686,Z686⟩,⟨(R u100 Z1794 100),(R Z5501 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2661,(R Z6690 u44 44),Z2661,Z2661⟩,⟨Z3632,(R Z7649 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7746 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4651,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1862 100),(R Z5546 u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6780 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2013 71),(R Z5774 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),(R Z6086 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3294 126),(R Z7135 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z582,(R Z4387 u107 107),Z582,Z582⟩,⟨Z1643,(R Z5424 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z6486,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3491,(R (R Z7444 u28 28) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7778 u44 44),(R u65 Z29 65)⟩,⟨Z782,Z4749,Z782,Z782⟩,⟨Z1902,Z5606,Z1902,Z1902⟩,⟨(R u117 Z2864 117),Z6853,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u86 Z289 86),(R Z3939 u107 107),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1135 7),(R Z4964 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z5809 u107 107),Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6999 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4147 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1490,Z1490⟩,⟨Z2418,Z6190,Z2418,Z2418⟩,⟨Z3337,Z7222,Z3337,Z3337⟩⟩,⟨⟨Z625,Z4443,Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5457 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6559 u28 28),Z2602,Z2602⟩,⟨Z3548,(R Z7497 u44 44),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z4803 u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1947,(R Z5709 u106 106),Z1947,Z1947⟩,⟨(R (R u56 Z2899 56) u64 64),Z6892,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4014 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z4990,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5911,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7035,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4183 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1558,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1558,Z1558⟩,⟨Z2451,(R Z6322 u80 80),Z2451,Z2451⟩,⟨Z3384,(R Z7268 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z4555 u106 106) u107 107),Z653,Z653⟩,⟨(R u100 Z1751 100),(R (R Z5479 u91 91) u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2642,Z6642,Z2642,Z2642⟩,⟨Z3595,(R Z7601 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4869 u107 107),Z943,Z943⟩,⟨(R Z1975 u118 118),Z5738,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R Z4062 u91 91),Z334,Z334⟩,⟨(R u57 Z1250 57),Z5031,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2316 u46 46),Z6006,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7075 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4335 u91 91) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1600 u91 91),(R (R Z5171 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2497,Z6398,Z2497,Z2497⟩,⟨Z3445,Z7335,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R Z4595 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 Z1846 100),(R Z5511 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2665,Z6710,Z2665,Z2665⟩,⟨Z3642,(R (R Z7693 u28 28) u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7753 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4686,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1866 100),(R Z5558 u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6811,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1108 86),(R (R Z4916 u20 20) u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u71 Z2021 71),(R Z5782 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6973,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4119,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6118,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3315 u120 120),Z7149,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z592,Z4399,Z592,Z592⟩,⟨(R Z1655 u80 80),(R Z5432 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,Z6510,Z2560,Z2560⟩,⟨Z3501,(R (R (R Z7449 u28 28) u44 44) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z7812 u44 44),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R Z4755 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),(R Z5615 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,(R Z6878 u44 44),Z2869,Z2869⟩⟩,⟨⟨(R u86 Z293 86),Z3976,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1143 7),(R Z4969 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1498 u125 125),(R (R Z5122 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2426,Z6206,Z2426,Z2426⟩,⟨Z3352,(R Z7244 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z631,Z4466,Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z5463 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u118 118),Z6574,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3566,(R Z7568 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z884 26),(R Z4808 u91 91),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1951,(R Z5716 u106 106),Z1951,Z1951⟩,⟨(R (R u56 Z2904 56) u64 64),Z6896,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1191 56),Z5006,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7040,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4188 u20 20) u84 84),Z493,Z493⟩,⟨Z1571,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1571,Z1571⟩,⟨Z2463,(R (R Z6335 u44 44) u80 80),Z2463,Z2463⟩,⟨Z3390,(R Z7283 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z674 u46 46),(R Z4566 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1765,(R Z5483 u91 91),Z1765,Z1765⟩,⟨Z2646,(R Z6658 u44 44),Z2646,Z2646⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4877,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4071,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u26 Z1296 26),Z5040,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2323,Z6018,Z2323,Z2323⟩,⟨Z3246,(R Z7097 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z546,(R Z4343 u91 91),Z546,Z546⟩,⟨(R Z1604 u91 91),(R (R Z5177 u20 20) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2504 u80 80),(R Z6411 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3452,(R Z7353 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z703,(R Z4602 u107 107),Z703,Z703⟩,⟨(R u100 Z1850 100),Z5515,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2677 56),Z6726,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3649,Z7703,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7760 u28 28),(R u65 Z21 65)⟩,⟨Z768,Z4702,Z768,Z768⟩,⟨(R u100 Z1870 100),Z5576,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2832 56),(R Z6840 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u86 Z1119 86),(R Z4953 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u56 Z2038 56),(R Z5791 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3045 121),Z6980,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4134 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R (R Z5107 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z6142,Z2404,Z2404⟩,⟨Z3321,(R Z7168 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z596,Z4419,Z596,Z596⟩,⟨(R u1 Z1663 1),(R Z5436 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6530,Z2570,Z2570⟩,⟨Z3517,(R (R Z7457 u44 44) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7830,(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R (R Z4760 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1925,Z5627,Z1925,Z1925⟩,⟨(R u56 Z2882 56),Z6884,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z4977,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z5827,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3115,Z7020,Z3115,Z3115⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4164 u20 20) u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u126 Z1536 126),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2431,Z6226,Z2431,Z2431⟩,⟨Z3359,(R Z7251 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4519 u107 107),Z638,Z638⟩,⟨Z1718,(R (R Z5467 u91 91) u106 106),Z1718,Z1718⟩,⟨Z2619,Z6594,Z2619,Z2619⟩,⟨Z3572,(R Z7589 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4851,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z5724 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4026,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 Z1222 86),(R Z5013 u106 106),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2213 u44 44),Z5974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3205 126),(R Z7049 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z506,(R Z4318 u91 91),Z506,Z506⟩,⟨Z1578,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1578,Z1578⟩,⟨(R (R Z2479 u44 44) u64 64),Z6358,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3424,(R Z7289 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4582 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1788 u36 36),(R Z5493 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R Z6675 u44 44),Z2656,Z2656⟩,⟨Z3616,Z7630,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3860,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1046 u22 22) u53 53),Z4889,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4083 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5050,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6031,Z2334,Z2334⟩,⟨Z3257,(R Z7118 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z557,(R Z4366 u91 91),Z557,Z557⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5185 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6430,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,Z7390,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R Z4619 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1854 100),Z5534,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2706 100),Z6741,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3665,(R Z7735 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z7740 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4646,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1859 100),(R Z5543 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2764 117),(R Z6754 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4908 u20 20) u84 84),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u71 Z2007 71),(R Z5767 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6959,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4093,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6062 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3263 u125 125),(R Z7132 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z576,(R Z4383 u106 106),Z576,Z576⟩,⟨Z1634,(R (R Z5421 u91 91) u106 106),Z1634,Z1634⟩,⟨(R u121 Z2535 121),Z6446,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3475,(R Z7418 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7765 u28 28) u44 44),(R u65 Z26 65)⟩,⟨Z778,Z4738,Z778,Z778⟩,⟨(R Z1897 u53 53),Z5601,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),(R Z6846 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z271 u22 22),Z3899,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z4959 u91 91),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u100 Z2061 100),(R Z5802 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4140 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5114 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2411,(R Z6174 u80 80),Z2411,Z2411⟩,⟨Z3328,(R (R Z7198 u44 44) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4435 u107 107),Z620,Z620⟩,⟨(R u1 Z1675 1),(R (R Z5454 u91 91) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u58 58),(R (R Z6554 u28 28) u44 44),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3545,(R (R Z7483 u44 44) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7849 u44 44),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z4767 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u56 Z2891 56),Z6889,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4010 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z4985,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5862,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3120,Z7026,Z3120,Z3120⟩⟩,⟨⟨Z477,(R (R Z4172 u20 20) u84 84),Z477,Z477⟩,⟨Z1554,(R (R Z5146 u20 20) u84 84),Z1554,Z1554⟩,⟨(R Z2448 u107 107),(R Z6306 u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z649,Z4547,Z649,Z649⟩,⟨(R u100 Z1741 100),(R (R Z5474 u91 91) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2632,Z6626,Z2632,Z2632⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z4866 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u118 118),Z5731,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),(R Z6913 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4050 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5023 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2291 u106 106) u107 107),Z5994,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3231,(R Z7064 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z519,(R (R Z4331 u91 91) u106 106),Z519,Z519⟩,⟨Z1589,(R (R Z5166 u20 20) u84 84),Z1589,Z1589⟩,⟨Z2486,(R Z6386 u44 44),Z2486,Z2486⟩,⟨Z3433,(R Z7301 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z687,(R Z4590 u107 107),Z687,Z687⟩,⟨(R u100 Z1797 100),(R Z5502 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2662,(R Z6694 u44 44),Z2662,Z2662⟩,⟨Z3633,(R Z7650 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R (R Z7750 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1863 100),(R Z5549 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6783 u28 28) u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1103 86),(R (R Z4913 u20 20) u84 84),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u71 Z2016 71),(R Z5777 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6968,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4115,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2384 126),Z6094,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z586,Z4390,Z586,Z586⟩,⟨Z1650,(R Z5425 u91 91),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R (R Z7445 u28 28) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R Z7787 u44 44),(R u65 Z30 65)⟩,⟨Z783,Z4750,Z783,Z783⟩,⟨(R u117 Z1903 117),(R Z5609 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2865 117),Z6866,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u86 Z290 86),Z3967,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1137 7),(R Z4965 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z5810 u107 107),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3102,Z7002,Z3102,Z3102⟩⟩,⟨⟨Z436,(R (R Z4148 u20 20) u84 84),Z436,Z436⟩,⟨(R Z1495 u125 125),(R (R Z5119 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2420,(R Z6194 u28 28),Z2420,Z2420⟩,⟨Z3339,(R Z7223 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z626,Z4446,Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5458 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),(R Z6562 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3550,(R (R Z7527 u28 28) u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R (R Z4804 u91 91) u107 107),Z859,Z859⟩,⟨(R Z1948 u46 46),(R Z5711 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6893,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4015 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5002 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z5915 u28 28),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7036,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4184 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1559,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1559,Z1559⟩,⟨(R Z2452 u107 107),(R Z6330 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3385,(R Z7274 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R Z4556 u106 106) u107 107),Z654,Z654⟩,⟨(R u100 Z1754 100),(R (R Z5480 u91 91) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2643,Z6646,Z2643,Z2643⟩,⟨Z3596,Z7602,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4871 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1976 u118 118),Z5741,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4063 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z6010,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7076 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4336 u91 91) u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1601 u91 91),(R (R Z5172 u20 20) u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2501,Z6402,Z2501,Z2501⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),(R Z4596 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 Z1847 100),(R Z5512 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2666,Z6713,Z2666,Z2666⟩,⟨Z3644,(R Z7695 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4688,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1867 100),Z5560,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2789 62),(R Z6814 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1113 86),(R (R Z4919 u20 20) u84 84),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u71 Z2022 71),(R Z5788 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6975,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,(R (R Z5104 u20 20) u84 84),Z1447,Z1447⟩,⟨(R Z2396 u106 106),Z6122,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩,⟨⟨(R Z593 u80 80),Z4414,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z5433 u91 91) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2564,Z6514,Z2564,Z2564⟩,⟨Z3503,(R (R Z7450 u28 28) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R Z7823 u44 44),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z4757 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1914 117),(R Z5624 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2876 u120 120),(R Z6879 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z295,(R (R Z3978 u20 20) u84 84),Z295,Z295⟩,⟨(R u7 Z1145 7),Z4971,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3106,Z7013,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4158 u20 20) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1499 u125 125),(R (R Z5125 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2427,Z6214,Z2427,Z2427⟩,⟨Z3353,(R Z7248 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z632,Z4467,Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6582,Z2613,Z2613⟩,⟨Z3568,(R Z7578 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4812 u91 91),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1952,(R Z5717 u107 107),Z1952,Z1952⟩,⟨(R u57 Z2938 57),(R Z6897 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4020,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),Z5007,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2209,Z5963,Z2209,Z2209⟩,⟨(R u126 Z3200 126),Z7041,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z497,(R Z4314 u91 91),Z497,Z497⟩,⟨Z1574,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1574,Z1574⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6338 u80 80),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3413,Z7285,Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4567 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1779,(R Z5486 u91 91),Z1779,Z1779⟩,⟨Z2649,Z6666,Z2649,Z2649⟩,⟨Z3613,(R Z7623 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R Z969 u91 91),Z4878,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6928 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4078,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5041,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6022,Z2325,Z2325⟩,⟨Z3254,Z7100,Z3254,Z3254⟩⟩,⟨⟨Z547,(R Z4347 u91 91),Z547,Z547⟩,⟨(R Z1605 u91 91),(R (R Z5178 u20 20) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2505 u80 80),Z6418,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3454,(R Z7357 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z704 u80 80),(R Z4614 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1851 100),Z5519,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2694,Z6731,Z2694,Z2694⟩,⟨Z3651,(R Z7727 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7761 u28 28),(R u65 Z22 65)⟩,⟨Z770,Z4706,Z770,Z770⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u56 Z2833 56),(R Z6841 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z4955 u91 91),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u56 Z2044 56),(R Z5794 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3046 121),Z6981,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4135 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R (R Z5108 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z6150,Z2406,Z2406⟩,⟨Z3322,Z7175,Z3322,Z3322⟩⟩,⟨⟨(R Z597 u80 80),Z4427,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5437 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,(R Z6534 u28 28),Z2572,Z2572⟩,⟨Z3519,(R Z7460 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7831,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z4761 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨(R u56 Z2884 56),Z6885,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z307 7),Z3994,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),Z4978,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5837,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3116,Z7021,Z3116,Z3116⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4166 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5140 u20 20) u84 84),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2435,Z6231,Z2435,Z2435⟩,⟨Z3372,(R Z7252 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z641,Z4523,Z641,Z641⟩,⟨Z1729,(R (R Z5468 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2620,Z6602,Z2620,Z2620⟩,⟨Z3574,(R Z7590 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4853,Z917,Z917⟩,⟨Z1959,Z5725,Z1959,Z1959⟩,⟨(R u57 Z2942 57),Z6901,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4030,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5015 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),Z5978,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3206 126),Z7055,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z509,(R Z4319 u91 91),Z509,Z509⟩,⟨Z1581,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6362 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3425,(R Z7294 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4583 u106 106),Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z5494 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z6678,Z2657,Z2657⟩,⟨Z3618,Z7631,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3861,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1049 u53 53),Z4892,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R Z5761 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6937 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4084 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1353,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1353,Z1353⟩,⟨Z2336,(R Z6042 u80 80),Z2336,Z2336⟩,⟨(R Z3258 u125 125),(R Z7128 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4370,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5186 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z6434 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3469,Z7391,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z4623,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1855 100),Z5536,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6743,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3670,(R Z7736 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z7742 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4647,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1860 100),(R Z5544 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6757,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4910 u20 20) u84 84),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u71 Z2010 71),(R Z5768 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4095,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1439,Z1439⟩,⟨(R Z2346 u125 125),Z6074,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3291 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z580,(R Z4384 u106 106),Z580,Z580⟩,⟨Z1637,(R (R Z5422 u91 91) u107 107),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,(R (R Z7419 u44 44) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7766 u28 28),(R u65 Z27 65)⟩,⟨Z779,Z4745,Z779,Z779⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨(R u117 Z2862 117),(R Z6847 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z3903 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1129,(R Z4960 u91 91),Z1129,Z1129⟩,⟨(R u100 Z2067 100),(R Z5805 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4145 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R (R Z5116 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2413,Z6182,Z2413,Z2413⟩,⟨Z3333,(R Z7211 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5455 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),(R (R Z6555 u28 28) u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3546,(R (R Z7484 u44 44) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R Z7851 u44 44),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4800 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1940,Z5642,Z1940,Z1940⟩,⟨(R u56 Z2894 56),Z6890,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4011 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z4986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5875,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3121,(R Z7031 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4181 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1555,(R (R Z5147 u20 20) u84 84),Z1555,Z1555⟩,⟨(R Z2449 u107 107),(R (R Z6310 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3380,(R Z7261 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z651,Z4551,Z651,Z651⟩,⟨Z1744,(R (R Z5475 u91 91) u107 107),Z1744,Z1744⟩,⟨Z2634,Z6634,Z2634,Z2634⟩,⟨Z3593,(R Z7595 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R Z4867 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1973 u118 118),Z5732,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z6914,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4051 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5024 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z520,(R (R Z4332 u91 91) u106 106),Z520,Z520⟩,⟨Z1594,(R (R Z5167 u20 20) u84 84),Z1594,Z1594⟩,⟨Z2488,(R Z6387 u44 44),Z2488,Z2488⟩,⟨Z3441,(R (R Z7303 u44 44) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z695,(R Z4591 u107 107),Z695,Z695⟩,⟨(R Z1817 u107 107),(R Z5508 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,(R Z6698 u44 44),Z2663,Z2663⟩,⟨Z3635,(R Z7688 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7751 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4670,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1864 100),(R Z5553 u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6789 u44 44) u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1105 86),(R (R Z4914 u20 20) u84 84),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u71 Z2018 71),(R Z5778 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6969,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2388 126),Z6098,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3303 126),(R Z7141 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z587,Z4391,Z587,Z587⟩,⟨(R Z1653 u80 80),(R Z5429 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6502,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R (R Z7446 u28 28) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R Z7791 u44 44),(R u65 Z31 65)⟩,⟨Z811,(R (R (R Z4753 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨(R u117 Z1905 117),(R Z5611 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2866 117),(R Z6874 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z291,Z3974,Z291,Z291⟩,⟨(R u7 Z1139 7),Z4966,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),(R Z5816 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3103,Z7003,Z3103,Z3103⟩⟩,⟨⟨Z440,(R (R (R Z4150 u20 20) u84 84) u106 106),Z440,Z440⟩,⟨(R Z1496 u125 125),(R (R Z5120 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,Z6198,Z2423,Z2423⟩,⟨Z3341,Z7224,Z3341,Z3341⟩⟩,⟨⟨Z628,Z4447,Z628,Z628⟩,⟨(R u65 Z1698 65),(R Z5459 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u118 118),(R Z6566 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3563,(R Z7529 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z4805 u91 91),Z864,Z864⟩,⟨(R Z1949 u46 46),(R Z5712 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6894,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4016 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5003 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,(R Z5939 u44 44),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7037,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4186 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1560,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1560,Z1560⟩,⟨(R Z2453 u107 107),(R Z6331 u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4558 u106 106),Z657,Z657⟩,⟨Z1757,(R Z5481 u91 91),Z1757,Z1757⟩,⟨Z2644,Z6650,Z2644,Z2644⟩,⟨Z3609,(R Z7608 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z4875 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4067,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5036,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),(R Z6014 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3242,(R (R Z7078 u44 44) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4338 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1602 u91 91),(R (R Z5173 u20 20) u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2502 u80 80),Z6406,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3449,Z7340,Z3449,Z3449⟩⟩,⟨⟨(R Z701 u80 80),(R Z4598 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u100 Z1848 100),Z5513,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2667 56),Z6723,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R Z7757 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),Z4690,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1868 100),Z5571,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2825,Z6815,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1114 86),(R (R Z4920 u20 20) u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u71 Z2023 71),(R Z5789 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1461,Z1461⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R Z594 u80 80),Z4415,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z5434 u91 91) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2566,(R Z6518 u44 44),Z2566,Z2566⟩,⟨Z3505,(R (R Z7451 u28 28) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7827 u44 44),Z35⟩,⟨(R u1 Z825 1),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u56 Z2879 56),(R Z6880 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3979 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z4972,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z7016,Z3107,Z3107⟩⟩,⟨⟨Z453,(R (R Z4162 u20 20) u84 84),Z453,Z453⟩,⟨(R u126 Z1530 126),(R (R Z5126 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R Z6218 u44 44),Z2429,Z2429⟩,⟨Z3355,(R Z7249 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z635,(R Z4515 u106 106),Z635,Z635⟩,⟨(R u65 Z1704 65),(R (R Z5465 u91 91) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2616,(R Z6586 u44 44),Z2616,Z2616⟩,⟨Z3569,(R Z7584 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z897 86),(R Z4828 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1954,(R Z5719 u107 107),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4022,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5010,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2210 u44 44),(R Z5970 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3202 126),(R Z7043 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z499,(R Z4315 u91 91),Z499,Z499⟩,⟨Z1576,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1576,Z1576⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6342 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R Z7287 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4570 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1782,(R Z5488 u91 91),Z1782,Z1782⟩,⟨Z2651,Z6670,Z2651,Z2651⟩,⟨Z3614,(R Z7627 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z4884,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6929,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5042,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,Z6026,Z2330,Z2330⟩,⟨Z3255,(R Z7103 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z548,(R Z4350 u91 91),Z548,Z548⟩,⟨Z1606,(R (R Z5181 u20 20) u84 84),Z1606,Z1606⟩,⟨(R Z2506 u80 80),Z6422,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3455,Z7365,Z3455,Z3455⟩⟩,⟨⟨Z705,(R Z4615 u107 107),Z705,Z705⟩,⟨(R u100 Z1852 100),(R Z5532 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2695 100),(R Z6738 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3661,(R Z7728 u44 44),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7762 u28 28),(R u65 Z23 65)⟩,⟨Z771,Z4730,Z771,Z771⟩,⟨Z1893,(R Z5598 u106 106),Z1893,Z1893⟩,⟨(R u56 Z2834 56),(R Z6843 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z268 u22 22),Z3885,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z4956 u91 91) u106 106),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z2052 u36 36),(R Z5796 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3055 121),Z6986,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4136 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R (R Z5109 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,(R Z6154 u44 44),Z2407,Z2407⟩,⟨Z3323,Z7176,Z3323,Z3323⟩⟩,⟨⟨(R Z598 u80 80),(R Z4430 u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u1 Z1668 1),(R Z5438 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,⟨Z3521,(R (R Z7470 u44 44) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7843 u44 44),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z4762 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1930,Z5632,Z1930,Z1930⟩,⟨(R u56 Z2885 56),(R Z6886 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3995,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z4981 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,(R Z7023 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4168 u20 20) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u126 Z1542 126),(R (R Z5141 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2437,(R Z6278 u44 44),Z2437,Z2437⟩,⟨Z3373,(R (R Z7253 u28 28) u44 44),Z3373,Z3373⟩⟩,⟨⟨Z644,Z4527,Z644,Z644⟩,⟨(R Z1734 u36 36),(R (R Z5471 u91 91) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,⟨Z3575,(R Z7591 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4854,Z932,Z932⟩,⟨Z1963,Z5726,Z1963,Z1963⟩,⟨(R u57 Z2943 57),Z6905,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5016 u106 106),Z1235,Z1235⟩,⟨(R u100 Z2286 100),Z5986,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3209 126),(R Z7058 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z512,(R Z4320 u91 91),Z512,Z512⟩,⟨Z1582,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1582,Z1582⟩,⟨Z2481,Z6370,Z2481,Z2481⟩,⟨Z3427,(R Z7295 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z684,(R Z4584 u106 106),Z684,Z684⟩,⟨Z1791,(R Z5497 u91 91),Z1791,Z1791⟩,⟨Z2658,Z6682,Z2658,Z2658⟩,⟨Z3619,(R Z7643 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3862,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1051 86),Z4897,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u7 Z1995 7),(R Z5762 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6940 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4086 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1358,Z1358⟩,⟨Z2339,Z6050,Z2339,Z2339⟩,⟨(R Z3259 u125 125),(R Z7129 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4371,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5192 u20 20) u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6435 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3470,(R Z7393 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1856 100),Z5540,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2757 117),(R Z6744 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3671,(R (R Z7737 u28 28) u44 44),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38701 ok38701)
