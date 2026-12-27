import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s9940 : Store4 := (node (node (node (node (node (lf 548899) (lf 2105595) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 2031736) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 1130507971483648042) (lf 4362592315) (lf 4362592315)) (lf 991329)) (node (node (lf 147339658526733) (lf 3162371) (lf 147339658526733) (lf 147339658526733)) (node (lf 11678310562) (lf 1130507969201946632) (lf 11678310562) (lf 11678310562)) (node (lf 1597507) (lf 16846274744) (lf 1597507) (lf 1597507)) (lf 6913040483)) (node (node (lf 9731940489) (lf 3211553) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 138004682424342) (lf 3288719399) (lf 3288719399)) (node (lf 57729259986953) (lf 1130525565817438282) (lf 57729259986953) (lf 57729259986953)) (lf 136904835916005)) (node (node (lf 1270064576834289691) (lf 105564659515436) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11215908654132681342992) (lf 138001997414432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5369339916) (lf 2056437))) (node (node (node (lf 1335443) (lf 2105589) (lf 1335443) (lf 1335443)) (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 1130517867088445482) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1843421)) (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 102266259734699) (lf 1130496974353940492) (lf 102266259734699) (lf 102266259734699)) (node (lf 13624729795) (lf 1130517868430622782) (lf 13624729795) (lf 13624729795)) (lf 6980149346)) (node (node (lf 14026940553) (lf 3309863) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1130507970409906202) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614601) (lf 138004683014238) (lf 114912455614601) (lf 114912455614601)) (lf 802890)) (node (node (lf 12617728140) (lf 126455380754476) (lf 12617728140) (lf 12617728140)) (node (lf 4228177943) (lf 134705744511008) (lf 4228177943) (lf 4228177943)) (lf 8707854109071898083468) (lf 2040053))) (node (node (node (lf 13221568645) (lf 1941725) (lf 13221568645) (lf 13221568645)) (node (lf 1297071879269629968) (lf 123158724870216) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1144019871287591070) (lf 1130507971886301232) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 139652943790238)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 1130496975025029142) (lf 3288703019) (lf 3288703019)) (node (lf 1468229558850871362) (lf 138002669535312) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1892455)) (node (node (lf 10604437650) (lf 3244351) (lf 10604437650) (lf 10604437650)) (node (lf 11745452199) (lf 1130525562596212762) (lf 11745452199) (lf 11745452199)) (lf 128107132035209) (lf 15906480301)) (node (node (lf 14765490316) (lf 1572928) (lf 14765490316) (lf 14765490316)) (node (lf 9224227824150619963546) (lf 1130507971215212582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 5302214727) (lf 17114800375))) (node (node (node (lf 145140366835721) (lf 8523792446) (lf 145140366835721) (lf 145140366835721)) (node (lf 2886000675) (lf 1130485978969063432) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 1130525564072607792) (lf 106115691389105) (lf 106115691389105)) (lf 140752589668572)) (node (node (lf 5435957257) (lf 3227927) (lf 5435957257) (lf 5435957257)) (node (lf 1062952877965025450) (lf 1130512368188047382) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15436669122) (lf 1130514570432561222) (lf 15436669122) (lf 15436669122)) (lf 9076870068535266394278)) (node (node (lf 1507464) (lf 3285391) (lf 1507464) (lf 1507464)) (node (lf 16040452263) (lf 138000520839200) (lf 16040452263) (lf 16040452263)) (lf 119860459299010) (lf 852048)) (node (node (lf 4228128799) (lf 123158993305676) (lf 4228128799) (lf 4228128799)) (node (lf 1548475) (lf 1130517866820010022) (lf 1548475) (lf 1548475)) (lf 5436448841) (lf 1153058410315284664)))) (node (node (node (node (lf 17314627618) (lf 2056429) (lf 17314627618) (lf 17314627618)) (node (lf 10671579287) (lf 2080894) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956091) (lf 138001864015914) (lf 69823350956091) (lf 69823350956091)) (lf 991305)) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 15436464295) (lf 1130525561388253192) (lf 15436464295) (lf 15436464295)) (node (lf 5033746499) (lf 138001864179774) (lf 5033746499) (lf 5033746499)) (lf 827491)) (node (node (lf 11879456909) (lf 3244321) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1130494776270176282) (lf 4228259887) (lf 4228259887)) (node (lf 57729796874249) (lf 138004682850378) (lf 57729796874249) (lf 57729796874249)) (lf 136904835915977)) (node (node (lf 1270064576834289691) (lf 1409068) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 864788446912544912) (lf 138002265882656) (lf 864788446912544912) (lf 864788446912544912)) (lf 114912724082885) (lf 2056439))) (node (node (node (lf 1597587) (lf 2105581) (lf 1597587) (lf 1597587)) (node (lf 14966579351) (lf 9371927876426256826426) (lf 14966579351) (lf 14966579351)) (node (lf 1144019871287689390) (lf 1130525563669954602) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1810637)) (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 102266125508770) (lf 1130500272888872972) (lf 102266125508770) (lf 102266125508770)) (node (lf 1630279) (lf 1130525565012131902) (lf 1630279) (lf 1630279)) (lf 1099008067021611234)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 138001863884826) (lf 11879702695) (lf 11879702695)) (node (lf 128107132035269) (lf 138004683096168) (lf 128107132035269) (lf 128107132035269)) (lf 802858)) (node (node (lf 14765211788) (lf 105565599039546) (lf 14765211788) (lf 14765211788)) (node (lf 16711688377) (lf 16846274592) (lf 16711688377) (lf 16711688377)) (lf 5436465227) (lf 2007269))) (node (node (node (lf 13221601413) (lf 1941693) (lf 13221601413) (lf 13221601413)) (node (lf 1297089471455674384) (lf 136352864600136) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1144019321196232862) (lf 1130512369932877872) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1843297)) (node (node (lf 1140957193) (lf 3260687) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 1130500273559961622) (lf 26941055131661) (lf 26941055131661)) (node (lf 13423403202) (lf 138003609059422) (lf 13423403202) (lf 13423403202)) (lf 131407277777095)) (node (node (lf 12416376969) (lf 3162439) (lf 12416376969) (lf 12416376969)) (node (lf 12819226795) (lf 138004682457114) (lf 12819226795) (lf 12819226795)) (lf 6107537483) (lf 17047609574)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 138001863983142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6375989323) (lf 8121139304))) (node (node (node (lf 109960827576452) (lf 17249067257) (lf 109960827576452) (lf 109960827576452)) (node (lf 11476983971) (lf 137997836353544) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231151800) (lf 138004682637360) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153045214564942032)) (node (node (lf 3288604689) (lf 3277079) (lf 3288604689) (lf 3288604689)) (node (lf 1062952877965025420) (lf 1130514567211335702) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1646665) (lf 1130525565549002822) (lf 1646665) (lf 1646665)) (lf 1908841)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 16040583343) (lf 138001460477984) (lf 16040583343) (lf 16040583343)) (lf 14631403723) (lf 852016)) (node (node (lf 4228112411) (lf 1785946) (lf 4228112411) (lf 4228112411)) (node (lf 1581245) (lf 1130525563401519142) (lf 1581245) (lf 1581245)) (lf 6510223433) (lf 2089211)))) (node (node (node (node (lf 1204357) (lf 2056413) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 7084387488397454164012) (lf 12819095707) (lf 12819095707)) (node (lf 8523358271) (lf 1130512369530224682) (lf 8523358271) (lf 8523358271)) (lf 52232909840411)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400875) (lf 138004682309640) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 1130512370872401982) (lf 13356277955) (lf 13356277955)) (lf 843875)) (node (node (lf 14026940557) (lf 3277089) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 1130496975293464602) (lf 4228243499) (lf 4228243499)) (node (lf 114912455614661) (lf 1103509466014089296) (lf 114912455614661) (lf 114912455614661)) (lf 136904835899593)) (node (node (lf 14698373275) (lf 123156845821996) (lf 14698373275) (lf 14698373275)) (node (lf 97318457409680) (lf 138002668584992) (lf 97318457409680) (lf 97318457409680)) (lf 114912724082829) (lf 2023603))) (node (node (node (lf 1597603) (lf 2007261) (lf 1597603) (lf 1597603)) (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (node (lf 1144019871287689374) (lf 1130531061228175402) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 69825364451407)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 102266259726498) (lf 1130507969470382092) (lf 102266259726498) (lf 102266259726498)) (node (lf 1468216364308684866) (lf 138004682752062) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1099005867797004484)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 1130512368456482842) (lf 12819243183) (lf 12819243183)) (lf 114912455598217) (lf 15906676941)) (node (node (lf 14765490330) (lf 119859250413626) (lf 14765490330) (lf 14765490330)) (node (lf 16644571321) (lf 1130496976098770982) (lf 16644571321) (lf 16644571321)) (lf 5436465223) (lf 991351))) (node (node (node (lf 17716871177) (lf 1810621) (lf 17716871177) (lf 17716871177)) (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1130514568956166192) (lf 1581121) (lf 1581121)) (lf 6510338081)) (node (node (lf 2214731785) (lf 3293455) (lf 2214731785) (lf 2214731785)) (node (lf 3288702989) (lf 1130507970141470742) (lf 3288702989) (lf 3288702989)) (node (lf 126457260597442) (lf 134705745264744) (lf 126457260597442) (lf 126457260597442)) (lf 131407143297191)) (node (node (lf 1228936) (lf 3227975) (lf 1228936) (lf 1228936)) (node (lf 16040452267) (lf 137999849668640) (lf 16040452267) (lf 16040452267)) (lf 6107553867) (lf 17047609518)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 1130512369261789222) (lf 12953559227) (lf 12953559227)) (lf 6375989319) (lf 141303956185273))) (node (node (node (lf 1155085) (lf 17249018081) (lf 1155085) (lf 1155085)) (node (lf 827437) (lf 1130494775062216712) (lf 827437) (lf 827437)) (node (lf 1153027620231151792) (lf 16443277496) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140752589652176)) (node (node (lf 5436088337) (lf 3195163) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 1130525562327777302) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 138004682817606) (lf 44535120453641) (lf 44535120453641)) (lf 7047274597)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450033) (lf 16443277344) (lf 1450033) (lf 1450033)) (lf 14631395522) (lf 6979977264)) (node (node (lf 6375596059) (lf 1835104) (lf 6375596059) (lf 6375596059)) (node (lf 1548461) (lf 138004682555430) (lf 1548461) (lf 1548461)) (lf 114912656949392) (lf 2056411)))) (node (node (node (node (lf 1335429) (lf 2056381) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8043645209526441345082) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 1130514568553513002) (lf 8523341883) (lf 8523341883)) (lf 1810651)) (node (node (lf 1216014783430770704) (lf 3318163) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 10994520702001000833058) (lf 137998104789004) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624713411) (lf 1130514569895690302) (lf 13624713411) (lf 13624713411)) (lf 15369789635)) (node (node (lf 11879456905) (lf 3227943) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1130500273828397082) (lf 4228243495) (lf 4228243495)) (node (lf 128107132035271) (lf 138004682899536) (lf 128107132035271) (lf 128107132035271)) (lf 136355080077512)) (node (node (lf 981886983952621714) (lf 125355869110316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105564995960976) (lf 138003608223776) (lf 105564995960976) (lf 105564995960976)) (lf 114912724033677) (lf 2056419))) (node (node (node (lf 9463472261) (lf 2007229) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 9371927879724791709760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 138004682588202) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139653010940122)) (node (node (lf 11678236816) (lf 3211535) (lf 11678236816) (lf 11678236816)) (node (lf 1417261) (lf 137998775877654) (lf 1417261) (lf 1417261)) (node (lf 12027736546106405347394) (lf 134704134651984) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1099008066820260036)) (node (node (lf 18656509975) (lf 3178801) (lf 18656509975) (lf 18656509975)) (node (lf 16040468655) (lf 1130514567479771162) (lf 16040468655) (lf 16040468655)) (lf 128106595131529) (lf 15906676909)) (node (node (lf 120958896783500) (lf 112163071557696) (lf 120958896783500) (lf 120958896783500)) (node (lf 34638576050203) (lf 1130500274633703462) (lf 34638576050203) (lf 34638576050203)) (lf 6376005711) (lf 1040503))) (node (node (node (lf 145140366835721) (lf 9445858999802391134396) (lf 145140366835721) (lf 145140366835721)) (node (lf 352291) (lf 139653010145376) (lf 352291) (lf 352291)) (node (lf 35738356162593) (lf 1130517867491098672) (lf 35738356162593) (lf 35738356162593)) (lf 6510223393)) (node (node (lf 3288473609) (lf 3162391) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 134703328968726) (lf 97318390292621) (lf 97318390292621)) (node (lf 15436677319) (lf 16846274756) (lf 15436677319) (lf 15436677319)) (lf 9076870068535266394310)) (node (node (lf 1507478) (lf 3195211) (lf 1507478) (lf 1507478)) (node (lf 12819226791) (lf 138000118136864) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 139654017630382)) (node (node (lf 2214846487) (lf 1638472) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 1130514568285077542) (lf 12685107373) (lf 12685107373)) (lf 1712209) (lf 1153058410315284712))) (node (node (node (lf 147337511043085) (lf 17249018049) (lf 147337511043085) (lf 147337511043085)) (node (lf 1324114368627269666) (lf 1130500272620437512) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1153027620096901296) (lf 134705745166440) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1859683)) (node (node (lf 5436219409) (lf 3178785) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 1103509462121775126) (lf 3288719403) (lf 3288719403)) (node (lf 4899528713) (lf 1130517869235929162) (lf 4899528713) (lf 4899528713)) (lf 8121032805)) (node (node (lf 155035032076315) (lf 3219847) (lf 155035032076315) (lf 155035032076315)) (node (lf 4362477613) (lf 16845930528) (lf 4362477613) (lf 4362477613)) (lf 1679437) (lf 966754)) (node (node (lf 4228112407) (lf 1867876) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1130500274902138922) (lf 1564735) (lf 1564735)) (lf 794697) (lf 2056379)))))
set_option maxRecDepth 524288 in
private def p9940 : Prog := (q (q (ReplayFast.packedGroup 6 0x354026830101160c4401980b30456007a00ec02d040a07f4101810b02b60574090812702d200741ba80bd01b601340428192821700b40c2800303f607fc19380b981b6044a030c1fb01de0184185402d83f603bc0168061017102ee02280ba815b07fc06a80ad001a03160fe815c80bf06c4098402d81de0174010c175030a07f40fd805f02ee023418382d7005a056c01a815f0042028605e81d4811b07ec030c0d503a9017e0ba8185000608140fe820303fe017c0ad815d001a04840938169003a0184042802d01aa02b2042c039027a0462030c1ff017a030c01780ad00860bfa02fc2e3060e0cfc01a809b027a0bdc0638222809b0cac19482ad030a0a1a016c30b05520c240c28165060d000e042804d000600b4050805f059a06d4173405f80e60184046810b00be0c82030c04d00c2042c01680a101620312030c10b009a02841428125013601cc01380b1045e097c11e807300c20c3c077832c824b02840268073005a092c0468357024a06d402f4125811a0284026809b00e60b84092835486af026c18281b5061d03161ab80c5064a06d4196435781360c0418281b5051d0d56182838706490cee147832c8643013404d830e850b00b40fe837506b20cec1b68284849702840858349030a07f41ab419383fa0c941958129030a0c9a05cc371030a0c2a050c10b01620284085832c8143013404d810b061e042c173804d0136064c039828f004e08bc12f824b01de028405380af01710286026802d012a028205cc0b9005200b407242e780060b4a147c0c5061d064e085804d0136000c039817505a60c3c058834900bf0cb4077805f05d502e605c802d03f6064a0dac1fb036902e601681fb03aa02e20a0c141044502e605c82ea850b04a41a040b9809a07ec01681d501620804103811d051e026c001820303fe0cb4169830f01720a12147c1fb005a075419680df03fe09ac0fd802d03aa000c026809b071d0a2e19e817106850a1e0b28326850b045c07782848483025c0618300809b00b40fd81d5009908e604c8130846f07f40b981750641022e0fe817302ea0c9c0948324809b0134044808b031f0bf4063832c8117063c045807306920d640694227845a0974114801484430d541a041d7815a025404f418f806a0baa098c227013d022e045804d870601341c9410183fa07ec0ff8101020a0a2a06bc1fd03f607fc1478107050d013602680d6821700b41ba405f824a017a06bc03500e6023e0478090809b045401a8073009a024c047c0d70485013600181ff03f6042c026808f03fa063a092c1fd03f608f412f8241031e024a06bc25b0472013a05fc1b103ad025e06280bf0621021601681fb0249000e11b8087010a01cc0fe813105f60cac173809b006a0c2c062809701ae0054114825d04420db41a0815d0242000a1b6c02d03f605c419d8349036b06d40eb4131826208dc01681fb03aa0bf2129c1fd06d904c601681fb026207541ac4131810a04c4129825d04520e541cb82da872b04c4129825d0452026c1ca82d7072f00d400a43958262095412d823100e600b40fd80c5004e049601a8124826304c404d808500e600b40fe80a1001a05741718327072a0c1a098c09b010a01cc01681fb072e075c04d81b1026206d419282e1072a0c121cbc32d05d60c3c1cac0c501ad0e4e01681fb024908de11b835f070700b40fd8382846f021407482db006a0054114825d046e01cc027439186b20d221c7c2d301de0c3a1c6c1ff016e02a21c5c0cf03a908ae115802687130bfc0778310870f03bc02f419383aa0c6a04dc1ff013504960ea82ea81a30494099409b81360344056418f8326063a1c2c0cb0141003e00780708707075416042b585920d7c15a438186b60dfe0d881d286bf020c1af437d81b607521b6c17502e60db21bdc1ff02250de6058837781b60dd60fd81d486e70b8c03b82ba86e307f4183812906090dbe01d82d486db0bdc09482f486d300fc0134365807600dc14d402180ea009c010822b845a09741154363840e08140364225844a08c40134223804e08b4111822900310d6e04c809e82cb07f40b24131824604c21aac12906750c861668129059d098e12d8238849308e412d823081af00d4069c015004e0d6c11440b1840e080c0ff80b101a6035c12480b9013602b2069c36301a60c6c124c1ff03f6092408540dd819a0db2069c2fd016202bc103820301ba02e4069826300760baa069c0d306aa0d64017808d0691098e06081ff03f60d7408a810a823305b403e80270462089412a812c816302c4190410f844608fc04940e38122009c1ad823e816307fc0fd836901620c6c08c810f0052038a058c365061e02c4131436d83fe0dae0fd811286d3098c1b2830f019a02c418d436782be055a124c119064108d601e834682cb05940ad42278492009c113823486bf07fc0fe835e86cb07fc06980a886c70bac03981ff03fa01d403b82d306be0b021b0c19106910d7e025806686bb0384013824f06b70974116435983fa05d40b98357867a04a41a1435583fe07ec014802b022500460088048821b07fc0fe806682170434016810a825304a40ae40f383fe03ca0a6c1e903e207e20a2c12706a904d60a2812502690126024814d00350d560b1815886a705240994351831603f410b434f8316085a1a6c0d90141) (q (ReplayFast.packedGroup 6 0x35400580bd005a017c09c803700f5017e07482b8806f026402f817301d20af2016c0e90561006605e8001000607f40fd82c30322000404682c501320b1c01b81fb00320b4411b802c80c30324030835f00ea007401a806300fb0bdc03dc0e9057501d6000800303fa07ec0c88018806b00d401b82d880c705c405e80d280c3000416780c9003a0004163800303fa07ec0c8800105860dd406a82c5013205c4061803703f60064016405d812e090417f401d8212027c001805d0196007202ec109009b007c019c35f006500761038205003900e603f82c080670bf407482c0803f0004169401d805e010c038401980fe020415e835f05a1000600180010062006405880db005d006600c809f03fe07f400e80bf000200dc01a82d9000200cc01a8084803304240008037000607fc0fe801d0072006405f83108003000405883770003000400181fd03f6007c045802b83220caa010c10101ad006618b82ff01aa0082000c001016207ec00080db00060dea000c019013e00ac03a805d00fa000404d824100f500ae000809b0602007e03e801d040e0804080811d01ad0066064800180ea01340c78027045e097c11e8001013e01d406e400180c2007c03a804d031e01f400e800303fa0064194832505e20c040948021064e00ac000813506450006013822f04be095c0f381e3036206e409881470001006602682fd00c201d4026818f00ba007404a80630362009c116825d04520cf400c813b026d0256026830e80c7009c116825d049e07fc0988095020202ac05780e080c301d4026818f004e08bc12f823d00c20594096406180fa007c026834700ea063c001830f004200ac00e801f068e009c117825f04ae01740fe80b3066e0d240a2806106860d2c091814b0151013603a807d03f6018c04b807b009a0bc203dc027045e097c11e80dc80c7018c046830080c7018c03a80a100ba030c046837105da088c09d8027045e097c12b801d03f607540e9802b00be00060be800106cd01d603d807505b50286050807d012e0074013822f04be08f4053816305e1029e118825b048e07ec1c040a1803a07f40fd8063011a0284180807b004e088c117813b04be0c0c11e8257028a04bc0ea80a7005602a60ab815f02f9018e02e801f03fe0be41848329018e0354054807b017501761bc807d063601f4188807b011a018c17f401f803e05b40598140803f02b405880ad0172000c0fe81fb00ba02b40c78027045a0974114801f067a006409d80d1066d02e604d833b013e01ec013822f04be08f404d80b8817702bc00e810106b902e6056805b071e04b2056c00303f607fc05c80c9000607f40fd805d003e02b40fd80bb05e20234060804d060102ee00f80ad0186009c117825f047a02ec06ec0ef025902ee0fd801f03a606c40ea80d5004e08c412d82470176088c0d98143061902b603e81fb06220c4c03d808d02160bfc17780bd0099007e00f80b1000607f40fd805d003e02b404d8168815b007c0c780ad0232009a056c23104b60954090401f83f60df4064800303fa07ec02e813d00fa007c04b822280c701f404b8027045e097c11e80a5003a0e24031401f80fa007c06e80bd01820bc200fc07d06220bfc05680d5003d05a619d80dc82cb03bc04f412d803a018a08cc07b013d037609e8222817f03bc136401f80fa07ec05e801f004d01f606e80cb00fa0dd41ac80be80fb0374065800300fa01ec08c405d8322017203ec07d01ba000c0fd80cb06f502fe00181fd03f60d8203ec0dd013601f419d80d280fb033c06e405d80f601f4195401f817e08c412d8255045e097c11e805d003e04bc19340dd825a000c06e412d82b6000c0fe81fb025a0644084839082c703bc0314121827a04820adc109013d05060fe816f02d60882096c109031e01ec0694121825a048409180c5068504be03d801d0246018c07780a6824b009c124804e803b02cc00e40a183f6028208cc1fb03fe01d408982da810b0b5c04282a6821703640da410983f60e2a064c1fb0191033e0658374819303640ea40bd8186031c17740bb83fe0bd418280d503ad02ce0fe81fb00060642053c08d060d0216064838c803b00740428348813f02c41964085803a07f4042815d024e0cda042c185068600760fe801d010a05740938332810b00741a08375017a033c06c80db01aa0c6417d832b061600dc04c807b02aa07ec016405d82d6048c00fc13d025d00760fe81fb00fa06141ba80bd019e036406d80d5003e00741808193064e0c440ad8163006e0dfc04f401d803e0dd406a80d9019e02f40c2807d003a07f4042812902b605940b18303014e07ec0e981b1013e0bd402e8312813f05d4112809e814f00dc01982aa813f091c1ad82f2810b035406c80cf017a0c1c18a82f7006e0172030c03702ea050202ec09903f6074c0d8809f0262091c0c6825b049a094405380df0211007e1ba80db017a06140fe801f03260c9c194815d0242021200fc37501b202f40c2807d03fa07ec00f805d02520574090812706fe0cc403e803902de021411c82f480bb07ec19f82f7007205bc026c099005b0dfc098401f86ea03540c2807d003d0086103820303fe02a405d802e803f00841b8401d803a007c06d80610655007e00181fb03fe0184089832a803b0174016801d02ee0dd405e80cf01b6) (ReplayFast.packedGroup 5 0x2e0f581ae801307a40fc400783fe03c2001c06b042a01a2000c363003e0034001836300b60ad416d800706220c9c00082a1001e01dc04d805d0015000e003836300060c54171803b022e0d7c15d82e306e6023a001c007001a026c02e8201040e04741b1801d001e006403f8009010e006c0018201040a066403f8015002d006e0b9836c802f07ec0ff8319032a0a341448103052d00261b18007040e026c02e801d003201fc007820500e2010400d80170012000e027823b04b208cc001804905bd005e01780d9002e05241454009800e026c02e801900fe00541b181fd03fe019c0048007069a0c6a00cc007013601741b1835f003205c415c810b058100761af8001053e0d9414c829b00fe045c00e8087054605cc092401d800207f40fd8091048a0964119802702e60644151400d800e0d8c02d8001001a0ad415083270622003c16d82f10182000415080770017002c19480490645002e01d800b032e043c116400d86c60d7c03e83630402081c003811d004202f40aa801900fe0034018801d004d00361b1800703c60804103811d00420554006800f03c2006c014815103ee03b2014c0bd003201fc00e80038006009c18b803b05c9007603f822d04ba08fc07482ef05aa0dbc01b401986be0abc1598079002b00ec08b80e2801b0d7c000829d01d20a62003c02b003200ac065836303ce078c1c280a3000e0024006810d0052007400d801506a604240a881b6802b0d8c015838500120434043802900e607fc10281fb0402066c00a82e3068206541448107052d0056065809b019e0cec073811505d6005c00a80e28057056c1b181090065007e1af8056801f081c102800e803b000408482a48033032404f401782d60d1a00ac23505d5002e0b58368800705ac013803f007a0b62000c0010006036c058400383fe000c1b580018002000c0fe81ff002e0b24033800b002a057419340158002005c16481fd03fe000c0338009002a0bc41a6809e802b000400b82b5002a01dc16d4015803a005c18881fd000600d400a822904ba08b406081fb004e05cc0154017802e000400180c50016049c08682ca802f006400f835f00720064016809b003e07f40ff800300ce002c00e8035051e01340fd805f0672005c013835903220d0200bc22d04ba08a400b405f803200b404d81fd0006007401a828f03f6089c013817306c1005e00b813b0265013600c801d005a026c00f835f006a00e4147812b0516009c116825d045204fc00b4037822e0242016c04d0033032403a800303fa07ec0c8801d006a02f400c82fb04a6034a00cc01d00c200641af8003006a07f40ff806706ea))) (q (q (ReplayFast.packedGroup 4 0x15a01ec1e903f6086c00c403b82c202d40ee400b82fe09da000c00b000100760f78218802b05ec0bc8278801b003401d4013831200f2006c049009607b40dd81df033e011400a800d0426010c009801c804703f4011818b00dd00ae0a9802a8097060413e40438422082c0ce403b83da07ca019c08900a1006e01d8272803307441a840118022015401380428023012c019801b063e0cd40298011057e00641a2401b809600cc026814f02a20c741978053056e006600c807704c6090c00d404d83d607a40e34033841a08240f482e905ba053c008819d0065012e0f581e9050201260df827e808b073c00a4043841e0834036403d843a067200dc03d0035006603b804e801705640d381270015004e009801880830414083826a807f02940d181ca8053054c014403981be076a019c03300720a52017c1eb039a00ba01dc09d04c100be0ff802e8073060c148401f83fe007a01bc1ef020a086201ac1a1037a06a2019c17f03020a4a007c21b001d00c6089811101ea03ca007c1f1001d008607e8020805f03e41a7402d834606a2015c1a3039100a60d281c8804b010c05b8024804f020c02580508043062c0118070803f03dc10b401d831201c200dc1970125006602281670049005e10d814c802b07ac0d5400f83d207da006c1eb0359) (ReplayFast.packedGroup 3 0x3c1414013808a004c01b801e8027005c141400d8026003201ec03d0019000e00180408037000c00d4017802e0032007c00f001901160fa800c8087000c1394033800609ba018c1c10019009e0e1800c804b000c13a4023838a0032010c00304c1007e0018270800f03e400f80068007000c006401f80ca09ea00cc18704f500060fe8000801b00341404013802605dc00781bb03b100460088018802b004400f400982f209da002c01504ed00060e780210001000e07580fb043e00240f280170086016408f80570066033402380270112001400180e5004600940184033843e00cc08d404381d6087c08d40338066)) (q (ReplayFast.packedGroup 2 0x140ec4003801e06ec016827e8003003c00981bb0506005c0f78001003600840118219000600bc01980090075000614181ef001e00040218219002603fc00181ff002200ac01f80068003004c01881cf004a007407f80030002005400880290031005e01b828280230044019400f801e007400f8105001f) (ReplayFast.packedGroup 1 0x3e000400781bb000600140138023007209a401a8266800b00340dd800b00720992001c00d001e06ec0018023007a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9940 : (runProg 5 (evenMask 217) (s9940,get4 s9940 0) p9940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  intro h20 h28 h30 h43 h44 h46 h55 h56 h64 h80 h84 h90 h91 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4153 u20 20) u43 43) u84 84) u107 107)
  have u67 := (R (R (R (R Z4154 u20 20) u43 43) u84 84) u107 107)
  have u5 := (R (R (R (R Z4155 u20 20) u43 43) u84 84) u107 107)
  have u69 := (R (R (R (R Z4156 u20 20) u43 43) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z5079 u20 20) u43 43) u84 84) u90 90) u107 107)
  have u27 := (R (R (R (R (R Z5093 u20 20) u43 43) u84 84) u91 91) u107 107)
  have u42 := (R (R (R (R (R Z5148 u20 20) u43 43) u84 84) u106 106) u107 107)
  have u53 := (R (R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3566 u209 209)
  have u166 := (R Z3675 u211 211)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u41 := (R u44 (R u42 (R u10 Z2140 10) 42) 44)
  have u34 := (R u44 (R u42 (R u10 Z2151 10) 42) 44)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u82 := (R u18 Z864 18)
  have u76 := (R (R (R (R (R Z4759 u12 12) u20 20) u43 43) u84 84) u107 107)
  have u78 := (R (R (R (R (R Z4912 u14 14) u20 20) u43 43) u84 84) u107 107)
  have good : Claims4 f s9940 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3195 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u27 Z1554 27),Z6460,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u44 (R u42 Z2254 42) 44)⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z3317,(R (R (R Z269 u2 2) u5 5) u14 14),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5996,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1659,(R (R Z6568 u28 28) u55 55),Z1659,Z1659⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z361 71),Z3470,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z6232 u55 55),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1828,Z6664,Z1828,Z1828⟩,Z2694⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R (R Z5060 u20 20) u84 84),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨(R Z1203 u20 20),(R Z6324 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R u121 Z2950 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3200 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),(R (R Z5552 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,Z6476,Z1577,Z1577⟩,(R u126 (R u78 Z2390 78) 126)⟩,⟨⟨(R u71 Z320 71),Z3351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6056,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u65 Z1698 65),Z6584,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3505,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z6260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1851,(R Z6708 u55 55),Z1851,Z1851⟩,(R (R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R Z5068 u20 20) u84 84),(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨(R u27 Z1358 27),(R Z6342 u80 80),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z1976,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3207 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z779 u12 12) u14 14),(R (R Z5673 u43 43) u107 107),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1604 u91 91),Z6500,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R (R Z2453 u103 103) u107 107)⟩,⟨⟨Z334,Z3385,Z334,Z334⟩,⟨(R u18 Z1077 18),Z6188,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6612 u34 34),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2613⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z3609,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u71 Z1167 71),Z6284,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1863,(R u126 Z2818 126)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107),(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨Z1497,Z6416,Z1497,Z1497⟩,(R u7 Z1990 7),(R u121 Z3045 121)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z164 u2 2) u3 3) u20 20)⟩,⟨(R u1 Z823 1),Z5964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z6524,Z1637,Z1637⟩,(R (R Z2503 u80 80) u108 108)⟩,⟨⟨(R u7 Z341 7),Z3425,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u82 82),Z6208,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6632,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,Z2661⟩,⟨⟨(R (R (R u76 (R Z598 u74 74) 76) u80 80) u108 108),Z3823,(R (R (R u76 (R Z598 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z598 u74 74) 76) u80 80) u108 108)⟩,⟨(R u71 Z1174 71),(R Z6308 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z1919 u69 69) u103 103),(R (R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z713 7),(R (R Z5141 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6432,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u56 Z2042 56),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R u126 Z3197 126),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u71 Z742 71),(R (R (R (R Z5164 u20 20) u43 43) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1557,(R Z6464 u34 34),Z1557,Z1557⟩,(R u44 (R u42 Z2256 42) 44)⟩,⟨⟨(R u78 Z293 78),Z3318,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6020,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u1 Z1672 1),(R Z6572 u34 34),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 (R u53 Z2512 53) 57)⟩,⟨⟨(R u71 Z363 71),Z3471,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z6244,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1837,(R Z6672 u55 55),Z1837,Z1837⟩,Z2700⟩,⟨⟨(R (R Z625 u5 5) u9 9),(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107),(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,⟨(R Z1229 u84 84),(R Z6328 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z1951,(R u121 Z2954 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3201 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z749 71),Z5565,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u91 91),Z6484,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u126 (R u78 Z2394 78) 126)⟩,⟨⟨(R u71 Z321 71),Z3372,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6060,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,(R Z2608 u82 82)⟩,⟨⟨(R u65 Z424 65),Z3519,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z6264 u34 34),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1856,(R Z6712 u55 55),Z1856,Z1856⟩,(R (R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R Z5102 u20 20) u84 84),(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u76 Z1439 76),(R (R Z6348 u55 55) u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u7 Z1981 7),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3208 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z780 u12 12) u14 14),(R (R Z5678 u43 43) u107 107),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1605 u91 91),Z6508,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2454⟩,⟨⟨(R u7 Z335 7),Z3386,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z6192,Z1079,Z1079⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6620 u34 34),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,Z2645⟩,⟨⟨(R u76 Z580 76),Z3642,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u71 Z1169 71),(R Z6292 u55 55),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u53 Z1879 53),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨⟨Z705,(R (R Z5121 u20 20) u84 84),Z705,Z705⟩,⟨Z1498,(R Z6420 u34 34),Z1498,Z1498⟩,(R u7 Z1992 7),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R u126 Z3291 126),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u65 Z849 65),(R Z5972 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1655 u80 80),(R Z6532 u55 55),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2504 u80 80)⟩,⟨⟨(R u7 Z342 7),Z3427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u82 82),Z6212,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z1818,Z6644,Z1818,Z1818⟩,Z2666⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,⟨(R u71 Z1175 71),(R Z6316 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5157 u20 20) u43 43) u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6440,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u56 Z2047 56),(R u126 (R u121 Z3151 121) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3198 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),Z5222,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u27 Z1560 27),Z6468,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2310⟩,⟨⟨(R Z296 u69 69),Z3322,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,(R Z6028 u55 55),Z1023,Z1023⟩,⟨(R u65 Z1689 65),Z6576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u71 Z364 71),Z3472,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z6248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1845,Z6682,Z1845,Z1845⟩,Z2706⟩,⟨⟨(R u78 Z635 78),(R (R Z5066 u20 20) u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6332 u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z1954,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z3205 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),(R (R Z5618 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u91 91),Z6488,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2415⟩,⟨⟨(R u71 Z330 71),Z3382,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6068,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6600 u55 55),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R Z2610 u82 82)⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,⟨(R u71 Z1163 71),Z6268,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1857,(R u126 Z2815 126)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R Z5107 u20 20) u84 84),(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6404,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u7 Z1984 7),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R u126 Z3209 126),(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20)⟩,⟨Z811,(R (R Z5800 u43 43) u107 107),Z811,Z811⟩,⟨Z1606,Z6512,Z1606,Z1606⟩,(R u44 Z2461 44)⟩,⟨⟨(R u7 Z339 7),Z3388,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u18 Z1088 18),Z6200,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6622 u34 34),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2658⟩,⟨⟨(R (R (R u76 (R Z594 u74 74) 76) u80 80) u108 108),Z3645,(R (R (R u76 (R Z594 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z594 u74 74) 76) u80 80) u108 108)⟩,⟨(R u71 Z1171 71),(R Z6300 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u53 Z1885 53),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z5122 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1530 126),Z6424,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u7 Z1995 7),Z3115⟩⟩,⟨⟨⟨Z247,(R u126 Z3302 126),Z247,Z247⟩,⟨(R u26 (R u18 Z882 18) 26),Z5980,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R Z1656 u80 80),(R (R Z6538 u28 28) u34 34),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2506 u80 80) u108 108)⟩,⟨⟨(R u7 Z343 7),Z3443,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z6224,Z1129,Z1129⟩,⟨Z1825,(R Z6652 u55 55),Z1825,Z1825⟩,(R u56 Z2667 56)⟩,⟨⟨Z615,Z3866,Z615,Z615⟩,⟨Z1182,(R (R Z6318 u34 34) u80 80),Z1182,Z1182⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R u56 (R Z2903 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5158 u20 20) u43 43) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6448 u55 55),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R (R Z2079 u103 103) u120 120),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3199 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z5513,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u27 Z1566 27),Z6472,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u126 (R u78 Z2384 78) 126)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3326,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1044 u5 5),(R Z6044 u80 80),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u65 Z1692 65),Z6580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z366 71),Z3501,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z6252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1850,(R Z6688 u55 55),Z1850,Z1850⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R Z651 u69 69),(R (R Z5067 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6340 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z1963,(R u121 Z2958 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z3206 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z754 u80 80),Z5631,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1603,(R Z6492 u55 55),Z1603,Z1603⟩,(R (R Z2448 u103 103) u107 107)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3384,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1076,(R Z6176 u80 80),Z1076,Z1076⟩,⟨(R Z1788 u3 3),(R Z6610 u34 34),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2611 u82 82)⟩,⟨⟨(R (R (R (R Z515 u3 3) u9 9) u12 12) u43 43),Z3545,(R (R (R (R Z515 u3 3) u9 9) u12 12) u43 43),(R (R (R (R Z515 u3 3) u9 9) u12 12) u43 43)⟩,⟨(R u71 Z1165 71),Z6272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1860,(R u126 Z2816 126)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5116 u20 20) u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1461,Z6408,Z1461,Z1461⟩,(R u7 Z1986 7),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),(R u126 Z3210 126),(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,⟨(R u18 (R u1 Z817 1) 18),(R (R Z5801 u43 43) u107 107),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1614,Z6516,Z1614,Z1614⟩,(R u44 Z2472 44)⟩,⟨⟨(R u7 Z340 7),Z3422,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R Z6202 u34 34),Z1105,Z1105⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z6628 u34 34) u55 55),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,Z2660⟩,⟨⟨(R (R (R u76 (R Z595 u74 74) 76) u80 80) u108 108),Z3663,(R (R (R u76 (R Z595 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z595 u74 74) 76) u80 80) u108 108)⟩,⟨(R u71 Z1172 71),(R Z6304 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z1893 u5 5),(R (R Z2877 u103 103) u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5129 u20 20) u43 43) u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z6428,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2030,(R Z3118 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u14 14),(R u126 Z3303 126),(R (R (R Z268 u2 2) u5 5) u14 14),(R (R (R Z268 u2 2) u5 5) u14 14)⟩,⟨(R (R Z940 u3 3) u20 20),Z5988,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1658 u80 80),(R Z6562 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2507⟩,⟨⟨(R u7 Z344 7),Z3469,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z6226,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z1827 44),Z6656,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2677 56)⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z3868,(R (R (R Z620 u5 5) u9 9) u14 14),(R (R (R Z620 u5 5) u9 9) u14 14)⟩,⟨(R u56 Z1197 56),(R (R Z6320 u34 34) u80 80),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z1924,(R (R (R (R u57 (R (R Z2948 u25 25) u41 41) 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6452,Z1553,Z1553⟩,(R u44 (R u42 Z2253 42) 44),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9940 ok9940)
